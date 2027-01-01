import Mathlib
import PvsNP.Fortune

/-!
# Mahaney's theorem: pruning the witness tree with the left set

Mahaney (1982) proved: if some sparse set is NP-hard under polynomial-time many-one
reductions, then P = NP.  The proof given by Ogihara and Watanabe uses the *left set* of a
formula: the pairs (formula, partial assignment `u`) such that some satisfying assignment
lies at or to the right of the leftmost leaf below `u`.  The left set is in NP, so a
reduction to a sparse set codes it into few values.  A level-by-level search of the tree of
partial assignments can then discard all but polynomially many nodes per level and still
keep an ancestor of the rightmost satisfying assignment.

This file formalizes that pruning procedure, its invariant, its size bound and its
correctness in an abstract setting, and instantiates it with CNF formulas.

## Setting

Witness candidates are the leaves `w : List Bool` of length `n`; `good w` is the leaf test.
A node `u` of length at most `n` stands for the leaves that extend it.

* `rank u` is the position of `u` among the nodes of its length, from the left (its binary
  value).  `rank_lt_rank_iff` and `rank_le_rank_iff` show that on nodes of equal length this
  is the lexicographic order of `List Bool` with `false < true`.
* `pad n u` is the leftmost leaf below `u`.
* `LeftSet good n u`: some witness `w` has `rank (pad n u) ≤ rank w`; `leftSet_iff_lex`
  restates this as `pad n u ≤ w` lexicographically.
* Hypothesis of the main theorems: a code function `f` and a finite set `S` with `|S| ≤ p`
  such that `LeftSet good n u ↔ f u ∈ S` for all nodes of length at most `n`.  (Membership
  form for the left set itself; `Fortune.lean` uses the complement of satisfiability.)

## The algorithm

`level f p j` is the list of nodes kept at depth `j`, sorted from left to right.  It starts
from the root, and `step` expands every kept node to its two children (`children`) and
prunes:

1. `pruneCodes`: scanning from the right, when the code of a node `u` already occurs at a
   kept node `v` to its right, delete `u` and all kept nodes between `u` and `v`;
2. keep only the leftmost `p` nodes.

`S` is not an input of the algorithm, only the bound `p` is.

## Main results

* `LeftSet.mono`, `LeftSet.mono_lex`: the left set is closed to the left.
* `exists_isRightmost`, `leftSet_iff_of_isRightmost`: if a witness exists there is a
  rightmost one, `w`, and at depth `j` the left set consists of the nodes at or to the left
  of `w.take j`.
* `pruneCodes_cut`, `mem_take_pruneCodes`: if the codes in `S` are exactly those of an
  initial segment of a list ending at `y`, then `y` survives both pruning rules.
* **Invariant** `take_mem_level`: under the hypothesis, the ancestor `w.take j` of the
  rightmost witness is kept at every depth `j ≤ n`.
* **Size** `length_level_le`: at most `p` nodes are kept at every depth; `examined_le`: at
  most `2 * p * n` nodes are generated in total.
* **Correctness** `any_good_level_iff`: some leaf kept at depth `n` is good exactly when a
  witness exists.  `getLast?_filter_level`: the last good kept leaf is the rightmost witness.
  `filter_level_eq_nil`: without witnesses no kept leaf is good.
* **Contrast** `length_fullLevel`, `mem_fullLevel`: without pruning, depth `j` has all `2 ^ j`
  nodes.
* `any_good_level_oracle`: the hypothesis is consistent for every `good` (with a
  non-computable code function and `p = 1`, where the algorithm is a binary search).
* **CNF formulas**: `leftSet_cnf_iff`, `leftSet_cnf_iff_lex` (a node is in the left set of
  `φ` exactly when some satisfying assignment is lexicographically at least `pad n u`), and
  `mahaney_cnf`, `mahaney_cnf_lex`, `mahaney_cnf_of_reduction`: if `g (φ, u) ∈ S` codes the
  left set of `φ` with `|S| ≤ p`, the pruning decides satisfiability of `φ`, keeping at most
  `p` nodes per depth and generating at most `2 * p * n` nodes.

## Proof idea

Let `y` be the ancestor at the current depth of the rightmost witness.  The nodes at or to
the left of `y` are in the left set, so their codes are in `S`; the nodes to the right of
`y` are not, so their codes are outside `S`.  Rule 1 therefore never matches a node at or
left of `y` with a node right of `y`, and when it deletes an interval that starts at or left
of `y` the interval ends at or left of `y`, at a kept node; so `y` is never deleted.  After
rule 1 the codes are distinct, so at most `|S| ≤ p` kept nodes lie at or left of `y`, and
`y` is among the leftmost `p`.

## Why the left set

Membership in the left set has a short certificate (`leftSet_cnf_iff_lex`: a satisfying
assignment that is lexicographically at least `pad n u`), which is why a many-one reduction
of an NP-complete set to a sparse set provides the hypothesis.  Fortune's argument needs the
corresponding statement for unsatisfiability, hence a coNP-hard sparse set.  This remark is
not formalized: NP and reductions are not defined here.

## What is not proved

Turing machines, polynomial time, the classes P and NP, many-one reductions and sparse sets
as languages are not formalized, so the implication "a sparse NP-hard set gives P = NP" is
NOT proved in this file; only the combinatorial pruning core is.  The costs of evaluating
the code function and the leaf test are not measured; `examined` counts generated nodes.  No
sparse NP-hard set is known, and nothing here says anything about whether P equals NP.
-/

open Finset

namespace PvsNP.Mahaney

/-! ## Positions of nodes and the left-to-right order -/

/-- The position of a node among the nodes of its length, counted from the left: its binary
value, with the first decision as the most significant bit. -/
def rank : List Bool → ℕ
  | [] => 0
  | b :: u => b.toNat * 2 ^ u.length + rank u

/-- Position of a concatenation. -/
theorem rank_append (u v : List Bool) : rank (u ++ v) = rank u * 2 ^ v.length + rank v := by
  induction u with
  | nil => simp [rank]
  | cons b u ih =>
    simp only [List.cons_append, rank, ih, List.length_append, pow_add]
    ring

/-- Position of a child: `2 * (position of the parent) + (last decision)`. -/
theorem rank_concat (u : List Bool) (b : Bool) : rank (u ++ [b]) = 2 * rank u + b.toNat := by
  rw [rank_append]
  simp [rank, mul_comm]

/-- The position of a node of length `k` is below `2 ^ k`. -/
theorem rank_lt (u : List Bool) : rank u < 2 ^ u.length := by
  induction u with
  | nil => simp [rank]
  | cons b u ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> simp
    have hmul : b.toNat * 2 ^ u.length ≤ 1 * 2 ^ u.length := Nat.mul_le_mul_right _ hb
    simp only [rank, List.length_cons, pow_succ]
    omega

/-- The all-`false` node is the leftmost of its length. -/
theorem rank_replicate_false (k : ℕ) : rank (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, rank, ih]

/-- **Positions agree with the lexicographic order** (`false < true`) on nodes of the same
length: strict version. -/
theorem rank_lt_rank_iff : ∀ {u v : List Bool}, u.length = v.length → (rank u < rank v ↔ u < v)
  | [], [], _ => by simp [rank]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: v, h => by
    have hl : u.length = v.length := by simpa using h
    have ih := rank_lt_rank_iff hl
    have hu := rank_lt u
    have hv := rank_lt v
    rw [hl] at hu
    rw [List.cons_lt_cons_iff, ← ih]
    simp only [rank, hl]
    obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ v.length := ⟨_, rfl⟩
    rw [← hN] at hu hv ⊢
    cases a <;> cases b <;> simp [Bool.lt_iff] <;> omega

/-- **Positions agree with the lexicographic order** on nodes of the same length. -/
theorem rank_le_rank_iff {u v : List Bool} (h : u.length = v.length) :
    rank u ≤ rank v ↔ u ≤ v := by
  rw [← not_lt, ← not_lt, rank_lt_rank_iff h.symm]

/-- The leftmost leaf below the node `u`: `u` extended by `false` to length `n`. -/
def pad (n : ℕ) (u : List Bool) : List Bool :=
  u ++ List.replicate (n - u.length) false

/-- The leftmost leaf below a node of depth at most `n` has length `n`. -/
theorem length_pad {n : ℕ} {u : List Bool} (h : u.length ≤ n) : (pad n u).length = n := by
  simp [pad]
  omega

/-- Position of the leftmost leaf below `u`. -/
theorem rank_pad (n : ℕ) (u : List Bool) : rank (pad n u) = rank u * 2 ^ (n - u.length) := by
  rw [pad, rank_append, rank_replicate_false, List.length_replicate, add_zero]

/-! ## The left set -/

section LeftSet

variable {good : List Bool → Bool} {n : ℕ}

/-- **The left set.** A node `u` is in the left set when some witness (a leaf `w` of depth
`n` with `good w`) lies at or to the right of the leftmost leaf below `u`. -/
def LeftSet (good : List Bool → Bool) (n : ℕ) (u : List Bool) : Prop :=
  ∃ w, good w = true ∧ w.length = n ∧ rank (pad n u) ≤ rank w

/-- The left set in lexicographic terms: `u` is in it when some witness `w` satisfies
`pad n u ≤ w` in the lexicographic order of `List Bool`. -/
theorem leftSet_iff_lex {u : List Bool} (hu : u.length ≤ n) :
    LeftSet good n u ↔ ∃ w, good w = true ∧ w.length = n ∧ pad n u ≤ w := by
  constructor
  · rintro ⟨w, hg, hl, hle⟩
    exact ⟨w, hg, hl, (rank_le_rank_iff ((length_pad hu).trans hl.symm)).1 hle⟩
  · rintro ⟨w, hg, hl, hle⟩
    exact ⟨w, hg, hl, (rank_le_rank_iff ((length_pad hu).trans hl.symm)).2 hle⟩

/-- The root is in the left set exactly when a witness exists. -/
theorem leftSet_nil : LeftSet good n [] ↔ ∃ w, good w = true ∧ w.length = n := by
  constructor
  · rintro ⟨w, hg, hl, -⟩
    exact ⟨w, hg, hl⟩
  · rintro ⟨w, hg, hl⟩
    refine ⟨w, hg, hl, ?_⟩
    rw [rank_pad]
    simp [rank]

/-- **Monotonicity of the left set.** If `u` is at or to the left of `v` (same length) and
`v` is in the left set, then so is `u`. -/
theorem LeftSet.mono {u v : List Bool} (hlen : u.length = v.length) (huv : rank u ≤ rank v)
    (hv : LeftSet good n v) : LeftSet good n u := by
  obtain ⟨w, hg, hl, hle⟩ := hv
  refine ⟨w, hg, hl, le_trans ?_ hle⟩
  rw [rank_pad, rank_pad, hlen]
  exact Nat.mul_le_mul_right _ huv

/-- Monotonicity of the left set, stated with the lexicographic order. -/
theorem LeftSet.mono_lex {u v : List Bool} (hlen : u.length = v.length) (huv : u ≤ v)
    (hv : LeftSet good n v) : LeftSet good n u :=
  hv.mono hlen ((rank_le_rank_iff hlen).2 huv)

/-- `w` is the rightmost witness. -/
def IsRightmost (good : List Bool → Bool) (n : ℕ) (w : List Bool) : Prop :=
  good w = true ∧ w.length = n ∧ ∀ w', good w' = true → w'.length = n → rank w' ≤ rank w

/-- If a witness exists, a rightmost witness exists. -/
theorem exists_isRightmost (h : ∃ w, good w = true ∧ w.length = n) :
    ∃ w, IsRightmost good n w := by
  classical
  obtain ⟨w₀, hg₀, hl₀⟩ := h
  have hb : ∀ w : List Bool, w.length = n → rank w ≤ 2 ^ n := fun w hw => by
    have := rank_lt w
    rw [hw] at this
    exact this.le
  have hspec := Nat.findGreatest_spec
    (P := fun k => ∃ w, good w = true ∧ w.length = n ∧ rank w = k) (hb w₀ hl₀)
    ⟨w₀, hg₀, hl₀, rfl⟩
  obtain ⟨w, hg, hl, hv⟩ := hspec
  refine ⟨w, hg, hl, fun w' hg' hl' => ?_⟩
  rw [hv]
  exact Nat.le_findGreatest (P := fun k => ∃ w, good w = true ∧ w.length = n ∧ rank w = k)
    (hb w' hl') ⟨w', hg', hl', rfl⟩

/-- With a rightmost witness `w`, the left set at depth `j` is the set of nodes at or to the
left of the ancestor `w.take j` of `w`. -/
theorem leftSet_iff_of_isRightmost {w : List Bool} (hw : IsRightmost good n w)
    (u : List Bool) : LeftSet good n u ↔ rank u ≤ rank (w.take u.length) := by
  obtain ⟨hg, hl, hmax⟩ := hw
  have hsplit : rank w = rank (w.take u.length) * 2 ^ (n - u.length) + rank (w.drop u.length) := by
    conv_lhs => rw [← List.take_append_drop u.length w]
    rw [rank_append, List.length_drop, hl]
  have hdrop : rank (w.drop u.length) < 2 ^ (n - u.length) := by
    have := rank_lt (w.drop u.length)
    rwa [List.length_drop, hl] at this
  have hpad := rank_pad n u
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ (n - u.length) := ⟨_, rfl⟩
  rw [← hN] at hsplit hdrop hpad
  constructor
  · rintro ⟨w', hg', hl', hle⟩
    have h1 := hmax w' hg' hl'
    by_contra hlt
    have h2 : (rank (w.take u.length) + 1) * N ≤ rank u * N :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at h2
    omega
  · intro hle
    refine ⟨w, hg, hl, ?_⟩
    have h2 : rank u * N ≤ rank (w.take u.length) * N := Nat.mul_le_mul_right _ hle
    omega

end LeftSet

/-! ## The pruning algorithm -/

section Algorithm

variable {C : Type*} [DecidableEq C]

/-- The two children of every node of a level, in left-to-right order. -/
def children (A : List (List Bool)) : List (List Bool) :=
  A.flatMap fun u => [u ++ [false], u ++ [true]]

/-- **Pruning rule 1.** Scan the list from the right; when the code of a new element `u`
already occurs at a kept element `v` to its right, delete `u` and all kept elements between
`u` and `v`.  The result has pairwise distinct codes. -/
def pruneCodes {α : Type*} (f : α → C) : List α → List α
  | [] => []
  | u :: rest =>
    if f u ∈ (pruneCodes f rest).map f then
      (pruneCodes f rest).dropWhile fun v => decide (f v ≠ f u)
    else u :: pruneCodes f rest

/-- One level of the algorithm: expand to the children, apply pruning rule 1, then
**pruning rule 2**: keep only the leftmost `p` nodes. -/
def step (f : List Bool → C) (p : ℕ) (A : List (List Bool)) : List (List Bool) :=
  (pruneCodes f (children A)).take p

/-- The list of nodes kept at depth `j`.  Depth `0` is the root, truncated to `p` nodes like
every other depth (so that nothing is kept when `p = 0`). -/
def level (f : List Bool → C) (p : ℕ) : ℕ → List (List Bool)
  | 0 => [[]].take p
  | j + 1 => step f p (level f p j)

/-- The number of nodes generated below the kept nodes of depths `0, …, n - 1`; these are the
nodes whose codes the algorithm evaluates. -/
def examined (f : List Bool → C) (p n : ℕ) : ℕ :=
  ∑ j ∈ range n, (children (level f p j)).length

/-! ### Properties of the pruning rules -/

/-- Pruning rule 1 only deletes elements. -/
theorem pruneCodes_sublist {α : Type*} (f : α → C) :
    ∀ l : List α, (pruneCodes f l).Sublist l
  | [] => List.Sublist.slnil
  | u :: rest => by
    have ih := pruneCodes_sublist f rest
    rw [pruneCodes]
    split_ifs
    · exact ((List.dropWhile_suffix _).sublist.trans ih).cons u
    · exact ih.cons_cons u

/-- After pruning rule 1 the codes are pairwise distinct. -/
theorem nodup_map_pruneCodes {α : Type*} (f : α → C) :
    ∀ l : List α, ((pruneCodes f l).map f).Nodup
  | [] => List.nodup_nil
  | u :: rest => by
    have ih := nodup_map_pruneCodes f rest
    rw [pruneCodes]
    split_ifs with h
    · exact ih.sublist ((List.dropWhile_suffix _).sublist.map f)
    · rw [List.map_cons]
      exact List.nodup_cons.2 ⟨h, ih⟩

/-- Dropping a prefix whose elements satisfy `q` stops at the latest at an element `y` with
`q y = false`: if `y` or some element before it fails `q`, the part from `y` on survives. -/
theorem dropWhile_append_cons {α : Type*} (q : α → Bool) :
    ∀ (xs : List α) (y : α) (ys : List α), ((∃ x ∈ xs, q x = false) ∨ q y = false) →
      ∃ xs' : List α, xs'.Sublist xs ∧ (xs ++ y :: ys).dropWhile q = xs' ++ y :: ys
  | [], y, ys, h => by
    have hy : q y = false := by
      rcases h with ⟨x, hx, -⟩ | h
      · simp at hx
      · exact h
    exact ⟨[], List.Sublist.slnil, by simp [hy]⟩
  | x :: xs, y, ys, h => by
    cases hx : q x
    · exact ⟨x :: xs, List.Sublist.refl _, by simp [hx]⟩
    · have h' : (∃ x' ∈ xs, q x' = false) ∨ q y = false := by
        rcases h with ⟨x', hx', hq⟩ | h
        · rcases List.mem_cons.1 hx' with rfl | hx'
          · rw [hx] at hq
            exact absurd hq (by simp)
          · exact Or.inl ⟨x', hx', hq⟩
        · exact Or.inr h
      obtain ⟨xs', hsub, heq⟩ := dropWhile_append_cons q xs y ys h'
      exact ⟨xs', hsub.cons x, by simp [hx, heq]⟩

/-- **Pruning rule 1 keeps a cut point.** Let the list be `L ++ y :: R` and suppose that no
code of `L ++ [y]` occurs in `R`.  Then pruning rule 1 keeps `y`, and what it keeps before
`y` comes from `L` and what it keeps after `y` comes from `R`. -/
theorem pruneCodes_cut {α : Type*} (f : α → C) :
    ∀ (L : List α) (y : α) (R : List α), (∀ u ∈ L, ∀ v ∈ R, f u ≠ f v) →
      (∀ v ∈ R, f y ≠ f v) →
      ∃ L' R' : List α, pruneCodes f (L ++ y :: R) = L' ++ y :: R' ∧ L'.Sublist L ∧
        R'.Sublist R
  | [], y, R, _, hy => by
    refine ⟨[], pruneCodes f R, ?_, List.Sublist.slnil, pruneCodes_sublist f R⟩
    have hnot : f y ∉ (pruneCodes f R).map f := by
      intro hmem
      obtain ⟨v, hv, hfv⟩ := List.mem_map.1 hmem
      exact hy v ((pruneCodes_sublist f R).subset hv) hfv.symm
    simp [pruneCodes, hnot]
  | u :: L, y, R, hL, hy => by
    obtain ⟨L', R', heq, hL', hR'⟩ := pruneCodes_cut f L y R
      (fun x hx => hL x (List.mem_cons_of_mem u hx)) hy
    by_cases hmem : f u ∈ (pruneCodes f (L ++ y :: R)).map f
    · have hq : (∃ x ∈ L', decide (f x ≠ f u) = false) ∨ decide (f y ≠ f u) = false := by
        rw [heq] at hmem
        obtain ⟨v, hv, hfv⟩ := List.mem_map.1 hmem
        rcases List.mem_append.1 hv with hv | hv
        · exact Or.inl ⟨v, hv, by simp [hfv]⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          · exact Or.inr (by simp [hfv])
          · exact absurd hfv.symm (hL u List.mem_cons_self v (hR'.subset hv))
      obtain ⟨L'', hsub, hdrop⟩ := dropWhile_append_cons (fun v => decide (f v ≠ f u))
        L' y R' hq
      refine ⟨L'', R', ?_, (hsub.trans hL').cons u, hR'⟩
      rw [List.cons_append, pruneCodes]
      simp only [hmem, ↓reduceIte]
      rw [heq, hdrop]
    · refine ⟨u :: L', R', ?_, hL'.cons_cons u, hR'⟩
      rw [List.cons_append, pruneCodes]
      simp only [hmem, ↓reduceIte]
      rw [heq, List.cons_append]

/-- **Both pruning rules keep the cut point.** Let the list be `L ++ y :: R`, where the codes
of `L` and of `y` are in `S` and the codes of `R` are not, and let `|S| ≤ p`.  Then `y`
survives pruning rule 1 followed by the truncation to the leftmost `p` elements. -/
theorem mem_take_pruneCodes {α : Type*} (f : α → C) (S : Finset C) {p : ℕ} (hp : #S ≤ p)
    (L : List α) (y : α) (R : List α) (hL : ∀ u ∈ L, f u ∈ S) (hy : f y ∈ S)
    (hR : ∀ v ∈ R, f v ∉ S) : y ∈ (pruneCodes f (L ++ y :: R)).take p := by
  obtain ⟨L', R', heq, hL', -⟩ := pruneCodes_cut f L y R
    (fun u hu v hv h => hR v hv (h ▸ hL u hu)) (fun v hv h => hR v hv (h ▸ hy))
  have hpre : (L' ++ [y]) <+: (L' ++ y :: R') := ⟨R', by simp⟩
  have hnodup : ((L' ++ [y]).map f).Nodup := by
    have := nodup_map_pruneCodes f (L ++ y :: R)
    rw [heq] at this
    exact this.sublist (hpre.sublist.map f)
  have hsub : ((L' ++ [y]).map f).toFinset ⊆ S := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    rcases List.mem_append.1 hu with hu | hu
    · exact hL u (hL'.subset hu)
    · rw [List.mem_singleton.1 hu]
      exact hy
  have hlen : (L' ++ [y]).length ≤ p := by
    have h1 := card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, List.length_map] at h1
    exact h1.trans hp
  have hpre' : (L' ++ [y]) <+: (pruneCodes f (L ++ y :: R)).take p := by
    rw [heq]
    exact List.prefix_take_iff.2 ⟨hpre, hlen⟩
  exact hpre'.subset (by simp)

/-! ### Shape of the levels -/

/-- Expanding doubles the number of nodes. -/
theorem length_children (A : List (List Bool)) : (children A).length = 2 * A.length := by
  induction A with
  | nil => rfl
  | cons u A ih =>
    have : children (u :: A) = (u ++ [false]) :: (u ++ [true]) :: children A := rfl
    rw [this, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

/-- The nodes of the expanded list are the children of the nodes of the list. -/
theorem mem_children {A : List (List Bool)} {v : List Bool} :
    v ∈ children A ↔ ∃ u ∈ A, v = u ++ [false] ∨ v = u ++ [true] := by
  simp [children, List.mem_flatMap]

/-- Expanding a list sorted from left to right gives a list sorted from left to right. -/
theorem children_sorted {A : List (List Bool)} (h : A.Pairwise fun u v => rank u < rank v) :
    (children A).Pairwise fun u v => rank u < rank v := by
  rw [children, List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, h.imp ?_⟩
  · simp [rank_concat]
  · intro u v huv x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [rank_concat] <;> omega

/-- The nodes kept at depth `j` have length `j`. -/
theorem length_of_mem_level (f : List Bool → C) (p : ℕ) :
    ∀ (j : ℕ) (u : List Bool), u ∈ level f p j → u.length = j
  | 0, u, hu => by
    have := List.mem_of_mem_take hu
    simp at this
    simp [this]
  | j + 1, u, hu => by
    have h1 := (pruneCodes_sublist f _).subset (List.mem_of_mem_take hu)
    obtain ⟨u', hu', rfl | rfl⟩ := mem_children.1 h1 <;>
      simp [length_of_mem_level f p j u' hu']

/-- Every level is sorted from left to right. -/
theorem level_sorted (f : List Bool → C) (p : ℕ) :
    ∀ j : ℕ, (level f p j).Pairwise fun u v => rank u < rank v
  | 0 => (List.pairwise_singleton _ _).sublist (List.take_sublist _ _)
  | j + 1 => ((children_sorted (level_sorted f p j)).sublist
      (pruneCodes_sublist f _)).sublist (List.take_sublist _ _)

/-- **Size.** At most `p` nodes are kept at every depth. -/
theorem length_level_le (f : List Bool → C) (p j : ℕ) : (level f p j).length ≤ p := by
  cases j <;> simp [level, step, List.length_take]

/-- At most `2 * p` nodes are generated below each level, hence at most `2 * p * n` up to
depth `n`. -/
theorem examined_le (f : List Bool → C) (p n : ℕ) : examined f p n ≤ 2 * p * n := by
  unfold examined
  calc ∑ j ∈ range n, (children (level f p j)).length ≤ ∑ _j ∈ range n, 2 * p :=
        sum_le_sum fun j _ => by
          rw [length_children]
          exact Nat.mul_le_mul_left 2 (length_level_le f p j)
    _ = 2 * p * n := by simp [mul_comm]

/-! ### The invariant and correctness -/

section Main

variable {good : List Bool → Bool} {n : ℕ} {f : List Bool → C} {S : Finset C} {p : ℕ}

/-- **Invariant.** Suppose that the left set is coded into `S` by `f` and `|S| ≤ p`.  Then
at every depth `j ≤ n` the ancestor of the rightmost witness is among the kept nodes. -/
theorem take_mem_level (hS : ∀ u : List Bool, u.length ≤ n → (LeftSet good n u ↔ f u ∈ S))
    (hp : #S ≤ p) {w : List Bool} (hw : IsRightmost good n w) :
    ∀ j : ℕ, j ≤ n → w.take j ∈ level f p j
  | 0, _ => by
    have h1 : f [] ∈ S :=
      (hS [] (Nat.zero_le n)).1 (leftSet_nil.2 ⟨w, hw.1, hw.2.1⟩)
    have h2 : 1 ≤ p := (card_pos.2 ⟨_, h1⟩).trans_le hp
    rw [List.take_zero, level, List.take_of_length_le (by simpa using h2)]
    exact List.mem_singleton_self _
  | j + 1, hj => by
    have ih := take_mem_level hS hp hw j (by omega)
    have hjw : j < w.length := by
      rw [hw.2.1]
      omega
    have hy : w.take (j + 1) = w.take j ++ [w[j]] := (List.take_append_getElem hjw).symm
    have hmem : w.take (j + 1) ∈ children (level f p j) := by
      rw [hy]
      refine mem_children.2 ⟨w.take j, ih, ?_⟩
      cases w[j]
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hlen : ∀ u ∈ children (level f p j), u.length = j + 1 := by
      intro u hu
      obtain ⟨u', hu', rfl | rfl⟩ := mem_children.1 hu <;>
        simp [length_of_mem_level f p j u' hu']
    have hleft : ∀ u ∈ children (level f p j),
        (f u ∈ S ↔ rank u ≤ rank (w.take (j + 1))) := by
      intro u hu
      rw [← hS u (by rw [hlen u hu]; exact hj), leftSet_iff_of_isRightmost hw u, hlen u hu]
    obtain ⟨L, R, hsplit⟩ := List.append_of_mem hmem
    have hsorted := children_sorted (level_sorted f p j)
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsorted
    obtain ⟨-, ⟨hyR, -⟩, hLR⟩ := hsorted
    have hmemL : ∀ u ∈ L, u ∈ children (level f p j) := fun u hu => by
      rw [hsplit]
      exact List.mem_append_left _ hu
    have hmemR : ∀ v ∈ R, v ∈ children (level f p j) := fun v hv => by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    have key := mem_take_pruneCodes f S hp L (w.take (j + 1)) R
      (fun u hu => (hleft u (hmemL u hu)).2 (hLR u hu _ List.mem_cons_self).le)
      ((hleft _ hmem).2 le_rfl)
      (fun v hv h => by
        have := (hleft v (hmemR v hv)).1 h
        have := hyR v hv
        omega)
    rw [← hsplit] at key
    exact key

/-- The rightmost witness is among the leaves kept at depth `n`. -/
theorem isRightmost_mem_level
    (hS : ∀ u : List Bool, u.length ≤ n → (LeftSet good n u ↔ f u ∈ S)) (hp : #S ≤ p)
    {w : List Bool} (hw : IsRightmost good n w) : w ∈ level f p n := by
  have h := take_mem_level hS hp hw n le_rfl
  rwa [List.take_of_length_le hw.2.1.le] at h

/-- **Correctness.** Some leaf kept at depth `n` is good exactly when a witness exists. -/
theorem any_good_level_iff
    (hS : ∀ u : List Bool, u.length ≤ n → (LeftSet good n u ↔ f u ∈ S)) (hp : #S ≤ p) :
    (level f p n).any good = true ↔ ∃ w, good w = true ∧ w.length = n := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hg⟩
    exact ⟨u, hg, length_of_mem_level f p n u hu⟩
  · intro h
    obtain ⟨w, hw⟩ := exists_isRightmost h
    exact ⟨w, isRightmost_mem_level hS hp hw, hw.1⟩

/-- **The algorithm finds the rightmost witness.** The last good leaf among the leaves kept
at depth `n` is the rightmost witness. -/
theorem getLast?_filter_level
    (hS : ∀ u : List Bool, u.length ≤ n → (LeftSet good n u ↔ f u ∈ S)) (hp : #S ≤ p)
    {w : List Bool} (hw : IsRightmost good n w) :
    ((level f p n).filter good).getLast? = some w := by
  have hmem : w ∈ (level f p n).filter good :=
    List.mem_filter.2 ⟨isRightmost_mem_level hS hp hw, hw.1⟩
  obtain ⟨s, t, hsplit⟩ := List.append_of_mem hmem
  have hsorted : ((level f p n).filter good).Pairwise fun u v => rank u < rank v :=
    (level_sorted f p n).sublist List.filter_sublist
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsorted
  obtain ⟨-, ⟨hwt, -⟩, -⟩ := hsorted
  have ht : t = [] := by
    rcases t with _ | ⟨v, t⟩
    · rfl
    · exfalso
      have hv : v ∈ (level f p n).filter good := by
        rw [hsplit]
        simp
      obtain ⟨hv1, hv2⟩ := List.mem_filter.1 hv
      have h1 := hw.2.2 v hv2 (length_of_mem_level f p n v hv1)
      have h2 := hwt v List.mem_cons_self
      omega
  rw [hsplit, ht]
  simp

/-- If no witness exists, no kept leaf is good (no hypothesis on the codes is needed). -/
theorem filter_level_eq_nil (f : List Bool → C) (p : ℕ)
    (h : ¬ ∃ w, good w = true ∧ w.length = n) : (level f p n).filter good = [] := by
  rw [List.filter_eq_nil_iff]
  intro u hu hg
  exact h ⟨u, hg, length_of_mem_level f p n u hu⟩

end Main

/-! ### Contrast: the levels without pruning -/

/-- The levels without any pruning. -/
def fullLevel : ℕ → List (List Bool)
  | 0 => [[]]
  | j + 1 => children (fullLevel j)

/-- **Contrast.** Without pruning, depth `j` has `2 ^ j` nodes. -/
theorem length_fullLevel (j : ℕ) : (fullLevel j).length = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fullLevel, length_children, ih, pow_succ, mul_comm]

/-- Without pruning, depth `j` consists of all nodes of length `j`. -/
theorem mem_fullLevel : ∀ {j : ℕ} {u : List Bool}, u ∈ fullLevel j ↔ u.length = j
  | 0, u => by simp [fullLevel]
  | j + 1, u => by
    rw [fullLevel, mem_children]
    constructor
    · rintro ⟨u', hu', rfl | rfl⟩ <;> simp [mem_fullLevel.1 hu']
    · intro hu
      rcases List.eq_nil_or_concat u with rfl | ⟨u', b, rfl⟩
      · simp at hu
      · rw [List.concat_eq_append] at hu ⊢
        have hu' : u'.length = j := by simpa using hu
        refine ⟨u', mem_fullLevel.2 hu', ?_⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl

/-! ### The hypothesis is satisfiable for every instance -/

open Classical in
/-- For every `good` the left set is coded into a one-element set by the (non-computable)
truth value of membership.  With this code and `p = 1` the algorithm is a binary search for
the rightmost witness. -/
theorem any_good_level_oracle (good : List Bool → Bool) (n : ℕ) :
    (level (fun u => decide (LeftSet good n u)) 1 n).any good = true ↔
      ∃ w, good w = true ∧ w.length = n :=
  any_good_level_iff (S := {true}) (fun u _ => by simp) (by simp)

end Algorithm

/-! ## The instance of CNF formulas -/

section CNF

open SAT Fortune

variable {C : Type*} [DecidableEq C] {n : ℕ}

/-- The witnesses of a CNF formula are its satisfying assignments, read as leaves. -/
theorem exists_good_iff_satisfiable (φ : CNF (Fin n)) :
    (∃ w, leafTest φ w = true ∧ w.length = n) ↔ Satisfiable φ := by
  have H := selfReducible_cnf φ
  constructor
  · rintro ⟨w, hg, hl⟩
    obtain ⟨a, -, ha⟩ := (H.leaf w hl).2 hg
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨List.ofFn a, (H.leaf _ (by simp)).1 ⟨a, List.prefix_refl _, ha⟩, by simp⟩

/-- **The left set of a CNF formula has witnesses of the NP kind.** A node `u` is in the
left set of `φ` exactly when some satisfying assignment lies at or to the right of the
leftmost leaf below `u`. -/
theorem leftSet_cnf_iff (φ : CNF (Fin n)) (u : List Bool) :
    LeftSet (leafTest φ) n u ↔
      ∃ a : Fin n → Bool, satCNF a φ ∧ rank (pad n u) ≤ rank (List.ofFn a) := by
  have H := selfReducible_cnf φ
  constructor
  · rintro ⟨w, hg, hl, hle⟩
    obtain ⟨a, hpre, ha⟩ := (H.leaf w hl).2 hg
    have hw : w = List.ofFn a := hpre.eq_of_length (by simp [hl])
    exact ⟨a, ha, hw ▸ hle⟩
  · rintro ⟨a, ha, hle⟩
    exact ⟨List.ofFn a, (H.leaf _ (by simp)).1 ⟨a, List.prefix_refl _, ha⟩, by simp, hle⟩

/-- The left set of a CNF formula in lexicographic terms: some satisfying assignment, read as
a list of `n` values, is lexicographically at least `pad n u`. -/
theorem leftSet_cnf_iff_lex (φ : CNF (Fin n)) {u : List Bool} (hu : u.length ≤ n) :
    LeftSet (leafTest φ) n u ↔ ∃ a : Fin n → Bool, satCNF a φ ∧ pad n u ≤ List.ofFn a := by
  rw [leftSet_cnf_iff]
  have hlen : ∀ a : Fin n → Bool, (pad n u).length = (List.ofFn a).length := fun a => by
    rw [length_pad hu, List.length_ofFn]
  exact exists_congr fun a => and_congr_right fun _ => rank_le_rank_iff (hlen a)

/-- **Combinatorial core of Mahaney's theorem for CNF formulas.** Let `g` map pairs
(formula, node) to codes, and let `S` be a finite set with `|S| ≤ p` such that a node `u` of
the tree of partial assignments of `φ` is in the left set of `φ` exactly when
`g (φ, u) ∈ S`.  Then the level-by-level pruning keeps at most `p` nodes per depth,
generates at most `2 * p * n` nodes in total, and some leaf kept at depth `n` satisfies `φ`
exactly when `φ` is satisfiable. -/
theorem mahaney_cnf (φ : CNF (Fin n)) (g : CNF (Fin n) × List Bool → C) (S : Finset C)
    (p : ℕ)
    (hS : ∀ u : List Bool, u.length ≤ n → (LeftSet (leafTest φ) n u ↔ g (φ, u) ∈ S))
    (hp : #S ≤ p) :
    ((level (fun u => g (φ, u)) p n).any (leafTest φ) = true ↔ Satisfiable φ) ∧
      (∀ j, (level (fun u => g (φ, u)) p j).length ≤ p) ∧
      examined (fun u => g (φ, u)) p n ≤ 2 * p * n :=
  ⟨(any_good_level_iff hS hp).trans (exists_good_iff_satisfiable φ),
    fun j => length_level_le _ p j, examined_le _ p n⟩

/-- `mahaney_cnf` with the hypothesis spelled out lexicographically: `g (φ, u) ∈ S` exactly
when some satisfying assignment of `φ` is lexicographically at least `pad n u`. -/
theorem mahaney_cnf_lex (φ : CNF (Fin n)) (g : CNF (Fin n) × List Bool → C) (S : Finset C)
    (p : ℕ)
    (hS : ∀ u : List Bool, u.length ≤ n →
      ((∃ a : Fin n → Bool, satCNF a φ ∧ pad n u ≤ List.ofFn a) ↔ g (φ, u) ∈ S))
    (hp : #S ≤ p) :
    ((level (fun u => g (φ, u)) p n).any (leafTest φ) = true ↔ Satisfiable φ) ∧
      (∀ j, (level (fun u => g (φ, u)) p j).length ≤ p) ∧
      examined (fun u => g (φ, u)) p n ≤ 2 * p * n :=
  mahaney_cnf φ g S p (fun u hu => (leftSet_cnf_iff_lex φ hu).trans (hS u hu)) hp

/-- **The same with a reduction to a set `T`.** Let `g` reduce the left set of `φ` to
membership in a set `T` (`T` may be infinite), and let the finite set `S ⊆ T` contain every
member of `T` that `g` produces on the nodes of `φ`, with `|S| ≤ p`.  Then the conclusions
of `mahaney_cnf` hold. -/
theorem mahaney_cnf_of_reduction (φ : CNF (Fin n)) (g : CNF (Fin n) × List Bool → C)
    (T : Set C)
    (hg : ∀ u : List Bool, u.length ≤ n → (LeftSet (leafTest φ) n u ↔ g (φ, u) ∈ T))
    (S : Finset C) (hST : ∀ c ∈ S, c ∈ T)
    (hTS : ∀ u : List Bool, u.length ≤ n → g (φ, u) ∈ T → g (φ, u) ∈ S)
    (p : ℕ) (hp : #S ≤ p) :
    ((level (fun u => g (φ, u)) p n).any (leafTest φ) = true ↔ Satisfiable φ) ∧
      (∀ j, (level (fun u => g (φ, u)) p j).length ≤ p) ∧
      examined (fun u => g (φ, u)) p n ≤ 2 * p * n :=
  mahaney_cnf φ g S p (fun u hu => (hg u hu).trans ⟨hTS u hu, hST _⟩) hp

end CNF

end PvsNP.Mahaney
