import Mathlib

/-!
# Inductive counting: certificates of non-reachability checked by a small automaton

This file formalizes the combinatorial core of the Immerman–Szelepcsényi theorem
(`NL = coNL`): in a directed graph, the statement "`t` is NOT reachable from `s`" has a short
certificate that can be checked in one left-to-right pass by a deterministic automaton with
polynomially many states (that is, with logarithmic memory).

Setting: a directed graph on `Fin n` given by `E : Fin n → Fin n → Bool`, and a source `s`.
`R E s i` is the set of vertices reachable from `s` by a path with at most `i` edges
(`R 0 = {s}`, `R (i + 1) = R i ∪ {v | ∃ u ∈ R i, E u v}`), and `cnt E s i = #(R E s i)`.
Reachability is `Relation.ReflTransGen (fun u v => E u v = true) s t`.

## Reachability, stabilization

* `R_eq_of_le`: `R j = R (n - 1)` for all `j ≥ n - 1` (a shortest path has at most `n - 1`
  edges), proved by counting: as long as the sets grow, `R k` has more than `k` elements.
* `mem_R_iff_reachable`: for `j ≥ n - 1`, `v ∈ R j` if and only if `v` is reachable from `s`.

## Part 1: structured certificates

* Path certificate (`IsPath E s i v p`): the list `p` of the vertices after `s` on a path from
  `s` to `v` with at most `i` edges. Sound and complete for `v ∈ R i`
  (`mem_R_iff_exists_isPath`).
* Non-membership certificate relative to a number `c` (`IsNonMem E s i c v L`): a list `L` of
  exactly `c` pairs `(u, path certificate for u ∈ R i)` with the `u` strictly increasing, such
  that no listed `u` equals `v` or has an edge to `v`. If `c` is the true count `cnt i`, the
  list must enumerate all of `R i`, so `v ∉ R (i + 1)`; and conversely such a list exists
  (`notMem_R_iff_exists_isNonMem`).
* Level certificate relative to `c` (`LevelValid E s i c C`): for every vertex either a path
  certificate for `v ∈ R (i + 1)` or a non-membership certificate relative to `c`. If
  `c = cnt i`, the number `memCount C` of vertices of the first kind is `cnt (i + 1)`
  (`LevelValid.memCount_eq`), and a valid level certificate exists (`exists_levelValid`).
* Full certificate (`FullCert.Valid E s t cert`): level certificates for the levels
  `0, …, n - 2`, each relative to the number claimed by the previous one (starting from
  `cnt 0 = 1`), then a non-membership certificate for `t ∉ R n` relative to the last number.
  - `FullCert.Valid.not_reachable` (soundness): a valid certificate exists only if `t` is not
    reachable from `s`.
  - `exists_valid_of_not_reachable` (completeness): if `t` is not reachable, a valid
    certificate exists.
  - `FullCert.Valid.size_le` (size): a valid certificate writes at most `n ^ 4` vertices.

## Part 2: one-pass verification by a finite automaton (token form, fully proved)

A certificate is flattened to a list of tokens (`FullCert.tokens`): vertices and the three
markers `sep`, `isIn`, `isOut` (`Token n`). The verifier is a deterministic finite automaton:

* `State n` is `Option` of a tuple of eight registers with values at most `n` and one flag;
  `card_state_le`: `Fintype.card (State n) ≤ (n + 2) ^ 9`.
* `step E s t : State n → Token n → State n`, `run E s t w = List.foldl (step E s t) (init s) w`,
  and `Accepts E s t w` says that the state after reading `w` is accepting.
* The registers are: the level `i`, the count for `R i`, the running count for `R (i + 1)`,
  the current vertex `v`, the number of entries read in the current non-membership block, a
  lower bound for the next entry, the current vertex of the path being read, and the number
  of edges of that path.
* `Accepts.not_reachable` (soundness): if the automaton accepts some token list, `t` is not
  reachable from `s`. The proof is an invariant (`Inv`) preserved by every step (`inv_step`):
  the registers always hold true facts about the graph.
* `accepts_tokens` (completeness): the automaton accepts the flattening of every valid full
  certificate of Part 1; `FullCert.Valid.length_tokens_le`: this flattening has at most
  `n ^ 4 + n ^ 2` tokens.
* `exists_accepts_iff`: the automaton accepts some token list if and only if `t` is not
  reachable from `s`.

The transition function is defined through a verifier with unbounded natural-number registers
(`stepN`) whose guards keep all registers bounded (`bounded_step`); `step` stores them as
elements of `Fin`.

## Part 3: summary

`reachability_and_non_reachability_certificates`: reachability (certificate: a path of at most
`n - 1` vertices, automaton with `n + 1` states) and non-reachability (certificate: at most
`n ^ 4 + n ^ 2` tokens, automaton with at most `(n + 2) ^ 9` states) both have polynomial-length
certificates checked in one pass by an automaton with polynomially many states.

## What is not proved

This is the inductive counting argument as a statement about certificates and a finite
automaton with polynomially many states. Turing machines, the classes `NL` and `coNL`, and
the equivalence between logarithmic space and polynomially many configurations are not
formalized. Nothing here says anything about P versus NP.
-/

namespace PvsNP.IS

open Finset

variable {n : ℕ}

/-! ## Bounded reachability and the counts -/

section Reach

variable (E : Fin n → Fin n → Bool) (s : Fin n)

/-- One round of breadth-first search: add the out-neighbours of the vertices of `A`. -/
def expand (A : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ univ.filter fun v => ∃ u ∈ A, E u v = true

/-- `R E s i` is the set of vertices reachable from `s` by a path with at most `i` edges. -/
def R : ℕ → Finset (Fin n)
  | 0 => {s}
  | i + 1 => expand E (R i)

/-- `cnt E s i` is the number of vertices reachable from `s` by a path with at most `i`
edges. -/
def cnt (i : ℕ) : ℕ := #(R E s i)

/-- Membership in one round of breadth-first search. -/
theorem mem_expand {A : Finset (Fin n)} {v : Fin n} :
    v ∈ expand E A ↔ v ∈ A ∨ ∃ u ∈ A, E u v = true := by
  simp [expand]

/-- Only the source is within `0` edges. -/
@[simp] theorem R_zero : R E s 0 = {s} := rfl

/-- The defining recursion of `R`. -/
theorem R_succ (i : ℕ) : R E s (i + 1) = expand E (R E s i) := rfl

/-- The source is the only vertex within `0` edges. -/
theorem cnt_zero : cnt E s 0 = 1 := by
  simp [cnt]

/-- A vertex is within `i + 1` edges iff it is within `i` edges or an out-neighbour of such a
vertex. -/
theorem mem_R_succ {i : ℕ} {v : Fin n} :
    v ∈ R E s (i + 1) ↔ v ∈ R E s i ∨ ∃ u ∈ R E s i, E u v = true :=
  mem_expand E

/-- The source belongs to every `R i`. -/
theorem source_mem_R (i : ℕ) : s ∈ R E s i := by
  induction i with
  | zero => simp
  | succ i ih => exact (mem_R_succ E s).mpr (Or.inl ih)

/-- `R i` is contained in `R (i + 1)`. -/
theorem R_subset_succ (i : ℕ) : R E s i ⊆ R E s (i + 1) :=
  fun _ hv => (mem_R_succ E s).mpr (Or.inl hv)

/-- The sets `R i` grow with `i`. -/
theorem R_mono {i j : ℕ} (h : i ≤ j) : R E s i ⊆ R E s j :=
  monotone_nat_of_le_succ (f := R E s) (fun i => R_subset_succ E s i) h

/-- Every vertex of `R i` is reachable from `s`. -/
theorem reachable_of_mem_R :
    ∀ {i : ℕ} {v : Fin n}, v ∈ R E s i → Relation.ReflTransGen (fun u v => E u v = true) s v
  | 0, v, h => by
    rw [R_zero, mem_singleton] at h
    rw [h]
  | i + 1, v, h => by
    rcases (mem_R_succ E s).mp h with h | ⟨u, hu, huv⟩
    · exact reachable_of_mem_R h
    · exact (reachable_of_mem_R hu).tail huv

/-- Every reachable vertex lies in some `R i`. -/
theorem exists_mem_R_of_reachable {v : Fin n}
    (h : Relation.ReflTransGen (fun u v => E u v = true) s v) : ∃ i, v ∈ R E s i := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, (mem_R_succ E s).mpr (Or.inr ⟨_, hi, hbc⟩)⟩

/-- Once the sequence `R i` stops growing, it is constant. -/
theorem R_add_of_stable {i : ℕ} (h : R E s (i + 1) = R E s i) (j : ℕ) :
    R E s (i + j) = R E s i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, R_succ, ih, ← R_succ, h]

/-- As long as the sequence `R i` keeps growing, `R k` has more than `k` elements. -/
theorem succ_le_card_R_of_unstable (k : ℕ) (h : ∀ i < k, R E s (i + 1) ≠ R E s i) :
    k + 1 ≤ #(R E s k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 : R E s k ⊂ R E s (k + 1) :=
      (R_subset_succ E s k).ssubset_of_ne (h k (Nat.lt_succ_self k)).symm
    have h3 := card_lt_card h2
    omega

/-- The sequence `R i` stops growing before step `n`. -/
theorem exists_stable : ∃ i < n, R E s (i + 1) = R E s i := by
  by_contra hcon
  have h1 := succ_le_card_R_of_unstable E s n fun i hi h => hcon ⟨i, hi, h⟩
  have h2 : #(R E s n) ≤ n := by simpa using card_le_univ (R E s n)
  omega

/-- **Stabilization.** From index `n - 1` on, the sets `R j` are all equal: a shortest path has
at most `n - 1` edges. -/
theorem R_eq_of_le {j : ℕ} (hj : n - 1 ≤ j) : R E s j = R E s (n - 1) := by
  obtain ⟨i, hi, hst⟩ := exists_stable E s
  have h1 := R_add_of_stable E s hst (j - i)
  have h2 := R_add_of_stable E s hst (n - 1 - i)
  rw [show i + (j - i) = j by omega] at h1
  rw [show i + (n - 1 - i) = n - 1 by omega] at h2
  rw [h1, h2]

/-- For `j ≥ n - 1`, the set `R j` is exactly the set of vertices reachable from `s`. -/
theorem mem_R_iff_reachable {j : ℕ} (hj : n - 1 ≤ j) {v : Fin n} :
    v ∈ R E s j ↔ Relation.ReflTransGen (fun u v => E u v = true) s v := by
  constructor
  · exact reachable_of_mem_R E s
  · intro h
    obtain ⟨i, hi⟩ := exists_mem_R_of_reachable E s h
    rw [R_eq_of_le E s hj, ← R_eq_of_le E s (le_max_left (n - 1) i)]
    exact R_mono E s (le_max_right _ _) hi

end Reach

/-! ## Part 1: structured certificates -/

section Certificates

variable (E : Fin n → Fin n → Bool) (s : Fin n)

/-- Follow the list of vertices `p` starting from `a`, checking that every step is an edge.
The result is the last vertex reached, or `none` if some step is not an edge. -/
def walk : Fin n → List (Fin n) → Option (Fin n)
  | a, [] => some a
  | a, b :: p => if E a b = true then walk b p else none

/-- The empty walk stays where it is. -/
@[simp] theorem walk_nil (a : Fin n) : walk E a [] = some a := rfl

/-- The defining recursion of `walk`. -/
theorem walk_cons (a b : Fin n) (p : List (Fin n)) :
    walk E a (b :: p) = if E a b = true then walk E b p else none := rfl

/-- A walk with a first step succeeds iff that step is an edge and the rest succeeds. -/
theorem walk_cons_eq_some {a b v : Fin n} {p : List (Fin n)} :
    walk E a (b :: p) = some v ↔ E a b = true ∧ walk E b p = some v := by
  rw [walk_cons]
  split_ifs with h <;> simp [h]

/-- Walking along a concatenation: walk the first part, then the second. -/
theorem walk_append (a : Fin n) (p q : List (Fin n)) :
    walk E a (p ++ q) = (walk E a p).bind fun b => walk E b q := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih =>
    rw [List.cons_append, walk_cons, walk_cons]
    split_ifs with h
    · exact ih b
    · rfl

/-- **Path certificate** for `v ∈ R i`: the list `p = [p₁, …, p_k]` of the vertices after `s`
on a path `s = p₀, p₁, …, p_k = v` with `k ≤ i` edges. -/
def IsPath (i : ℕ) (v : Fin n) (p : List (Fin n)) : Prop :=
  p.length ≤ i ∧ walk E s p = some v

/-- A successful walk of `k` steps from a vertex of `R j` ends in `R (j + k)`. -/
theorem walk_mem_R {v : Fin n} :
    ∀ (p : List (Fin n)) (a : Fin n) (j : ℕ),
      a ∈ R E s j → walk E a p = some v → v ∈ R E s (j + p.length)
  | [], a, j, ha, h => by
    rw [walk_nil, Option.some.injEq] at h
    subst h
    exact ha
  | b :: p, a, j, ha, h => by
    obtain ⟨hab, hw⟩ := (walk_cons_eq_some E).mp h
    have hb : b ∈ R E s (j + 1) := (mem_R_succ E s).mpr (Or.inr ⟨a, ha, hab⟩)
    have h1 := walk_mem_R p b (j + 1) hb hw
    rw [List.length_cons, show j + (p.length + 1) = j + 1 + p.length by omega]
    exact h1

/-- Path certificates are sound. -/
theorem IsPath.mem_R {i : ℕ} {v : Fin n} {p : List (Fin n)} (h : IsPath E s i v p) :
    v ∈ R E s i := by
  have h1 := walk_mem_R E s p s 0 (by simp) h.2
  exact R_mono E s (by have := h.1; omega) h1

/-- Path certificates are complete. -/
theorem exists_isPath : ∀ {i : ℕ} {v : Fin n}, v ∈ R E s i → ∃ p, IsPath E s i v p
  | 0, v, h => by
    rw [R_zero, mem_singleton] at h
    exact ⟨[], Nat.le_refl _, by rw [h]; rfl⟩
  | i + 1, v, h => by
    rcases (mem_R_succ E s).mp h with h | ⟨u, hu, huv⟩
    · obtain ⟨p, hp⟩ := exists_isPath h
      exact ⟨p, hp.1.trans (Nat.le_succ i), hp.2⟩
    · obtain ⟨p, hp⟩ := exists_isPath hu
      refine ⟨p ++ [v], ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ hp.1
      · rw [walk_append, hp.2]
        simp [walk_cons, huv]

/-- **Path certificates are sound and complete** for membership in `R i`. -/
theorem mem_R_iff_exists_isPath {i : ℕ} {v : Fin n} :
    v ∈ R E s i ↔ ∃ p, IsPath E s i v p :=
  ⟨exists_isPath E s, fun ⟨_, hp⟩ => hp.mem_R⟩

/-- A non-membership certificate: a list of pairs (vertex `u`, path certificate for `u`). -/
abbrev NonMemCert (n : ℕ) := List (Fin n × List (Fin n))

/-- **Non-membership certificate** for `v ∉ R (i + 1)` relative to the number `c`: a list of
exactly `c` pairs `(u, p)`, with the vertices `u` strictly increasing, where each `p` is a path
certificate for `u ∈ R i`, and no listed `u` equals `v` or has an edge to `v`. -/
def IsNonMem (i c : ℕ) (v : Fin n) (L : NonMemCert n) : Prop :=
  L.length = c ∧ (L.map Prod.fst).Pairwise (· < ·) ∧
    ∀ e ∈ L, IsPath E s i e.1 e.2 ∧ e.1 ≠ v ∧ E e.1 v = false

/-- If the number `c` is the true count `cnt i`, a non-membership certificate lists all of
`R i`: so no vertex of `R i` equals `v` or has an edge to `v`. -/
theorem IsNonMem.forall_mem_R {i : ℕ} {v : Fin n} {L : NonMemCert n}
    (h : IsNonMem E s i (cnt E s i) v L) : ∀ u ∈ R E s i, u ≠ v ∧ E u v = false := by
  obtain ⟨hlen, hsorted, hall⟩ := h
  have hnodup : (L.map Prod.fst).Nodup := hsorted.imp ne_of_lt
  have hsub : (L.map Prod.fst).toFinset ⊆ R E s i := by
    intro u hu
    rw [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact (hall e he).1.mem_R
  have hcard : #(R E s i) ≤ #(L.map Prod.fst).toFinset := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
    exact Nat.le_refl _
  have heq := eq_of_subset_of_card_le hsub hcard
  intro u hu
  rw [← heq, List.mem_toFinset, List.mem_map] at hu
  obtain ⟨e, he, rfl⟩ := hu
  exact (hall e he).2

/-- **Soundness of non-membership certificates**, relative to the true count. -/
theorem IsNonMem.notMem_R {i : ℕ} {v : Fin n} {L : NonMemCert n}
    (h : IsNonMem E s i (cnt E s i) v L) : v ∉ R E s (i + 1) := by
  intro hv
  rcases (mem_R_succ E s).mp hv with hv | ⟨u, hu, huv⟩
  · exact (IsNonMem.forall_mem_R E s h v hv).1 rfl
  · have h1 := (IsNonMem.forall_mem_R E s h u hu).2
    rw [huv] at h1
    cases h1

/-- The elements of a set of vertices in increasing order. -/
def enum (A : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun u => u ∈ A

/-- The list `enum A` contains exactly the elements of `A`. -/
theorem mem_enum {A : Finset (Fin n)} {u : Fin n} : u ∈ enum A ↔ u ∈ A := by
  simp [enum]

/-- The list `enum A` is strictly increasing. -/
theorem pairwise_enum (A : Finset (Fin n)) : (enum A).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

/-- The list `enum A` has `#A` elements. -/
theorem length_enum (A : Finset (Fin n)) : (enum A).length = #A := by
  rw [← List.toFinset_card_of_nodup ((pairwise_enum A).imp ne_of_lt)]
  congr 1
  ext u
  simp [mem_enum]

/-- A chosen path certificate for each vertex of `R i`. -/
noncomputable def pathTo (i : ℕ) (u : Fin n) : List (Fin n) :=
  if h : u ∈ R E s i then Classical.choose (exists_isPath E s h) else []

/-- The chosen path is a path certificate. -/
theorem isPath_pathTo {i : ℕ} {u : Fin n} (h : u ∈ R E s i) :
    IsPath E s i u (pathTo E s i u) := by
  simp only [pathTo, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_isPath E s h)

/-- **Completeness of non-membership certificates**: list all of `R i` in increasing order. -/
theorem exists_isNonMem {i : ℕ} {v : Fin n} (h : v ∉ R E s (i + 1)) :
    ∃ L, IsNonMem E s i (cnt E s i) v L := by
  refine ⟨(enum (R E s i)).map fun u => (u, pathTo E s i u), ?_, ?_, ?_⟩
  · rw [List.length_map, length_enum]
    rfl
  · have hid : (Prod.fst ∘ fun u : Fin n => (u, pathTo E s i u)) = id := rfl
    rw [List.map_map, hid, List.map_id]
    exact pairwise_enum (R E s i)
  · intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    rw [mem_enum] at hu
    refine ⟨isPath_pathTo E s hu, ?_, ?_⟩
    · rintro rfl
      exact h (R_subset_succ E s i hu)
    · by_contra hE
      rw [Bool.not_eq_false] at hE
      exact h ((mem_R_succ E s).mpr (Or.inr ⟨u, hu, hE⟩))

/-- **Non-membership certificates relative to the true count are sound and complete.** -/
theorem notMem_R_iff_exists_isNonMem {i : ℕ} {v : Fin n} :
    v ∉ R E s (i + 1) ↔ ∃ L, IsNonMem E s i (cnt E s i) v L :=
  ⟨exists_isNonMem E s, fun ⟨_, hL⟩ => hL.notMem_R⟩

/-- The certificate for one vertex `v` inside a level certificate: either a path certificate
(`v ∈ R (i + 1)`) or a non-membership certificate (`v ∉ R (i + 1)`). -/
inductive VertexCert (n : ℕ)
  | mem (p : List (Fin n))
  | nonmem (L : NonMemCert n)

/-- Is this the certificate of a member? -/
def VertexCert.isMem : VertexCert n → Bool
  | .mem _ => true
  | .nonmem _ => false

/-- Validity of the certificate of the vertex `v` at level `i`, relative to the number `c`. -/
def VertexValid (i c : ℕ) (v : Fin n) : VertexCert n → Prop
  | .mem p => IsPath E s (i + 1) v p
  | .nonmem L => IsNonMem E s i c v L

/-- Relative to the true count, a valid vertex certificate is of the first kind exactly for the
members of `R (i + 1)`. -/
theorem VertexValid.isMem_iff {i : ℕ} {v : Fin n} {b : VertexCert n}
    (h : VertexValid E s i (cnt E s i) v b) : b.isMem = true ↔ v ∈ R E s (i + 1) := by
  cases b with
  | mem p => simpa [VertexCert.isMem] using IsPath.mem_R E s h
  | nonmem L => simpa [VertexCert.isMem] using IsNonMem.notMem_R E s h

/-- Relative to the true count, every vertex has a valid vertex certificate. -/
theorem exists_vertexValid (i : ℕ) (v : Fin n) :
    ∃ b, VertexValid E s i (cnt E s i) v b := by
  by_cases h : v ∈ R E s (i + 1)
  · obtain ⟨p, hp⟩ := exists_isPath E s h
    exact ⟨.mem p, hp⟩
  · obtain ⟨L, hL⟩ := exists_isNonMem E s h
    exact ⟨.nonmem L, hL⟩

/-- A level certificate: one vertex certificate for every vertex, in increasing order. -/
abbrev LevelCert (n : ℕ) := Fin n → VertexCert n

/-- **Level certificate**, relative to the number `c` (the claimed value of `cnt i`): for every
vertex `v` either a path certificate for `v ∈ R (i + 1)` or a non-membership certificate for
`v ∉ R (i + 1)` relative to `c`. -/
def LevelValid (i c : ℕ) (C : LevelCert n) : Prop :=
  ∀ v, VertexValid E s i c v (C v)

/-- The number that a level certificate claims for `cnt (i + 1)`: the number of vertices with
a path certificate. -/
def memCount (C : LevelCert n) : ℕ := #{v | (C v).isMem = true}

/-- **Soundness of level certificates**: relative to the true count `cnt i`, the claimed number
is the true count `cnt (i + 1)`. -/
theorem LevelValid.memCount_eq {i : ℕ} {C : LevelCert n}
    (h : LevelValid E s i (cnt E s i) C) : memCount C = cnt E s (i + 1) := by
  unfold memCount cnt
  congr 1
  ext v
  simp [(h v).isMem_iff]

/-- **Completeness of level certificates.** -/
theorem exists_levelValid (i : ℕ) : ∃ C, LevelValid E s i (cnt E s i) C := by
  choose C hC using exists_vertexValid E s i
  exact ⟨C, hC⟩

/-- The full certificate for "`t` is not reachable from `s`": level certificates for the
levels `0, …, n - 2`, then a non-membership certificate for `t`. -/
structure FullCert (n : ℕ) where
  /-- The level certificates, for the levels `0, 1, …, n - 2`. -/
  levels : List (LevelCert n)
  /-- The final non-membership certificate for `t ∉ R n`. -/
  final : NonMemCert n

variable (t : Fin n)

/-- Validity of the tail of a full certificate, from level `i` on, relative to the number `c`
(the claimed value of `cnt i`): each level certificate is valid relative to the number claimed
by the previous one, and after the last level (`i = n - 1`) comes a non-membership certificate
for `t ∉ R n` relative to the last claimed number. -/
def ValidFrom : ℕ → ℕ → List (LevelCert n) → NonMemCert n → Prop
  | i, c, [], final => i + 1 = n ∧ IsNonMem E s i c t final
  | i, c, C :: rest, final =>
      LevelValid E s i c C ∧ ValidFrom (i + 1) (memCount C) rest final

/-- **Validity of a full certificate**: start at level `0` with the count `cnt 0 = 1`. -/
def FullCert.Valid (cert : FullCert n) : Prop :=
  ValidFrom E s t 0 1 cert.levels cert.final

/-- A valid tail starting at level `i` has exactly `n - 1 - i` level certificates. -/
theorem ValidFrom.length_eq :
    ∀ {i c : ℕ} {levels : List (LevelCert n)} {final : NonMemCert n},
      ValidFrom E s t i c levels final → i + levels.length + 1 = n
  | i, c, [], final, h => by
    have := h.1
    simpa using this
  | i, c, C :: rest, final, h => by
    have h1 := ValidFrom.length_eq h.2
    rw [List.length_cons]
    omega

/-- Soundness of a valid tail: if the number `c` is the true count `cnt i`, then `t ∉ R n`. -/
theorem ValidFrom.notMem :
    ∀ {i c : ℕ} {levels : List (LevelCert n)} {final : NonMemCert n},
      ValidFrom E s t i c levels final → c = cnt E s i → t ∉ R E s n
  | i, c, [], final, h, hc => by
    obtain ⟨hi, hfinal⟩ := h
    rw [hc] at hfinal
    have h2 : R E s (i + 1) = R E s n := by rw [hi]
    rw [← h2]
    exact hfinal.notMem_R
  | i, c, C :: rest, final, h, hc => by
    obtain ⟨hC, hrest⟩ := h
    rw [hc] at hC
    exact ValidFrom.notMem hrest hC.memCount_eq

/-- **Soundness of full certificates**: a valid certificate exists only if `t` is not reachable
from `s`. -/
theorem FullCert.Valid.not_reachable {cert : FullCert n} (h : cert.Valid E s t) :
    ¬ Relation.ReflTransGen (fun u v => E u v = true) s t := by
  intro hr
  exact ValidFrom.notMem E s t h (cnt_zero E s).symm
    ((mem_R_iff_reachable E s (Nat.sub_le n 1)).mpr hr)

/-- Completeness for tails: from every level `i ≤ n - 1` there is a valid tail relative to the
true count `cnt i`. -/
theorem exists_validFrom (hnr : t ∉ R E s n) :
    ∀ (m i : ℕ), i + m + 1 = n →
      ∃ (levels : List (LevelCert n)) (final : NonMemCert n),
        ValidFrom E s t i (cnt E s i) levels final
  | 0, i, hi => by
    have hi' : i + 1 = n := by omega
    have h2 : R E s (i + 1) = R E s n := by rw [hi']
    rw [← h2] at hnr
    obtain ⟨L, hL⟩ := exists_isNonMem E s hnr
    exact ⟨[], L, hi', hL⟩
  | m + 1, i, hi => by
    obtain ⟨C, hC⟩ := exists_levelValid E s i
    obtain ⟨levels, final, h⟩ := exists_validFrom hnr m (i + 1) (by omega)
    refine ⟨C :: levels, final, hC, ?_⟩
    rw [hC.memCount_eq]
    exact h

/-- **Completeness of full certificates**: if `t` is not reachable from `s`, a valid
certificate exists. -/
theorem exists_valid_of_not_reachable
    (h : ¬ Relation.ReflTransGen (fun u v => E u v = true) s t) :
    ∃ cert : FullCert n, cert.Valid E s t := by
  have hnr : t ∉ R E s n := fun ht => h (reachable_of_mem_R E s ht)
  have hn : 0 + (n - 1) + 1 = n := by have := s.pos; omega
  obtain ⟨levels, final, hv⟩ := exists_validFrom E s t hnr (n - 1) 0 hn
  rw [cnt_zero] at hv
  exact ⟨⟨levels, final⟩, hv⟩

/-- **Full certificates are sound and complete for non-reachability.** -/
theorem not_reachable_iff_exists_valid :
    ¬ Relation.ReflTransGen (fun u v => E u v = true) s t ↔
      ∃ cert : FullCert n, cert.Valid E s t :=
  ⟨exists_valid_of_not_reachable E s t, fun ⟨_, h⟩ => h.not_reachable⟩

/-! ### The size of a certificate -/

/-- The number of vertices written in a non-membership certificate: every listed vertex `u`
and the vertices of its path. -/
def nonMemSize (L : NonMemCert n) : ℕ := (L.map fun e => e.2.length + 1).sum

/-- The number of vertices written in a vertex certificate. -/
def vertexSize : VertexCert n → ℕ
  | .mem p => p.length
  | .nonmem L => nonMemSize L

/-- The number of vertices written in a level certificate. -/
def levelSize (C : LevelCert n) : ℕ := ∑ v, vertexSize (C v)

/-- The number of vertices written in a full certificate. -/
def FullCert.size (cert : FullCert n) : ℕ :=
  (cert.levels.map levelSize).sum + nonMemSize cert.final

/-- A non-membership certificate has at most `n` entries. -/
theorem IsNonMem.length_le {i c : ℕ} {v : Fin n} {L : NonMemCert n}
    (h : IsNonMem E s i c v L) : L.length ≤ n := by
  have hnodup : (L.map Prod.fst).Nodup := h.2.1.imp ne_of_lt
  simpa using hnodup.length_le_card

/-- A non-membership certificate at a level `i < n` writes at most `n * n` vertices. -/
theorem IsNonMem.size_le {i c : ℕ} {v : Fin n} {L : NonMemCert n}
    (h : IsNonMem E s i c v L) (hi : i + 1 ≤ n) : nonMemSize L ≤ n * n := by
  unfold nonMemSize
  calc (L.map fun e => e.2.length + 1).sum
      ≤ (L.map fun e => e.2.length + 1).length • n :=
        List.sum_le_length_nsmul _ _ (by
          intro x hx
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          have := (h.2.2 e he).1.1
          omega)
    _ = L.length * n := by rw [List.length_map, smul_eq_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n (IsNonMem.length_le E s h)

/-- A valid vertex certificate at a level `i < n` writes at most `n * n` vertices. -/
theorem VertexValid.size_le {i c : ℕ} {v : Fin n} {b : VertexCert n}
    (h : VertexValid E s i c v b) (hi : i + 1 ≤ n) : vertexSize b ≤ n * n := by
  cases b with
  | mem p =>
    have h1 : p.length ≤ i + 1 := h.1
    exact (h1.trans hi).trans (Nat.le_mul_self n)
  | nonmem L => exact IsNonMem.size_le E s h hi

/-- A valid level certificate at a level `i < n` writes at most `n * (n * n)` vertices. -/
theorem LevelValid.size_le {i c : ℕ} {C : LevelCert n} (h : LevelValid E s i c C)
    (hi : i + 1 ≤ n) : levelSize C ≤ n * (n * n) := by
  unfold levelSize
  calc ∑ v, vertexSize (C v) ≤ ∑ _v : Fin n, n * n :=
        Finset.sum_le_sum fun v _ => VertexValid.size_le E s (h v) hi
    _ = n * (n * n) := by simp

/-- The size of a valid tail: at most `n ^ 3` per level certificate, plus `n ^ 2`. -/
theorem ValidFrom.size_le :
    ∀ {i c : ℕ} {levels : List (LevelCert n)} {final : NonMemCert n},
      ValidFrom E s t i c levels final →
        (levels.map levelSize).sum + nonMemSize final ≤ levels.length * (n * (n * n)) + n * n
  | i, c, [], final, h => by
    simpa using IsNonMem.size_le E s h.2 (le_of_eq h.1)
  | i, c, C :: rest, final, h => by
    have h1 := ValidFrom.size_le h.2
    have h2 := LevelValid.size_le E s h.1 (by have := ValidFrom.length_eq E s t h.2; omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- **Size of full certificates**: a valid full certificate writes at most `n ^ 4` vertices. -/
theorem FullCert.Valid.size_le {cert : FullCert n} (h : cert.Valid E s t) :
    cert.size ≤ n ^ 4 := by
  have h1 := ValidFrom.size_le E s t h
  have h2 := ValidFrom.length_eq E s t h
  have hK : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left _ s.pos
  have h3 : (cert.levels.length + 1) * (n * (n * n)) = n ^ 4 := by
    rw [show cert.levels.length + 1 = n by omega]
    ring
  rw [Nat.succ_mul] at h3
  unfold FullCert.size
  omega

end Certificates

/-! ## Part 2: one-pass verification by a finite automaton -/

/-- The tokens of a flattened certificate: vertices and three markers. -/
inductive Token (n : ℕ)
  /-- The next vertex of the path being read. -/
  | vtx (x : Fin n)
  /-- End of an entry `(u, path)` of a non-membership block; `u` is the end of the path. -/
  | sep
  /-- End of the block of the current vertex `v`: the path just read ends at `v`. -/
  | isIn
  /-- End of a non-membership block. -/
  | isOut

/-- The registers of the verifier (with unbounded numbers; `State` below is the bounded
version). -/
structure Regs (n : ℕ) where
  /-- The current level `i`. -/
  lvl : ℕ
  /-- The count claimed for `R i`. -/
  c : ℕ
  /-- The number of vertices below `v` certified to be in `R (i + 1)`. -/
  acc : ℕ
  /-- The current vertex of the level. -/
  v : Fin n
  /-- The number of entries read so far in the current non-membership block. -/
  k : ℕ
  /-- The next entry of the non-membership block must be a vertex `u` with `lo ≤ u`. -/
  lo : ℕ
  /-- The current vertex of the path being read. -/
  cur : Fin n
  /-- The number of edges of the path being read. -/
  len : ℕ
  /-- Has the final non-membership block been completed? -/
  done : Bool

section Verifier

variable (E : Fin n → Fin n → Bool) (s t : Fin n)

/-- The registers at the start of the block of the vertex `v` at level `i`. -/
def blockStart (i c acc : ℕ) (v : Fin n) : Regs n := ⟨i, c, acc, v, 0, 0, s, 0, false⟩

/-- The registers after the block of the vertex `v` at level `i`: go to the next vertex, or,
after the last vertex, to the next level with the new count. -/
def nextBlock (i c acc : ℕ) (v : Fin n) : Regs n :=
  if h : v.val + 1 < n then blockStart s i c acc ⟨v.val + 1, h⟩
  else blockStart s (i + 1) acc 0 ⟨0, s.pos⟩

/-- The vertex whose non-membership is being checked: the current vertex `v` at the levels
`i < n - 1`, and `t` at the last level `i = n - 1`. -/
def Regs.target (r : Regs n) : Fin n := if r.lvl + 1 < n then r.v else t

/-- One step of the verifier on registers with unbounded numbers; `none` means "reject". -/
def stepN (r : Regs n) : Token n → Option (Regs n)
  | .vtx x =>
    if r.done = false ∧ r.len ≤ r.lvl ∧ E r.cur x = true then
      some { r with cur := x, len := r.len + 1 }
    else none
  | .sep =>
    if r.done = false ∧ r.len ≤ r.lvl ∧ r.lo ≤ r.cur.val ∧ r.cur ≠ r.target t ∧
        E r.cur (r.target t) = false ∧ r.k < r.c then
      some { r with k := r.k + 1, lo := r.cur.val + 1, cur := s, len := 0 }
    else none
  | .isIn =>
    if r.done = false ∧ r.lvl + 1 < n ∧ r.cur = r.v ∧ r.len ≤ r.lvl + 1 ∧ r.acc < n then
      some (nextBlock s r.lvl r.c (r.acc + 1) r.v)
    else none
  | .isOut =>
    if r.done = false ∧ r.k = r.c then
      if r.lvl + 1 < n then some (nextBlock s r.lvl r.c r.acc r.v)
      else some { r with done := true }
    else none

/-- Run the verifier with unbounded registers on a list of tokens. -/
def runN (o : Option (Regs n)) (w : List (Token n)) : Option (Regs n) :=
  w.foldl (fun o tok => o.bind fun r => stepN E s t r tok) o

/-- Running on no tokens changes nothing. -/
@[simp] theorem runN_nil (o : Option (Regs n)) : runN E s t o [] = o := rfl

/-- Running on a nonempty token list: do one step, then run on the rest. -/
theorem runN_cons (r : Regs n) (tok : Token n) (w : List (Token n)) :
    runN E s t (some r) (tok :: w) = runN E s t (stepN E s t r tok) w := rfl

/-- Once the verifier has rejected, it stays rejected. -/
theorem runN_none (w : List (Token n)) : runN E s t none w = none := by
  induction w with
  | nil => rfl
  | cons tok w ih => exact ih

/-- Running on a concatenation: run on the first part, then on the second. -/
theorem runN_append (o : Option (Regs n)) (w₁ w₂ : List (Token n)) :
    runN E s t o (w₁ ++ w₂) = runN E s t (runN E s t o w₁) w₂ :=
  List.foldl_append ..

/-- The registers at the start of the run: level `0`, count `1`, vertex `0`. -/
def initRegs : Regs n := blockStart s 0 1 0 ⟨0, s.pos⟩

/-! ### Soundness of the verifier: an invariant -/

/-- Counting the elements of `A` below `v + 1`: those below `v`, plus one if `v ∈ A`. -/
theorem card_filter_lt_succ (A : Finset (Fin n)) (v : Fin n) :
    #{w ∈ A | w.val < v.val + 1} = #{w ∈ A | w.val < v.val} + if v ∈ A then 1 else 0 := by
  by_cases hv : v ∈ A
  · have h1 : {w ∈ A | w.val < v.val + 1} = insert v {w ∈ A | w.val < v.val} := by
      ext w
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hw, hlt⟩
        by_cases hwv : w = v
        · exact Or.inl hwv
        · exact Or.inr ⟨hw, by have := Fin.val_ne_of_ne hwv; omega⟩
      · rintro (rfl | ⟨hw, hlt⟩)
        · exact ⟨hv, Nat.lt_succ_self _⟩
        · exact ⟨hw, by omega⟩
    rw [h1, card_insert_of_notMem (by simp)]
    simp only [hv, ↓reduceIte]
  · have h1 : {w ∈ A | w.val < v.val + 1} = {w ∈ A | w.val < v.val} := by
      ext w
      simp only [mem_filter]
      constructor
      · rintro ⟨hw, hlt⟩
        have hwv : w ≠ v := fun h => hv (h ▸ hw)
        exact ⟨hw, by have := Fin.val_ne_of_ne hwv; omega⟩
      · rintro ⟨hw, hlt⟩
        exact ⟨hw, by omega⟩
    rw [h1]
    simp only [hv, ↓reduceIte, add_zero]

/-- The invariant of the verifier: the registers hold true facts about the graph. -/
structure Inv (r : Regs n) : Prop where
  /-- The level is below `n`. -/
  lvl_lt : r.lvl < n
  /-- The count register holds the true count of the current level. -/
  c_eq : r.c = #(R E s r.lvl)
  /-- The running count is the number of members of `R (i + 1)` below the current vertex. -/
  acc_eq : r.lvl + 1 < n → r.acc = #{w ∈ R E s (r.lvl + 1) | w.val < r.v.val}
  /-- The path being read is a path from `s`. -/
  cur_mem : r.cur ∈ R E s r.len
  /-- The entries read so far are distinct members of `R i` below `lo`, none of which equals
  the target or has an edge to it. -/
  k_le : r.k ≤
    #{w ∈ R E s r.lvl | w.val < r.lo ∧ w ≠ r.target t ∧ E w (r.target t) = false}
  /-- If the run is complete, `t` is not in `R n`. -/
  done_imp : r.done = true → t ∉ R E s n

/-- The invariant holds at the start of a vertex block if the counts are the true ones. -/
theorem inv_blockStart {i c acc : ℕ} {v : Fin n} (hi : i < n) (hc : c = #(R E s i))
    (hacc : i + 1 < n → acc = #{w ∈ R E s (i + 1) | w.val < v.val}) :
    Inv E s t (blockStart s i c acc v) where
  lvl_lt := hi
  c_eq := hc
  acc_eq := hacc
  cur_mem := source_mem_R E s 0
  k_le := Nat.zero_le _
  done_imp := fun h => by cases h

/-- The invariant holds after a vertex block if the counts are the true ones. -/
theorem inv_nextBlock {i c acc : ℕ} {v : Fin n} (hi : i + 1 < n) (hc : c = #(R E s i))
    (hacc : acc = #{w ∈ R E s (i + 1) | w.val < v.val + 1}) :
    Inv E s t (nextBlock s i c acc v) := by
  unfold nextBlock
  split_ifs with h
  · exact inv_blockStart E s t (by omega) hc fun _ => hacc
  · refine inv_blockStart E s t hi ?_ fun _ => ?_
    · rw [hacc]
      congr 1
      exact filter_true_of_mem fun w _ => by have := w.isLt; omega
    · simp

/-- The invariant holds at the start of the run. -/
theorem inv_initRegs : Inv E s t (initRegs s) :=
  inv_blockStart E s t s.pos (by simp) fun _ => by simp

/-- When the count of entries reaches the true count, the target is not in `R (i + 1)`. -/
theorem Inv.target_notMem {r : Regs n} (hI : Inv E s t r) (hk : r.k = r.c) :
    r.target t ∉ R E s (r.lvl + 1) := by
  have hle := hI.k_le
  have heq : {w ∈ R E s r.lvl | w.val < r.lo ∧ w ≠ r.target t ∧ E w (r.target t) = false} =
      R E s r.lvl :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [← hI.c_eq, ← hk]; exact hle)
  intro hmem
  rcases (mem_R_succ E s).mp hmem with h1 | ⟨u, hu, huv⟩
  · rw [← heq] at h1
    exact (mem_filter.mp h1).2.2.1 rfl
  · rw [← heq] at hu
    have h2 := (mem_filter.mp hu).2.2.2
    rw [huv] at h2
    cases h2

/-- Every step of the verifier preserves the invariant. -/
theorem inv_step {r r' : Regs n} {tok : Token n} (hI : Inv E s t r)
    (h : stepN E s t r tok = some r') : Inv E s t r' := by
  cases tok with
  | vtx x =>
    simp only [stepN] at h
    split_ifs at h with hg
    obtain ⟨-, -, hE⟩ := hg
    cases h
    exact
      { lvl_lt := hI.lvl_lt
        c_eq := hI.c_eq
        acc_eq := hI.acc_eq
        cur_mem := (mem_R_succ E s).mpr (Or.inr ⟨r.cur, hI.cur_mem, hE⟩)
        k_le := hI.k_le
        done_imp := hI.done_imp }
  | sep =>
    simp only [stepN] at h
    split_ifs at h with hg
    obtain ⟨-, hlen, hlo, hne, hE, -⟩ := hg
    cases h
    have hcur : r.cur ∈ R E s r.lvl := R_mono E s hlen hI.cur_mem
    have hsub : insert r.cur
          {w ∈ R E s r.lvl | w.val < r.lo ∧ w ≠ r.target t ∧ E w (r.target t) = false} ⊆
        {w ∈ R E s r.lvl | w.val < r.cur.val + 1 ∧ w ≠ r.target t ∧
          E w (r.target t) = false} := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_filter.mpr ⟨hcur, Nat.lt_succ_self _, hne, hE⟩
      · obtain ⟨hw1, hw2, hw3⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hw1, by omega, hw3⟩
    have hnot : r.cur ∉
        {w ∈ R E s r.lvl | w.val < r.lo ∧ w ≠ r.target t ∧ E w (r.target t) = false} :=
      fun hmem => by have := (mem_filter.mp hmem).2.1; omega
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hcard
    exact
      { lvl_lt := hI.lvl_lt
        c_eq := hI.c_eq
        acc_eq := hI.acc_eq
        cur_mem := source_mem_R E s 0
        k_le := le_trans (Nat.succ_le_succ hI.k_le) hcard
        done_imp := hI.done_imp }
  | isIn =>
    simp only [stepN] at h
    split_ifs at h with hg
    obtain ⟨-, hlvl, hcur, hlen, -⟩ := hg
    cases h
    have hv : r.v ∈ R E s (r.lvl + 1) := hcur ▸ R_mono E s hlen hI.cur_mem
    refine inv_nextBlock E s t hlvl hI.c_eq ?_
    rw [card_filter_lt_succ, ← hI.acc_eq hlvl]
    simp [hv]
  | isOut =>
    simp only [stepN] at h
    split_ifs at h with hg hlvl
    · obtain ⟨-, hk⟩ := hg
      cases h
      have key := hI.target_notMem E s t hk
      simp only [Regs.target, hlvl, ↓reduceIte] at key
      refine inv_nextBlock E s t hlvl hI.c_eq ?_
      rw [card_filter_lt_succ, ← hI.acc_eq hlvl]
      simp [key]
    · obtain ⟨-, hk⟩ := hg
      cases h
      have key := hI.target_notMem E s t hk
      simp only [Regs.target, hlvl, ↓reduceIte] at key
      have hn : r.lvl + 1 = n := by have := hI.lvl_lt; omega
      have h2 : R E s (r.lvl + 1) = R E s n := by rw [hn]
      rw [h2] at key
      exact
        { lvl_lt := hI.lvl_lt
          c_eq := hI.c_eq
          acc_eq := hI.acc_eq
          cur_mem := hI.cur_mem
          k_le := hI.k_le
          done_imp := fun _ => key }

/-- The invariant holds along every non-rejecting run. -/
theorem inv_runN :
    ∀ (w : List (Token n)) {r r' : Regs n},
      Inv E s t r → runN E s t (some r) w = some r' → Inv E s t r'
  | [], r, r', hI, h => by
    cases h
    exact hI
  | tok :: w, r, r', hI, h => by
    rw [runN_cons] at h
    cases hst : stepN E s t r tok with
    | none =>
      rw [hst, runN_none] at h
      cases h
    | some r1 =>
      rw [hst] at h
      exact inv_runN w (inv_step E s t hI hst) h

/-- **Soundness of the verifier with unbounded registers.** -/
theorem notMem_of_runN_done {w : List (Token n)} {r : Regs n}
    (h : runN E s t (some (initRegs s)) w = some r) (hd : r.done = true) : t ∉ R E s n :=
  (inv_runN E s t w (inv_initRegs E s t) h).done_imp hd

/-! ### Flattening a certificate into tokens -/

/-- The tokens of a non-membership certificate: every entry `(u, p)` is written as the path
`p` followed by the marker `sep`. The vertex `u` is the end of the path and is not written
again. -/
def nonMemTokens (L : NonMemCert n) : List (Token n) :=
  L.flatMap fun e => e.2.map Token.vtx ++ [Token.sep]

/-- The tokens of a vertex certificate: a path followed by `isIn`, or a non-membership
certificate followed by `isOut`. -/
def vertexTokens : VertexCert n → List (Token n)
  | .mem p => p.map Token.vtx ++ [Token.isIn]
  | .nonmem L => nonMemTokens L ++ [Token.isOut]

/-- The tokens of a level certificate: the blocks of the vertices `0, 1, …, n - 1` in order. -/
def levelTokens (C : LevelCert n) : List (Token n) :=
  (List.ofFn fun v => vertexTokens (C v)).flatten

/-- The tokens of a full certificate: the levels in order, then the final non-membership
certificate followed by `isOut`. -/
def FullCert.tokens (cert : FullCert n) : List (Token n) :=
  cert.levels.flatMap levelTokens ++ (nonMemTokens cert.final ++ [Token.isOut])

/-! ### Completeness of the verifier: the run on a valid certificate -/

/-- Reading a path: the verifier follows it and counts its edges. -/
theorem runN_path (i c acc : ℕ) (v : Fin n) (k lo : ℕ) :
    ∀ (p : List (Fin n)) (a u : Fin n) (l : ℕ), walk E a p = some u → l + p.length ≤ i + 1 →
      runN E s t (some ⟨i, c, acc, v, k, lo, a, l, false⟩) (p.map Token.vtx) =
        some ⟨i, c, acc, v, k, lo, u, l + p.length, false⟩
  | [], a, u, l, hw, _ => by
    rw [walk_nil, Option.some.injEq] at hw
    subst hw
    rfl
  | b :: p, a, u, l, hw, hl => by
    obtain ⟨hab, hw'⟩ := (walk_cons_eq_some E).mp hw
    rw [List.length_cons] at hl
    have hstep : stepN E s t ⟨i, c, acc, v, k, lo, a, l, false⟩ (Token.vtx b) =
        some ⟨i, c, acc, v, k, lo, b, l + 1, false⟩ := by
      show (if false = false ∧ l ≤ i ∧ E a b = true then
        some (⟨i, c, acc, v, k, lo, b, l + 1, false⟩ : Regs n) else none) = _
      rw [ite_eq_left ⟨rfl, by omega, hab⟩]
    have hrest := runN_path i c acc v k lo p b u (l + 1) hw' (by omega)
    rw [List.map_cons, runN_cons, hstep, hrest, List.length_cons,
      show l + 1 + p.length = l + (p.length + 1) by omega]

/-- Reading the entries of a non-membership block: the verifier counts them. -/
theorem runN_nonMem (i c acc : ℕ) (v tg : Fin n) (htg : tg = if i + 1 < n then v else t) :
    ∀ (L : NonMemCert n) (k lo : ℕ),
      (∀ e ∈ L, IsPath E s i e.1 e.2 ∧ e.1 ≠ tg ∧ E e.1 tg = false) →
      (L.map Prod.fst).Pairwise (· < ·) → (∀ e ∈ L, lo ≤ e.1.val) → k + L.length ≤ c →
      ∃ lo', runN E s t (some ⟨i, c, acc, v, k, lo, s, 0, false⟩) (nonMemTokens L) =
        some ⟨i, c, acc, v, k + L.length, lo', s, 0, false⟩
  | [], k, lo, _, _, _, _ => ⟨lo, rfl⟩
  | (u, p) :: L, k, lo, hall, hsorted, hlo, hk => by
    obtain ⟨hpath, hne, hE⟩ : IsPath E s i u p ∧ u ≠ tg ∧ E u tg = false :=
      hall (u, p) List.mem_cons_self
    have hp1 : p.length ≤ i := hpath.1
    have hlou : lo ≤ u.val := hlo (u, p) List.mem_cons_self
    rw [List.map_cons, List.pairwise_cons] at hsorted
    obtain ⟨hlt, hsorted'⟩ := hsorted
    rw [List.length_cons] at hk
    have h1 := runN_path E s t i c acc v k lo p s u 0 hpath.2 (by omega)
    have h2 : stepN E s t ⟨i, c, acc, v, k, lo, u, 0 + p.length, false⟩ Token.sep =
        some ⟨i, c, acc, v, k + 1, u.val + 1, s, 0, false⟩ := by
      show (if false = false ∧ 0 + p.length ≤ i ∧ lo ≤ u.val ∧
          u ≠ (if i + 1 < n then v else t) ∧ E u (if i + 1 < n then v else t) = false ∧ k < c
        then some (⟨i, c, acc, v, k + 1, u.val + 1, s, 0, false⟩ : Regs n) else none) = _
      rw [← htg, ite_eq_left ⟨rfl, by omega, hlou, hne, hE, by omega⟩]
    obtain ⟨lo', h3⟩ := runN_nonMem i c acc v tg htg L (k + 1) (u.val + 1)
      (fun e he => hall e (List.mem_cons_of_mem _ he)) hsorted'
      (fun e he => by
        have hue : u < e.1 := hlt e.1 (List.mem_map_of_mem he)
        have := Fin.lt_def.mp hue
        omega)
      (by omega)
    refine ⟨lo', ?_⟩
    have htok : nonMemTokens ((u, p) :: L) =
        p.map Token.vtx ++ (Token.sep :: nonMemTokens L) := by
      simp [nonMemTokens]
    rw [htok, runN_append, h1, runN_cons, h2, h3, List.length_cons,
      show k + 1 + L.length = k + (L.length + 1) by omega]

/-- Reading the block of one vertex at a level `i < n - 1`. -/
theorem runN_vertex (i c acc : ℕ) (v : Fin n) (hi : i + 1 < n) (hacc : acc < n)
    (b : VertexCert n) (hb : VertexValid E s i c v b) :
    runN E s t (some (blockStart s i c acc v)) (vertexTokens b) =
      some (nextBlock s i c (acc + if b.isMem = true then 1 else 0) v) := by
  cases b with
  | mem p =>
    have hp : IsPath E s (i + 1) v p := hb
    have h1 := runN_path E s t i c acc v 0 0 p s v 0 hp.2 (by have := hp.1; omega)
    have h2 : stepN E s t ⟨i, c, acc, v, 0, 0, v, 0 + p.length, false⟩ Token.isIn =
        some (nextBlock s i c (acc + 1) v) := by
      show (if false = false ∧ i + 1 < n ∧ v = v ∧ 0 + p.length ≤ i + 1 ∧ acc < n then
        some (nextBlock s i c (acc + 1) v) else none) = _
      rw [ite_eq_left ⟨rfl, hi, rfl, by have := hp.1; omega, hacc⟩]
    show runN E s t (some ⟨i, c, acc, v, 0, 0, s, 0, false⟩)
      (p.map Token.vtx ++ [Token.isIn]) = _
    rw [runN_append, h1, runN_cons, h2]
    rfl
  | nonmem L =>
    have hL : IsNonMem E s i c v L := hb
    obtain ⟨lo', h1⟩ := runN_nonMem E s t i c acc v v (by simp [hi]) L 0 0 hL.2.2 hL.2.1
      (fun _ _ => Nat.zero_le _) (by have := hL.1; omega)
    have h2 : stepN E s t ⟨i, c, acc, v, 0 + L.length, lo', s, 0, false⟩ Token.isOut =
        some (nextBlock s i c acc v) := by
      show (if false = false ∧ 0 + L.length = c then
        (if i + 1 < n then some (nextBlock s i c acc v) else
          some (⟨i, c, acc, v, 0 + L.length, lo', s, 0, true⟩ : Regs n)) else none) = _
      rw [ite_eq_left ⟨rfl, by have := hL.1; omega⟩, ite_eq_left hi]
    show runN E s t (some ⟨i, c, acc, v, 0, 0, s, 0, false⟩)
      (nonMemTokens L ++ [Token.isOut]) = _
    rw [runN_append, h1, runN_cons, h2]
    rfl

/-- Reading the blocks of the vertices `v, v + 1, …, n - 1` of a level `i < n - 1`: the
verifier arrives at the start of the next level with the new count. -/
theorem runN_blocks (i c : ℕ) (hi : i + 1 < n) :
    ∀ (m : ℕ) (g : Fin m → VertexCert n) (v : Fin n) (acc : ℕ), v.val + m = n → acc ≤ v.val →
      (∀ (j : Fin m) (w : Fin n), w.val = v.val + j.val → VertexValid E s i c w (g j)) →
      runN E s t (some (blockStart s i c acc v))
          ((List.ofFn fun j => vertexTokens (g j)).flatten) =
        some (blockStart s (i + 1) (acc + ∑ j, if (g j).isMem = true then 1 else 0) 0
          ⟨0, s.pos⟩)
  | 0, g, v, acc, hv, _, _ => by
    have := v.isLt
    omega
  | m + 1, g, v, acc, hv, hacc, hg => by
    rw [List.ofFn_succ, List.flatten_cons, runN_append,
      runN_vertex E s t i c acc v hi (by have := v.isLt; omega) (g 0) (hg 0 v (by simp)),
      Fin.sum_univ_succ]
    by_cases h : v.val + 1 < n
    · have hnb : nextBlock s i c (acc + if (g 0).isMem = true then 1 else 0) v =
          blockStart s i c (acc + if (g 0).isMem = true then 1 else 0) ⟨v.val + 1, h⟩ := by
        simp only [nextBlock, h, ↓reduceDIte]
      rw [hnb, runN_blocks i c hi m (fun j => g j.succ) ⟨v.val + 1, h⟩ _ (by simp only; omega)
        (by simp only; split_ifs <;> omega)
        (fun j w hw => hg j.succ w (by simp only [Fin.val_succ] at hw ⊢; omega)), add_assoc]
    · have hm : m = 0 := by
        have := v.isLt
        omega
      subst hm
      have hnb : nextBlock s i c (acc + if (g 0).isMem = true then 1 else 0) v =
          blockStart s (i + 1) (acc + if (g 0).isMem = true then 1 else 0) 0 ⟨0, s.pos⟩ := by
        simp only [nextBlock, h, ↓reduceDIte]
      rw [hnb]
      simp

/-- **The run of the verifier on a valid certificate** (from level `i` on) ends with the flag
`done` set. -/
theorem runN_validFrom :
    ∀ {i c : ℕ} {levels : List (LevelCert n)} {final : NonMemCert n},
      ValidFrom E s t i c levels final →
      ∃ r, runN E s t (some (blockStart s i c 0 ⟨0, s.pos⟩))
          (levels.flatMap levelTokens ++ (nonMemTokens final ++ [Token.isOut])) = some r ∧
        r.done = true
  | i, c, [], final, h => by
    obtain ⟨hi, hfinal⟩ := h
    have hni : ¬ i + 1 < n := by omega
    obtain ⟨lo', h1⟩ := runN_nonMem E s t i c 0 ⟨0, s.pos⟩ t (by simp [hni]) final 0 0
      hfinal.2.2 hfinal.2.1 (fun _ _ => Nat.zero_le _) (by have := hfinal.1; omega)
    refine ⟨⟨i, c, 0, ⟨0, s.pos⟩, 0 + final.length, lo', s, 0, true⟩, ?_, rfl⟩
    have h2 : stepN E s t ⟨i, c, 0, ⟨0, s.pos⟩, 0 + final.length, lo', s, 0, false⟩
        Token.isOut = some ⟨i, c, 0, ⟨0, s.pos⟩, 0 + final.length, lo', s, 0, true⟩ := by
      show (if false = false ∧ 0 + final.length = c then
        (if i + 1 < n then some (nextBlock s i c 0 ⟨0, s.pos⟩) else
          some (⟨i, c, 0, ⟨0, s.pos⟩, 0 + final.length, lo', s, 0, true⟩ : Regs n))
        else none) = _
      rw [ite_eq_left ⟨rfl, by have := hfinal.1; omega⟩, ite_eq_right hni]
    show runN E s t (some ⟨i, c, 0, ⟨0, s.pos⟩, 0, 0, s, 0, false⟩)
      ([] ++ (nonMemTokens final ++ [Token.isOut])) = _
    rw [List.nil_append, runN_append, h1, runN_cons, h2]
    rfl
  | i, c, C :: rest, final, h => by
    obtain ⟨hC, hrest⟩ := h
    have hlen := ValidFrom.length_eq E s t hrest
    have hi : i + 1 < n := by omega
    obtain ⟨r, hr, hd⟩ := runN_validFrom hrest
    refine ⟨r, ?_, hd⟩
    have hlevel := runN_blocks E s t i c hi n C ⟨0, s.pos⟩ 0 (by simp) (Nat.zero_le _)
      (fun j w hw => by
        have hwj : w = j := Fin.ext (by simpa using hw)
        subst hwj
        exact hC w)
    have hcount : (0 + ∑ j, if (C j).isMem = true then 1 else 0) = memCount C := by
      rw [zero_add, memCount, Finset.card_filter]
    rw [hcount] at hlevel
    rw [List.flatMap_cons, List.append_assoc, runN_append]
    show runN E s t (runN E s t (some (blockStart s i c 0 ⟨0, s.pos⟩))
      ((List.ofFn fun v => vertexTokens (C v)).flatten)) _ = _
    rw [hlevel]
    exact hr

/-- **Completeness of the verifier with unbounded registers.** -/
theorem runN_tokens_of_valid {cert : FullCert n} (h : cert.Valid E s t) :
    ∃ r, runN E s t (some (initRegs s)) cert.tokens = some r ∧ r.done = true :=
  runN_validFrom E s t h

/-! ### The finite automaton -/

/-- The registers are bounded: the level is below `n`, the other numbers are at most `n`. -/
def Regs.Bounded (r : Regs n) : Prop :=
  r.lvl < n ∧ r.c ≤ n ∧ r.acc ≤ n ∧ r.k ≤ n ∧ r.lo ≤ n ∧ r.len ≤ n

/-- Boundedness of the registers is decidable. -/
instance (r : Regs n) : Decidable r.Bounded :=
  inferInstanceAs (Decidable (r.lvl < n ∧ r.c ≤ n ∧ r.acc ≤ n ∧ r.k ≤ n ∧ r.lo ≤ n ∧ r.len ≤ n))

/-- The registers at the start of a vertex block are bounded. -/
theorem bounded_blockStart {i c acc : ℕ} {v : Fin n} (hi : i < n) (hc : c ≤ n)
    (hacc : acc ≤ n) : (blockStart s i c acc v).Bounded :=
  ⟨hi, hc, hacc, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- The registers after a vertex block are bounded. -/
theorem bounded_nextBlock {i c acc : ℕ} {v : Fin n} (hi : i + 1 < n) (hc : c ≤ n)
    (hacc : acc ≤ n) : (nextBlock s i c acc v).Bounded := by
  unfold nextBlock
  split_ifs
  · exact bounded_blockStart s (by omega) hc hacc
  · exact bounded_blockStart s hi hacc (Nat.zero_le _)

/-- The initial registers are bounded. -/
theorem bounded_initRegs : (initRegs s).Bounded :=
  bounded_blockStart s s.pos s.pos (Nat.zero_le _)

/-- The guards of the verifier keep the registers bounded. -/
theorem bounded_step {r r' : Regs n} {tok : Token n} (hb : r.Bounded)
    (h : stepN E s t r tok = some r') : r'.Bounded := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
  cases tok with
  | vtx x =>
    simp only [stepN] at h
    split_ifs at h with hg
    cases h
    have hlen : r.len + 1 ≤ n := by have := hg.2.1; omega
    exact ⟨h1, h2, h3, h4, h5, hlen⟩
  | sep =>
    simp only [stepN] at h
    split_ifs at h with hg
    cases h
    have hk : r.k + 1 ≤ n := by have := hg.2.2.2.2.2; omega
    have hlo : r.cur.val + 1 ≤ n := r.cur.isLt
    exact ⟨h1, h2, h3, hk, hlo, Nat.zero_le _⟩
  | isIn =>
    simp only [stepN] at h
    split_ifs at h with hg
    cases h
    exact bounded_nextBlock s hg.2.1 h2 (by have := hg.2.2.2.2; omega)
  | isOut =>
    simp only [stepN] at h
    split_ifs at h with hg hlvl
    · cases h
      exact bounded_nextBlock s hlvl h2 h3
    · cases h
      exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- A tuple of bounded registers: the level, the two counts, the current vertex, the number
of entries, the lower bound for the next entry, the path vertex, the path length, and the
flag `done`. -/
abbrev Tuple (n : ℕ) :=
  Fin n × Fin (n + 1) × Fin (n + 1) × Fin n × Fin (n + 1) × Fin (n + 1) × Fin n ×
    Fin (n + 1) × Bool

/-- **The state space of the verifier**: a tuple of eight registers with values at most `n`
and one flag, or the rejecting state `none`. -/
abbrev State (n : ℕ) := Option (Tuple n)

/-- Read a tuple of bounded registers as registers. -/
def decode (x : Tuple n) : Regs n :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩

/-- Store registers as a tuple of bounded registers; `none` if a number is out of range (this
never happens along a run, see `bounded_step`). -/
def encode (r : Regs n) : State n :=
  if h : r.Bounded then
    some (⟨r.lvl, h.1⟩, ⟨r.c, Nat.lt_succ_of_le h.2.1⟩, ⟨r.acc, Nat.lt_succ_of_le h.2.2.1⟩, r.v,
      ⟨r.k, Nat.lt_succ_of_le h.2.2.2.1⟩, ⟨r.lo, Nat.lt_succ_of_le h.2.2.2.2.1⟩, r.cur,
      ⟨r.len, Nat.lt_succ_of_le h.2.2.2.2.2⟩, r.done)
  else none

/-- Storing registers and reading them back gives the same registers. -/
theorem decode_of_encode {r : Regs n} {x : Tuple n} (h : encode r = some x) : decode x = r := by
  unfold encode at h
  split_ifs at h with hb
  cases h
  rfl

/-- Bounded registers can be stored. -/
theorem encode_of_bounded {r : Regs n} (h : r.Bounded) :
    ∃ x, encode r = some x ∧ decode x = r := by
  simp only [encode, h, ↓reduceDIte]
  exact ⟨_, rfl, rfl⟩

/-- Stored registers are bounded. -/
theorem bounded_decode (x : Tuple n) : (decode x).Bounded :=
  ⟨x.1.isLt, Nat.le_of_lt_succ x.2.1.isLt, Nat.le_of_lt_succ x.2.2.1.isLt,
    Nat.le_of_lt_succ x.2.2.2.2.1.isLt, Nat.le_of_lt_succ x.2.2.2.2.2.1.isLt,
    Nat.le_of_lt_succ x.2.2.2.2.2.2.2.1.isLt⟩

/-- **The transition function of the verifier**, a deterministic finite automaton. It may
consult the graph `E`, the source `s` and the target `t`. -/
def step (st : State n) (tok : Token n) : State n :=
  st.bind fun x => (stepN E s t (decode x) tok).bind encode

/-- The initial state of the verifier. -/
def init : State n := encode (initRegs s)

/-- The state of the verifier after reading a list of tokens. -/
def run (w : List (Token n)) : State n := w.foldl (step E s t) (init s)

/-- The accepting states: the flag `done` is set. -/
def accepting : State n → Bool
  | none => false
  | some x => (decode x).done

/-- The verifier accepts the token list `w`. -/
def Accepts (w : List (Token n)) : Prop := accepting (run E s t w) = true

/-- Once the automaton has rejected, it stays rejected. -/
theorem foldl_step_none (w : List (Token n)) : w.foldl (step E s t) none = none := by
  induction w with
  | nil => rfl
  | cons tok w ih => exact ih

/-- One step of the automaton, when the step on registers succeeds and the result can be stored. -/
theorem step_some_of_encode {x x1 : Tuple n} {tok : Token n} {r1 : Regs n}
    (hst : stepN E s t (decode x) tok = some r1) (henc : encode r1 = some x1) :
    step E s t (some x) tok = some x1 := by
  show (stepN E s t (decode x) tok).bind encode = some x1
  rw [hst]
  exact henc

/-- A run of the automaton is a run of the verifier with unbounded registers. -/
theorem runN_of_foldl_step :
    ∀ (w : List (Token n)) {x x' : Tuple n}, w.foldl (step E s t) (some x) = some x' →
      runN E s t (some (decode x)) w = some (decode x')
  | [], x, x', h => by
    cases h
    rfl
  | tok :: w, x, x', h => by
    rw [List.foldl_cons] at h
    rw [runN_cons]
    cases hst : stepN E s t (decode x) tok with
    | none =>
      have h1 : step E s t (some x) tok = none := by
        show (stepN E s t (decode x) tok).bind encode = none
        rw [hst]
        rfl
      rw [h1, foldl_step_none] at h
      cases h
    | some r1 =>
      cases henc : encode r1 with
      | none =>
        have h1 : step E s t (some x) tok = none := by
          show (stepN E s t (decode x) tok).bind encode = none
          rw [hst]
          exact henc
        rw [h1, foldl_step_none] at h
        cases h
      | some x1 =>
        rw [step_some_of_encode E s t hst henc] at h
        rw [← decode_of_encode henc]
        exact runN_of_foldl_step w h

/-- A run of the verifier with unbounded registers is a run of the automaton. -/
theorem foldl_step_of_runN :
    ∀ (w : List (Token n)) {x : Tuple n} {r' : Regs n},
      runN E s t (some (decode x)) w = some r' →
      ∃ x', w.foldl (step E s t) (some x) = some x' ∧ decode x' = r'
  | [], x, r', h => by
    cases h
    exact ⟨x, rfl, rfl⟩
  | tok :: w, x, r', h => by
    rw [runN_cons] at h
    cases hst : stepN E s t (decode x) tok with
    | none =>
      rw [hst, runN_none] at h
      cases h
    | some r1 =>
      rw [hst] at h
      obtain ⟨x1, henc, hdec⟩ := encode_of_bounded (bounded_step E s t (bounded_decode x) hst)
      rw [← hdec] at h
      obtain ⟨x', hx', hd⟩ := foldl_step_of_runN w h
      refine ⟨x', ?_, hd⟩
      rw [List.foldl_cons, step_some_of_encode E s t hst henc]
      exact hx'

/-- **The automaton has polynomially many states**: at most `(n + 2) ^ 9`. -/
theorem card_state_le : Fintype.card (State n) ≤ (n + 2) ^ 9 := by
  have h1 : Fintype.card (State n) =
      n * ((n + 1) * ((n + 1) * (n * ((n + 1) * ((n + 1) * (n * ((n + 1) * 2))))))) + 1 := by
    simp [Fintype.card_option, Fintype.card_prod]
  have h2 : n * ((n + 1) * ((n + 1) * (n * ((n + 1) * ((n + 1) * (n * ((n + 1) * 2))))))) ≤
      (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) *
        ((n + 1) * 2))))))) := by
    gcongr <;> omega
  have h3 : (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) *
      ((n + 1) * 2))))))) = 2 * (n + 1) ^ 8 := by ring
  have h4 : (n + 1) ^ 8 < (n + 2) ^ 8 := Nat.pow_lt_pow_left (by omega) (by omega)
  have h5 : (n + 2) ^ 9 = (n + 2) ^ 8 * n + 2 * (n + 2) ^ 8 := by ring
  have h6 : 0 ≤ (n + 2) ^ 8 * n := Nat.zero_le _
  rw [h1, h5]
  omega

/-- **Soundness of the automaton**: if it accepts some token list, `t` is not reachable from
`s`. -/
theorem Accepts.not_reachable {w : List (Token n)} (h : Accepts E s t w) :
    ¬ Relation.ReflTransGen (fun u v => E u v = true) s t := by
  obtain ⟨x0, hx0, hd0⟩ := encode_of_bounded (bounded_initRegs s)
  unfold Accepts run init at h
  rw [hx0] at h
  cases hrun : w.foldl (step E s t) (some x0) with
  | none =>
    rw [hrun] at h
    cases h
  | some x' =>
    rw [hrun] at h
    have h1 := runN_of_foldl_step E s t w hrun
    rw [hd0] at h1
    have h2 : t ∉ R E s n := notMem_of_runN_done E s t h1 h
    exact fun hr => h2 ((mem_R_iff_reachable E s (Nat.sub_le n 1)).mpr hr)

/-- **Completeness of the automaton**: it accepts the flattening of every valid full
certificate. -/
theorem accepts_tokens {cert : FullCert n} (h : cert.Valid E s t) :
    Accepts E s t cert.tokens := by
  obtain ⟨r, hr, hd⟩ := runN_tokens_of_valid E s t h
  obtain ⟨x0, hx0, hd0⟩ := encode_of_bounded (bounded_initRegs s)
  rw [← hd0] at hr
  obtain ⟨x', hx', hdx⟩ := foldl_step_of_runN E s t _ hr
  unfold Accepts run init
  rw [hx0, hx']
  show (decode x').done = true
  rw [hdx]
  exact hd

/-! ### The length of the flattened certificate -/

/-- A non-membership certificate has one token per vertex written. -/
theorem length_nonMemTokens (L : NonMemCert n) : (nonMemTokens L).length = nonMemSize L := by
  simp [nonMemTokens, nonMemSize, List.length_flatMap]

/-- A vertex block has one token per vertex written, plus its end marker. -/
theorem length_vertexTokens (b : VertexCert n) :
    (vertexTokens b).length = vertexSize b + 1 := by
  cases b <;> simp [vertexTokens, vertexSize, length_nonMemTokens]

/-- A level has one token per vertex written, plus `n` end markers. -/
theorem length_levelTokens (C : LevelCert n) : (levelTokens C).length = levelSize C + n := by
  simp [levelTokens, levelSize, List.length_flatten, List.sum_ofFn, length_vertexTokens,
    Finset.sum_add_distrib]

/-- The total length of the level blocks. -/
theorem length_flatMap_levelTokens (levels : List (LevelCert n)) :
    (levels.flatMap levelTokens).length = (levels.map levelSize).sum + levels.length * n := by
  induction levels with
  | nil => simp
  | cons C rest ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_levelTokens, List.map_cons,
      List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The flattened certificate has one token per vertex written, plus one marker per vertex
block and one final marker. -/
theorem FullCert.length_tokens (cert : FullCert n) :
    cert.tokens.length = cert.size + cert.levels.length * n + 1 := by
  unfold FullCert.tokens FullCert.size
  rw [List.length_append, List.length_append, length_flatMap_levelTokens, length_nonMemTokens,
    List.length_singleton]
  omega

/-- **The flattening of a valid certificate is short**: at most `n ^ 4 + n ^ 2` tokens. -/
theorem FullCert.Valid.length_tokens_le {cert : FullCert n} (h : cert.Valid E s t) :
    cert.tokens.length ≤ n ^ 4 + n ^ 2 := by
  have h1 := FullCert.Valid.size_le E s t h
  have h2 := ValidFrom.length_eq E s t h
  have h3 : (cert.levels.length + 1) * n = n ^ 2 := by
    rw [show cert.levels.length + 1 = n by omega]
    ring
  rw [Nat.succ_mul] at h3
  have h4 := s.pos
  rw [cert.length_tokens]
  omega

/-- **The automaton decides non-reachability with certificates**: some token list is accepted
if and only if `t` is not reachable from `s`. -/
theorem exists_accepts_iff :
    (∃ w : List (Token n), Accepts E s t w) ↔
      ¬ Relation.ReflTransGen (fun u v => E u v = true) s t := by
  constructor
  · rintro ⟨w, hw⟩
    exact hw.not_reachable
  · intro h
    obtain ⟨cert, hcert⟩ := exists_valid_of_not_reachable E s t h
    exact ⟨cert.tokens, accepts_tokens E s t hcert⟩

/-- Non-reachability has accepted token lists of polynomial length. -/
theorem not_reachable_iff_exists_short_accepts :
    ¬ Relation.ReflTransGen (fun u v => E u v = true) s t ↔
      ∃ w : List (Token n), w.length ≤ n ^ 4 + n ^ 2 ∧ Accepts E s t w := by
  constructor
  · intro h
    obtain ⟨cert, hcert⟩ := exists_valid_of_not_reachable E s t h
    exact ⟨cert.tokens, hcert.length_tokens_le, accepts_tokens E s t hcert⟩
  · rintro ⟨w, -, hw⟩
    exact hw.not_reachable

/-- A concrete run. On the graph with two vertices and no edges, the automaton accepts the
five-token certificate of "`1` is not reachable from `0`": vertex `0` is in `R 1` (empty path,
`isIn`); vertex `1` is not (the entry `0`, then `isOut`); finally `1 ∉ R 2` (the entry `0`,
then `isOut`). -/
example : Accepts (n := 2) (fun _ _ => false) 0 1
    [Token.isIn, Token.sep, Token.isOut, Token.sep, Token.isOut] := by
  unfold Accepts
  decide

/-- The same token list is rejected when the graph has the edge `0 → 1`. -/
example : ¬ Accepts (n := 2) (fun u v => decide (u = 0 ∧ v = 1)) 0 1
    [Token.isIn, Token.sep, Token.isOut, Token.sep, Token.isOut] := by
  unfold Accepts
  decide

/-! ## Part 3: reachability, and the summary -/

/-- The verifier for reachability reads a path; its state is the current vertex, or `none`
after a step that is not an edge. -/
def reachStep (o : Option (Fin n)) (x : Fin n) : Option (Fin n) :=
  o.bind fun a => if E a x = true then some x else none

/-- The verifier for reachability accepts the list of vertices `w`: it is a path from `s`
that ends at `t`. -/
def ReachAccepts (w : List (Fin n)) : Prop := w.foldl (reachStep E) (some s) = some t

/-- Once the path verifier has rejected, it stays rejected. -/
theorem foldl_reachStep_none (w : List (Fin n)) : w.foldl (reachStep E) none = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

/-- The path verifier computes the walk along the list it reads. -/
theorem foldl_reachStep (w : List (Fin n)) (a : Fin n) :
    w.foldl (reachStep E) (some a) = walk E a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons, walk_cons]
    by_cases h : E a b = true
    · have h1 : reachStep E (some a) b = some b := by
        show (if E a b = true then some b else none) = some b
        rw [ite_eq_left h]
      rw [h1, ite_eq_left h]
      exact ih b
    · have h1 : reachStep E (some a) b = none := by
        show (if E a b = true then some b else none) = none
        rw [ite_eq_right h]
      rw [h1, ite_eq_right h]
      exact foldl_reachStep_none E w

/-- **Reachability has short one-pass certificates**: `t` is reachable from `s` if and only if
the path verifier accepts some list of at most `n - 1` vertices. -/
theorem reachable_iff_exists_reachAccepts :
    Relation.ReflTransGen (fun u v => E u v = true) s t ↔
      ∃ w : List (Fin n), w.length ≤ n - 1 ∧ ReachAccepts E s t w := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_isPath E s ((mem_R_iff_reachable E s (Nat.le_refl (n - 1))).mpr h)
    exact ⟨p, hp.1, by rw [ReachAccepts, foldl_reachStep]; exact hp.2⟩
  · rintro ⟨w, -, hw⟩
    rw [ReachAccepts, foldl_reachStep] at hw
    exact reachable_of_mem_R E s (IsPath.mem_R E s ⟨Nat.le_refl _, hw⟩)

/-- **Summary (the combinatorial core of Immerman–Szelepcsényi).** Both reachability and
non-reachability in a directed graph on `n` vertices have certificates of polynomial length
that are checked in one left-to-right pass by a deterministic automaton with polynomially many
states: `n + 1` states and at most `n - 1` vertices for reachability, at most `(n + 2) ^ 9`
states and at most `n ^ 4 + n ^ 2` tokens for non-reachability. -/
theorem reachability_and_non_reachability_certificates :
    (Relation.ReflTransGen (fun u v => E u v = true) s t ↔
        ∃ w : List (Fin n), w.length ≤ n - 1 ∧ ReachAccepts E s t w) ∧
      (¬ Relation.ReflTransGen (fun u v => E u v = true) s t ↔
        ∃ w : List (Token n), w.length ≤ n ^ 4 + n ^ 2 ∧ Accepts E s t w) ∧
      Fintype.card (Option (Fin n)) = n + 1 ∧ Fintype.card (State n) ≤ (n + 2) ^ 9 :=
  ⟨reachable_iff_exists_reachAccepts E s t, not_reachable_iff_exists_short_accepts E s t,
    by simp, card_state_le⟩

end Verifier

end PvsNP.IS
