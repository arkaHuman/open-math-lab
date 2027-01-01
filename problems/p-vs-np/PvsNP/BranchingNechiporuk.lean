import Mathlib
import PvsNP.Nechiporuk

/-!
# Nechiporuk's lower bound for branching programs

This file proves Nechiporuk's subfunction-counting lower bound for deterministic *branching
programs* and applies it to element distinctness. It is the companion of
`PvsNP/Nechiporuk.lean`, which does the same for formulas over the full binary basis, and it
reuses `merge`, `restrict`, `subfunctions`, `ED` and `block` from there.

## What is proved

* `BP ι V` is the type of deterministic branching programs over variables `ι` with query
  nodes `V`: every node queries a variable and has a successor (a node or a `0`/`1` sink) for
  each answer, and a height function `rank` certifies that the graph is acyclic. `BP.eval` is
  the computed function and the size is the number of query nodes, `Fintype.card V`.
  Programs with nodes `0, …, s - 1` in topological order are the instances
  `BP.ofTopological`, of size `s`.
* `BP.exists_bp`, `BP.exists_bp_fin`: every Boolean function on finitely many variables is
  computed by some branching program (a decision tree), so the lower bounds are not vacuous.
* `BP.card_subfunctions_le` (counting subfunctions): if `h = P.nodesIn Y` nodes of `P` query a
  variable of the block `Y`, then `P.eval` has at most `(h + 2) ^ (2 * h + 1)` subfunctions on
  `Y`. The bound depends only on the nodes querying the block.
* `BP.sum_nodesIn_le`: for pairwise disjoint blocks the numbers `P.nodesIn (Y j)` add up to at
  most the size.
* `BP.nechiporuk`: for pairwise disjoint blocks `Y j`, if block `j` has more than
  `(H j + 2) ^ (2 * H j + 1)` subfunctions, the size is at least `∑ j, (H j + 1)`.
  `BP.nechiporuk_of_eval_eq` is the same for any program computing a given function, and
  `BP.exists_block_counts` packages the counting bound and the sum bound in one statement.
* Element distinctness on `m` blocks of `b` bits: in every branching program computing `ED`,
  each block is queried at `h` nodes with `(2 ^ b).choose (m - 1) ≤ (h + 2) ^ (2 * h + 1)`
  (`ED_bp_block`). If `(H + 2) ^ (2 * H + 1) < (2 ^ b).choose (m - 1)` the size is at least
  `m * (H + 1)` (`ED_bp_size_of_lt_choose`). When `m * m ≤ 2 ^ b` the size is at least
  `m * (m / 2 - 1)` (`ED_bp_size_ge`). For `m = 2 ^ a` and `b = 2 * a`, so `n = 2 * a * 2 ^ a`
  input bits, this reads `n * (n - 4 * a) ≤ 8 * a ^ 2 * size` (`ED_bp_size_ge_sq`). Since
  `a ≤ log₂ n`, the size is of order at least `n ^ 2 / log² n`.

## Idea of the proof

Fix the variables outside the block `Y` by an assignment `ρ`. From any position of the
program, `BP.skip Y ρ` follows the nodes outside `Y` (whose answers are known) until it
reaches a node querying `Y` or a sink. The *skeleton* of `ρ` records where the start leads
and, for each of the `h` nodes querying `Y` and each of its two out-edges, where that edge
leads after skipping. Two assignments with the same skeleton give the same subfunction
(`BP.restrict_eq_of_skeleton_eq`), and a skeleton is one of `h + 2` targets for the start and
`(h + 2) ^ 2` pairs of targets for each of the `h` nodes, which gives
`(h + 2) * ((h + 2) ^ 2) ^ h = (h + 2) ^ (2 * h + 1)`. Disjoint blocks are queried at disjoint
sets of nodes, so the lower bounds for the blocks add up.

## What is NOT proved

This is a lower bound on *branching program size*, a non-uniform measure of space
(polynomial-size branching programs correspond to non-uniform logarithmic space; that
correspondence is not formalized here). The bound is only quadratic, up to logarithmic
factors, and it is known that Nechiporuk's method cannot give more; that limitation is not
formalized either. The file says nothing about Boolean circuits and nothing about P versus
NP: even a superpolynomial branching-program lower bound for a function in P would separate
P from non-uniform logarithmic space, not P from NP, and no such bound is known or claimed.
-/

namespace PvsNP.Nechiporuk

/-- A deterministic branching program over variables `ι` with inner (query) nodes `V`. Each
node queries a variable and has a successor for each of the two answers; a successor is
another node or a sink labelled by a Boolean. The field `rank` is a height function along
which every edge descends, so the underlying graph is acyclic. The size of the program is
the number of query nodes, `Fintype.card V`. -/
structure BP (ι V : Type) where
  /-- the variable queried at a node -/
  var : V → ι
  /-- the successor of a node for each answer: a node (`Sum.inl`) or a sink (`Sum.inr`) -/
  succ : V → Bool → V ⊕ Bool
  /-- where the computation starts: a node, or a sink for a constant program -/
  start : V ⊕ Bool
  /-- a height function witnessing acyclicity -/
  rank : V → ℕ
  /-- every edge between nodes goes strictly down in height -/
  rank_succ : ∀ v b w, succ v b = Sum.inl w → rank w < rank v

namespace BP

variable {ι V : Type}

/-- Height of a position (a node or a sink): sinks have height `0`. -/
def prank (P : BP ι V) : V ⊕ Bool → ℕ
  | .inl v => P.rank v + 1
  | .inr _ => 0

lemma prank_succ_lt (P : BP ι V) (v : V) (b : Bool) :
    P.prank (P.succ v b) < P.prank (.inl v) := by
  cases h : P.succ v b with
  | inl w =>
    have := P.rank_succ v b w h
    simp only [prank]
    omega
  | inr c => simp [prank]

/-- The output of the program on input `x` when started from a given position. -/
def evalFrom (P : BP ι V) (x : ι → Bool) : V ⊕ Bool → Bool
  | .inr c => c
  | .inl v => evalFrom P x (P.succ v (x (P.var v)))
termination_by p => P.prank p
decreasing_by exact P.prank_succ_lt v _

/-- The function computed by a branching program. -/
def eval (P : BP ι V) (x : ι → Bool) : Bool := P.evalFrom x P.start

@[simp] lemma evalFrom_inr (P : BP ι V) (x : ι → Bool) (c : Bool) :
    P.evalFrom x (.inr c) = c := by
  rw [evalFrom]

lemma evalFrom_inl (P : BP ι V) (x : ι → Bool) (v : V) :
    P.evalFrom x (.inl v) = P.evalFrom x (P.succ v (x (P.var v))) := by
  rw [evalFrom]

/-- Induction over positions of a branching program, from the sinks upwards. -/
theorem pos_induction (P : BP ι V) {motive : V ⊕ Bool → Prop}
    (sink : ∀ c, motive (.inr c))
    (node : ∀ v, (∀ b, motive (P.succ v b)) → motive (.inl v)) : ∀ p, motive p := by
  have key : ∀ n p, P.prank p < n → motive p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      omega
    | succ n ih =>
      intro p hp
      cases p with
      | inr c => exact sink c
      | inl v =>
        refine node v fun b => ih _ ?_
        have := P.prank_succ_lt v b
        omega
  exact fun p => key _ p (Nat.lt_succ_self _)

section Skip

variable [DecidableEq ι]

/-- Positions at which a walk that only follows nodes outside `Y` stops: the nodes querying a
variable of `Y`, and the two sinks. -/
abbrev Stop (P : BP ι V) (Y : Finset ι) : Type := {v : V // P.var v ∈ Y} ⊕ Bool

/-- A stopping position, seen as a position of the program. -/
def emb (P : BP ι V) (Y : Finset ι) : P.Stop Y → V ⊕ Bool
  | .inl v => .inl v.1
  | .inr c => .inr c

/-- `skip Y ρ p` is the first node querying a variable of `Y`, or the sink, reached from the
position `p` when the variables outside `Y` are answered according to `ρ`. -/
def skip (P : BP ι V) (Y : Finset ι) (ρ : ι → Bool) : V ⊕ Bool → P.Stop Y
  | .inr c => .inr c
  | .inl v =>
    if h : P.var v ∈ Y then .inl ⟨v, h⟩ else skip P Y ρ (P.succ v (ρ (P.var v)))
termination_by p => P.prank p
decreasing_by exact P.prank_succ_lt v _

lemma skip_inr (P : BP ι V) (Y : Finset ι) (ρ : ι → Bool) (c : Bool) :
    P.skip Y ρ (.inr c) = .inr c := by
  rw [skip]

lemma skip_inl_of_mem (P : BP ι V) (Y : Finset ι) (ρ : ι → Bool) {v : V}
    (h : P.var v ∈ Y) : P.skip Y ρ (.inl v) = .inl ⟨v, h⟩ := by
  rw [skip]
  simp only [h, ↓reduceDIte]

lemma skip_inl_of_notMem (P : BP ι V) (Y : Finset ι) (ρ : ι → Bool) {v : V}
    (h : P.var v ∉ Y) : P.skip Y ρ (.inl v) = P.skip Y ρ (P.succ v (ρ (P.var v))) := by
  rw [skip]
  simp only [h, ↓reduceDIte]

/-- Skipping the nodes outside `Y` does not change the output, on inputs that agree with `ρ`
outside `Y`. -/
lemma evalFrom_skip (P : BP ι V) (Y : Finset ι) (x ρ : ι → Bool) (p : V ⊕ Bool) :
    P.evalFrom (merge Y x ρ) (P.emb Y (P.skip Y ρ p)) = P.evalFrom (merge Y x ρ) p := by
  induction p using P.pos_induction with
  | sink c => rw [skip_inr, emb]
  | node v ih =>
    by_cases h : P.var v ∈ Y
    · rw [skip_inl_of_mem P Y ρ h, emb]
    · rw [skip_inl_of_notMem P Y ρ h, ih, evalFrom_inl P _ v]
      congr 2
      simp [merge, h]

/-- Skipping never goes up. -/
lemma prank_skip_le (P : BP ι V) (Y : Finset ι) (ρ : ι → Bool) (p : V ⊕ Bool) :
    P.prank (P.emb Y (P.skip Y ρ p)) ≤ P.prank p := by
  induction p using P.pos_induction with
  | sink c => rw [skip_inr, emb]
  | node v ih =>
    by_cases h : P.var v ∈ Y
    · rw [skip_inl_of_mem P Y ρ h, emb]
    · rw [skip_inl_of_notMem P Y ρ h]
      exact (ih _).trans (P.prank_succ_lt v _).le

/-- The skeleton of an outside assignment `ρ`: where the start leads, and where each
out-edge of each node querying `Y` leads, after skipping the nodes outside `Y`. -/
def skeleton (P : BP ι V) (Y : Finset ι) (ρ : ι → Bool) :
    P.Stop Y × ({v : V // P.var v ∈ Y} → Bool → P.Stop Y) :=
  (P.skip Y ρ P.start, fun v b => P.skip Y ρ (P.succ v.1 b))

/-- Two outside assignments with the same skipped out-edges give the same outputs from every
stopping position. -/
lemma evalFrom_emb_congr (P : BP ι V) (Y : Finset ι) (x ρ ρ' : ι → Bool)
    (hsk : ∀ (v : {v : V // P.var v ∈ Y}) (b : Bool),
      P.skip Y ρ (P.succ v.1 b) = P.skip Y ρ' (P.succ v.1 b)) :
    ∀ (n : ℕ) (t : P.Stop Y), P.prank (P.emb Y t) < n →
      P.evalFrom (merge Y x ρ) (P.emb Y t) = P.evalFrom (merge Y x ρ') (P.emb Y t) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    omega
  | succ n ih =>
    intro t ht
    rcases t with v | c
    · have hv : merge Y x ρ (P.var v.1) = x (P.var v.1) := by simp [merge, v.2]
      have hv' : merge Y x ρ' (P.var v.1) = x (P.var v.1) := by simp [merge, v.2]
      have hlt : P.prank (P.emb Y (P.skip Y ρ (P.succ v.1 (x (P.var v.1))))) < n := by
        have h1 := P.prank_skip_le Y ρ (P.succ v.1 (x (P.var v.1)))
        have h2 := P.prank_succ_lt v.1 (x (P.var v.1))
        simp only [emb] at ht
        omega
      simp only [emb]
      rw [evalFrom_inl P _ v.1, evalFrom_inl P _ v.1, hv, hv', ← evalFrom_skip P Y x ρ,
        ← evalFrom_skip P Y x ρ', ← hsk v, ih _ hlt]
    · simp [emb]

/-- **The subfunction is determined by the skeleton.** -/
theorem restrict_eq_of_skeleton_eq (P : BP ι V) (Y : Finset ι) (ρ ρ' : ι → Bool)
    (h : P.skeleton Y ρ = P.skeleton Y ρ') :
    restrict P.eval Y ρ = restrict P.eval Y ρ' := by
  have h1 : P.skip Y ρ P.start = P.skip Y ρ' P.start := congrArg Prod.fst h
  have h2 : ∀ (v : {v : V // P.var v ∈ Y}) (b : Bool),
      P.skip Y ρ (P.succ v.1 b) = P.skip Y ρ' (P.succ v.1 b) :=
    fun v b => congrFun (congrFun (congrArg Prod.snd h) v) b
  funext x
  show P.evalFrom (merge Y x ρ) P.start = P.evalFrom (merge Y x ρ') P.start
  rw [← evalFrom_skip P Y x ρ, ← evalFrom_skip P Y x ρ', ← h1]
  exact evalFrom_emb_congr P Y x ρ ρ' h2 _ _ (Nat.lt_succ_self _)

end Skip

section Counting

variable [DecidableEq ι] [Fintype V]

/-- The number of nodes querying a variable of the block `Y`. -/
def nodesIn (P : BP ι V) (Y : Finset ι) : ℕ := (Finset.univ.filter fun v => P.var v ∈ Y).card

/-- Pairwise disjoint blocks are queried at disjoint sets of nodes, so their node counts add
up to at most the size of the program. -/
theorem sum_nodesIn_le {J : Type} (t : Finset J) (Y : J → Finset ι)
    (hY : (t : Set J).PairwiseDisjoint Y) (P : BP ι V) :
    ∑ j ∈ t, P.nodesIn (Y j) ≤ Fintype.card V := by
  classical
  unfold nodesIn
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro j hj k hk hjk
    show Disjoint (Finset.univ.filter fun v => P.var v ∈ Y j)
      (Finset.univ.filter fun v => P.var v ∈ Y k)
    rw [Finset.disjoint_left]
    intro v hvj hvk
    rw [Finset.mem_filter] at hvj hvk
    exact Finset.disjoint_left.mp (hY hj hk hjk) hvj.2 hvk.2

variable [Fintype ι]

/-- **Counting subfunctions of a branching program.** A program with `h` nodes querying the
block `Y` has at most `(h + 2) ^ (2 * h + 1)` subfunctions on `Y`, whatever the rest of the
program looks like. -/
theorem card_subfunctions_le (P : BP ι V) (Y : Finset ι) :
    (subfunctions P.eval Y).card ≤ (P.nodesIn Y + 2) ^ (2 * P.nodesIn Y + 1) := by
  classical
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff (f := P.skeleton Y) (restrict P.eval Y)).mp
    (fun ρ ρ' h => P.restrict_eq_of_skeleton_eq Y ρ ρ' h)
  have hcard : Fintype.card (P.Stop Y × ({v : V // P.var v ∈ Y} → Bool → P.Stop Y)) =
      (P.nodesIn Y + 2) ^ (2 * P.nodesIn Y + 1) := by
    have h0 : Fintype.card {v : V // P.var v ∈ Y} = P.nodesIn Y := Fintype.card_subtype _
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, h0]
    rw [← pow_mul, ← pow_succ']
  calc (subfunctions P.eval Y).card
      = ((Finset.univ.image (P.skeleton Y)).image e).card := by
        rw [subfunctions, he, Finset.image_image]
    _ ≤ (Finset.univ.image (P.skeleton Y)).card := Finset.card_image_le
    _ ≤ Fintype.card _ := Finset.card_le_univ _
    _ = _ := hcard

/-- The bound `(h + 2) ^ (2 * h + 1)` is monotone in `h`. -/
lemma bound_mono {h h' : ℕ} (hh : h ≤ h') :
    (h + 2) ^ (2 * h + 1) ≤ (h' + 2) ^ (2 * h' + 1) :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- A block with more than `(H + 2) ^ (2 * H + 1)` subfunctions is queried at more than `H`
nodes. -/
theorem lt_nodesIn_of_lt_card (P : BP ι V) (Y : Finset ι) (H : ℕ)
    (hH : (H + 2) ^ (2 * H + 1) < (subfunctions P.eval Y).card) : H < P.nodesIn Y := by
  by_contra hcon
  have h1 := P.card_subfunctions_le Y
  have h2 := bound_mono (Nat.le_of_not_lt hcon)
  omega

/-- **Nechiporuk's theorem for branching programs.** For pairwise disjoint blocks `Y j`, if
block `j` has more than `(H j + 2) ^ (2 * H j + 1)` subfunctions, then the program has at
least `∑ j, (H j + 1)` query nodes. -/
theorem nechiporuk {J : Type} (t : Finset J) (Y : J → Finset ι)
    (hY : (t : Set J).PairwiseDisjoint Y) (P : BP ι V) (H : J → ℕ)
    (hH : ∀ j ∈ t, (H j + 2) ^ (2 * H j + 1) < (subfunctions P.eval (Y j)).card) :
    ∑ j ∈ t, (H j + 1) ≤ Fintype.card V :=
  (Finset.sum_le_sum fun j hj => P.lt_nodesIn_of_lt_card (Y j) (H j) (hH j hj)).trans
    (P.sum_nodesIn_le t Y hY)

/-- Nechiporuk's theorem as a lower bound for a function: the same conclusion for every
program computing `f`. -/
theorem nechiporuk_of_eval_eq {J : Type} (t : Finset J) (Y : J → Finset ι)
    (hY : (t : Set J).PairwiseDisjoint Y) (P : BP ι V) (f : (ι → Bool) → Bool)
    (hP : P.eval = f) (H : J → ℕ)
    (hH : ∀ j ∈ t, (H j + 2) ^ (2 * H j + 1) < (subfunctions f (Y j)).card) :
    ∑ j ∈ t, (H j + 1) ≤ Fintype.card V := by
  subst hP
  exact P.nechiporuk t Y hY H hH

/-- Nechiporuk's theorem in packaged form: there are numbers `h j`, one for each block, that
add up to at most the size of the program, such that block `j` has at most
`(h j + 2) ^ (2 * h j + 1)` subfunctions. -/
theorem exists_block_counts {J : Type} (t : Finset J) (Y : J → Finset ι)
    (hY : (t : Set J).PairwiseDisjoint Y) (P : BP ι V) :
    ∃ h : J → ℕ, (∀ j, (subfunctions P.eval (Y j)).card ≤ (h j + 2) ^ (2 * h j + 1)) ∧
      ∑ j ∈ t, h j ≤ Fintype.card V :=
  ⟨fun j => P.nodesIn (Y j), fun j => P.card_subfunctions_le (Y j), P.sum_nodesIn_le t Y hY⟩

end Counting

section Universality

variable {V₀ V₁ : Type}

/-- A position of the left program, seen in the combined program `ite`. -/
def liftL : V₀ ⊕ Bool → Option (V₀ ⊕ V₁) ⊕ Bool
  | .inl v => .inl (some (.inl v))
  | .inr c => .inr c

/-- A position of the right program, seen in the combined program `ite`. -/
def liftR : V₁ ⊕ Bool → Option (V₀ ⊕ V₁) ⊕ Bool
  | .inl v => .inl (some (.inr v))
  | .inr c => .inr c

lemma liftL_eq_inl {p : V₀ ⊕ Bool} {w : Option (V₀ ⊕ V₁)} (h : liftL p = .inl w) :
    ∃ u, p = .inl u ∧ w = some (.inl u) := by
  cases p with
  | inl u => exact ⟨u, rfl, (Sum.inl.inj h).symm⟩
  | inr c => simp [liftL] at h

lemma liftR_eq_inl {p : V₁ ⊕ Bool} {w : Option (V₀ ⊕ V₁)} (h : liftR p = .inl w) :
    ∃ u, p = .inl u ∧ w = some (.inr u) := by
  cases p with
  | inl u => exact ⟨u, rfl, (Sum.inl.inj h).symm⟩
  | inr c => simp [liftR] at h

/-- `ite i P₀ P₁` queries the variable `i` at a new root and continues with `P₁` if the
answer is `true` and with `P₀` otherwise. -/
def ite (i : ι) (P₀ : BP ι V₀) (P₁ : BP ι V₁) : BP ι (Option (V₀ ⊕ V₁)) where
  var v :=
    match v with
    | none => i
    | some (.inl v) => P₀.var v
    | some (.inr v) => P₁.var v
  succ v b :=
    match v with
    | none => cond b (liftR P₁.start) (liftL P₀.start)
    | some (.inl v) => liftL (P₀.succ v b)
    | some (.inr v) => liftR (P₁.succ v b)
  start := .inl none
  rank v :=
    match v with
    | none => P₀.prank P₀.start + P₁.prank P₁.start
    | some (.inl v) => P₀.rank v
    | some (.inr v) => P₁.rank v
  rank_succ := by
    rintro (_ | v | v) b w h
    · cases b
      · change liftL P₀.start = Sum.inl w at h
        obtain ⟨u, hu, rfl⟩ := liftL_eq_inl h
        show P₀.rank u < P₀.prank P₀.start + P₁.prank P₁.start
        rw [hu]
        simp only [prank]
        omega
      · change liftR P₁.start = Sum.inl w at h
        obtain ⟨u, hu, rfl⟩ := liftR_eq_inl h
        show P₁.rank u < P₀.prank P₀.start + P₁.prank P₁.start
        rw [hu]
        simp only [prank]
        omega
    · change liftL (P₀.succ v b) = Sum.inl w at h
      obtain ⟨u, hu, rfl⟩ := liftL_eq_inl h
      exact P₀.rank_succ v b u hu
    · change liftR (P₁.succ v b) = Sum.inl w at h
      obtain ⟨u, hu, rfl⟩ := liftR_eq_inl h
      exact P₁.rank_succ v b u hu

lemma evalFrom_ite_liftL (i : ι) (P₀ : BP ι V₀) (P₁ : BP ι V₁) (x : ι → Bool)
    (p : V₀ ⊕ Bool) : (ite i P₀ P₁).evalFrom x (liftL p) = P₀.evalFrom x p := by
  induction p using P₀.pos_induction with
  | sink c => simp [liftL]
  | node v ih =>
    show (ite i P₀ P₁).evalFrom x (.inl (some (.inl v))) = _
    rw [evalFrom_inl, evalFrom_inl]
    exact ih _

lemma evalFrom_ite_liftR (i : ι) (P₀ : BP ι V₀) (P₁ : BP ι V₁) (x : ι → Bool)
    (p : V₁ ⊕ Bool) : (ite i P₀ P₁).evalFrom x (liftR p) = P₁.evalFrom x p := by
  induction p using P₁.pos_induction with
  | sink c => simp [liftR]
  | node v ih =>
    show (ite i P₀ P₁).evalFrom x (.inl (some (.inr v))) = _
    rw [evalFrom_inl, evalFrom_inl]
    exact ih _

/-- The combined program computes "if `x i` then `P₁` else `P₀`". -/
lemma eval_ite (i : ι) (P₀ : BP ι V₀) (P₁ : BP ι V₁) (x : ι → Bool) :
    (ite i P₀ P₁).eval x = if x i then P₁.eval x else P₀.eval x := by
  show (ite i P₀ P₁).evalFrom x (.inl none) = _
  rw [evalFrom_inl]
  show (ite i P₀ P₁).evalFrom x ((ite i P₀ P₁).succ none (x i)) = _
  cases x i
  · exact evalFrom_ite_liftL i P₀ P₁ x P₀.start
  · exact evalFrom_ite_liftR i P₀ P₁ x P₁.start

/-- A function depending only on the variables in `T` is computed by a branching program
(a decision tree on the variables of `T`). -/
lemma exists_bp_of_dependsOn [DecidableEq ι] (T : Finset ι) :
    ∀ f : (ι → Bool) → Bool, (∀ x y, (∀ i ∈ T, x i = y i) → f x = f y) →
      ∃ (V : Type) (_ : Fintype V) (P : BP ι V), ∀ x, P.eval x = f x := by
  induction T using Finset.induction_on with
  | empty =>
    intro f hf
    refine ⟨Empty, inferInstance,
      ⟨Empty.elim, fun v => v.elim, .inr (f fun _ => false), Empty.elim, fun v => v.elim⟩,
      fun x => ?_⟩
    show BP.evalFrom _ x (.inr (f fun _ => false)) = f x
    rw [evalFrom_inr]
    exact hf _ _ (by simp)
  | insert i T hi ih =>
    intro f hf
    have hdep : ∀ c : Bool, ∀ x y : ι → Bool, (∀ j ∈ T, x j = y j) →
        f (Function.update x i c) = f (Function.update y i c) := by
      intro c x y hxy
      apply hf
      intro j _
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Function.update_of_ne hji, hxy j (by simp_all)]
    obtain ⟨V₀, _, P₀, h₀⟩ := ih (fun x => f (Function.update x i false)) (hdep false)
    obtain ⟨V₁, _, P₁, h₁⟩ := ih (fun x => f (Function.update x i true)) (hdep true)
    refine ⟨Option (V₀ ⊕ V₁), inferInstance, ite i P₀ P₁, fun x => ?_⟩
    rw [eval_ite, h₀, h₁]
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hx, Function.update_eq_self]
    · simp only [↓reduceIte]
      rw [← hx, Function.update_eq_self]

/-- **Every Boolean function on finitely many variables is computed by a branching program.**
So "`P` computes `f`" is always a satisfiable hypothesis. -/
theorem exists_bp [DecidableEq ι] [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ (V : Type) (_ : Fintype V) (P : BP ι V), P.eval = f := by
  obtain ⟨V, hV, P, hP⟩ := exists_bp_of_dependsOn Finset.univ f
    (fun x y h => congrArg f (funext fun i => h i (Finset.mem_univ i)))
  exact ⟨V, hV, P, funext hP⟩

/-- Rename the nodes of a program along a bijection. -/
def relabel {W : Type} (e : V ≃ W) (P : BP ι V) : BP ι W where
  var w := P.var (e.symm w)
  succ w b := Sum.map e id (P.succ (e.symm w) b)
  start := Sum.map e id P.start
  rank w := P.rank (e.symm w)
  rank_succ := by
    intro w b w' h
    cases hs : P.succ (e.symm w) b with
    | inl u =>
      rw [hs] at h
      simp only [Sum.map_inl, Sum.inl.injEq] at h
      subst h
      simpa using P.rank_succ _ _ _ hs
    | inr c =>
      rw [hs] at h
      simp at h

lemma evalFrom_relabel {W : Type} (e : V ≃ W) (P : BP ι V) (x : ι → Bool) (p : V ⊕ Bool) :
    (P.relabel e).evalFrom x (Sum.map e id p) = P.evalFrom x p := by
  induction p using P.pos_induction with
  | sink c => simp
  | node v ih =>
    show (P.relabel e).evalFrom x (.inl (e v)) = _
    rw [evalFrom_inl, evalFrom_inl]
    simpa [relabel] using ih (x (P.var v))

/-- Renaming the nodes does not change the computed function. -/
lemma eval_relabel {W : Type} (e : V ≃ W) (P : BP ι V) : (P.relabel e).eval = P.eval :=
  funext fun x => evalFrom_relabel e P x P.start

/-- A program whose nodes are `0, …, s - 1` listed in topological order: every edge goes to a
node with a larger index, or to a sink. This is the usual concrete presentation; it is an
instance of `BP` with node type `Fin s`. -/
def ofTopological {s : ℕ} (var : Fin s → ι) (succ : Fin s → Bool → Fin s ⊕ Bool)
    (start : Fin s ⊕ Bool) (h : ∀ v b w, succ v b = Sum.inl w → v < w) : BP ι (Fin s) where
  var := var
  succ := succ
  start := start
  rank v := s - v
  rank_succ := by
    intro v b w hw
    have h1 : (v : ℕ) < w := h v b w hw
    have h2 := w.2
    omega

/-- Sanity check of the model: the one-node program that queries `i` computes `x i`. -/
example (i : ι) (x : ι → Bool) :
    (ofTopological (s := 1) (fun _ => i) (fun _ b => .inr b) (.inl 0) (by simp)).eval x =
      x i := by
  simp [eval, ofTopological, evalFrom_inl]

/-- Every Boolean function is computed by a branching program with nodes `Fin s` for some
`s`. -/
theorem exists_bp_fin [DecidableEq ι] [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ (s : ℕ) (P : BP ι (Fin s)), P.eval = f := by
  obtain ⟨V, _, P, hP⟩ := exists_bp f
  exact ⟨Fintype.card V, P.relabel (Fintype.equivFin V), by rw [eval_relabel, hP]⟩

end Universality

end BP

section ElementDistinctness

variable {m b : ℕ} {V : Type} [Fintype V]

/-- In a branching program computing element distinctness, the number `h` of nodes querying
any one block satisfies `(2 ^ b).choose (m - 1) ≤ (h + 2) ^ (2 * h + 1)`. -/
theorem ED_bp_block (P : BP (Fin m × Fin b) V) (hP : ∀ x, P.eval x = ED x) (j : Fin m) :
    (2 ^ b).choose (m - 1) ≤
      (P.nodesIn (block j) + 2) ^ (2 * P.nodesIn (block j) + 1) := by
  have hPe : P.eval = ED := funext hP
  have h := P.card_subfunctions_le (block j)
  rw [hPe] at h
  exact (choose_le_card_subfunctions_ED j).trans h

/-- **Nechiporuk's bound for element distinctness, raw form.** If
`(H + 2) ^ (2 * H + 1) < (2 ^ b).choose (m - 1)`, every branching program computing element
distinctness on `m` blocks of `b` bits has at least `m * (H + 1)` query nodes. -/
theorem ED_bp_size_of_lt_choose (P : BP (Fin m × Fin b) V) (hP : ∀ x, P.eval x = ED x)
    (H : ℕ) (hH : (H + 2) ^ (2 * H + 1) < (2 ^ b).choose (m - 1)) :
    m * (H + 1) ≤ Fintype.card V := by
  have h := P.nechiporuk_of_eval_eq Finset.univ block (block_pairwiseDisjoint _) ED
    (funext hP) (fun _ => H) (fun j _ => hH.trans_le (choose_le_card_subfunctions_ED j))
  simpa using h

/-- The same with `m ^ (m - 1)` in place of the binomial coefficient, when `m * m ≤ 2 ^ b`. -/
theorem ED_bp_size_of_lt (P : BP (Fin m × Fin b) V) (hP : ∀ x, P.eval x = ED x)
    (hmb : m * m ≤ 2 ^ b) (H : ℕ) (hH : (H + 2) ^ (2 * H + 1) < m ^ (m - 1)) :
    m * (H + 1) ≤ Fintype.card V :=
  ED_bp_size_of_lt_choose P hP H (hH.trans_le (pow_le_choose_of_sq_le hmb))

/-- **Element distinctness needs large branching programs.** If the strings are long enough
that `m * m ≤ 2 ^ b`, every branching program computing element distinctness on `m` blocks
of `b` bits has at least `m * (m / 2 - 1)` query nodes. -/
theorem ED_bp_size_ge (P : BP (Fin m × Fin b) V) (hP : ∀ x, P.eval x = ED x)
    (hmb : m * m ≤ 2 ^ b) : m * (m / 2 - 1) ≤ Fintype.card V := by
  rcases Nat.lt_or_ge m 4 with hm | hm
  · have h0 : m / 2 - 1 = 0 := by omega
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  · have hH : (m / 2 - 2 + 2) ^ (2 * (m / 2 - 2) + 1) < m ^ (m - 1) := by
      have e : m / 2 - 2 + 2 = m / 2 := by omega
      rw [e]
      calc (m / 2) ^ (2 * (m / 2 - 2) + 1) ≤ m ^ (2 * (m / 2 - 2) + 1) :=
            Nat.pow_le_pow_left (Nat.div_le_self m 2) _
        _ < m ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h := ED_bp_size_of_lt P hP hmb (m / 2 - 2) hH
    have e : m / 2 - 2 + 1 = m / 2 - 1 := by omega
    rwa [e] at h

/-- The same for programs presented with nodes `Fin s`: the number of nodes is `s`. -/
theorem ED_bp_size_ge_fin {s : ℕ} (P : BP (Fin m × Fin b) (Fin s))
    (hP : ∀ x, P.eval x = ED x) (hmb : m * m ≤ 2 ^ b) : m * (m / 2 - 1) ≤ s := by
  simpa using ED_bp_size_ge P hP hmb

/-- Element distinctness on `m = 2 ^ a` strings of `b = 2 * a` bits: every branching program
computing it has at least `2 ^ a * (2 ^ a / 2 - 1)` query nodes. -/
theorem ED_bp_size_ge_pow_two (a : ℕ) (P : BP (Fin (2 ^ a) × Fin (2 * a)) V)
    (hP : ∀ x, P.eval x = ED x) : 2 ^ a * (2 ^ a / 2 - 1) ≤ Fintype.card V :=
  ED_bp_size_ge P hP (by rw [← pow_add, two_mul])

/-- **The `n ^ 2 / log² n` bound.** In terms of the number of input bits `n = 2 * a * 2 ^ a`:
every branching program computing element distinctness has
`n * (n - 4 * a) ≤ 8 * a ^ 2 * size`, that is, at least `n * (n - 4 * a) / (8 * a ^ 2)` query
nodes, where `a ≤ log₂ n`. -/
theorem ED_bp_size_ge_sq (a : ℕ) (P : BP (Fin (2 ^ a) × Fin (2 * a)) V)
    (hP : ∀ x, P.eval x = ED x) :
    2 * a * 2 ^ a * (2 * a * 2 ^ a - 4 * a) ≤ 8 * a ^ 2 * Fintype.card V := by
  have h := ED_bp_size_ge_pow_two a P hP
  rcases Nat.eq_zero_or_pos a with ha | ha
  · simp [ha]
  obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have e1 : 2 ^ a / 2 = 2 ^ k := by
    rw [hk, pow_succ]
    simp
  have e2 : 2 * a * 2 ^ a - 4 * a = 4 * a * (2 ^ k - 1) := by
    rw [Nat.mul_sub_one, hk, pow_succ]
    congr 1
    ring
  have e3 : 2 ^ a = 2 * 2 ^ k := by rw [hk, pow_succ, mul_comm]
  rw [e1] at h
  rw [e2]
  calc 2 * a * 2 ^ a * (4 * a * (2 ^ k - 1))
      = 8 * a ^ 2 * (2 ^ a * (2 ^ k - 1)) := by ring
    _ ≤ 8 * a ^ 2 * Fintype.card V := Nat.mul_le_mul_left _ h

/-- A concrete instance: element distinctness on `256` strings of `16` bits (`4096` input
bits) needs more than `32000` query nodes. -/
example (P : BP (Fin 256 × Fin 16) V) (hP : ∀ x, P.eval x = ED x) :
    32512 ≤ Fintype.card V := by
  have h := ED_bp_size_ge_pow_two 8 P hP
  norm_num at h
  exact h

/-- The hypothesis "`P` computes element distinctness" is satisfiable. -/
theorem exists_bp_ED (m b : ℕ) :
    ∃ (s : ℕ) (P : BP (Fin m × Fin b) (Fin s)), ∀ x, P.eval x = ED x := by
  obtain ⟨s, P, hP⟩ := BP.exists_bp_fin (ED : (Fin m × Fin b → Bool) → Bool)
  exact ⟨s, P, fun x => congrFun hP x⟩

end ElementDistinctness

end PvsNP.Nechiporuk
