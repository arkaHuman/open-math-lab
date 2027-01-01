import Mathlib
import PvsNP.Query
import PvsNP.Sensitivity

/-!
# Evasive Boolean functions

A Boolean function of `n` variables is *evasive* if every deterministic decision tree computing
it has depth `n`: some input forces the tree to read every variable. Everything in this file
is about the decision tree (query) model; it says nothing about Turing machines, running time,
or P versus NP.

## Setting

Graph properties have edges as variables, so the file works over an arbitrary finite index
type `ι`: `Tree ι` is a decision tree with queries in `ι`, and `IsEvasive f` says that every
`t : Tree ι` with `t.eval = f` has `Fintype.card ι ≤ t.depth`. For `ι = Fin n` this is
`Sens.D f = n` with the `D` of `PvsNP.Sensitivity` (`evasive_iff_D`). Every function has a
tree of depth at most `card ι` (`exists_tree_depth_le_card`), so for an evasive function the
optimal depth is exactly `card ι` (`IsEvasive.exists_depth_eq`).

## Main results

Part 1, parity-weight criterion:
* `evasive_of_signedCount_ne_zero`, `D_eq_of_signedCount_ne_zero`: if the numbers of true
  inputs of even and of odd weight differ (`signedCount f ≠ 0`), then `f` is evasive. This is
  the full-degree criterion of `PvsNP.Sensitivity`, transported to any finite index type.

Part 2, Rivest–Vuillemin (1976):
* `rivest_vuillemin`: if `card ι = p ^ k` with `p` prime, `f` is `TransInvariant` (any
  variable can be moved to any other by a permutation of the variables preserving `f`) and
  `f` differs on the all-`false` and the all-`true` input, then `f` is evasive.
  `rivest_vuillemin_action` is the same for a group acting transitively on `ι`, and
  `rivest_vuillemin_D` is the `Fin n` form `Sens.D f = n`.
  Proof (`not_dvd_signedCount`): by transitivity the number of true inputs of weight `w` with
  a `true` at coordinate `i` does not depend on `i`, so double counting gives
  `w * slice f w = p ^ k * (that number)` (`mul_slice`); hence `p ∣ slice f w` for
  `0 < w < p ^ k` (`dvd_slice`), and modulo `p` the signed count is `±1`.
* `rivest_vuillemin_symmetric`, `rivest_vuillemin_cyclic`: the cases of symmetric functions
  and of functions on `Fin n` invariant under the rotation `finRotate n`.
* `adjOnes_D`: "two cyclically adjacent ones" on a cycle of prime power length is evasive;
  it is rotation invariant but not symmetric.

Part 3, adversary arguments, for every number of variables:
* `Adversary`, `Adversary.isEvasive`: the adversary lemma. A property of partial assignments
  that holds initially, can be maintained by some answer to every query, and leaves `f`
  undetermined while a variable is unset, forces depth `card ι`.
* `isEvasive_of_wt`, `SymmetricFn.isEvasive`, `SymmetricFn.D_eq`: every non-constant symmetric
  function is evasive. `threshold_isEvasive`, `threshold_D`, `majority_D`, `orFn_D`,
  `andFn_D`: thresholds (`1 ≤ t ≤ n`), majority, OR and AND.
* `connFn_isEvasive`, `connFn_depth`: graph connectivity on `v` vertices, as a function of
  the `v.choose 2` edge variables `Edge v`, is evasive. The adversary answers "no" unless
  that would disconnect the graph of edges still possible (`ConnInv.step`).

Part 4, a non-evasive function:
* `mux_not_isEvasive`: the addressing function with `k ≥ 1` address bits and `2 ^ k` data
  bits has a tree of depth `k + 1 < k + 2 ^ k`.
* `mux_one_not_transInvariant`: with `k = 1` it has `3` variables and differs on the two
  constant inputs, so by `rivest_vuillemin` it is not transitive-invariant: the transitivity
  hypothesis cannot be dropped.

## What is not proved

* The Aanderaa–Karp–Rosenberg (evasiveness) conjecture, that every non-trivial monotone graph
  property is evasive, is open and is not claimed here. Only connectivity is treated. Neither
  the Rivest–Vuillemin quadratic lower bound for monotone graph properties nor the
  Kahn–Saks–Sturtevant theorem (prime power number of vertices) is proved.
* Nothing is proved about transitive-invariant functions when the number of variables is not
  a prime power; the statement of `rivest_vuillemin` is known to fail there in general
  (Illies, 12 variables), and that counterexample is not formalized.
* These are statements about decision trees only and have no consequence for P versus NP.
-/

namespace PvsNP.Evasive

open Finset

/-! ## Decision trees over an arbitrary index type -/

/-- A deterministic decision tree whose queries are elements of the index type `ι`. -/
inductive Tree (ι : Type*)
  /-- answer without further queries -/
  | leaf : Bool → Tree ι
  /-- query variable `i`; continue with the first subtree on `false`, the second on `true` -/
  | query : ι → Tree ι → Tree ι → Tree ι

namespace Tree

variable {ι κ : Type*}

/-- The answer of the tree on input `x`. -/
def eval : Tree ι → (ι → Bool) → Bool
  | leaf b, _ => b
  | query i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- Worst-case number of queries. -/
def depth : Tree ι → ℕ
  | leaf _ => 0
  | query _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Rename the variables of a tree along `e`. -/
def map (e : ι → κ) : Tree ι → Tree κ
  | leaf b => leaf b
  | query i t₀ t₁ => query (e i) (t₀.map e) (t₁.map e)

theorem eval_map (e : ι → κ) (t : Tree ι) (y : κ → Bool) : (t.map e).eval y = t.eval (y ∘ e) := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [map, eval, ih₀, ih₁, Function.comp_apply]

theorem depth_map (e : ι → κ) (t : Tree ι) : (t.map e).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [map, depth, ih₀, ih₁]

/-- A tree over `Fin n` as a `DTree n`. -/
def toDTree {n : ℕ} : Tree (Fin n) → DTree n
  | leaf b => .leaf b
  | query i t₀ t₁ => .query i t₀.toDTree t₁.toDTree

/-- A `DTree n` as a tree over `Fin n`. -/
def ofDTree {n : ℕ} : DTree n → Tree (Fin n)
  | .leaf b => leaf b
  | .query i t₀ t₁ => query i (ofDTree t₀) (ofDTree t₁)

theorem eval_toDTree {n : ℕ} (t : Tree (Fin n)) : t.toDTree.eval = t.eval := by
  funext x
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [toDTree, DTree.eval, eval, ih₀, ih₁]

theorem depth_toDTree {n : ℕ} (t : Tree (Fin n)) : t.toDTree.depth = t.depth := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [toDTree, DTree.depth, depth, ih₀, ih₁]

theorem eval_ofDTree {n : ℕ} (t : DTree n) : (ofDTree t).eval = t.eval := by
  funext x
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [ofDTree, DTree.eval, eval, ih₀, ih₁]

theorem depth_ofDTree {n : ℕ} (t : DTree n) : (ofDTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [ofDTree, DTree.depth, depth, ih₀, ih₁]

end Tree

/-- A Boolean function on `ι`-indexed inputs is evasive if every decision tree computing it has
depth at least the number of variables: some input forces all variables to be queried. -/
def IsEvasive {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∀ t : Tree ι, t.eval = f → Fintype.card ι ≤ t.depth

/-- For inputs indexed by `Fin n`, evasive means that the deterministic query complexity `D`
of `PvsNP.Sensitivity` equals `n`. -/
theorem evasive_iff_D {n : ℕ} (f : (Fin n → Bool) → Bool) : IsEvasive f ↔ Sens.D f = n := by
  constructor
  · intro h
    refine le_antisymm (Sens.D_le_n f) ?_
    obtain ⟨t, hd, ht⟩ := Sens.exists_dtree_depth_le_D f
    have h' := h (Tree.ofDTree t) (by rw [Tree.eval_ofDTree, ht])
    rw [Tree.depth_ofDTree, Fintype.card_fin] at h'
    exact h'.trans hd
  · intro h t ht
    rw [Fintype.card_fin]
    have hD : Sens.D f ≤ t.depth :=
      Sens.D_le_iff.mpr ⟨t.toDTree, by rw [Tree.depth_toDTree], by rw [Tree.eval_toDTree, ht]⟩
    exact h.symm.le.trans hD

/-- Evasiveness does not depend on how the variables are named. -/
theorem IsEvasive.of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {f : (ι → Bool) → Bool} (h : IsEvasive fun y : κ → Bool => f (y ∘ e)) : IsEvasive f := by
  intro t ht
  have h' := h (t.map e) (by funext y; rw [Tree.eval_map, ht])
  rwa [Tree.depth_map, ← Fintype.card_congr e] at h'

/-- Every function is computed by a tree of depth at most the number of variables. -/
theorem exists_tree_depth_le_card {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ t : Tree ι, t.depth ≤ Fintype.card ι ∧ t.eval = f := by
  obtain ⟨t, hd, ht⟩ := Sens.exists_dtree_depth_le_n
    fun y : Fin (Fintype.card ι) → Bool => f (y ∘ Fintype.equivFin ι)
  refine ⟨(Tree.ofDTree t).map (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rw [Tree.depth_map, Tree.depth_ofDTree]
    exact hd
  · funext x
    rw [Tree.eval_map, Tree.eval_ofDTree, ht]
    have hx : (x ∘ ⇑(Fintype.equivFin ι).symm) ∘ ⇑(Fintype.equivFin ι) = x := by
      funext i
      simp
    show f ((x ∘ ⇑(Fintype.equivFin ι).symm) ∘ ⇑(Fintype.equivFin ι)) = f x
    rw [hx]

/-- For an evasive function the optimal depth is exactly the number of variables. -/
theorem IsEvasive.exists_depth_eq {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    (h : IsEvasive f) : ∃ t : Tree ι, t.depth = Fintype.card ι ∧ t.eval = f := by
  obtain ⟨t, hd, ht⟩ := exists_tree_depth_le_card f
  exact ⟨t, le_antisymm hd (h t ht), ht⟩

/-! ## Part 1: the parity-weight criterion -/

section Criterion

variable {ι : Type*} [Fintype ι]

/-- The weight of an input: its number of `true` coordinates. -/
def wt (x : ι → Bool) : ℕ := #{i | x i = true}

theorem wt_le (x : ι → Bool) : wt x ≤ Fintype.card ι :=
  card_le_univ _

/-- Renaming the coordinates does not change the weight. -/
theorem wt_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x : ι → Bool) :
    wt (x ∘ e) = wt x :=
  card_equiv e fun i => by simp

theorem wt_eq_zero_iff (x : ι → Bool) : wt x = 0 ↔ x = fun _ => false := by
  rw [wt, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    simpa using h (mem_univ i)
  · rintro rfl i _
    simp

theorem wt_eq_card_iff (x : ι → Bool) : wt x = Fintype.card ι ↔ x = fun _ => true := by
  rw [wt, card_eq_iff_eq_univ, filter_eq_self]
  constructor
  · intro h
    funext i
    exact h i (mem_univ i)
  · rintro rfl i _
    rfl

variable [DecidableEq ι]

/-- The signed count of `f`: the number of true inputs of even weight minus the number of
true inputs of odd weight. -/
def signedCount (f : (ι → Bool) → Bool) : ℤ := ∑ x, if f x then (-1) ^ wt x else 0

/-- The signed count does not depend on how the variables are named. -/
theorem signedCount_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (f : (ι → Bool) → Bool) : signedCount (fun y : κ → Bool => f (y ∘ e)) = signedCount f := by
  unfold signedCount
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun y => ?_
  have hy : (e.symm.arrowCongr (Equiv.refl Bool)) y = y ∘ e := rfl
  rw [hy, wt_comp_equiv]

end Criterion

/-- On `Fin n`, `(-1) ^ wt x` is the sign of `PvsNP.Sensitivity` up to the factor `(-1) ^ n`. -/
theorem neg_one_pow_wt {n : ℕ} (x : Fin n → Bool) :
    (-1 : ℚ) ^ wt x = (-1) ^ n * Sens.sign x := by
  have h : ∀ i, (if x i then (-1 : ℚ) else 1) = -1 * (if x i then 1 else -1) := by
    intro i
    cases x i <;> simp
  calc (-1 : ℚ) ^ wt x = ∏ i, (if x i then (-1 : ℚ) else 1) := by
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        rfl
    _ = ∏ i, (-1 * (if x i then (1 : ℚ) else -1)) := prod_congr rfl fun i _ => h i
    _ = (-1) ^ n * Sens.sign x := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        rfl

/-- The signed count is, up to sign, the signed sum of `PvsNP.Sensitivity`. -/
theorem signedCount_eq_sum_sign {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ((signedCount f : ℤ) : ℚ) =
      (-1) ^ n * ∑ x : Fin n → Bool, Sens.sign x * (if f x then (1 : ℚ) else 0) := by
  unfold signedCount
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [mul_one, ← neg_one_pow_wt]
    push_cast
    rfl
  · simp

/-- **Parity-weight criterion, in terms of `D`.** If the true inputs of even weight and those
of odd weight are not equally many, then `D f = n`. -/
theorem D_eq_of_signedCount_ne_zero {n : ℕ} (f : (Fin n → Bool) → Bool)
    (h : signedCount f ≠ 0) : Sens.D f = n := by
  have hsum : ∑ x : Fin n → Bool, Sens.sign x * (if f x then (1 : ℚ) else 0) ≠ 0 := by
    intro h0
    have h1 := signedCount_eq_sum_sign f
    rw [h0, mul_zero] at h1
    exact h (by exact_mod_cast h1)
  refine le_antisymm (Sens.D_le_n f) ?_
  obtain ⟨t, hd, ht⟩ := Sens.exists_dtree_depth_le_D f
  obtain ⟨P, hP, hrep⟩ := Sens.exists_represents_of_dtree t ht
  exact ((Sens.le_totalDegree_of_sum_sign_ne_zero hrep hsum).trans hP).trans hd

/-- **Parity-weight criterion.** If the true inputs of even weight and those of odd weight
are not equally many, then `f` is evasive. -/
theorem evasive_of_signedCount_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (h : signedCount f ≠ 0) : IsEvasive f := by
  refine IsEvasive.of_equiv (Fintype.equivFin ι) ((evasive_iff_D _).mpr ?_)
  refine D_eq_of_signedCount_ne_zero _ ?_
  rwa [signedCount_comp_equiv]

/-! ## Part 2: the Rivest–Vuillemin theorem -/

section RivestVuillemin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f` is invariant under a transitive family of permutations of the variables: any variable
can be moved to any other by a permutation of the variables that does not change `f`. -/
def TransInvariant (f : (ι → Bool) → Bool) : Prop :=
  ∀ i j : ι, ∃ σ : Equiv.Perm ι, σ i = j ∧ ∀ x, f (x ∘ σ) = f x

/-- The true inputs of `f` of weight `w`. -/
def sliceSet (f : (ι → Bool) → Bool) (w : ℕ) : Finset (ι → Bool) := {x | wt x = w ∧ f x = true}

/-- The number of true inputs of `f` of weight `w`. -/
def slice (f : (ι → Bool) → Bool) (w : ℕ) : ℕ := #(sliceSet f w)

theorem mem_sliceSet {f : (ι → Bool) → Bool} {w : ℕ} {x : ι → Bool} :
    x ∈ sliceSet f w ↔ wt x = w ∧ f x = true := by
  simp [sliceSet]

/-- The signed count, grouped by weight. -/
theorem signedCount_eq_sum_slice (f : (ι → Bool) → Bool) :
    signedCount f = ∑ w ∈ range (Fintype.card ι + 1), (-1) ^ w * (slice f w : ℤ) := by
  unfold signedCount
  rw [← sum_fiberwise_of_maps_to (g := wt) (t := range (Fintype.card ι + 1))
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (wt_le x))]
  refine sum_congr rfl fun w _ => ?_
  have hslice : (slice f w : ℤ) = ∑ x with wt x = w, if f x then (1 : ℤ) else 0 := by
    rw [slice, sliceSet, ← filter_filter, card_filter]
    push_cast
    rfl
  rw [hslice, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]
  split_ifs <;> simp

/-- By transitivity, the number of true inputs of weight `w` with a `true` at coordinate `i`
does not depend on `i`. -/
theorem card_sliceSet_filter_eq {f : (ι → Bool) → Bool} (hf : TransInvariant f) (w : ℕ)
    (i j : ι) : #{x ∈ sliceSet f w | x i = true} = #{x ∈ sliceSet f w | x j = true} := by
  obtain ⟨σ, hσ, hinv⟩ := hf i j
  symm
  refine card_bij (fun x _ => x ∘ σ) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    obtain ⟨hw, hfx⟩ := mem_sliceSet.mp hx1
    refine mem_filter.mpr ⟨mem_sliceSet.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [wt_comp_equiv, hw]
    · rw [hinv, hfx]
    · rw [Function.comp_apply, hσ, hx2]
  · intro x _ y _ h
    exact σ.surjective.injective_comp_right h
  · intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    obtain ⟨hw, hfy⟩ := mem_sliceSet.mp hy1
    have hyσ : (y ∘ σ.symm) ∘ σ = y := by
      funext a
      simp
    refine ⟨y ∘ σ.symm, mem_filter.mpr ⟨mem_sliceSet.mpr ⟨?_, ?_⟩, ?_⟩, hyσ⟩
    · rw [wt_comp_equiv, hw]
    · rw [← hinv, hyσ, hfy]
    · rw [Function.comp_apply, ← hσ, Equiv.symm_apply_apply, hy2]

/-- Double counting the pairs (true input `x` of weight `w`, coordinate `i` with `x i = true`):
`w` times the number of such inputs is the number of variables times the number of such inputs
with a `true` at a fixed coordinate. -/
theorem mul_slice {f : (ι → Bool) → Bool} (hf : TransInvariant f) (w : ℕ) (i₀ : ι) :
    w * slice f w = Fintype.card ι * #{x ∈ sliceSet f w | x i₀ = true} := by
  have h1 : ∑ x ∈ sliceSet f w, wt x = w * slice f w := by
    rw [sum_congr rfl fun x hx => (mem_sliceSet.mp hx).1, sum_const, smul_eq_mul, mul_comm]
    rfl
  have h2 : ∑ x ∈ sliceSet f w, wt x = ∑ i : ι, #{x ∈ sliceSet f w | x i = true} := by
    simp only [wt, card_filter]
    exact sum_comm
  rw [← h1, h2, sum_congr rfl fun i _ => card_sliceSet_filter_eq hf w i i₀, sum_const,
    card_univ, smul_eq_mul]

/-- For a transitive-invariant function on `p ^ k` variables, the number of true inputs of
each weight strictly between `0` and `p ^ k` is divisible by `p`. -/
theorem dvd_slice {p k : ℕ} (hp : p.Prime) (hcard : Fintype.card ι = p ^ k)
    {f : (ι → Bool) → Bool} (hf : TransInvariant f) {w : ℕ} (hw0 : 0 < w) (hw : w < p ^ k) :
    p ∣ slice f w := by
  by_contra hnd
  have hpos : 0 < Fintype.card ι := by
    rw [hcard]
    exact pow_pos hp.pos k
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
  have h := mul_slice hf w i₀
  rw [hcard] at h
  have hdvd : p ^ k ∣ w * slice f w := ⟨_, h⟩
  have hcop : Nat.Coprime (p ^ k) (slice f w) :=
    Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hnd)
  have hle := Nat.le_of_dvd hw0 (hcop.dvd_of_dvd_mul_right hdvd)
  omega

theorem slice_zero (f : (ι → Bool) → Bool) :
    slice f 0 = if f (fun _ => false) then 1 else 0 := by
  unfold slice
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨fun _ => false, ?_⟩
    ext x
    rw [mem_sliceSet, mem_singleton, wt_eq_zero_iff]
    constructor
    · exact fun hx => hx.1
    · rintro rfl
      exact ⟨rfl, h⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sliceSet.mp hx
    rw [wt_eq_zero_iff] at hx1
    subst hx1
    exact h hx2

theorem slice_card (f : (ι → Bool) → Bool) :
    slice f (Fintype.card ι) = if f (fun _ => true) then 1 else 0 := by
  unfold slice
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨fun _ => true, ?_⟩
    ext x
    rw [mem_sliceSet, mem_singleton, wt_eq_card_iff]
    constructor
    · exact fun hx => hx.1
    · rintro rfl
      exact ⟨rfl, h⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sliceSet.mp hx
    rw [wt_eq_card_iff] at hx1
    subst hx1
    exact h hx2

/-- **Rivest–Vuillemin, counting form.** For a transitive-invariant function on `p ^ k`
variables whose values on the all-`false` and the all-`true` input differ, the signed count is
not divisible by `p`: modulo `p` only those two inputs contribute. -/
theorem not_dvd_signedCount {p k : ℕ} (hp : p.Prime) (hcard : Fintype.card ι = p ^ k)
    {f : (ι → Bool) → Bool} (hf : TransInvariant f)
    (h01 : f (fun _ => false) ≠ f (fun _ => true)) : ¬ (p : ℤ) ∣ signedCount f := by
  have hpos : Fintype.card ι ≠ 0 := by
    rw [hcard]
    exact pow_ne_zero k hp.ne_zero
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hmid : (p : ℤ) ∣ ∑ w ∈ range m, (-1) ^ (w + 1) * (slice f (w + 1) : ℤ) := by
    refine dvd_sum fun w hw => Dvd.dvd.mul_left ?_ _
    have hlt : w + 1 < p ^ k := by
      have := mem_range.mp hw
      omega
    exact Int.natCast_dvd_natCast.mpr (dvd_slice hp hcard hf (Nat.succ_pos w) hlt)
  have hsplit : signedCount f =
      ∑ w ∈ range m, (-1) ^ (w + 1) * (slice f (w + 1) : ℤ) +
        ((slice f 0 : ℤ) + (-1) ^ (m + 1) * (slice f (m + 1) : ℤ)) := by
    rw [signedCount_eq_sum_slice, hm, sum_range_succ, sum_range_succ']
    ring
  have hc := slice_card f
  rw [hm] at hc
  rw [hsplit, dvd_add_right hmid, slice_zero, hc]
  have hunit : ∀ u : ℤ, u = 1 ∨ u = -1 → ¬ (p : ℤ) ∣ u := by
    rintro u (rfl | rfl) hdvd
    · have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hdvd
      have hp1 := hp.one_lt
      omega
    · have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) ((dvd_neg).mp hdvd)
      have hp1 := hp.one_lt
      omega
  cases h0 : f (fun _ => false) <;> cases h1 : f (fun _ => true)
  · exact absurd (h0.trans h1.symm) h01
  · refine hunit _ ?_
    simpa using neg_one_pow_eq_or ℤ (m + 1)
  · refine hunit _ ?_
    simp
  · exact absurd (h0.trans h1.symm) h01

/-- **Rivest–Vuillemin theorem.** A Boolean function on `p ^ k` variables (`p` prime) that is
invariant under a transitive family of permutations of the variables, and takes different
values on the all-`false` and the all-`true` input, is evasive. -/
theorem rivest_vuillemin {p k : ℕ} (hp : p.Prime) (hcard : Fintype.card ι = p ^ k)
    {f : (ι → Bool) → Bool} (hf : TransInvariant f)
    (h01 : f (fun _ => false) ≠ f (fun _ => true)) : IsEvasive f :=
  evasive_of_signedCount_ne_zero f fun h0 =>
    not_dvd_signedCount hp hcard hf h01 (h0 ▸ dvd_zero _)

/-- **Rivest–Vuillemin theorem, group action form.** Let a group `G` act transitively on the
`p ^ k` variables and let `f` be invariant under the induced action on inputs. If `f` takes
different values on the all-`false` and the all-`true` input, then `f` is evasive. -/
theorem rivest_vuillemin_action {G : Type*} [Group G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] {p k : ℕ} (hp : p.Prime) (hcard : Fintype.card ι = p ^ k)
    {f : (ι → Bool) → Bool} (hinv : ∀ (g : G) (x : ι → Bool), f (fun i => x (g • i)) = f x)
    (h01 : f (fun _ => false) ≠ f (fun _ => true)) : IsEvasive f :=
  rivest_vuillemin hp hcard (fun i j => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G i j
    exact ⟨MulAction.toPerm g, hg, fun x => hinv g x⟩) h01

end RivestVuillemin

/-- **Rivest–Vuillemin theorem, in terms of `D`.** A transitive-invariant function on
`n = p ^ k` variables with different values on the all-`false` and the all-`true` input has
deterministic query complexity `n`. -/
theorem rivest_vuillemin_D {n p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    {f : (Fin n → Bool) → Bool} (hf : TransInvariant f)
    (h01 : f (fun _ => false) ≠ f (fun _ => true)) : Sens.D f = n :=
  (evasive_iff_D f).mp (rivest_vuillemin hp (by rw [Fintype.card_fin, hn]) hf h01)

/-! ### Corollaries: symmetric and cyclically invariant functions -/

section Corollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f` is symmetric: invariant under every permutation of the variables. -/
def SymmetricFn (f : (ι → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → Bool), f (x ∘ σ) = f x

omit [Fintype ι] in
theorem SymmetricFn.transInvariant {f : (ι → Bool) → Bool} (hf : SymmetricFn f) :
    TransInvariant f :=
  fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j, hf _⟩

/-- Rivest–Vuillemin for symmetric functions on `p ^ k` variables. (`SymmetricFn.isEvasive`
below removes the prime power hypothesis by an adversary argument.) -/
theorem rivest_vuillemin_symmetric {p k : ℕ} (hp : p.Prime) (hcard : Fintype.card ι = p ^ k)
    {f : (ι → Bool) → Bool} (hf : SymmetricFn f)
    (h01 : f (fun _ => false) ≠ f (fun _ => true)) : IsEvasive f :=
  rivest_vuillemin hp hcard hf.transInvariant h01

omit [Fintype ι] [DecidableEq ι] in
/-- If `f` is invariant under a permutation `σ` whose powers move one variable to every other
variable, then `f` is transitive-invariant. -/
theorem transInvariant_of_cycle {f : (ι → Bool) → Bool} (σ : Equiv.Perm ι)
    (hσ : ∀ x, f (x ∘ σ) = f x) (i₀ : ι) (hcyc : ∀ j, ∃ m : ℕ, (σ ^ m) i₀ = j) :
    TransInvariant f := by
  have hpow : ∀ (m : ℕ) (x : ι → Bool), f (x ∘ ⇑(σ ^ m)) = f x := by
    intro m
    induction m with
    | zero =>
      intro x
      rfl
    | succ m ih =>
      intro x
      have h : x ∘ ⇑(σ ^ (m + 1)) = (x ∘ ⇑(σ ^ m)) ∘ σ := by
        rw [pow_succ]
        rfl
      rw [h, hσ, ih]
  have hinv : ∀ τ : Equiv.Perm ι, (∀ x, f (x ∘ τ) = f x) → ∀ x, f (x ∘ ⇑τ⁻¹) = f x := by
    intro τ h x
    rw [← h (x ∘ ⇑τ⁻¹)]
    congr 1
    funext a
    simp
  intro i j
  obtain ⟨a, ha⟩ := hcyc i
  obtain ⟨b, hb⟩ := hcyc j
  refine ⟨σ ^ b * (σ ^ a)⁻¹, ?_, fun x => ?_⟩
  · rw [Equiv.Perm.mul_apply, ← ha]
    simpa using hb
  · have h : x ∘ ⇑(σ ^ b * (σ ^ a)⁻¹) = (x ∘ ⇑(σ ^ b)) ∘ ⇑(σ ^ a)⁻¹ := rfl
    rw [h, hinv _ (hpow a), hpow b]

end Corollaries

/-- `f` is invariant under the cyclic shift `i ↦ i + 1 (mod n)` of its `n` variables. -/
def CyclicInvariant {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, f (x ∘ finRotate n) = f x

/-- The powers of the rotation move `0` to every position. -/
theorem finRotate_pow_zero {n : ℕ} (m : ℕ) (h : m < n + 1) :
    (finRotate (n + 1) ^ m) 0 = ⟨m, h⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    exact finRotate_of_lt (by omega)

theorem CyclicInvariant.transInvariant {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : CyclicInvariant f) : TransInvariant f := by
  rcases n with _ | n
  · intro i
    exact i.elim0
  · exact transInvariant_of_cycle (finRotate (n + 1)) hf 0 fun j =>
      ⟨j.val, finRotate_pow_zero j.val j.isLt⟩

/-- **Rivest–Vuillemin for cyclically invariant functions.** A function of `n = p ^ k` bits
that is invariant under cyclic shifts and takes different values on the all-`false` and the
all-`true` input has deterministic query complexity `n`. -/
theorem rivest_vuillemin_cyclic {n p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    {f : (Fin n → Bool) → Bool} (hf : CyclicInvariant f)
    (h01 : f (fun _ => false) ≠ f (fun _ => true)) : Sens.D f = n :=
  rivest_vuillemin_D hp hn hf.transInvariant h01

/-- "Some two cyclically adjacent positions are both `true`", on a cycle of length `n`. -/
def adjOnes (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i, x i = true ∧ x (finRotate n i) = true)

theorem adjOnes_cyclicInvariant (n : ℕ) : CyclicInvariant (adjOnes n) := by
  intro x
  unfold adjOnes
  rw [decide_eq_decide]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨finRotate n i, h1, h2⟩
  · rintro ⟨j, h1, h2⟩
    refine ⟨(finRotate n).symm j, ?_, ?_⟩
    · rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact h1
    · rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact h2

/-- On a cycle of prime power length, "two adjacent ones" is evasive. This function is
invariant under rotations but not symmetric. -/
theorem adjOnes_D {n p k : ℕ} (hp : p.Prime) (hn : n = p ^ k) : Sens.D (adjOnes n) = n := by
  refine rivest_vuillemin_cyclic hp hn (adjOnes_cyclicInvariant n) ?_
  have hpos : 0 < n := by
    rw [hn]
    exact pow_pos hp.pos k
  have h0 : adjOnes n (fun _ => false) = false := by simp [adjOnes]
  have h1 : adjOnes n (fun _ => true) = true := by
    simp only [adjOnes, and_self, exists_const_iff, and_true, decide_eq_true_eq]
    exact ⟨⟨0, hpos⟩⟩
  rw [h0, h1]
  exact Bool.false_ne_true

example : Sens.D (adjOnes 9) = 9 :=
  adjOnes_D (p := 3) (k := 2) (by norm_num) (by norm_num)

/-! ## Part 3: adversary arguments -/

section Adversary

variable {ι : Type*}

/-- The input `x` extends the partial assignment `ρ`. -/
def Extends (ρ : ι → Option Bool) (x : ι → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

variable [DecidableEq ι]

/-- An adversary strategy for `f`: a property `P` of partial assignments (the positions the
adversary is willing to be in) such that the empty assignment has `P`; whenever a variable is
queried and at least one other variable is still unset, some answer keeps `P`; and as long as
some variable is unset, a partial assignment with `P` does not determine `f`. -/
structure Adversary (f : (ι → Bool) → Bool) (P : (ι → Option Bool) → Prop) : Prop where
  /-- the empty assignment is allowed -/
  init : P fun _ => none
  /-- every query has an allowed answer, while another variable is still unset -/
  step : ∀ ρ i, P ρ → ρ i = none → (∃ j, j ≠ i ∧ ρ j = none) →
    ∃ b, P (Function.update ρ i (some b))
  /-- an allowed assignment with an unset variable does not determine `f` -/
  undetermined : ∀ ρ, P ρ → (∃ i, ρ i = none) →
    ∃ x y, Extends ρ x ∧ Extends ρ y ∧ f x ≠ f y

variable [Fintype ι]

/-- Against an adversary strategy, a tree that is correct on all inputs extending an allowed
partial assignment `ρ` has depth at least the number of variables unset in `ρ`. -/
theorem Adversary.card_unset_le_depth {f : (ι → Bool) → Bool} {P : (ι → Option Bool) → Prop}
    (hA : Adversary f P) (t : Tree ι) :
    ∀ ρ, P ρ → (∀ x, Extends ρ x → t.eval x = f x) → #{i | ρ i = none} ≤ t.depth := by
  induction t with
  | leaf b =>
    intro ρ hρ ht
    by_contra hpos
    have hne : ({i | ρ i = none} : Finset ι).Nonempty := by
      rw [← card_pos]
      exact Nat.pos_of_ne_zero fun h0 => hpos (by rw [h0]; exact Nat.zero_le _)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨x, y, hx, hy, hxy⟩ := hA.undetermined ρ hρ ⟨i, (mem_filter.mp hi).2⟩
    exact hxy ((ht x hx).symm.trans (ht y hy))
  | query i t₀ t₁ ih₀ ih₁ =>
    intro ρ hρ ht
    -- uniform access to the two subtrees
    have ih : ∀ b : Bool, ∀ ρ', P ρ' → (∀ x, Extends ρ' x → (cond b t₁ t₀).eval x = f x) →
        #{j | ρ' j = none} ≤ (cond b t₁ t₀).depth := by
      intro b
      cases b
      · exact ih₀
      · exact ih₁
    have hev : ∀ (b : Bool) (x : ι → Bool), x i = b →
        (Tree.query i t₀ t₁).eval x = (cond b t₁ t₀).eval x := by
      intro b x hx
      cases b <;> simp [Tree.eval, hx]
    have hdep : ∀ b : Bool, (cond b t₁ t₀).depth + 1 ≤ (Tree.query i t₀ t₁).depth := by
      intro b
      cases b <;> simp [Tree.depth]
    rcases hρi : ρ i with _ | b
    · by_cases hj : ∃ j, j ≠ i ∧ ρ j = none
      · obtain ⟨b, hb⟩ := hA.step ρ i hρ hρi hj
        have hsub := ih b _ hb fun x hx => by
          have hxi : x i = b := hx i b (Function.update_self ..)
          rw [← hev b x hxi]
          refine ht x fun j c hjc => ?_
          have hji : j ≠ i := by
            intro hji
            rw [hji, hρi] at hjc
            exact Option.some_ne_none c hjc.symm
          exact hx j c (by rw [Function.update_of_ne hji]; exact hjc)
        have hset : ({j | ρ j = none} : Finset ι) =
            insert i ({j | Function.update ρ i (some b) j = none} : Finset ι) := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [hρi]
          · simp [hji]
        have hnot : i ∉ ({j | Function.update ρ i (some b) j = none} : Finset ι) := by simp
        rw [hset, card_insert_of_notMem hnot]
        exact (Nat.succ_le_succ hsub).trans (hdep b)
      · have hsub : ({j | ρ j = none} : Finset ι) ⊆ {i} := by
          intro j hj'
          rw [mem_singleton]
          by_contra hji
          exact hj ⟨j, hji, (mem_filter.mp hj').2⟩
        refine (card_le_card hsub).trans ?_
        rw [card_singleton]
        exact (Nat.le_add_left 1 _).trans (hdep true)
    · have hsub := ih b ρ hρ fun x hx => by
        rw [← hev b x (hx i b hρi)]
        exact ht x hx
      exact hsub.trans ((Nat.le_succ _).trans (hdep b))

/-- **Adversary lemma.** A function with an adversary strategy is evasive. -/
theorem Adversary.isEvasive {f : (ι → Bool) → Bool} {P : (ι → Option Bool) → Prop}
    (hA : Adversary f P) : IsEvasive f := by
  intro t ht
  have h := hA.card_unset_le_depth t (fun _ => none) hA.init fun x _ => by rw [ht]
  simpa using h

end Adversary

/-! ### (a) Symmetric functions and thresholds, for every number of variables -/

section Symmetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Every variable is `true`, `false` or unset. -/
theorem card_true_add_card_false_add_card_none (ρ : ι → Option Bool) :
    #{i | ρ i = some true} + #{i | ρ i = some false} + #{i | ρ i = none} =
      Fintype.card ι := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun i _ => ?_
  rcases h : ρ i with _ | b
  · simp
  · cases b <;> simp

/-- Setting an unset variable to `b` adds one to the count of variables set to `b`. -/
theorem card_filter_update_eq_some {ρ : ι → Option Bool} {i : ι} (h : ρ i = none)
    (b c : Bool) : #{j | Function.update ρ i (some b) j = some c} =
      #{j | ρ j = some c} + if b = c then 1 else 0 := by
  by_cases hbc : b = c
  · subst hbc
    have hset : ({j | Function.update ρ i (some b) j = some b} : Finset ι) =
        insert i ({j | ρ j = some b} : Finset ι) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have hnot : i ∉ ({j | ρ j = some b} : Finset ι) := by simp [h]
    rw [hset, card_insert_of_notMem hnot]
    simp
  · have hset : ({j | Function.update ρ i (some b) j = some c} : Finset ι) =
        ({j | ρ j = some c} : Finset ι) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [h, hbc]
      · simp [hj]
    rw [hset]
    simp [hbc]

/-- A partial assignment with `a` variables set to `true` and `u` unset has an extension of
every weight between `a` and `a + u`. -/
theorem exists_extends_wt (ρ : ι → Option Bool) (m : ℕ) (h1 : #{i | ρ i = some true} ≤ m)
    (h2 : m ≤ #{i | ρ i = some true} + #{i | ρ i = none}) :
    ∃ x, Extends ρ x ∧ wt x = m := by
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (s := ({i | ρ i = none} : Finset ι))
    (n := m - #{i | ρ i = some true}) (by omega)
  refine ⟨fun i => (ρ i).getD (decide (i ∈ T)), fun i b hi => by simp [hi], ?_⟩
  have hset : ({i | (ρ i).getD (decide (i ∈ T)) = true} : Finset ι) =
      ({i | ρ i = some true} : Finset ι) ∪ T := by
    ext i
    rcases hρ : ρ i with _ | b
    · simp [hρ]
    · have hiT : i ∉ T := fun h => by
        have h' := (mem_filter.mp (hT h)).2
        rw [hρ] at h'
        exact Option.some_ne_none b h'
      simp [hρ, hiT]
  have hdisj : Disjoint ({i | ρ i = some true} : Finset ι) T := by
    rw [disjoint_left]
    intro i hi hiT
    have h3 := (mem_filter.mp hi).2
    have h4 := (mem_filter.mp (hT hiT)).2
    rw [h3] at h4
    exact Option.some_ne_none _ h4
  show #({i | (ρ i).getD (decide (i ∈ T)) = true} : Finset ι) = m
  rw [hset, card_union_of_disjoint hdisj, hcard]
  omega

/-- **Functions of the weight with a jump are evasive.** If `f x` depends only on the weight
of `x`, through `g`, and `g w ≠ g (w + 1)` for some `w` below the number of variables, then
`f` is evasive. The adversary answers `true` to the first `w` queries and `false` to the
following ones, except that it never commits the last variable. -/
theorem isEvasive_of_wt {f : (ι → Bool) → Bool} (g : ℕ → Bool) (hf : ∀ x, f x = g (wt x))
    {w : ℕ} (hw : w < Fintype.card ι) (hg : g w ≠ g (w + 1)) : IsEvasive f := by
  refine Adversary.isEvasive (P := fun ρ => #{i | ρ i = some true} ≤ w ∧
    #{i | ρ i = some false} + w + 1 ≤ Fintype.card ι) ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp
    · simp only [reduceCtorEq, filter_false, card_empty]
      omega
  · rintro ρ i ⟨hT, hF⟩ hi ⟨j, hji, hj⟩
    have hsum := card_true_add_card_false_add_card_none ρ
    have hU : 2 ≤ #{a | ρ a = none} := by
      have hsub : ({i, j} : Finset ι) ⊆ ({a | ρ a = none} : Finset ι) := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_filter.mpr ⟨mem_univ _, hi⟩
        · rw [mem_singleton.mp ha]
          exact mem_filter.mpr ⟨mem_univ _, hj⟩
      have h := card_le_card hsub
      rwa [card_pair hji.symm] at h
    by_cases hlt : #{a | ρ a = some true} < w
    · refine ⟨true, ?_, ?_⟩
      · rw [card_filter_update_eq_some hi]
        simp only [↓reduceIte]
        omega
      · rw [card_filter_update_eq_some hi]
        simp only [Bool.true_eq_false, ↓reduceIte]
        omega
    · refine ⟨false, ?_, ?_⟩
      · rw [card_filter_update_eq_some hi]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [card_filter_update_eq_some hi]
        simp only [↓reduceIte]
        omega
  · rintro ρ ⟨hT, hF⟩ -
    have hsum := card_true_add_card_false_add_card_none ρ
    obtain ⟨x, hx, hxw⟩ := exists_extends_wt ρ w hT (by omega)
    obtain ⟨y, hy, hyw⟩ := exists_extends_wt ρ (w + 1) (by omega) (by omega)
    exact ⟨x, y, hx, hy, by rw [hf, hf, hxw, hyw]; exact hg⟩

omit [DecidableEq ι] in
/-- Two inputs of the same weight differ by a permutation of the variables. -/
theorem exists_perm_of_wt_eq (x y : ι → Bool) (h : wt x = wt y) :
    ∃ σ : Equiv.Perm ι, y = x ∘ σ := by
  have h1 : Fintype.card {i // y i = true} = Fintype.card {i // x i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  have h2 : Fintype.card {i // ¬ y i = true} = Fintype.card {i // ¬ x i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), ?_⟩
  funext i
  by_cases hi : y i = true
  · have hσ : Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2) i =
        Fintype.equivOfCardEq h1 ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, hi]
    rw [Function.comp_apply, hσ, hi, (Fintype.equivOfCardEq h1 ⟨i, hi⟩).2]
  · have hσ : Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2) i =
        Fintype.equivOfCardEq h2 ⟨i, hi⟩ := by
      simp [Equiv.subtypeCongr, hi]
    have h3 := (Fintype.equivOfCardEq h2 ⟨i, hi⟩).2
    rw [Bool.not_eq_true] at hi h3
    rw [Function.comp_apply, hσ, hi, h3]

omit [DecidableEq ι] in
/-- A symmetric function takes the same value on inputs of the same weight. -/
theorem SymmetricFn.eq_of_wt_eq {f : (ι → Bool) → Bool} (hf : SymmetricFn f) {x y : ι → Bool}
    (h : wt x = wt y) : f x = f y := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_wt_eq x y h
  exact (hf σ x).symm

/-- A symmetric function is a function of the weight. -/
theorem SymmetricFn.exists_wt {f : (ι → Bool) → Bool} (hf : SymmetricFn f) :
    ∃ g : ℕ → Bool, ∀ x, f x = g (wt x) := by
  classical
  refine ⟨fun m => if h : ∃ x : ι → Bool, wt x = m then f h.choose else false, fun x => ?_⟩
  have h : ∃ y : ι → Bool, wt y = wt x := ⟨x, rfl⟩
  simp only [h, ↓reduceDIte]
  exact hf.eq_of_wt_eq h.choose_spec.symm

/-- **Every non-constant symmetric function is evasive**, on any number of variables. -/
theorem SymmetricFn.isEvasive {f : (ι → Bool) → Bool} (hf : SymmetricFn f)
    (hnc : ∃ x y, f x ≠ f y) : IsEvasive f := by
  obtain ⟨g, hg⟩ := hf.exists_wt
  obtain ⟨x, y, hxy⟩ := hnc
  have hjump : ∃ w, w < Fintype.card ι ∧ g w ≠ g (w + 1) := by
    by_contra hno
    have hno' : ∀ w, w < Fintype.card ι → g w = g (w + 1) := fun w hw => by
      by_contra hne
      exact hno ⟨w, hw, hne⟩
    have hconst : ∀ m, m ≤ Fintype.card ι → g m = g 0 := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro hm
        rw [← hno' m (by omega)]
        exact ih (by omega)
    exact hxy (by rw [hg, hg, hconst _ (wt_le x), hconst _ (wt_le y)])
  obtain ⟨w, hw, hgw⟩ := hjump
  exact isEvasive_of_wt g hg hw hgw

/-- The threshold function: at least `t` of the variables are `true`. -/
def threshold (t : ℕ) (x : ι → Bool) : Bool := decide (t ≤ wt x)

/-- **Every threshold function with `1 ≤ t ≤ n` is evasive.** -/
theorem threshold_isEvasive {t : ℕ} (h1 : 1 ≤ t) (hn : t ≤ Fintype.card ι) :
    IsEvasive (threshold (ι := ι) t) := by
  refine isEvasive_of_wt (fun m => decide (t ≤ m)) (fun _ => rfl) (w := t - 1) (by omega) ?_
  have e : t - 1 + 1 = t := by omega
  rw [e]
  simp only [ne_eq, decide_eq_decide, le_refl, iff_true]
  omega

end Symmetric

/-- Every non-constant symmetric function of `n` bits has `D = n`. -/
theorem SymmetricFn.D_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : SymmetricFn f)
    (hnc : ∃ x y, f x ≠ f y) : Sens.D f = n :=
  (evasive_iff_D f).mp (hf.isEvasive hnc)

/-- The threshold function "at least `t` ones" on `n` bits has `D = n`, for `1 ≤ t ≤ n`. -/
theorem threshold_D {n t : ℕ} (h1 : 1 ≤ t) (hn : t ≤ n) :
    Sens.D (threshold (ι := Fin n) t) = n :=
  (evasive_iff_D _).mp (threshold_isEvasive h1 (by rw [Fintype.card_fin]; exact hn))

/-- Majority: more than half of the `n` bits are `true`. -/
def majority (n : ℕ) : (Fin n → Bool) → Bool := threshold (n / 2 + 1)

/-- Majority on `n ≥ 1` bits has `D = n`. -/
theorem majority_D {n : ℕ} (hn : 0 < n) : Sens.D (majority n) = n :=
  threshold_D (Nat.succ_pos _) (by omega)

/-- OR is the threshold function with `t = 1`. -/
theorem orFn_eq_threshold (n : ℕ) : orFn n = threshold 1 := by
  funext x
  simp only [orFn, threshold, wt, one_le_card, filter_nonempty_iff, mem_univ, true_and]

/-- AND is the threshold function with `t = n`. -/
theorem andFn_eq_threshold (n : ℕ) : Sens.andFn n = threshold n := by
  funext x
  simp only [Sens.andFn, threshold, decide_eq_decide]
  constructor
  · intro h
    have hx : x = fun _ => true := funext h
    have hw := (wt_eq_card_iff x).mpr hx
    rw [Fintype.card_fin] at hw
    exact hw.ge
  · intro h
    have hw : wt x = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact le_antisymm ((wt_le x).trans (by rw [Fintype.card_fin])) h
    exact fun i => congrFun ((wt_eq_card_iff x).mp hw) i

/-- OR of `n` bits has `D = n`. -/
theorem orFn_D (n : ℕ) : Sens.D (orFn n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_zero.mp (Sens.D_le_n _)
  · rw [orFn_eq_threshold]
    exact threshold_D le_rfl hn

/-- AND of `n` bits has `D = n`. -/
theorem andFn_D (n : ℕ) : Sens.D (Sens.andFn n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_zero.mp (Sens.D_le_n _)
  · rw [andFn_eq_threshold]
    exact threshold_D hn le_rfl

/-! ### (b) Graph connectivity -/

section Connectivity

/-- Reachability transfers along a map of adjacency into reachability. -/
theorem reachable_of_forall_adj {V : Type*} {G H : SimpleGraph V}
    (h : ∀ a b, G.Adj a b → H.Reachable a b) {a b : V} (hab : G.Reachable a b) :
    H.Reachable a b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Reachability after adding the single edge `{c, d}` to `G`: a walk either avoids the new
edge or can be cut at its first use. -/
theorem reachable_add_edge {V : Type*} {G H : SimpleGraph V} {c d : V}
    (hH : ∀ a b, H.Adj a b → G.Adj a b ∨ s(a, b) = s(c, d)) {a b : V}
    (h : H.Reachable a b) :
    G.Reachable a b ∨ (G.Reachable a c ∧ G.Reachable d b) ∨
      (G.Reachable a d ∧ G.Reachable c b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u w b hadj _ ih =>
    rcases hH _ _ hadj with hG | hcd
    · have huw := hG.reachable
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (huw.trans h1)
      · exact Or.inr (Or.inl ⟨huw.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨huw.trans h1, h2⟩)
    · rcases Sym2.eq_iff.mp hcd with ⟨huc, hwd⟩ | ⟨hud, hwc⟩
      · rw [huc]
        rw [hwd] at ih
        rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rw [hud]
        rw [hwc] at ih
        rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)

/-- The edge slots of the complete graph on `Fin v`: unordered pairs of distinct vertices.
These are the variables of a graph property on `v` vertices. -/
abbrev Edge (v : ℕ) : Type := {e : Sym2 (Fin v) // ¬ e.IsDiag}

/-- There are `v.choose 2` edge slots. -/
theorem card_edge (v : ℕ) : Fintype.card (Edge v) = v.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

variable {v : ℕ}

/-- Every edge slot joins two vertices. -/
theorem Edge.exists_eq (e : Edge v) : ∃ a b, e.val = s(a, b) :=
  Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) e.val

/-- The graph on `Fin v` whose edges are the edge slots in `S`. -/
def graphOn (S : Set (Edge v)) : SimpleGraph (Fin v) :=
  SimpleGraph.fromEdgeSet (Subtype.val '' S)

theorem graphOn_adj {S : Set (Edge v)} {a b : Fin v} :
    (graphOn S).Adj a b ↔ ∃ e ∈ S, e.val = s(a, b) := by
  rw [graphOn, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, heq⟩, -⟩
    exact ⟨e, he, heq⟩
  · rintro ⟨e, he, heq⟩
    refine ⟨⟨e, he, heq⟩, fun hab => e.2 ?_⟩
    rw [heq, hab]
    exact Sym2.mk_isDiag_iff.mpr rfl

theorem graphOn_mono {S T : Set (Edge v)} (h : S ⊆ T) : graphOn S ≤ graphOn T := by
  intro a b hab
  obtain ⟨e, he, heq⟩ := graphOn_adj.mp hab
  exact graphOn_adj.mpr ⟨e, h he, heq⟩

open Classical in
/-- Connectivity as a function of the `v.choose 2` edge variables: the graph whose edges are
the slots set to `true` is connected (in Mathlib's sense, `SimpleGraph.Connected`). -/
noncomputable def connFn (v : ℕ) (x : Edge v → Bool) : Bool :=
  decide (graphOn {e | x e = true}).Connected

theorem connFn_eq_true_iff (x : Edge v → Bool) :
    connFn v x = true ↔ (graphOn {e | x e = true}).Connected := by
  simp [connFn]

/-- The graph of the edges answered "yes" so far. -/
def yesGraph (ρ : Edge v → Option Bool) : SimpleGraph (Fin v) := graphOn {e | ρ e = some true}

/-- The graph of the edges answered "yes" or not yet asked. -/
def maybeGraph (ρ : Edge v → Option Bool) : SimpleGraph (Fin v) :=
  graphOn {e | ρ e ≠ some false}

/-- The adversary's invariant for connectivity: the graph of possible edges is connected, and
the two ends of every edge not yet asked are not joined by "yes" edges. -/
def ConnInv (ρ : Edge v → Option Bool) : Prop :=
  (maybeGraph ρ).Connected ∧
    ∀ e a b, ρ e = none → e.val = s(a, b) → ¬ (yesGraph ρ).Reachable a b

/-- At the start all edges are possible and none is present. -/
theorem connInv_init (hv : 0 < v) : ConnInv (fun _ : Edge v => none) := by
  have : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  refine ⟨?_, ?_⟩
  · have htop : maybeGraph (fun _ : Edge v => none) = ⊤ := by
      ext a b
      rw [maybeGraph, graphOn_adj, SimpleGraph.top_adj]
      constructor
      · rintro ⟨e, -, heq⟩ hab
        refine e.2 ?_
        rw [heq, hab]
        exact Sym2.mk_isDiag_iff.mpr rfl
      · intro hab
        exact ⟨⟨s(a, b), fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩, by simp, rfl⟩
    rw [htop]
    exact SimpleGraph.connected_top
  · intro e a b _ heq hreach
    have hbot : yesGraph (fun _ : Edge v => none) = ⊥ := by
      ext a b
      rw [yesGraph, graphOn_adj]
      simp
    rw [hbot, SimpleGraph.reachable_bot] at hreach
    refine e.2 ?_
    rw [heq, hreach]
    exact Sym2.mk_isDiag_iff.mpr rfl

/-- The adversary's answer: "no" if the possible graph stays connected without the edge, and
"yes" otherwise. Either way the invariant is kept. -/
theorem ConnInv.step {ρ : Edge v → Option Bool} (hρ : ConnInv ρ) {e : Edge v}
    (he : ρ e = none) : ∃ b, ConnInv (Function.update ρ e (some b)) := by
  obtain ⟨c, d, hcd⟩ := e.exists_eq
  by_cases hbr : (graphOn {e' | ρ e' ≠ some false ∧ e' ≠ e}).Reachable c d
  · -- the edge is not needed: answer "no"
    refine ⟨false, ?_, ?_⟩
    · have hset : {e' | Function.update ρ e (some false) e' ≠ some false} =
          {e' | ρ e' ≠ some false ∧ e' ≠ e} := by
        ext e'
        by_cases h : e' = e
        · subst h
          simp
        · simp [h]
      rw [maybeGraph, hset]
      have := hρ.1.nonempty
      refine ⟨fun a b => reachable_of_forall_adj (fun a b hab => ?_) (hρ.1 a b)⟩
      obtain ⟨e', he', heq⟩ := graphOn_adj.mp hab
      by_cases h : e' = e
      · rw [h, hcd] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hbr
        · exact hbr.symm
      · have hmem : ρ e' ≠ some false ∧ e' ≠ e := ⟨he', h⟩
        exact (graphOn_adj.mpr ⟨e', hmem, heq⟩).reachable
    · intro e' a b he' heq
      have hne : e' ≠ e := by
        rintro rfl
        simp at he'
      rw [Function.update_of_ne hne] at he'
      have hset : {e'' | Function.update ρ e (some false) e'' = some true} =
          {e'' | ρ e'' = some true} := by
        ext e''
        by_cases h : e'' = e
        · subst h
          simp [he]
        · simp [Function.update_of_ne h]
      rw [yesGraph, hset]
      exact hρ.2 e' a b he' heq
  · -- the edge is a bridge of the possible graph: answer "yes"
    refine ⟨true, ?_, ?_⟩
    · have hset : {e' | Function.update ρ e (some true) e' ≠ some false} =
          {e' | ρ e' ≠ some false} := by
        ext e'
        by_cases h : e' = e
        · subst h
          simp [he]
        · simp [Function.update_of_ne h]
      rw [maybeGraph, hset]
      exact hρ.1
    · intro e' a b he' heq hreach
      have hne : e' ≠ e := by
        rintro rfl
        simp at he'
      rw [Function.update_of_ne hne] at he'
      have hYM : yesGraph ρ ≤ graphOn {e' | ρ e' ≠ some false ∧ e' ≠ e} :=
        graphOn_mono fun e'' h'' => by
          have h3 : ρ e'' = some true := h''
          show ρ e'' ≠ some false ∧ e'' ≠ e
          refine ⟨by simp [h3], ?_⟩
          rintro rfl
          rw [he] at h3
          exact Option.some_ne_none _ h3.symm
      have hadd : ∀ a b, (yesGraph (Function.update ρ e (some true))).Adj a b →
          (yesGraph ρ).Adj a b ∨ s(a, b) = s(c, d) := by
        intro a b hab
        obtain ⟨e'', he'', heq''⟩ := graphOn_adj.mp hab
        by_cases h : e'' = e
        · right
          rw [← heq'', h, hcd]
        · left
          have h3 : Function.update ρ e (some true) e'' = some true := he''
          rw [Function.update_of_ne h] at h3
          exact graphOn_adj.mpr ⟨e'', h3, heq''⟩
      have hmem : ρ e' ≠ some false ∧ e' ≠ e := ⟨by simp [he'], hne⟩
      have hab' : (graphOn {e' | ρ e' ≠ some false ∧ e' ≠ e}).Adj a b :=
        graphOn_adj.mpr ⟨e', hmem, heq⟩
      rcases reachable_add_edge hadd hreach with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hρ.2 e' a b he' heq h1
      · exact hbr (((h1.mono hYM).symm.trans hab'.reachable).trans (h2.mono hYM).symm)
      · exact hbr (((h1.mono hYM).symm.trans hab'.reachable).trans (h2.mono hYM).symm).symm

/-- While an edge is unasked, the invariant leaves connectivity undetermined: taking all
unasked edges gives a connected graph, taking none gives a disconnected one. -/
theorem ConnInv.undetermined {ρ : Edge v → Option Bool} (hρ : ConnInv ρ) {e : Edge v}
    (he : ρ e = none) : ∃ x y, Extends ρ x ∧ Extends ρ y ∧ connFn v x ≠ connFn v y := by
  refine ⟨fun e' => (ρ e').getD true, fun e' => (ρ e').getD false,
    fun e' b h => by simp [h], fun e' b h => by simp [h], ?_⟩
  have hx : connFn v (fun e' => (ρ e').getD true) = true := by
    rw [connFn_eq_true_iff]
    have hset : {e' | (ρ e').getD true = true} = {e' | ρ e' ≠ some false} := by
      ext e'
      rcases h : ρ e' with _ | b
      · simp [h]
      · cases b <;> simp [h]
    show (graphOn {e' | (ρ e').getD true = true}).Connected
    rw [hset]
    exact hρ.1
  have hy : connFn v (fun e' => (ρ e').getD false) = false := by
    rw [← Bool.not_eq_true, connFn_eq_true_iff]
    have hset : {e' | (ρ e').getD false = true} = {e' | ρ e' = some true} := by
      ext e'
      rcases h : ρ e' with _ | b
      · simp [h]
      · cases b <;> simp [h]
    show ¬ (graphOn {e' | (ρ e').getD false = true}).Connected
    rw [hset]
    intro hconn
    obtain ⟨a, b, hab⟩ := e.exists_eq
    exact hρ.2 e a b he hab (hconn a b)
  rw [hx, hy]
  exact Bool.false_ne_true.symm

/-- **Connectivity is evasive.** Every decision tree over the edge variables that decides
whether a graph on `v` vertices is connected has depth at least the number of edge slots. -/
theorem connFn_isEvasive (v : ℕ) : IsEvasive (connFn v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · intro t _
    rw [card_edge]
    exact Nat.zero_le _
  · exact Adversary.isEvasive (P := ConnInv)
      ⟨connInv_init hv, fun ρ e hρ he _ => hρ.step he, fun ρ hρ ⟨e, he⟩ => hρ.undetermined he⟩

/-- Deciding connectivity of a graph on `v` vertices needs all `v.choose 2` edge queries in
the worst case. -/
theorem connFn_depth (v : ℕ) (t : Tree (Edge v)) (ht : t.eval = connFn v) :
    v.choose 2 ≤ t.depth := by
  rw [← card_edge]
  exact connFn_isEvasive v t ht

/-- The optimal depth of a decision tree for connectivity on `v` vertices is exactly
`v.choose 2`: some tree of that depth computes it, and none is shallower (`connFn_depth`). -/
theorem exists_tree_connFn (v : ℕ) :
    ∃ t : Tree (Edge v), t.depth = v.choose 2 ∧ t.eval = connFn v := by
  obtain ⟨t, hd, ht⟩ := (connFn_isEvasive v).exists_depth_eq
  exact ⟨t, by rw [hd, card_edge], ht⟩

end Connectivity

/-! ## Part 4: a non-evasive function, for contrast -/

/-- The addressing (multiplexer) function with `k` address bits and `2 ^ k` data bits: the
value of the data bit selected by the address. The variables are `Sum.inl a` for the address
bits `a : Fin k` and `Sum.inr d` for the data bits, indexed by the addresses
`d : Fin k → Bool`. -/
def mux (k : ℕ) (x : Fin k ⊕ (Fin k → Bool) → Bool) : Bool :=
  x (Sum.inr fun a => x (Sum.inl a))

/-- The tree that reads the address bits `m - 1, …, 0` and then the data bit they select; the
address bits `≥ m` are taken from `a`. -/
def muxTree (k : ℕ) : (m : ℕ) → m ≤ k → (Fin k → Bool) → Tree (Fin k ⊕ (Fin k → Bool))
  | 0, _, a => .query (Sum.inr a) (.leaf false) (.leaf true)
  | m + 1, h, a => .query (Sum.inl ⟨m, h⟩)
      (muxTree k m (Nat.le_of_succ_le h) (Function.update a ⟨m, h⟩ false))
      (muxTree k m (Nat.le_of_succ_le h) (Function.update a ⟨m, h⟩ true))

theorem depth_muxTree (k m : ℕ) (h : m ≤ k) (a : Fin k → Bool) :
    (muxTree k m h a).depth = m + 1 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [muxTree, Tree.depth, ih, max_self]

theorem eval_muxTree (k m : ℕ) (h : m ≤ k) (a : Fin k → Bool)
    (x : Fin k ⊕ (Fin k → Bool) → Bool) :
    (muxTree k m h a).eval x =
      x (Sum.inr fun i => if i.val < m then x (Sum.inl i) else a i) := by
  induction m generalizing a with
  | zero =>
    have ha : (fun i : Fin k => if i.val < 0 then x (Sum.inl i) else a i) = a := by
      funext i
      simp
    rw [ha]
    simp only [muxTree, Tree.eval]
    cases x (Sum.inr a) <;> rfl
  | succ m ih =>
    have key : ∀ b : Bool, x (Sum.inl ⟨m, h⟩) = b →
        (fun i : Fin k => if i.val < m then x (Sum.inl i)
          else Function.update a ⟨m, h⟩ b i) =
        fun i : Fin k => if i.val < m + 1 then x (Sum.inl i) else a i := by
      intro b hb
      funext i
      by_cases h1 : i.val < m
      · have h2 : i.val < m + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
      · by_cases h2 : i = ⟨m, h⟩
        · subst h2
          simp [hb]
        · have h3 : ¬ i.val < m + 1 := fun h3 => h2 (Fin.ext (show i.val = m by omega))
          simp only [h1, h3, ↓reduceIte, Function.update_of_ne h2]
    simp only [muxTree, Tree.eval]
    cases hb : x (Sum.inl ⟨m, h⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, key false hb]
    · simp only [↓reduceIte, ih, key true hb]

/-- The addressing function is computed by a tree of depth `k + 1`. -/
theorem exists_tree_mux (k : ℕ) :
    ∃ t : Tree (Fin k ⊕ (Fin k → Bool)), t.depth = k + 1 ∧ t.eval = mux k := by
  refine ⟨muxTree k k le_rfl fun _ => false, depth_muxTree k k le_rfl _, ?_⟩
  funext x
  rw [eval_muxTree]
  simp only [Fin.is_lt, ↓reduceIte]
  rfl

/-- **The addressing function is not evasive** for `k ≥ 1`: it has `k + 2 ^ k` variables and
a decision tree of depth `k + 1`. -/
theorem mux_not_isEvasive {k : ℕ} (hk : 1 ≤ k) : ¬ IsEvasive (mux k) := by
  intro h
  obtain ⟨t, hd, ht⟩ := exists_tree_mux k
  have hle := h t ht
  rw [hd, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] at hle
  have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- **The transitivity hypothesis of Rivest–Vuillemin cannot be dropped.** The addressing
function with one address bit has `3 = 3 ^ 1` variables and different values on the
all-`false` and the all-`true` input, but is not evasive; so it is not transitive-invariant. -/
theorem mux_one_not_transInvariant : ¬ TransInvariant (mux 1) := by
  intro hf
  refine mux_not_isEvasive le_rfl (rivest_vuillemin (p := 3) (k := 1) (by norm_num) ?_ hf ?_)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num
  · simp [mux]

end PvsNP.Evasive
