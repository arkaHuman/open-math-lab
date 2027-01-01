import Mathlib

/-! # Depth reduction, matrix rigidity, and Valiant's theorem

This file formalizes the three ingredients of Valiant's 1977 argument ("Graph-theoretic
arguments in low-level complexity") relating the size of low-depth *linear* circuits to matrix
rigidity. Every statement in the file is proved in full.

## Part 1: depth reduction (Erdős–Graham–Szemerédi; Valiant)

A digraph is a finite edge set `E : Finset (V × V)`. A labelling `lab : V → ℕ` that strictly
increases along every edge and stays below `N` certifies that every path has at most `N`
vertices (`IsPath.length_le`); conversely such a labelling exists whenever all paths have at
most `N` vertices (`exists_lab_of_paths`).

* `depth_reduction_step`: if the labels are below `2 ^ k`, `k ≥ 1`, there are `D ⊆ E` with
  `k * #D ≤ #E` and a labelling below `2 ^ (k - 1)` that strictly increases along `E \ D`.
* `depth_reduction_iter`: `r ≤ k` rounds bring the bound down to `2 ^ (k - r)`, deleting a set
  `D` with `k * #D ≤ r * #E` (Valiant's lemma: at most `r * #E / k` edges).
  `depth_reduction_iter_sum` is the variant with the bound `#D ≤ ∑ i < r, #E / (k - i)`.
* `depth_reduction_step_paths`, `depth_reduction_iter_paths`: the same in path language.

Proof idea: for an edge `(u, v)` let `j` be the most significant bit in which `lab u` and
`lab v` differ (`SepAt`). This splits `E` into `k` disjoint classes. Delete the smallest class,
say the one of bit `j`, and delete bit `j` from every label (`delBit`); the labels of the
remaining edges still strictly increase (`delBit_lt_delBit`).

## Part 2: matrix rigidity

* `hdist A B` is the number of entries in which `A` and `B` differ. `RigidAt A r s` says that
  every matrix differing from `A` in fewer than `s` entries has rank greater than `r`, i.e.
  `R_A(r) ≥ s` for the rigidity function `rigidity` (`rigidAt_iff_le_rigidity`).
* `RigidAt.mono`, `rigidAt_one_iff`, `RigidAt.lt_rank`: basic facts.
* `exists_hdist_le_rank_le`, `RigidAt.le_mul`, `RigidAt.le_sq`, `rigidity_le`: the trivial
  upper bound `R_A(r) ≤ (n - r) ^ 2`. Proof: pick `r` independent columns, then `r` rows that
  span the rows of that column submatrix, and rewrite the other `(n - r) ^ 2` entries so that
  every row becomes a combination of the chosen rows.
* `card_not_rigidAt_le`, `exists_rigidAt_of_count`, `exists_rigidAt_square`: over a finite
  field with `q` elements a matrix that is not rigid is (rank `≤ r`) + (fewer than `s` nonzero
  entries); there are at most `q ^ (2 * n * r)` of the first kind (`card_rank_le`, by the
  factorization `exists_mul_of_rank_le`) and at most `∑ i < s, choose (n ^ 2) i * (q - 1) ^ i`
  of the second (`card_sparse_le`), so rigid matrices exist once this product is below
  `q ^ (n ^ 2)`; explicitly when `n ^ 2 ≤ q ^ t` and `2 * n * r + (t + 1) * s ≤ n ^ 2`.

## Part 3: Valiant's theorem for linear circuits

A `LinCircuit K ι V` has gates `V`, a finite set of weighted wires and input gates reading the
variables `x j`, `j : ι`; a gate computes its input variable (if any) plus the weighted sum of
the gates wired into it. Its size is the number of wires. `IsEval` is the system of gate
equations, `Computes` says which matrix appears at the output gates. A layered circuit has
exactly one evaluation (`isEval_eval`, `IsEval.unique`).

* `IsEval.sub_mem_span`, `Computes.exists_add_of_remove`: deleting a set `D` of wires changes
  the computed matrix by a matrix of rank at most `#D`.
* `Computes.exists_input_of_ne_zero`, `IsEval.card_support_le`: a row of the computed matrix
  is supported on the inputs that reach the output; with fan-in `≤ f` and layer `l` that is at
  most `f ^ l` inputs.
* `valiant_decomposition` (and `_wires`, `_paths`): a circuit with `m` wires, fan-in `≤ f` and
  layers below `2 ^ k` computing `A` gives, for each `r ≤ k`, a decomposition `A = B + A'` with
  `k * rank B ≤ r * m` and at most `f ^ (2 ^ (k - r) - 1)` nonzero entries in each row of `A'`.
* `valiant_rigidity_bound` (and `_paths`): hence if `A` is `RigidAt ρ` with threshold
  `(number of rows) * f ^ (2 ^ (k - r) - 1) + 1`, every such circuit has more than
  `k * ρ / r` wires, precisely `k * ρ < r * m`. (Taking `2 ^ k ≈ log n` and a constant `r`
  gives the familiar corollary: rigidity `n ^ (1 + δ)` for rank `ε n` rules out linear circuits
  of size `O(n)` and depth `O(log n)`. Only the finite inequality is stated in Lean.)
* `direct_computes` and the final `example`: every matrix is computed by some linear circuit,
  and the hypotheses of `valiant_rigidity_bound` can hold together.

## What is NOT proved

* Explicit rigid matrices with the parameters Valiant's theorem needs are NOT known; finding
  them has been an open problem since 1977. Nothing in this file constructs one. The existence
  results of Part 2 are counting arguments over finite fields and give no explicit matrix.
  So this file yields no superlinear lower bound for any explicit matrix.
* The asymptotic form of Valiant's theorem (size `O(n)`, depth `O(log n)`) is not stated as a
  Lean theorem; `valiant_rigidity_bound` is the finite inequality behind it.
* The results are about linear circuits (and digraphs and matrices) only. They say nothing
  about P versus NP.
-/

namespace PvsNP.Rigidity

open Finset Module

/-! ## Part 1: depth reduction for layered directed acyclic graphs -/

/-- Delete bit `j` from the binary expansion of `a`. -/
def delBit (j a : ℕ) : ℕ := a / 2 ^ (j + 1) * 2 ^ j + a % 2 ^ j

/-- Bit `j` is the most significant bit in which `a` and `b` differ: the bits above position
`j` agree (equal quotients by `2 ^ (j + 1)`), the bits from position `j` upwards do not. -/
def SepAt (j a b : ℕ) : Prop := a / 2 ^ (j + 1) = b / 2 ^ (j + 1) ∧ a / 2 ^ j ≠ b / 2 ^ j

instance (j a b : ℕ) : Decidable (SepAt j a b) := by unfold SepAt; infer_instance

/-- Deleting a bit below position `k` from a number below `2 ^ k` gives a number below
`2 ^ (k - 1)`. -/
theorem delBit_lt {j k a : ℕ} (hj : j < k) (ha : a < 2 ^ k) : delBit j a < 2 ^ (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
  have h1 : a / 2 ^ (j + 1) < 2 ^ d := by
    apply Nat.div_lt_of_lt_mul
    rwa [← pow_add]
  have h2 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have h3 : 2 ^ (j + 1 + d - 1) = 2 ^ d * 2 ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [h3, delBit]
  calc a / 2 ^ (j + 1) * 2 ^ j + a % 2 ^ j < a / 2 ^ (j + 1) * 2 ^ j + 2 ^ j := by omega
    _ = (a / 2 ^ (j + 1) + 1) * 2 ^ j := by ring
    _ ≤ 2 ^ d * 2 ^ j := Nat.mul_le_mul_right _ h1

/-- Deleting bit `j` keeps `a < b` unless bit `j` is the most significant bit in which `a` and
`b` differ. -/
theorem delBit_lt_delBit {j a b : ℕ} (hab : a < b) (h : ¬ SepAt j a b) :
    delBit j a < delBit j b := by
  have hP : 0 < 2 ^ j := by positivity
  have h2 : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hle : a / 2 ^ (j + 1) ≤ b / 2 ^ (j + 1) := Nat.div_le_div_right hab.le
  have hma : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ hP
  unfold delBit
  rcases hle.lt_or_eq with hlt | heq
  · calc a / 2 ^ (j + 1) * 2 ^ j + a % 2 ^ j < a / 2 ^ (j + 1) * 2 ^ j + 2 ^ j := by omega
      _ = (a / 2 ^ (j + 1) + 1) * 2 ^ j := by ring
      _ ≤ b / 2 ^ (j + 1) * 2 ^ j := Nat.mul_le_mul_right _ hlt
      _ ≤ b / 2 ^ (j + 1) * 2 ^ j + b % 2 ^ j := Nat.le_add_right _ _
  · have heq' : a / 2 ^ j = b / 2 ^ j := by
      by_contra hne
      exact h ⟨heq, hne⟩
    have ha := Nat.div_add_mod a (2 ^ j)
    have hb := Nat.div_add_mod b (2 ^ j)
    rw [heq'] at ha
    rw [heq]
    omega

/-- The most significant differing bit is unique. -/
theorem SepAt.unique {i j a b : ℕ} (hi : SepAt i a b) (hj : SepAt j a b) : i = j := by
  have key : ∀ {i j : ℕ}, SepAt i a b → SepAt j a b → ¬ i < j := by
    intro i j hi hj hij
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    apply hj.2
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hi.1]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h (key hi hj)
  · exact h
  · exact absurd h (key hj hi)

/-- Two distinct numbers below `2 ^ k` have a most significant differing bit below `k`. -/
theorem exists_sepAt {k a b : ℕ} (hab : a < b) (hb : b < 2 ^ k) : ∃ j < k, SepAt j a b := by
  classical
  have hk : 1 ≤ k := by
    rcases k with _ | k
    · simp at hb; omega
    · omega
  have hex : ∃ j, a / 2 ^ (j + 1) = b / 2 ^ (j + 1) := by
    refine ⟨k - 1, ?_⟩
    have hk' : k - 1 + 1 = k := by omega
    rw [hk', Nat.div_eq_of_lt (hab.trans hb), Nat.div_eq_of_lt hb]
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have : Nat.find hex ≤ k - 1 := Nat.find_min' hex (by
      have hk' : k - 1 + 1 = k := by omega
      rw [hk', Nat.div_eq_of_lt (hab.trans hb), Nat.div_eq_of_lt hb])
    omega
  · rcases hfind : Nat.find hex with _ | j
    · simpa using hab.ne
    · exact Nat.find_min hex (by omega : j < Nat.find hex)

section DepthReduction

variable {V : Type*} [DecidableEq V]

/-- **Depth reduction, one step** (Erdős–Graham–Szemerédi, Valiant). Let `E` be the edge set
of a digraph with a labelling `lab` that strictly increases along every edge and takes values
below `2 ^ k`, `k ≥ 1`. Then one can delete a set `D` of at most `#E / k` edges so that the
rest has a labelling with values below `2 ^ (k - 1)` that strictly increases along edges. -/
theorem depth_reduction_step (E : Finset (V × V)) (lab : V → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hE : ∀ e ∈ E, lab e.1 < lab e.2) (hlab : ∀ v, lab v < 2 ^ k) :
    ∃ D ⊆ E, ∃ lab' : V → ℕ, k * #D ≤ #E ∧ (∀ v, lab' v < 2 ^ (k - 1)) ∧
      ∀ e ∈ E \ D, lab' e.1 < lab' e.2 := by
  classical
  let cls : ℕ → Finset (V × V) := fun j => E.filter (fun e => SepAt j (lab e.1) (lab e.2))
  have hdisj : (↑(range k) : Set ℕ).PairwiseDisjoint cls := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hi hj
    exact hij ((mem_filter.1 hi).2.unique (mem_filter.1 hj).2)
  have hsum : ∑ j ∈ range k, #(cls j) ≤ #E := by
    rw [← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.2 fun j _ => filter_subset _ _)
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range k) (fun j => #(cls j))
    ⟨0, mem_range.2 (by omega)⟩
  refine ⟨cls j, filter_subset _ _, fun v => delBit j (lab v), ?_, ?_, ?_⟩
  · calc k * #(cls j) = ∑ _i ∈ range k, #(cls j) := by simp
      _ ≤ ∑ i ∈ range k, #(cls i) := sum_le_sum fun i hi => hmin i hi
      _ ≤ #E := hsum
  · intro v
    exact delBit_lt (mem_range.1 hj) (hlab v)
  · intro e he
    rw [mem_sdiff, mem_filter] at he
    exact delBit_lt_delBit (hE e he.1) (fun h => he.2 ⟨he.1, h⟩)

/-- **Depth reduction, iterated** (sum form). Applying the step `r ≤ k` times brings the label
bound from `2 ^ k` down to `2 ^ (k - r)`; step `i` deletes at most `#E / (k - i)` edges. -/
theorem depth_reduction_iter_sum (E : Finset (V × V)) (lab : V → ℕ) {k : ℕ}
    (hE : ∀ e ∈ E, lab e.1 < lab e.2) (hlab : ∀ v, lab v < 2 ^ k) (r : ℕ) (hr : r ≤ k) :
    ∃ D ⊆ E, ∃ lab' : V → ℕ, #D ≤ ∑ i ∈ range r, #E / (k - i) ∧
      (∀ v, lab' v < 2 ^ (k - r)) ∧ ∀ e ∈ E \ D, lab' e.1 < lab' e.2 := by
  induction r with
  | zero => exact ⟨∅, empty_subset _, lab, by simp, by simpa using hlab, by simpa using hE⟩
  | succ r ih =>
    obtain ⟨D, hDE, lab', hD, hlab', hinc⟩ := ih (by omega)
    obtain ⟨D', hD'E, lab'', hD', hlab'', hinc'⟩ :=
      depth_reduction_step (E \ D) lab' (k := k - r) (by omega) hinc hlab'
    refine ⟨D ∪ D', union_subset hDE (hD'E.trans sdiff_subset), lab'', ?_, ?_, ?_⟩
    · rw [sum_range_succ]
      have h1 : #D' ≤ #E / (k - r) := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        exact hD'.trans (card_le_card sdiff_subset)
      exact (card_union_le _ _).trans (Nat.add_le_add hD h1)
    · intro v
      have : k - (r + 1) = k - r - 1 := by omega
      rw [this]
      exact hlab'' v
    · intro e he
      apply hinc'
      simp only [mem_sdiff, mem_union, not_or] at he ⊢
      exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩

/-- **Depth reduction, iterated** (Valiant's lemma). For `r ≤ k`, one can delete a set `D` of
at most `r * #E / k` edges so that the label bound drops from `2 ^ k` to `2 ^ (k - r)`. -/
theorem depth_reduction_iter (E : Finset (V × V)) (lab : V → ℕ) {k : ℕ}
    (hE : ∀ e ∈ E, lab e.1 < lab e.2) (hlab : ∀ v, lab v < 2 ^ k) (r : ℕ) (hr : r ≤ k) :
    ∃ D ⊆ E, ∃ lab' : V → ℕ, k * #D ≤ r * #E ∧
      (∀ v, lab' v < 2 ^ (k - r)) ∧ ∀ e ∈ E \ D, lab' e.1 < lab' e.2 := by
  induction r with
  | zero => exact ⟨∅, empty_subset _, lab, by simp, by simpa using hlab, by simpa using hE⟩
  | succ r ih =>
    obtain ⟨D, hDE, lab', hD, hlab', hinc⟩ := ih (by omega)
    obtain ⟨D', hD'E, lab'', hD', hlab'', hinc'⟩ :=
      depth_reduction_step (E \ D) lab' (k := k - r) (by omega) hinc hlab'
    refine ⟨D ∪ D', union_subset hDE (hD'E.trans sdiff_subset), lab'', ?_, ?_, ?_⟩
    · obtain ⟨d, rfl⟩ : ∃ d, k = r + d + 1 := ⟨k - (r + 1), by omega⟩
      have hd : r + d + 1 - r = d + 1 := by omega
      rw [hd] at hD'
      have hcard : #(E \ D) + #D = #E := card_sdiff_add_card_eq_card hDE
      have hA : (r + d + 1) * ((d + 1) * #D' + #D) ≤ (r + d + 1) * #E :=
        Nat.mul_le_mul_left _ (by rw [← hcard]; exact Nat.add_le_add_right hD' _)
      have hB : d * ((r + d + 1) * #D) ≤ d * (r * #E) := Nat.mul_le_mul_left _ hD
      have hkey : (d + 1) * ((r + d + 1) * (#D + #D')) ≤ (d + 1) * ((r + 1) * #E) := by
        calc (d + 1) * ((r + d + 1) * (#D + #D'))
            = d * ((r + d + 1) * #D) + (r + d + 1) * ((d + 1) * #D' + #D) := by ring
          _ ≤ d * (r * #E) + (r + d + 1) * #E := Nat.add_le_add hB hA
          _ = (d + 1) * ((r + 1) * #E) := by ring
      exact (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
        (Nat.le_of_mul_le_mul_left hkey (by omega))
    · intro v
      have : k - (r + 1) = k - r - 1 := by omega
      rw [this]
      exact hlab'' v
    · intro e he
      apply hinc'
      simp only [mem_sdiff, mem_union, not_or] at he ⊢
      exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩

end DepthReduction

section Paths

variable {V : Type*}

/-- A path in the digraph with edge set `F`: a list of vertices whose consecutive pairs are
edges of `F`. -/
def IsPath (F : Finset (V × V)) (p : List V) : Prop := p.IsChain (fun u v => (u, v) ∈ F)

/-- If a labelling with values below `N` strictly increases along the edges of `F`, then every
path in `F` has at most `N` vertices. -/
theorem IsPath.length_le {F : Finset (V × V)} {p : List V} (hp : IsPath F p) {lab : V → ℕ}
    {N : ℕ} (hF : ∀ e ∈ F, lab e.1 < lab e.2) (hlab : ∀ v, lab v < N) : p.length ≤ N := by
  have h1 : (p.map lab).IsChain (· < ·) :=
    List.isChain_map_of_isChain lab (fun a b hab => hF (a, b) hab) hp
  have h2 : (p.map lab).Pairwise (· < ·) := List.isChain_iff_pairwise.1 h1
  have h3 : (p.map lab).Nodup := h2.imp (fun h => h.ne)
  have h4 : (p.map lab).toFinset ⊆ range N := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact mem_range.2 (hlab v)
  have h5 := card_le_card h4
  rw [List.toFinset_card_of_nodup h3] at h5
  simpa using h5

/-- Conversely, if every path has at most `N` vertices, then "number of vertices on a longest
path ending at `v`, minus one" is a labelling with values below `N` that strictly increases
along every edge. -/
theorem exists_lab_of_paths (E : Finset (V × V)) (N : ℕ)
    (hN : ∀ p, IsPath E p → p.length ≤ N) :
    ∃ lab : V → ℕ, (∀ e ∈ E, lab e.1 < lab e.2) ∧ ∀ v, lab v < N := by
  classical
  let S : V → Set ℕ := fun v =>
    {n | ∃ p, IsPath E p ∧ p.getLast? = some v ∧ p.length = n + 1}
  have hne : ∀ v, (S v).Nonempty := fun v => ⟨0, [v], List.isChain_singleton v, rfl, rfl⟩
  have hbdd : ∀ v, BddAbove (S v) := fun v => ⟨N, by
    rintro n ⟨p, hp, -, hl⟩
    have := hN p hp
    omega⟩
  have hmem : ∀ v, sSup (S v) ∈ S v := fun v => Nat.sSup_mem (hne v) (hbdd v)
  refine ⟨fun v => sSup (S v), ?_, ?_⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨p, hp, hlast, hlen⟩ := hmem u
    have hmem' : sSup (S u) + 1 ∈ S v := by
      refine ⟨p ++ [v], ?_, by simp, by simp [hlen]⟩
      refine List.isChain_append.2 ⟨hp, List.isChain_singleton v, ?_⟩
      intro x hx y hy
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx; subst hy
      exact he
    exact Nat.lt_of_succ_le (le_csSup (hbdd v) hmem')
  · intro v
    obtain ⟨p, hp, -, hlen⟩ := hmem v
    have := hN p hp
    show sSup (S v) < N
    omega

variable [DecidableEq V]

/-- **Depth reduction in path language, one step.** If every path of `E` has at most `2 ^ k`
vertices (`k ≥ 1`), then deleting some `D ⊆ E` with `k * #D ≤ #E` leaves a digraph in which
every path has at most `2 ^ (k - 1)` vertices. -/
theorem depth_reduction_step_paths (E : Finset (V × V)) {k : ℕ} (hk : 1 ≤ k)
    (hE : ∀ p, IsPath E p → p.length ≤ 2 ^ k) :
    ∃ D ⊆ E, k * #D ≤ #E ∧ ∀ p, IsPath (E \ D) p → p.length ≤ 2 ^ (k - 1) := by
  obtain ⟨lab, hinc, hlab⟩ := exists_lab_of_paths E (2 ^ k) hE
  obtain ⟨D, hDE, lab', hD, hlab', hinc'⟩ := depth_reduction_step E lab hk hinc hlab
  exact ⟨D, hDE, hD, fun p hp => hp.length_le hinc' hlab'⟩

/-- **Depth reduction in path language, iterated.** If every path of `E` has at most `2 ^ k`
vertices and `r ≤ k`, then deleting some `D ⊆ E` with `k * #D ≤ r * #E` leaves a digraph in
which every path has at most `2 ^ (k - r)` vertices. -/
theorem depth_reduction_iter_paths (E : Finset (V × V)) {k : ℕ}
    (hE : ∀ p, IsPath E p → p.length ≤ 2 ^ k) (r : ℕ) (hr : r ≤ k) :
    ∃ D ⊆ E, k * #D ≤ r * #E ∧ ∀ p, IsPath (E \ D) p → p.length ≤ 2 ^ (k - r) := by
  obtain ⟨lab, hinc, hlab⟩ := exists_lab_of_paths E (2 ^ k) hE
  obtain ⟨D, hDE, lab', hD, hlab', hinc'⟩ := depth_reduction_iter E lab hinc hlab r hr
  exact ⟨D, hDE, hD, fun p hp => hp.length_le hinc' hlab'⟩

end Paths

/-! ## Part 2: matrix rigidity -/

/-- The number of `m × n` matrices with entries in a finite type with `q` elements is
`q ^ (m * n)`. -/
theorem card_matrix' {α m n : Type*} [Fintype α] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : Fintype.card (Matrix m n α) =
    Fintype.card α ^ (Fintype.card m * Fintype.card n) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
  simp [Nat.card_eq_fintype_card, mul_comm]

section RankLemmas

variable {K : Type*} [Field K]

/-- If every row of `B` lies in the span of the vectors `f e`, `e ∈ D`, then `rank B ≤ #D`. -/
theorem rank_le_card_of_rows_mem_span {m n ι' : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n K) (f : ι' → n → K) (D : Finset ι')
    (h : ∀ i, B i ∈ Submodule.span K (f '' (D : Set ι'))) : B.rank ≤ #D := by
  classical
  rw [← Matrix.finrank_span_range_row]
  have h1 : Submodule.span K (Set.range B.row) ≤
      Submodule.span K ((D.image f : Finset (n → K)) : Set (n → K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [coe_image]
    exact h i
  calc finrank K (Submodule.span K (Set.range B.row))
      ≤ finrank K (Submodule.span K ((D.image f : Finset (n → K)) : Set (n → K))) :=
        Submodule.finrank_mono h1
    _ ≤ #(D.image f) := finrank_span_finset_le_card _
    _ ≤ #D := card_image_le

/-- A finite family of vectors contains a linearly independent subfamily that spans the same
space; its size is the dimension of the span. -/
theorem exists_indep_finset {ι' M : Type*} [Fintype ι'] [AddCommGroup M] [Module K M]
    (v : ι' → M) :
    ∃ b : Finset ι', LinearIndepOn K v (b : Set ι') ∧
      (∀ i, v i ∈ Submodule.span K (v '' (b : Set ι'))) ∧
      #b = finrank K (Submodule.span K (Set.range v)) := by
  classical
  obtain ⟨b, -, -, hspan, hb⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K v) (Set.empty_subset Set.univ)
  refine ⟨b.toFinset, by simpa using hb, fun i => by simpa using hspan ⟨i, trivial, rfl⟩, ?_⟩
  have h1 : Submodule.span K (Set.range v) = Submodule.span K (Set.range fun x : b => v x) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← Set.image_eq_range]
      exact hspan ⟨i, trivial, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [h1, finrank_span_eq_card hb, Set.toFinset_card]

/-- A matrix of rank at most `r` factors through `K ^ r`. -/
theorem exists_mul_of_rank_le {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n K) {r : ℕ}
    (h : B.rank ≤ r) :
    ∃ (U : Matrix m (Fin r) K) (W : Matrix (Fin r) n K), B = U * W := by
  classical
  let S := Submodule.span K (Set.range B.row)
  have hfin : finrank K S ≤ r := by
    rw [Matrix.finrank_span_range_row]
    exact h
  let bas := Module.finBasis K S
  let v : Fin r → n → K := fun j =>
    if hj : j.1 < finrank K S then (bas ⟨j.1, hj⟩ : n → K) else 0
  have hS' : S = Submodule.span K (Set.range fun t => (bas t : n → K)) := by
    have := congrArg (Submodule.map S.subtype) bas.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this.symm
  have hSv : S ≤ Submodule.span K (Set.range v) := by
    rw [hS']
    apply Submodule.span_mono
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t.1, lt_of_lt_of_le t.2 hfin⟩, by simp [v]⟩
  have hrow : ∀ i, ∃ c : Fin r → K, ∑ j, c j • v j = B i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (hSv (Submodule.subset_span ⟨i, rfl⟩))
  choose c hc using hrow
  refine ⟨Matrix.of c, Matrix.of v, ?_⟩
  ext i j
  rw [Matrix.mul_apply, ← hc i]
  simp [Finset.sum_apply]

end RankLemmas

section Rigidity

variable {K : Type*} [DecidableEq K] {m n : Type*} [Fintype m] [Fintype n]

/-- The Hamming distance between two matrices: the number of entries in which they differ. -/
def hdist (A B : Matrix m n K) : ℕ := #{p : m × n | A p.1 p.2 ≠ B p.1 p.2}

/-- A matrix is at distance `0` from itself. -/
theorem hdist_self (A : Matrix m n K) : hdist A A = 0 := by simp [hdist]

/-- The Hamming distance is symmetric. -/
theorem hdist_comm (A B : Matrix m n K) : hdist A B = hdist B A := by
  simp only [hdist, ne_comm]

/-- Two matrices are at distance `0` exactly when they are equal. -/
theorem hdist_eq_zero {A B : Matrix m n K} : hdist A B = 0 ↔ A = B := by
  simp only [hdist, card_eq_zero, filter_eq_empty_iff, mem_univ, not_not, forall_true_left,
    Prod.forall]
  exact ⟨fun h => Matrix.ext h, fun h i j => by rw [h]⟩

variable [Field K]

/-- `RigidAt A r s`: the rigidity of `A` for target rank `r` is at least `s`, i.e. every
matrix that differs from `A` in fewer than `s` entries has rank greater than `r`. -/
def RigidAt (A : Matrix m n K) (r s : ℕ) : Prop :=
  ∀ B : Matrix m n K, hdist A B < s → r < B.rank

/-- The rigidity function `R_A(r)`: the least number of entries of `A` that have to be changed
to bring the rank down to at most `r`. -/
noncomputable def rigidity (A : Matrix m n K) (r : ℕ) : ℕ :=
  sInf {d | ∃ B : Matrix m n K, hdist A B = d ∧ B.rank ≤ r}

/-- `RigidAt A r s` says exactly that the rigidity function satisfies `R_A(r) ≥ s`. -/
theorem rigidAt_iff_le_rigidity {A : Matrix m n K} {r s : ℕ} :
    RigidAt A r s ↔ s ≤ rigidity A r := by
  have hne : {d | ∃ B : Matrix m n K, hdist A B = d ∧ B.rank ≤ r}.Nonempty :=
    ⟨hdist A 0, 0, rfl, by simp⟩
  unfold rigidity
  constructor
  · intro h
    obtain ⟨B, hB, hr⟩ := Nat.sInf_mem hne
    by_contra hcon
    have := h B (by rw [hB]; exact not_le.1 hcon)
    omega
  · intro h B hB
    by_contra hcon
    have : sInf {d | ∃ B : Matrix m n K, hdist A B = d ∧ B.rank ≤ r} ≤ hdist A B :=
      Nat.sInf_le ⟨B, rfl, not_lt.1 hcon⟩
    omega

/-- Monotonicity: rigidity for target rank `r` and threshold `s` implies it for any smaller
target rank and smaller threshold. -/
theorem RigidAt.mono {A : Matrix m n K} {r r' s s' : ℕ} (h : RigidAt A r s) (hr : r' ≤ r)
    (hs : s' ≤ s) : RigidAt A r' s' :=
  fun B hB => lt_of_le_of_lt hr (h B (lt_of_lt_of_le hB hs))

/-- Threshold `0` is vacuous. -/
theorem rigidAt_zero (A : Matrix m n K) (r : ℕ) : RigidAt A r 0 :=
  fun _ hB => absurd hB (Nat.not_lt_zero _)

/-- Threshold `1` just says that the rank of `A` exceeds `r`. -/
theorem rigidAt_one_iff {A : Matrix m n K} {r : ℕ} : RigidAt A r 1 ↔ r < A.rank := by
  constructor
  · intro h
    exact h A (by simp [hdist_self])
  · intro h B hB
    have : A = B := hdist_eq_zero.1 (by omega)
    rwa [← this]

/-- A matrix that is rigid with a positive threshold has rank above the target rank. -/
theorem RigidAt.lt_rank {A : Matrix m n K} {r s : ℕ} (h : RigidAt A r s) (hs : 0 < s) :
    r < A.rank :=
  rigidAt_one_iff.1 (h.mono le_rfl hs)

/-- The set of positions of the nonzero entries of a matrix. -/
def supp (Δ : Matrix m n K) : Finset (m × n) := {p | Δ p.1 p.2 ≠ 0}

/-- The Hamming distance is the number of nonzero entries of the difference. -/
theorem hdist_eq_card_supp_sub (A B : Matrix m n K) : hdist A B = #(supp (A - B)) := by
  simp [hdist, supp, sub_ne_zero]

/-- **Trivial upper bound on rigidity.** Every `m × n` matrix can be brought to rank at most
`r` by changing at most `(m - r) * (n - r)` entries (for square matrices: `(n - r) ^ 2`). -/
theorem exists_hdist_le_rank_le (A : Matrix m n K) (r : ℕ) :
    ∃ B : Matrix m n K,
      hdist A B ≤ (Fintype.card m - r) * (Fintype.card n - r) ∧ B.rank ≤ r := by
  classical
  by_cases hA : A.rank ≤ r
  · exact ⟨A, by simp [hdist_self], hA⟩
  -- `r` linearly independent columns
  obtain ⟨bc, hbc, -, hbc_card⟩ := exists_indep_finset (K := K) A.col
  rw [Matrix.finrank_span_range_col] at hbc_card
  obtain ⟨Cs, hCs_sub, hCs_card⟩ := exists_subset_card_eq (show r ≤ #bc by omega)
  have hCs : LinearIndepOn K A.col (Cs : Set n) := hbc.mono (by exact_mod_cast hCs_sub)
  let A' : Matrix m Cs K := A.submatrix id Subtype.val
  have hA'rank : A'.rank = r := by
    have h1 : LinearIndependent K A'.transpose.row := hCs
    rw [← Matrix.rank_transpose, h1.rank_matrix, Fintype.card_coe, hCs_card]
  obtain ⟨Rs, -, hRs_span, hRs_card⟩ := exists_indep_finset (K := K) A'.row
  rw [Matrix.finrank_span_range_row, hA'rank] at hRs_card
  let ρ : (n → K) →ₗ[K] (Cs → K) := LinearMap.funLeft K K Subtype.val
  have hw : ∀ i, ∃ w ∈ Submodule.span K (A.row '' (Rs : Set m)), ∀ j ∈ Cs, w j = A i j := by
    intro i
    have h1 : A'.row i ∈ Submodule.map ρ (Submodule.span K (A.row '' (Rs : Set m))) := by
      rw [Submodule.map_span, ← Set.image_comp]
      exact hRs_span i
    obtain ⟨w, hw, hwi⟩ := h1
    exact ⟨w, hw, fun j hj => congrFun hwi ⟨j, hj⟩⟩
  choose w hwmem hwC using hw
  refine ⟨Matrix.of fun i j => if i ∈ Rs ∨ j ∈ Cs then A i j else w i j, ?_, ?_⟩
  · calc hdist A _ ≤ #(Rsᶜ ×ˢ Csᶜ) := card_le_card (by
            intro p hp
            have hp' : A p.1 p.2 ≠ if p.1 ∈ Rs ∨ p.2 ∈ Cs then A p.1 p.2 else w p.1 p.2 :=
              (mem_filter.1 hp).2
            simp only [mem_product, mem_compl]
            by_contra hcon
            apply hp'
            have hor : p.1 ∈ Rs ∨ p.2 ∈ Cs := by tauto
            simp only [hor, ↓reduceIte])
      _ = (Fintype.card m - r) * (Fintype.card n - r) := by
            rw [card_product, card_compl, card_compl, hRs_card, hCs_card]
  · calc _ ≤ #Rs := rank_le_card_of_rows_mem_span _ A.row Rs (fun i => ?_)
      _ = r := hRs_card
    by_cases hi : i ∈ Rs
    · have : (Matrix.of fun i j => if i ∈ Rs ∨ j ∈ Cs then A i j else w i j) i = A.row i := by
        ext j
        simp [hi, Matrix.row]
      rw [this]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · have : (Matrix.of fun i j => if i ∈ Rs ∨ j ∈ Cs then A i j else w i j) i = w i := by
        ext j
        by_cases hj : j ∈ Cs
        · simp [hj, hwC i j hj]
        · simp [hi, hj]
      rw [this]
      exact hwmem i

/-- Rigidity with threshold `s` for target rank `r` forces `s ≤ (m - r) * (n - r)`. -/
theorem RigidAt.le_mul {A : Matrix m n K} {r s : ℕ} (h : RigidAt A r s) :
    s ≤ (Fintype.card m - r) * (Fintype.card n - r) := by
  obtain ⟨B, hB, hr⟩ := exists_hdist_le_rank_le A r
  by_contra hcon
  have := h B (by omega)
  omega

/-- The rigidity function is at most `(m - r) * (n - r)`. -/
theorem rigidity_le (A : Matrix m n K) (r : ℕ) :
    rigidity A r ≤ (Fintype.card m - r) * (Fintype.card n - r) :=
  (rigidAt_iff_le_rigidity.2 le_rfl).le_mul

/-- For square matrices: rigidity with threshold `s` for target rank `r` forces
`s ≤ (n - r) ^ 2`. -/
theorem RigidAt.le_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) K} {r s : ℕ} (h : RigidAt A r s) :
    s ≤ (N - r) ^ 2 := by
  have := h.le_mul
  rwa [Fintype.card_fin, ← sq] at this

end Rigidity

section Counting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m n : Type*} [Fintype m]
  [Fintype n] [DecidableEq m] [DecidableEq n]

noncomputable instance (A : Matrix m n K) (r s : ℕ) : Decidable (RigidAt A r s) := by
  unfold RigidAt; infer_instance

/-- There are at most `q ^ (m * r + r * n)` matrices of rank at most `r`. -/
theorem card_rank_le (r : ℕ) :
    #{B : Matrix m n K | B.rank ≤ r} ≤
      Fintype.card K ^ (Fintype.card m * r + r * Fintype.card n) := by
  classical
  have h1 : ({B : Matrix m n K | B.rank ≤ r} : Finset _) ⊆
      (univ : Finset (Matrix m (Fin r) K × Matrix (Fin r) n K)).image (fun p => p.1 * p.2) := by
    intro B hB
    obtain ⟨U, W, rfl⟩ := exists_mul_of_rank_le B (mem_filter.1 hB).2
    exact mem_image.2 ⟨(U, W), mem_univ _, rfl⟩
  calc #{B : Matrix m n K | B.rank ≤ r}
      ≤ #((univ : Finset (Matrix m (Fin r) K × Matrix (Fin r) n K)).image
          (fun p => p.1 * p.2)) := card_le_card h1
    _ ≤ #(univ : Finset (Matrix m (Fin r) K × Matrix (Fin r) n K)) := card_image_le
    _ = Fintype.card K ^ (Fintype.card m * r + r * Fintype.card n) := by
      rw [card_univ, Fintype.card_prod, card_matrix', card_matrix', Fintype.card_fin, pow_add]

/-- At most `(q - 1) ^ #S` matrices have their nonzero entries exactly at the positions `S`. -/
theorem card_supp_eq_le (S : Finset (m × n)) :
    #{Δ : Matrix m n K | supp Δ = S} ≤ (Fintype.card K - 1) ^ #S := by
  classical
  have h1 : #{Δ : Matrix m n K | supp Δ = S} ≤
      #(Fintype.piFinset fun p : m × n => if p ∈ S then (univ.erase (0 : K)) else {0}) := by
    apply card_le_card_of_injOn (fun Δ p => Δ p.1 p.2)
    · intro Δ hΔ
      have hΔ' : supp Δ = S := (mem_filter.1 hΔ).2
      simp only [mem_coe, Fintype.mem_piFinset]
      intro p
      split_ifs with hp
      · rw [← hΔ'] at hp
        simpa [supp] using hp
      · rw [← hΔ'] at hp
        simpa [supp] using hp
    · intro Δ₁ _ Δ₂ _ h
      ext i j
      exact congrFun h (i, j)
  refine h1.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [apply_ite card, card_erase_of_mem (mem_univ _), card_univ, card_singleton]
  rw [Fintype.prod_ite_mem, prod_const]

/-- The number of matrices with fewer than `s` nonzero entries. -/
theorem card_sparse_le (s : ℕ) :
    #{Δ : Matrix m n K | #(supp Δ) < s} ≤
      ∑ i ∈ range s, (Fintype.card m * Fintype.card n).choose i * (Fintype.card K - 1) ^ i := by
  classical
  have h1 : ({Δ : Matrix m n K | #(supp Δ) < s} : Finset _) ⊆
      (range s).biUnion fun i => (powersetCard i (univ : Finset (m × n))).biUnion
        fun S => ({Δ : Matrix m n K | supp Δ = S} : Finset _) := by
    intro Δ hΔ
    have hΔ' : #(supp Δ) < s := (mem_filter.1 hΔ).2
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and, mem_filter,
      mem_univ]
    exact ⟨_, hΔ', supp Δ, rfl, rfl⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
  refine card_biUnion_le.trans ?_
  calc ∑ S ∈ powersetCard i (univ : Finset (m × n)), #{Δ : Matrix m n K | supp Δ = S}
      ≤ ∑ S ∈ powersetCard i (univ : Finset (m × n)), (Fintype.card K - 1) ^ i :=
        sum_le_sum fun S hS => by
          have := card_supp_eq_le (K := K) S
          rwa [(mem_powersetCard.1 hS).2] at this
    _ = (Fintype.card m * Fintype.card n).choose i * (Fintype.card K - 1) ^ i := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_prod, smul_eq_mul]

/-- **Counting non-rigid matrices.** A matrix that is not `RigidAt r s` is a matrix of rank at
most `r` plus a matrix with fewer than `s` nonzero entries, so there are few of them. -/
theorem card_not_rigidAt_le (r s : ℕ) :
    #{A : Matrix m n K | ¬ RigidAt A r s} ≤
      Fintype.card K ^ (Fintype.card m * r + r * Fintype.card n) *
        ∑ i ∈ range s, (Fintype.card m * Fintype.card n).choose i * (Fintype.card K - 1) ^ i := by
  classical
  have h1 : ({A : Matrix m n K | ¬ RigidAt A r s} : Finset _) ⊆
      (({B : Matrix m n K | B.rank ≤ r} : Finset _) ×ˢ
        ({Δ : Matrix m n K | #(supp Δ) < s} : Finset _)).image (fun p => p.1 + p.2) := by
    intro A hA
    have hA' : ¬ RigidAt A r s := (mem_filter.1 hA).2
    simp only [RigidAt, not_forall, not_lt] at hA'
    obtain ⟨B, hB, hr⟩ := hA'
    refine mem_image.2 ⟨(B, A - B), ?_, by simp⟩
    simp [← hdist_eq_card_supp_sub, hB, hr]
  calc #{A : Matrix m n K | ¬ RigidAt A r s}
      ≤ #((({B : Matrix m n K | B.rank ≤ r} : Finset _) ×ˢ
        ({Δ : Matrix m n K | #(supp Δ) < s} : Finset _)).image (fun p => p.1 + p.2)) :=
        card_le_card h1
    _ ≤ #(({B : Matrix m n K | B.rank ≤ r} : Finset _) ×ˢ
        ({Δ : Matrix m n K | #(supp Δ) < s} : Finset _)) := card_image_le
    _ = #{B : Matrix m n K | B.rank ≤ r} * #{Δ : Matrix m n K | #(supp Δ) < s} :=
        card_product _ _
    _ ≤ _ := Nat.mul_le_mul (card_rank_le r) (card_sparse_le s)

/-- **Existence of rigid matrices by counting.** Over a field with `q` elements, if
`q ^ (m * r + r * n) * ∑ i < s, choose (m * n) i * (q - 1) ^ i < q ^ (m * n)` then some `m × n`
matrix stays of rank above `r` after changing any fewer than `s` entries. -/
theorem exists_rigidAt_of_count (r s : ℕ)
    (h : Fintype.card K ^ (Fintype.card m * r + r * Fintype.card n) *
        ∑ i ∈ range s, (Fintype.card m * Fintype.card n).choose i * (Fintype.card K - 1) ^ i <
      Fintype.card K ^ (Fintype.card m * Fintype.card n)) :
    ∃ A : Matrix m n K, RigidAt A r s := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ({A : Matrix m n K | ¬ RigidAt A r s} : Finset _) = univ := by
    ext A
    simp [hcon A]
  have h2 := card_not_rigidAt_le (K := K) (m := m) (n := n) r s
  rw [h1, card_univ, card_matrix'] at h2
  omega

/-- A crude bound on a geometric sum. -/
theorem sum_pow_le (y t : ℕ) : ∑ i ∈ range (t + 1), y ^ i ≤ (1 + y) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have h1 : y ^ (t + 1) ≤ y * (1 + y) ^ t := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    calc ∑ i ∈ range (t + 1), y ^ i + y ^ (t + 1) ≤ (1 + y) ^ t + y * (1 + y) ^ t :=
          Nat.add_le_add ih h1
      _ = (1 + y) ^ (t + 1) := by ring

/-- **Existence of rigid matrices, explicit numeric condition.** Over a field with `q` elements,
if `n ^ 2 ≤ q ^ t` and `2 * n * r + (t + 1) * s ≤ n ^ 2`, then there is an `n × n` matrix whose
rank stays above `r` after changing any fewer than `s` entries. (So rigidity
`(n ^ 2 - 2 * n * r) / (log_q (n ^ 2) + 1)` is attained; the proof is non-constructive.) -/
theorem exists_rigidAt_square (n r s t : ℕ) (ht : n ^ 2 ≤ Fintype.card K ^ t)
    (h : 2 * n * r + (t + 1) * s ≤ n ^ 2) :
    ∃ A : Matrix (Fin n) (Fin n) K, RigidAt A r s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨0, rigidAt_zero _ _⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h
    · exact hn
  have hN : 1 ≤ n * n := Nat.mul_pos hn hn
  apply exists_rigidAt_of_count
  simp only [Fintype.card_fin]
  set q := Fintype.card K with hqdef
  have hsum : ∑ i ∈ range (s + 1), (n * n).choose i * (q - 1) ^ i ≤ q ^ ((t + 1) * s) := by
    calc ∑ i ∈ range (s + 1), (n * n).choose i * (q - 1) ^ i
        ≤ ∑ i ∈ range (s + 1), (n * n * (q - 1)) ^ i := sum_le_sum fun i _ => by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
      _ ≤ (1 + n * n * (q - 1)) ^ s := sum_pow_le _ _
      _ ≤ (q ^ (t + 1)) ^ s := by
          apply Nat.pow_le_pow_left
          have h1 : 1 + n * n * (q - 1) ≤ n * n * q := by
            obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
            rw [hq', Nat.add_sub_cancel, mul_add]
            omega
          calc 1 + n * n * (q - 1) ≤ n * n * q := h1
            _ ≤ q ^ t * q := Nat.mul_le_mul_right _ (by rw [← sq]; exact ht)
            _ = q ^ (t + 1) := (pow_succ q t).symm
      _ = q ^ ((t + 1) * s) := by rw [← pow_mul]
  calc q ^ (n * r + r * n) * ∑ i ∈ range (s + 1), (n * n).choose i * (q - 1) ^ i
      ≤ q ^ (n * r + r * n) * q ^ ((t + 1) * s) := Nat.mul_le_mul_left _ hsum
    _ = q ^ (n * r + r * n + (t + 1) * s) := by rw [← pow_add]
    _ < q ^ (n * n) := by
        apply Nat.pow_lt_pow_right hq
        have : n * r + r * n = 2 * n * r := by ring
        have h3 : n ^ 2 = n * n := sq n
        have h4 : (t + 1) * (s + 1) = (t + 1) * s + (t + 1) := by ring
        omega

end Counting

/-- The numeric condition is satisfiable: some `16 × 16` matrix over `𝔽₂` keeps rank at least
`5` after changing any `13` entries. -/
example : ∃ A : Matrix (Fin 16) (Fin 16) (ZMod 2), RigidAt A 4 14 :=
  exists_rigidAt_square (K := ZMod 2) 16 4 14 8 (by rw [ZMod.card]; norm_num) (by norm_num)

/-! ## Part 3: linear circuits and Valiant's theorem -/

/-- A linear circuit over `K` with input variables indexed by `ι` and gates `V`. A wire
`(u, v)` feeds the value of gate `u` into gate `v`, multiplied by `coeff (u, v)`. Gate `v`
computes `x j` (if `input v = some j`) plus the weighted sum of the gates wired into it. The
size of the circuit is the number of wires. -/
structure LinCircuit (K : Type*) (ι : Type*) (V : Type*) where
  /-- The wires `(u, v)`: the value of `u` is fed into `v`. -/
  wires : Finset (V × V)
  /-- The coefficient carried by each wire. -/
  coeff : V × V → K
  /-- `input v = some j` says that `v` is an input gate reading the variable `x j`. -/
  input : V → Option ι

namespace LinCircuit

variable {K ι V : Type*} [DecidableEq V]

/-- The wires entering the gate `v`. -/
def inWires (C : LinCircuit K ι V) (v : V) : Finset (V × V) := C.wires.filter (fun e => e.2 = v)

/-- `lab` is a layering of the circuit: it strictly increases along every wire. -/
def Layered (C : LinCircuit K ι V) (lab : V → ℕ) : Prop := ∀ e ∈ C.wires, lab e.1 < lab e.2

/-- The circuit obtained by deleting the wires in `D`. -/
def remove (C : LinCircuit K ι V) (D : Finset (V × V)) : LinCircuit K ι V :=
  { C with wires := C.wires \ D }

/-- Membership in the set of wires entering `v`. -/
theorem mem_inWires {C : LinCircuit K ι V} {v : V} {e : V × V} :
    e ∈ C.inWires v ↔ e ∈ C.wires ∧ e.2 = v :=
  mem_filter

/-- Deleting wires keeps a layering. -/
theorem Layered.remove {C : LinCircuit K ι V} {lab : V → ℕ} (hlab : C.Layered lab)
    (D : Finset (V × V)) : (C.remove D).Layered lab := fun e he => hlab e (mem_sdiff.1 he).1

/-- The wires entering `v` after deleting `D`. -/
theorem inWires_remove (C : LinCircuit K ι V) (D : Finset (V × V)) (v : V) :
    (C.remove D).inWires v = (C.inWires v).filter (fun e => e ∉ D) := by
  ext e
  simp only [inWires, LinCircuit.remove, mem_filter, mem_sdiff]
  tauto

variable [Field K] [DecidableEq ι]

/-- The linear form that gate `v` reads directly from the inputs, as a coefficient vector. -/
def inputRow (C : LinCircuit K ι V) (v : V) : ι → K :=
  fun j => if C.input v = some j then 1 else 0

/-- `val` assigns to every gate the coefficient vector of the linear form it computes. -/
def IsEval (C : LinCircuit K ι V) (val : V → ι → K) : Prop :=
  ∀ v, val v = C.inputRow v + ∑ e ∈ C.inWires v, C.coeff e • val e.1

/-- The circuit `C` computes the matrix `A` at the output gates `out`: row `i` of `A` is the
coefficient vector of the linear form computed at gate `out i`. -/
def Computes {o : Type*} (C : LinCircuit K ι V) (out : o → V) (A : Matrix o ι K) : Prop :=
  ∃ val, C.IsEval val ∧ ∀ i, A i = val (out i)

variable {C : LinCircuit K ι V} {lab : V → ℕ}

/-- The evaluation of a layered circuit, defined by recursion on the layer. -/
noncomputable def eval (C : LinCircuit K ι V) (lab : V → ℕ) (hlab : C.Layered lab) (v : V) :
    ι → K :=
  C.inputRow v + ∑ e ∈ (C.inWires v).attach, C.coeff e.1 • eval C lab hlab e.1.1
termination_by lab v
decreasing_by
  have he := mem_inWires.1 e.2
  have := hlab e.1 he.1
  rw [he.2] at this
  exact this

/-- The recursively defined evaluation satisfies the gate equations. -/
theorem isEval_eval (hlab : C.Layered lab) : C.IsEval (C.eval lab hlab) := by
  intro v
  conv_lhs => rw [eval]
  rw [sum_attach (C.inWires v) (fun e => C.coeff e • C.eval lab hlab e.1)]

/-- In a layered circuit the gate equations have at most one solution. -/
theorem IsEval.unique (hlab : C.Layered lab) {val₁ val₂ : V → ι → K} (h1 : C.IsEval val₁)
    (h2 : C.IsEval val₂) : val₁ = val₂ := by
  funext v
  induction hn : lab v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [h1 v, h2 v]
    congr 1
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hew, hev⟩ := mem_inWires.1 he
    rw [ih _ (by rw [← hn, ← hev]; exact hlab e hew) e.1 rfl]

/-- Every layered circuit computes a matrix at any choice of output gates. -/
theorem Layered.computes_eval {o : Type*} (hlab : C.Layered lab) (out : o → V) :
    C.Computes out (Matrix.of fun i => C.eval lab hlab (out i)) :=
  ⟨C.eval lab hlab, isEval_eval hlab, fun _ => rfl⟩

/-- A layered circuit computes at most one matrix at given output gates. -/
theorem Computes.unique {o : Type*} (hlab : C.Layered lab) {out : o → V} {A A' : Matrix o ι K}
    (h : C.Computes out A) (h' : C.Computes out A') : A = A' := by
  obtain ⟨val, hval, hA⟩ := h
  obtain ⟨val', hval', hA'⟩ := h'
  funext i
  rw [hA i, hA' i, hval.unique hlab hval']

/-- **Key step of Valiant's theorem.** Delete the wires in `D`. At every gate, the old value
minus the new value is a linear combination of the old values at the tails of the deleted
wires. -/
theorem IsEval.sub_mem_span (hlab : C.Layered lab) (D : Finset (V × V)) {val val' : V → ι → K}
    (hval : C.IsEval val) (hval' : (C.remove D).IsEval val') (v : V) :
    val v - val' v ∈ Submodule.span K ((fun e : V × V => val e.1) '' (D : Set (V × V))) := by
  induction hn : lab v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have key : val v - val' v =
        ∑ e ∈ (C.inWires v).filter (fun e => e ∈ D), C.coeff e • val e.1 +
          ∑ e ∈ (C.inWires v).filter (fun e => e ∉ D), C.coeff e • (val e.1 - val' e.1) := by
      have h1 := hval v
      have h2 := hval' v
      rw [inWires_remove] at h2
      rw [← sum_filter_add_sum_filter_not (C.inWires v) (fun e => e ∈ D)] at h1
      have h3 : (C.remove D).inputRow v = C.inputRow v := rfl
      have h4 : (C.remove D).coeff = C.coeff := rfl
      rw [h3, h4] at h2
      rw [h1, h2]
      simp only [smul_sub, sum_sub_distrib]
      abel
    rw [key]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun e he => ?_)
      (Submodule.sum_mem _ fun e he => ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, (mem_filter.1 he).2, rfl⟩)
    · obtain ⟨hew, hev⟩ := mem_inWires.1 (mem_filter.1 he).1
      exact Submodule.smul_mem _ _ (ih _ (by rw [← hn, ← hev]; exact hlab e hew) e.1 rfl)

/-- **Valiant's decomposition for one set of deleted wires.** If a layered circuit computes `A`
and `D` is any set of wires, then `A = B + A'` where `B` has rank at most `#D` and `A'` is the
matrix computed by the circuit with the wires in `D` deleted. -/
theorem Computes.exists_add_of_remove {o : Type*} [Fintype o] [Fintype ι]
    (hlab : C.Layered lab) (D : Finset (V × V)) {out : o → V} {A : Matrix o ι K}
    (hA : C.Computes out A) :
    ∃ B A' : Matrix o ι K, A = B + A' ∧ B.rank ≤ #D ∧ (C.remove D).Computes out A' := by
  obtain ⟨val, hval, hAval⟩ := hA
  have hval' := isEval_eval (hlab.remove D)
  set val' := (C.remove D).eval lab (hlab.remove D) with hval'def
  refine ⟨Matrix.of fun i => val (out i) - val' (out i), Matrix.of fun i => val' (out i), ?_, ?_,
    val', hval', fun _ => rfl⟩
  · funext i
    rw [hAval i]
    funext j
    simp
  · exact rank_le_card_of_rows_mem_span _ (fun e : V × V => val e.1) D
      (fun i => hval.sub_mem_span hlab D hval' (out i))

/-- A nonzero coefficient of the linear form at gate `v` comes from an input gate that reaches
`v` along wires. -/
theorem IsEval.exists_input_of_ne_zero (hlab : C.Layered lab) {val : V → ι → K}
    (hval : C.IsEval val) (v : V) (j : ι) (h : val v j ≠ 0) :
    ∃ u, C.input u = some j ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ C.wires) u v := by
  induction hn : lab v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [hval v] at h
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    by_cases hin : C.inputRow v j = 0
    · rw [hin, zero_add] at h
      obtain ⟨e, he, hne⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hew, hev⟩ := mem_inWires.1 he
      obtain ⟨u, hu, hreach⟩ := ih _ (by rw [← hn, ← hev]; exact hlab e hew) e.1
        (right_ne_zero_of_mul hne) rfl
      exact ⟨u, hu, hreach.tail (by rw [← hev]; exact hew)⟩
    · refine ⟨v, ?_, Relation.ReflTransGen.refl⟩
      by_contra hc
      apply hin
      simp only [inputRow, hc, ↓reduceIte]

/-- **Sparsity in terms of reachable inputs.** If the circuit computes `A` and `A i j ≠ 0`, then
some input gate reading `x j` reaches the output gate `out i` along wires of the circuit. -/
theorem Computes.exists_input_of_ne_zero {o : Type*} (hlab : C.Layered lab) {out : o → V}
    {A : Matrix o ι K} (hA : C.Computes out A) {i : o} {j : ι} (h : A i j ≠ 0) :
    ∃ u, C.input u = some j ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ C.wires) u (out i) := by
  obtain ⟨val, hval, hAval⟩ := hA
  rw [hAval i] at h
  exact hval.exists_input_of_ne_zero hlab (out i) j h

/-- **Sparsity from small depth.** In a layered circuit with fan-in at most `f` whose input
gates have no incoming wires, the linear form at a gate of layer `l` involves at most `f ^ l`
input variables. -/
theorem IsEval.card_support_le [Fintype ι] [DecidableEq K] (hlab : C.Layered lab)
    {val : V → ι → K} (hval : C.IsEval val) {f : ℕ} (hf : 1 ≤ f)
    (hfan : ∀ v, #(C.inWires v) ≤ f) (hinp : ∀ e ∈ C.wires, C.input e.2 = none) (v : V) :
    #{j | val v j ≠ 0} ≤ f ^ lab v := by
  induction hn : lab v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases (C.inWires v).eq_empty_or_nonempty with hemp | ⟨e0, he0⟩
    · have hv : val v = C.inputRow v := by
        rw [hval v, hemp]
        simp
      calc #{j | val v j ≠ 0} ≤ 1 := by
            rw [hv]
            apply card_le_one.2
            intro a ha b hb
            simp only [mem_filter, mem_univ, true_and, inputRow, ne_eq, ite_eq_right_iff,
              one_ne_zero, imp_false, not_not] at ha hb
            exact Option.some.inj (ha.symm.trans hb)
        _ ≤ f ^ n := Nat.one_le_pow _ _ hf
    · obtain ⟨he0w, he0v⟩ := mem_inWires.1 he0
      have hnone : C.input v = none := he0v ▸ hinp e0 he0w
      have hpos : 1 ≤ n := by
        have := hlab e0 he0w
        rw [he0v, hn] at this
        omega
      have hsub : ({j | val v j ≠ 0} : Finset ι) ⊆
          (C.inWires v).biUnion (fun e => ({j | val e.1 j ≠ 0} : Finset ι)) := by
        intro j hj
        have hj' : val v j ≠ 0 := (mem_filter.1 hj).2
        rw [hval v] at hj'
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inputRow, hnone,
          reduceCtorEq, ↓reduceIte, zero_add] at hj'
        obtain ⟨e, he, hne⟩ := exists_ne_zero_of_sum_ne_zero hj'
        exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hne⟩⟩
      calc #{j | val v j ≠ 0} ≤ ∑ e ∈ C.inWires v, #{j | val e.1 j ≠ 0} :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _e ∈ C.inWires v, f ^ (n - 1) := sum_le_sum fun e he => by
            obtain ⟨hew, hev⟩ := mem_inWires.1 he
            have hlt : lab e.1 < n := by
              rw [← hn, ← hev]
              exact hlab e hew
            exact (ih _ hlt e.1 rfl).trans (Nat.pow_le_pow_right hf (by omega))
        _ = #(C.inWires v) * f ^ (n - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ f * f ^ (n - 1) := Nat.mul_le_mul_right _ (hfan v)
        _ = f ^ n := by
            rw [← pow_succ']
            congr 1
            omega

/-- **Valiant's theorem (decomposition form, with the deleted wires).** Let a linear circuit
with fan-in at most `f`, whose input gates are sources, have a layering with values below
`2 ^ k`, and let it compute the matrix `A`. Then for every `r ≤ k` there is a set `D` of at most
`r * (number of wires) / k` wires such that `A = B + A'`, where `rank B ≤ #D`, the matrix `A'`
is computed by the circuit without the wires in `D`, and every row of `A'` has at most
`f ^ (2 ^ (k - r) - 1)` nonzero entries. -/
theorem valiant_decomposition_wires {o : Type*} [Fintype o] [Fintype ι] [DecidableEq K]
    (hlab : C.Layered lab) {k : ℕ} (hdepth : ∀ v, lab v < 2 ^ k) {f : ℕ} (hf : 1 ≤ f)
    (hfan : ∀ v, #(C.inWires v) ≤ f) (hinp : ∀ e ∈ C.wires, C.input e.2 = none)
    {out : o → V} {A : Matrix o ι K} (hA : C.Computes out A) (r : ℕ) (hr : r ≤ k) :
    ∃ D ⊆ C.wires, k * #D ≤ r * #C.wires ∧ ∃ B A' : Matrix o ι K, A = B + A' ∧ B.rank ≤ #D ∧
      (C.remove D).Computes out A' ∧ ∀ i, #{j | A' i j ≠ 0} ≤ f ^ (2 ^ (k - r) - 1) := by
  obtain ⟨D, hDE, lab', hcard, hlab', hinc⟩ := depth_reduction_iter C.wires lab hlab hdepth r hr
  obtain ⟨B, A', hAB, hrank, val', hval', hA'⟩ := hA.exists_add_of_remove hlab D
  refine ⟨D, hDE, hcard, B, A', hAB, hrank, ⟨val', hval', hA'⟩, fun i => ?_⟩
  have hlay : (C.remove D).Layered lab' := hinc
  have h1 := hval'.card_support_le hlay hf
    (fun v => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hfan v))
    (fun e he => hinp e (mem_sdiff.1 he).1) (out i)
  rw [hA' i]
  refine h1.trans (Nat.pow_le_pow_right hf ?_)
  have := hlab' (out i)
  omega

/-- **Valiant's theorem (decomposition form).** Let a linear circuit with `m` wires and fan-in
at most `f`, whose input gates are sources, have a layering with values below `2 ^ k`, and let
it compute the matrix `A`. Then for every `r ≤ k` we can write `A = B + A'` where
`rank B ≤ r * m / k` and every row of `A'` has at most `f ^ (2 ^ (k - r) - 1)` nonzero
entries. -/
theorem valiant_decomposition {o : Type*} [Fintype o] [Fintype ι] [DecidableEq K]
    (hlab : C.Layered lab) {k : ℕ} (hdepth : ∀ v, lab v < 2 ^ k) {f : ℕ} (hf : 1 ≤ f)
    (hfan : ∀ v, #(C.inWires v) ≤ f) (hinp : ∀ e ∈ C.wires, C.input e.2 = none)
    {out : o → V} {A : Matrix o ι K} (hA : C.Computes out A) (r : ℕ) (hr : r ≤ k) :
    ∃ B A' : Matrix o ι K, A = B + A' ∧ k * B.rank ≤ r * #C.wires ∧
      ∀ i, #{j | A' i j ≠ 0} ≤ f ^ (2 ^ (k - r) - 1) := by
  obtain ⟨D, -, hcard, B, A', hAB, hrank, -, hsparse⟩ :=
    valiant_decomposition_wires hlab hdepth hf hfan hinp hA r hr
  exact ⟨B, A', hAB, (Nat.mul_le_mul_left _ hrank).trans hcard, hsparse⟩

/-- **Valiant's theorem (rigidity form).** If the matrix `A` is so rigid that changing at most
`(number of rows) * f ^ (2 ^ (k - r) - 1)` entries cannot bring its rank down to `ρ`, then every
linear circuit of fan-in at most `f` with a layering below `2 ^ k` that computes `A` has more
than `k * ρ / r` wires. -/
theorem valiant_rigidity_bound {o : Type*} [Fintype o] [Fintype ι] [DecidableEq K]
    (hlab : C.Layered lab) {k : ℕ} (hdepth : ∀ v, lab v < 2 ^ k) {f : ℕ} (hf : 1 ≤ f)
    (hfan : ∀ v, #(C.inWires v) ≤ f) (hinp : ∀ e ∈ C.wires, C.input e.2 = none)
    {out : o → V} {A : Matrix o ι K} (hA : C.Computes out A) (r : ℕ) (hr : r ≤ k) {ρ : ℕ}
    (hrig : RigidAt A ρ (Fintype.card o * f ^ (2 ^ (k - r) - 1) + 1)) :
    k * ρ < r * #C.wires := by
  classical
  obtain ⟨D, hDE, hcard, B, A', hAB, hrank, -, hsparse⟩ :=
    valiant_decomposition_wires hlab hdepth hf hfan hinp hA r hr
  have hdist_le : hdist A B ≤ Fintype.card o * f ^ (2 ^ (k - r) - 1) := by
    have hsub : ({p : o × ι | A p.1 p.2 ≠ B p.1 p.2} : Finset (o × ι)) ⊆
        (univ : Finset o).biUnion fun i =>
          ({j | A' i j ≠ 0} : Finset ι).image (Prod.mk i) := by
      rintro ⟨i, j⟩ hp
      have hp' : A i j ≠ B i j := (mem_filter.1 hp).2
      refine mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩⟩
      intro h0
      apply hp'
      rw [hAB, Matrix.add_apply, h0, add_zero]
    calc hdist A B ≤ ∑ i : o, #(({j | A' i j ≠ 0} : Finset ι).image (Prod.mk i)) :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _i : o, f ^ (2 ^ (k - r) - 1) :=
          sum_le_sum fun i _ => card_image_le.trans (hsparse i)
      _ = Fintype.card o * f ^ (2 ^ (k - r) - 1) := by rw [sum_const, card_univ, smul_eq_mul]
  have hρ : ρ < #D := lt_of_lt_of_le (hrig B (by omega)) hrank
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- a circuit whose layering is below `2 ^ 0 = 1` has no wires at all
    have hempty : C.wires = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have h1 := hlab e he
      have h2 := hdepth e.2
      omega
    rw [hempty, subset_empty] at hDE
    rw [hDE, card_empty] at hρ
    omega
  · exact lt_of_lt_of_le ((Nat.mul_lt_mul_left hk).2 hρ) hcard

/-- **Valiant's decomposition, depth stated with paths.** As `valiant_decomposition`, when the
depth hypothesis says that every directed path of the circuit has at most `2 ^ k` gates. -/
theorem valiant_decomposition_paths {o : Type*} [Fintype o] [Fintype ι] [DecidableEq K]
    {k : ℕ} (hpath : ∀ p, IsPath C.wires p → p.length ≤ 2 ^ k) {f : ℕ} (hf : 1 ≤ f)
    (hfan : ∀ v, #(C.inWires v) ≤ f) (hinp : ∀ e ∈ C.wires, C.input e.2 = none)
    {out : o → V} {A : Matrix o ι K} (hA : C.Computes out A) (r : ℕ) (hr : r ≤ k) :
    ∃ B A' : Matrix o ι K, A = B + A' ∧ k * B.rank ≤ r * #C.wires ∧
      ∀ i, #{j | A' i j ≠ 0} ≤ f ^ (2 ^ (k - r) - 1) := by
  obtain ⟨lab, hinc, hlab⟩ := exists_lab_of_paths C.wires (2 ^ k) hpath
  exact valiant_decomposition hinc hlab hf hfan hinp hA r hr

/-- **Valiant's theorem (rigidity form), depth stated with paths.** As
`valiant_rigidity_bound`, when the depth hypothesis says that every directed path of the
circuit has at most `2 ^ k` gates. -/
theorem valiant_rigidity_bound_paths {o : Type*} [Fintype o] [Fintype ι] [DecidableEq K]
    {k : ℕ} (hpath : ∀ p, IsPath C.wires p → p.length ≤ 2 ^ k) {f : ℕ} (hf : 1 ≤ f)
    (hfan : ∀ v, #(C.inWires v) ≤ f) (hinp : ∀ e ∈ C.wires, C.input e.2 = none)
    {out : o → V} {A : Matrix o ι K} (hA : C.Computes out A) (r : ℕ) (hr : r ≤ k) {ρ : ℕ}
    (hrig : RigidAt A ρ (Fintype.card o * f ^ (2 ^ (k - r) - 1) + 1)) :
    k * ρ < r * #C.wires := by
  obtain ⟨lab, hinc, hlab⟩ := exists_lab_of_paths C.wires (2 ^ k) hpath
  exact valiant_rigidity_bound hinc hlab hf hfan hinp hA r hr hrig

section Direct

variable {K ι o : Type*} [Field K] [Fintype ι] [Fintype o] [DecidableEq ι] [DecidableEq o]

/-- The depth-one circuit that computes `A` directly: one wire, with coefficient `A i j`, from
the input gate of `x j` to the output gate `i`. -/
def direct (A : Matrix o ι K) : LinCircuit K ι (ι ⊕ o) where
  wires := (univ : Finset (ι × o)).image fun p => (Sum.inl p.1, Sum.inr p.2)
  coeff := fun e =>
    Sum.elim (fun j => Sum.elim (fun _ => 0) (fun i => A i j) e.2) (fun _ => 0) e.1
  input := Sum.elim some fun _ => none

/-- The wires of the direct circuit go from an input gate to an output gate. -/
theorem mem_direct_wires {A : Matrix o ι K} {e : (ι ⊕ o) × (ι ⊕ o)} :
    e ∈ (direct A).wires ↔ ∃ j i, e = (Sum.inl j, Sum.inr i) := by
  simp [direct, eq_comm]

/-- The direct circuit has two layers: inputs in layer `0`, outputs in layer `1`. -/
theorem direct_layered (A : Matrix o ι K) :
    (direct A).Layered (Sum.elim (fun _ => 0) fun _ => 1) := by
  intro e he
  obtain ⟨j, i, rfl⟩ := mem_direct_wires.1 he
  simp

/-- The input gates of the direct circuit have no incoming wires. -/
theorem direct_input_none (A : Matrix o ι K) :
    ∀ e ∈ (direct A).wires, (direct A).input e.2 = none := by
  intro e he
  obtain ⟨j, i, rfl⟩ := mem_direct_wires.1 he
  rfl

/-- No wire of the direct circuit enters an input gate. -/
theorem direct_inWires_inl (A : Matrix o ι K) (j : ι) : (direct A).inWires (Sum.inl j) = ∅ := by
  ext e
  simp only [mem_inWires, mem_direct_wires, notMem_empty, iff_false]
  rintro ⟨⟨j', i, rfl⟩, h⟩
  simp at h

/-- The wires of the direct circuit entering the output gate `i`. -/
theorem direct_inWires_inr (A : Matrix o ι K) (i : o) :
    (direct A).inWires (Sum.inr i) = univ.image fun j => (Sum.inl j, Sum.inr i) := by
  ext e
  simp only [mem_inWires, mem_direct_wires, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, i', rfl⟩, h⟩
    simp only [Sum.inr.injEq] at h
    subst h
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, i, rfl⟩, rfl⟩

/-- The direct circuit has fan-in at most the number of inputs. -/
theorem direct_card_inWires_le (A : Matrix o ι K) (v : ι ⊕ o) :
    #((direct A).inWires v) ≤ Fintype.card ι := by
  rcases v with j | i
  · rw [direct_inWires_inl]
    simp
  · rw [direct_inWires_inr]
    exact card_image_le.trans (by simp)

/-- Every matrix is computed by a linear circuit: the direct circuit computes `A`. -/
theorem direct_computes (A : Matrix o ι K) : (direct A).Computes Sum.inr A := by
  refine ⟨Sum.elim (fun j => Pi.single j 1) (fun i => A i), ?_, fun i => rfl⟩
  rintro (j | i)
  · rw [direct_inWires_inl, sum_empty, add_zero]
    funext j'
    simp [inputRow, direct, Pi.single_apply, eq_comm]
  · rw [direct_inWires_inr, sum_image (by intro a _ b _ h; simpa using h)]
    funext j'
    simp [inputRow, direct, Pi.single_apply]

end Direct

/-- The hypotheses of `valiant_rigidity_bound` can hold together (here with `k = r = 1`,
`f = 16`, `ρ = 3`): a rigid `16 × 16` matrix over `𝔽₂` obtained by counting, computed by its
direct circuit. -/
example : ∃ (C : LinCircuit (ZMod 2) (Fin 16) (Fin 16 ⊕ Fin 16)) (lab : Fin 16 ⊕ Fin 16 → ℕ)
    (out : Fin 16 → Fin 16 ⊕ Fin 16) (A : Matrix (Fin 16) (Fin 16) (ZMod 2)),
    C.Layered lab ∧ (∀ v, lab v < 2 ^ 1) ∧ (∀ v, #(C.inWires v) ≤ 16) ∧
      (∀ e ∈ C.wires, C.input e.2 = none) ∧ C.Computes out A ∧
      RigidAt A 3 (Fintype.card (Fin 16) * 16 ^ (2 ^ (1 - 1) - 1) + 1) := by
  obtain ⟨A, hA⟩ := exists_rigidAt_square (K := ZMod 2) 16 3 17 8
    (by rw [ZMod.card]; norm_num) (by norm_num)
  refine ⟨direct A, _, Sum.inr, A, direct_layered A, ?_, ?_, direct_input_none A,
    direct_computes A, by simpa using hA⟩
  · rintro (j | i) <;> simp
  · intro v
    simpa using direct_card_inWires_le A v

end LinCircuit

end PvsNP.Rigidity
