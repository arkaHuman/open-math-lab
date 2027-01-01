import Mathlib
import PvsNP.CSP

/-!
# The tensor test and the equation test of the Hadamard PCP for quadratic equations

This file contains the algebraic core of the exponential-size PCP for systems of quadratic
equations over the two-element field (the "Hadamard PCP", the first step in the usual proof of
the PCP theorem), for proofs that are linear, or that are close to linear and queried through
self-correction.

## Setting

A system of quadratic equations over `ZMod 2` has variables indexed by a finite type `ι` and
equations indexed by a finite type `κ`; the `k`-th equation is
`∑ i j, A k i j * u i * u j = b k` (`IsSolution A b u`). Linear terms are covered, because
`u i * u i = u i` in `ZMod 2`.

A proof is a pair of functions `f : (ι → ZMod 2) → ZMod 2` and
`g : (ι → ι → ZMod 2) → ZMod 2`. The intended proof for a solution `u` is `f = lin u`
(`r ↦ ∑ i, r i * u i`) and `g = linMat (tensor u)` (`Z ↦ ∑ i j, Z i j * u i * u j`). The
verifier draws a random triple `((r, r'), s) : Rand ι κ` and makes two tests:

* the tensor test `TensorTest f g r r'`: `f r * f r' = g (fun i j => r i * r' j)`;
* the equation test `EquationTest A b g s`:
  `g (fun i j => ∑ k, s k * A k i j) = ∑ k, s k * b k`.

`Accepts A b f g p` says that both tests pass. All probabilities are stated as counts.

## Main results

Part 1, random subsums.
* `two_mul_card_dot_ne_zero`: for `v ≠ 0`, exactly half of the vectors `r` have
  `∑ i, r i * v i ≠ 0`.
* `four_pow_le_card_bilin_ne_zero`: for a matrix `M ≠ 0`, at least a quarter of the pairs
  `(r, r')` have `∑ i j, r i * M i j * r' j ≠ 0`.

Part 2, the two tests on a linear proof `(lin u, linMat W)`.
* `tensorTest_fail`: if `W ≠ tensor u`, the tensor test fails on at least a quarter of the
  pairs `(r, r')`.
* `equationTest_fail`: if `u` is not a solution, the proof `linMat (tensor u)` fails the
  equation test on exactly half of the vectors `s`.
* `completeness`: if `u` is a solution, `(lin u, linMat (tensor u))` passes both tests always.
* `soundness`: if the system has no solution, every linear proof `(lin u, linMat W)` is
  accepted on at most three quarters of the triples (`card_accepts_of_ne_tensor`: three
  quarters when `W ≠ tensor u`; `card_accepts_tensor`: exactly half when `W = tensor u`).
  `accepts_dichotomy` puts completeness and soundness together.
* `two_mul_card_dot_ne_zero_fin`, `four_pow_le_card_bilin_ne_zero_fin`, `tensorTest_fail_fin`,
  `equationTest_fail_fin`, `completeness_fin`, `soundness_fin`: the same statements for
  `ι = Fin n`, `κ = Fin m`, with the tests written out and the counts `2 ^ n`, `4 ^ n`,
  `2 ^ (n + n + m)`.

Part 3, self-corrected queries.
* `card_selfCorrect_ne`: if `f` disagrees with an additive function `L` on at most `D` points
  of a finite group, then for every `x` at most `2 * D` shifts `y` give
  `f (x + y) - f y ≠ L x`. `card_selfCorrect_lin_ne` and `card_selfCorrect_linMat_ne` are the
  cases `L = lin u` and `L = linMat W`.
* `exists_lin_of_additive`, `exists_linMat_of_additive`: every additive function on vectors
  (on matrices) over `ZMod 2` is some `lin u` (some `linMat W`).
* `card_acceptsSC_le` and `soundness_selfCorrect`: the verifier that asks all four queries
  through self-correction (`AcceptsSC`), against a proof `(f, g)` in which `f` and `g` each
  disagree with a linear function on at most a `1/64` fraction of the domain, accepts on at
  most seven eighths of its random choices when the system has no solution
  (`soundness_selfCorrect_additive`: the same with arbitrary additive functions).
  `completeness_selfCorrect` is the matching completeness statement.

Part 4, 3-SAT as quadratic equations (CNF formulas from `PvsNP.CSP`).
* `cnfA`, `cnfB`: the system of a CNF `φ`, with one fresh variable `y k` and two equations
  per clause: `(1 - l₀) * (1 - l₁) + y k = 0` and `y k * (1 - l₂) = 0`, where a literal is
  `x` or `1 - x` and a missing literal counts as false.
* `satisfiable_iff_exists_isSolution`: if every clause has at most three literals, `φ` is
  satisfiable exactly when the system has a solution. `cnf_accepts_dichotomy` combines this
  with Part 2.

## Proof ideas

For a nonzero vector `v` pick `j` with `v j = 1`; adding the `j`-th unit vector to `r` flips
`∑ i, r i * v i`, so the map pairs the `r` with value `0` with those with value `1`. For a
nonzero matrix, at least half of the `r'` make the vector `M r'` nonzero, and for each such
`r'` half of the `r` work. On a linear proof the tensor test compares the bilinear forms of
`W` and of `u ⊗ u`, and the equation test on `linMat (u ⊗ u)` is a random subsum of the vector
of violations. For self-correction, `f (x + y) - f y = L x` whenever `f` agrees with `L` at both
`y` and `x + y`, and each of these fails for at most `D` shifts `y`. For the reduction, the
two equations of a clause can be solved for `y k` exactly when the product of the three
values `1 - l` is zero.

## What is not proved

This is only the algebraic core of the Hadamard PCP, for linear (or self-corrected) proofs.
The linearity test, which shows that a proof passing it is close to linear, is not in this
file. The full PCP verifier that combines the linearity test with the tests here, and the PCP
theorem itself, are not formalized here. No statement about running time or about the
complexity classes NP and PCP is made: Part 4 proves that the translation is correct and
gives its size (`card_cnf_vars`, `card_cnf_eqs`), nothing more. Nothing here says anything
about P versus NP by itself.
-/

namespace PvsNP.QuadPCP

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Part 1: random subsum principles -/

/-- In `ZMod 2` an element that is not `0` is `1`. -/
theorem eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x
  decide

/-- **Random subsum principle.** For a nonzero vector `v` over `ZMod 2`, exactly half of all
vectors `r` have `∑ i, r i * v i ≠ 0`. -/
theorem two_mul_card_dot_ne_zero (v : ι → ZMod 2) (hv : v ≠ 0) :
    2 * #{r : ι → ZMod 2 | ∑ i, r i * v i ≠ 0} = 2 ^ Fintype.card ι := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  have hj1 : v j = 1 := eq_one_of_ne_zero hj
  let e : ι → ZMod 2 := Pi.single j 1
  have hflip : ∀ r : ι → ZMod 2, ∑ i, (r + e) i * v i = ∑ i, r i * v i + 1 := by
    intro r
    simp [e, add_mul, Finset.sum_add_distrib, Pi.single_apply, hj1]
  have hinv : ∀ r : ι → ZMod 2, r + e + e = r := by
    intro r
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h01 : ∀ x : ZMod 2, (x + 1 ≠ 0 ↔ ¬ x ≠ 0) := by decide
  have hcard : #{r : ι → ZMod 2 | ∑ i, r i * v i ≠ 0} =
      #{r : ι → ZMod 2 | ¬ ∑ i, r i * v i ≠ 0} := by
    refine Finset.card_bij' (fun r _ => r + e) (fun r _ => r + e)
      ?_ ?_ (fun r _ => hinv r) (fun r _ => hinv r)
    · intro r hr
      rw [mem_filter] at hr ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hflip, ← h01, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact hr.2
    · intro r hr
      rw [mem_filter] at hr ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hflip, h01]
      exact hr.2
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ι → ZMod 2)))
    (p := fun r : ι → ZMod 2 => ∑ i, r i * v i ≠ 0)
  rw [card_univ, Fintype.card_fun, ZMod.card] at hsum
  omega

/-- **Random subsum principle for matrices.** For a nonzero matrix `M` over `ZMod 2`, at least
a quarter of all pairs `(r, r')` have `∑ i j, r i * M i j * r' j ≠ 0`. -/
theorem four_pow_le_card_bilin_ne_zero (M : ι → ι → ZMod 2) (hM : M ≠ 0) :
    4 ^ Fintype.card ι ≤ 4 * #{p : (ι → ZMod 2) × (ι → ZMod 2) |
      ∑ i, ∑ j, p.1 i * M i j * p.2 j ≠ 0} := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, M i ≠ 0 := by
    by_contra h
    exact hM (funext fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  -- the vector `M r'`
  let Mv : (ι → ZMod 2) → ι → ZMod 2 := fun r' i => ∑ j, r' j * M i j
  -- half of the `r'` make `M r'` nonzero
  have hgood : 2 ^ Fintype.card ι ≤ 2 * #{r' : ι → ZMod 2 | Mv r' ≠ 0} := by
    rw [← two_mul_card_dot_ne_zero (M i₀) hi₀]
    refine Nat.mul_le_mul_left _ (Finset.card_le_card fun r' hr' => ?_)
    rw [mem_filter] at hr' ⊢
    exact ⟨mem_univ _, fun h => hr'.2 (congrFun h i₀)⟩
  -- count the pairs column by column
  have hcount : #{p : (ι → ZMod 2) × (ι → ZMod 2) | ∑ i, ∑ j, p.1 i * M i j * p.2 j ≠ 0} =
      ∑ r' : ι → ZMod 2, #{r : ι → ZMod 2 | ∑ i, r i * Mv r' i ≠ 0} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : ∑ i, ∑ j, r i * M i j * r' j = ∑ i, r i * Mv r' i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [heq]
  rw [hcount]
  calc 4 ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
        rw [← mul_pow]
        norm_num
    _ ≤ 2 * #{r' : ι → ZMod 2 | Mv r' ≠ 0} * 2 ^ Fintype.card ι := Nat.mul_le_mul_right _ hgood
    _ = ∑ r' ∈ {r' : ι → ZMod 2 | Mv r' ≠ 0},
          4 * #{r : ι → ZMod 2 | ∑ i, r i * Mv r' i ≠ 0} := by
        have hconst : ∀ r' ∈ ({r' : ι → ZMod 2 | Mv r' ≠ 0} : Finset (ι → ZMod 2)),
            4 * #{r : ι → ZMod 2 | ∑ i, r i * Mv r' i ≠ 0} = 2 * 2 ^ Fintype.card ι := by
          intro r' hr'
          rw [← two_mul_card_dot_ne_zero (Mv r') (mem_filter.mp hr').2]
          ring
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ ∑ r' : ι → ZMod 2, 4 * #{r : ι → ZMod 2 | ∑ i, r i * Mv r' i ≠ 0} :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 4 * ∑ r' : ι → ZMod 2, #{r : ι → ZMod 2 | ∑ i, r i * Mv r' i ≠ 0} := by
        rw [Finset.mul_sum]

/-! ## Part 2: the two tests on linear proofs -/

/-- The linear function `r ↦ ∑ i, r i * u i` (the Hadamard code word of `u`). -/
def lin (u : ι → ZMod 2) (r : ι → ZMod 2) : ZMod 2 := ∑ i, r i * u i

/-- The linear function `Z ↦ ∑ i j, Z i j * W i j` on matrices. -/
def linMat (W : ι → ι → ZMod 2) (Z : ι → ι → ZMod 2) : ZMod 2 := ∑ i, ∑ j, Z i j * W i j

/-- The tensor square `u ⊗ u` of a vector: the matrix with entries `u i * u j`. -/
def tensor (u : ι → ZMod 2) : ι → ι → ZMod 2 := fun i j => u i * u j

omit [DecidableEq ι] in
/-- The intended second half of the proof: `linMat (u ⊗ u) Z = ∑ i j, Z i j * u i * u j`. -/
theorem linMat_tensor_apply (u : ι → ZMod 2) (Z : ι → ι → ZMod 2) :
    linMat (tensor u) Z = ∑ i, ∑ j, Z i j * u i * u j :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- `u` solves the system of quadratic equations `∑ i j, A k i j * u i * u j = b k`. -/
def IsSolution (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2) : Prop :=
  ∀ k, ∑ i, ∑ j, A k i j * u i * u j = b k

/-- The tensor test with random vectors `r`, `r'`: check `f r * f r' = g (r ⊗ r')`. -/
def TensorTest (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2)
    (r r' : ι → ZMod 2) : Prop :=
  f r * f r' = g fun i j => r i * r' j

/-- The equation test with a random vector `s`: check the `s`-combination of the equations,
`g (∑ k, s k • A k) = ∑ k, s k * b k`. -/
def EquationTest (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2)
    (s : κ → ZMod 2) : Prop :=
  g (fun i j => ∑ k, s k * A k i j) = ∑ k, s k * b k

instance (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2) (r r' : ι → ZMod 2) :
    Decidable (TensorTest f g r r') :=
  inferInstanceAs (Decidable (f r * f r' = g fun i j => r i * r' j))

instance (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2)
    (s : κ → ZMod 2) : Decidable (EquationTest A b g s) :=
  inferInstanceAs (Decidable (g (fun i j => ∑ k, s k * A k i j) = ∑ k, s k * b k))

omit [DecidableEq ι] in
/-- On a linear proof the tensor test compares the bilinear forms of `W` and of `u ⊗ u`. -/
theorem tensorTest_lin_iff (u : ι → ZMod 2) (W : ι → ι → ZMod 2) (r r' : ι → ZMod 2) :
    TensorTest (lin u) (linMat W) r r' ↔
      ∑ i, ∑ j, r i * (W - tensor u) i j * r' j = 0 := by
  have h1 : lin u r * lin u r' = ∑ i, ∑ j, r i * tensor u i j * r' j := by
    unfold lin tensor
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : linMat W (fun i j => r i * r' j) = ∑ i, ∑ j, r i * W i j * r' j := by
    unfold linMat
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, ∑ j, r i * (W - tensor u) i j * r' j =
      linMat W (fun i j => r i * r' j) - lin u r * lin u r' := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.sub_apply]
      ring
  unfold TensorTest
  rw [h3, sub_eq_zero]
  exact eq_comm

/-- **Soundness of the tensor test.** If `W ≠ u ⊗ u`, the linear proof `(lin u, linMat W)`
fails the tensor test on at least a quarter of the pairs `(r, r')`. -/
theorem tensorTest_fail (u : ι → ZMod 2) (W : ι → ι → ZMod 2) (hW : W ≠ tensor u) :
    4 ^ Fintype.card ι ≤ 4 * #{p : (ι → ZMod 2) × (ι → ZMod 2) |
      ¬ TensorTest (lin u) (linMat W) p.1 p.2} := by
  have h := four_pow_le_card_bilin_ne_zero (W - tensor u) (sub_ne_zero.mpr hW)
  simpa only [tensorTest_lin_iff] using h

omit [DecidableEq ι] [DecidableEq κ] in
/-- The value that `linMat (u ⊗ u)` gives to an `s`-combination of the coefficient matrices is
the `s`-combination of the left-hand sides at `u`. -/
theorem linMat_tensor_comb (A : κ → ι → ι → ZMod 2) (u : ι → ZMod 2) (s : κ → ZMod 2) :
    linMat (tensor u) (fun i j => ∑ k, s k * A k i j) =
      ∑ k, s k * ∑ i, ∑ j, A k i j * u i * u j := by
  unfold linMat tensor
  calc ∑ i, ∑ j, (∑ k, s k * A k i j) * (u i * u j)
      = ∑ i, ∑ j, ∑ k, s k * (A k i j * u i * u j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, ∑ j, s k * (A k i j * u i * u j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, s k * (A k i j * u i * u j) := Finset.sum_comm
    _ = ∑ k, s k * ∑ i, ∑ j, A k i j * u i * u j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

omit [DecidableEq ι] [DecidableEq κ] in
/-- On the proof `linMat (u ⊗ u)` the equation test is a random subsum of the violations. -/
theorem equationTest_tensor_iff (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (s : κ → ZMod 2) :
    EquationTest A b (linMat (tensor u)) s ↔
      ∑ k, s k * (∑ i, ∑ j, A k i j * u i * u j - b k) = 0 := by
  unfold EquationTest
  rw [linMat_tensor_comb, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

omit [DecidableEq ι] in
/-- **Soundness of the equation test.** If `u` is not a solution, the proof `linMat (u ⊗ u)`
fails the equation test on exactly half of the vectors `s`. -/
theorem equationTest_fail (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (hu : ¬ IsSolution A b u) :
    2 * #{s : κ → ZMod 2 | ¬ EquationTest A b (linMat (tensor u)) s} = 2 ^ Fintype.card κ := by
  have hv : (fun k => ∑ i, ∑ j, A k i j * u i * u j - b k) ≠ 0 := by
    intro h
    exact hu fun k => sub_eq_zero.mp (congrFun h k)
  have h := two_mul_card_dot_ne_zero _ hv
  simpa only [equationTest_tensor_iff] using h

omit [DecidableEq ι] in
/-- The proof `(lin u, linMat (u ⊗ u))` always passes the tensor test. -/
theorem tensorTest_tensor (u r r' : ι → ZMod 2) :
    TensorTest (lin u) (linMat (tensor u)) r r' := by
  rw [tensorTest_lin_iff]
  simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Completeness.** If `u` is a solution, the proof `(lin u, linMat (u ⊗ u))` passes the
tensor test and the equation test for all random choices. -/
theorem completeness (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (hu : IsSolution A b u) (r r' : ι → ZMod 2) (s : κ → ZMod 2) :
    TensorTest (lin u) (linMat (tensor u)) r r' ∧ EquationTest A b (linMat (tensor u)) s := by
  refine ⟨tensorTest_tensor u r r', ?_⟩
  rw [equationTest_tensor_iff]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hu k, sub_self, mul_zero]

/-- The random choices of the verifier: a triple `((r, r'), s)` of two vectors indexed by the
variables and one vector indexed by the equations. -/
abbrev Rand (ι κ : Type*) := ((ι → ZMod 2) × (ι → ZMod 2)) × (κ → ZMod 2)

/-- The verifier accepts the proof `(f, g)` on the random triple `((r, r'), s)`: both the
tensor test and the equation test pass. -/
def Accepts (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (p : Rand ι κ) : Prop :=
  TensorTest f g p.1.1 p.1.2 ∧ EquationTest A b g p.2

instance (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (p : Rand ι κ) :
    Decidable (Accepts A b f g p) :=
  inferInstanceAs (Decidable (TensorTest f g p.1.1 p.1.2 ∧ EquationTest A b g p.2))

/-- The accepting triples are the product of the pairs passing the tensor test and the
vectors passing the equation test. -/
theorem card_accepts (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) :
    #{p : Rand ι κ | Accepts A b f g p} =
      #{q : (ι → ZMod 2) × (ι → ZMod 2) | TensorTest f g q.1 q.2} *
        #{s : κ → ZMod 2 | EquationTest A b g s} := by
  rw [← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]
  rfl

/-- The number of all pairs `(r, r')`. -/
theorem card_pairs : Fintype.card ((ι → ZMod 2) × (ι → ZMod 2)) = 4 ^ Fintype.card ι := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow]
  norm_num

omit [DecidableEq ι] [DecidableEq κ] in
/-- The number of all triples is `4 ^ |ι| * 2 ^ |κ|`. -/
theorem two_pow_triples :
    2 ^ (Fintype.card ι + Fintype.card ι + Fintype.card κ) =
      4 ^ Fintype.card ι * 2 ^ Fintype.card κ := by
  rw [pow_add, pow_add, ← mul_pow]
  norm_num

/-- **Soundness, first case.** If `W ≠ u ⊗ u`, the linear proof `(lin u, linMat W)` is
accepted on at most three quarters of the triples. -/
theorem card_accepts_of_ne_tensor (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (W : ι → ι → ZMod 2) (hW : W ≠ tensor u) :
    4 * #{p : Rand ι κ | Accepts A b (lin u) (linMat W) p} ≤
      3 * 2 ^ (Fintype.card ι + Fintype.card ι + Fintype.card κ) := by
  rw [card_accepts, two_pow_triples]
  have hfail := tensorTest_fail u W hW
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((ι → ZMod 2) × (ι → ZMod 2))))
    (p := fun q => TensorTest (lin u) (linMat W) q.1 q.2)
  rw [card_univ, card_pairs] at hsum
  have hT : 4 * #{q : (ι → ZMod 2) × (ι → ZMod 2) | TensorTest (lin u) (linMat W) q.1 q.2} ≤
      3 * 4 ^ Fintype.card ι := by omega
  have hE : #{s : κ → ZMod 2 | EquationTest A b (linMat W) s} ≤ 2 ^ Fintype.card κ := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [card_univ, Fintype.card_fun, ZMod.card]
  calc 4 * (#{q : (ι → ZMod 2) × (ι → ZMod 2) | TensorTest (lin u) (linMat W) q.1 q.2} *
        #{s : κ → ZMod 2 | EquationTest A b (linMat W) s})
      = 4 * #{q : (ι → ZMod 2) × (ι → ZMod 2) | TensorTest (lin u) (linMat W) q.1 q.2} *
        #{s : κ → ZMod 2 | EquationTest A b (linMat W) s} := by ring
    _ ≤ 3 * 4 ^ Fintype.card ι * 2 ^ Fintype.card κ := Nat.mul_le_mul hT hE
    _ = 3 * (4 ^ Fintype.card ι * 2 ^ Fintype.card κ) := by ring

/-- **Soundness, second case.** If `u` is not a solution, the proof `(lin u, linMat (u ⊗ u))`
is accepted on exactly half of the triples. -/
theorem card_accepts_tensor (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (hu : ¬ IsSolution A b u) :
    2 * #{p : Rand ι κ | Accepts A b (lin u) (linMat (tensor u)) p} =
      2 ^ (Fintype.card ι + Fintype.card ι + Fintype.card κ) := by
  rw [card_accepts, two_pow_triples]
  have hT : #{q : (ι → ZMod 2) × (ι → ZMod 2) |
      TensorTest (lin u) (linMat (tensor u)) q.1 q.2} = 4 ^ Fintype.card ι := by
    rw [Finset.filter_true_of_mem fun q _ => tensorTest_tensor u q.1 q.2, card_univ, card_pairs]
  have hfail := equationTest_fail A b u hu
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (κ → ZMod 2)))
    (p := fun s => EquationTest A b (linMat (tensor u)) s)
  rw [card_univ, Fintype.card_fun, ZMod.card] at hsum
  have hE : 2 * #{s : κ → ZMod 2 | EquationTest A b (linMat (tensor u)) s} =
      2 ^ Fintype.card κ := by omega
  rw [hT, ← hE]
  ring

/-- **Soundness of the two tests on linear proofs.** If the system of quadratic equations has
no solution, then every linear proof `(lin u, linMat W)` is accepted on at most three
quarters of the random triples `((r, r'), s)`. -/
theorem soundness (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (hno : ¬ ∃ u, IsSolution A b u)
    (u : ι → ZMod 2) (W : ι → ι → ZMod 2) :
    4 * #{p : Rand ι κ | Accepts A b (lin u) (linMat W) p} ≤
      3 * 2 ^ (Fintype.card ι + Fintype.card ι + Fintype.card κ) := by
  by_cases hW : W = tensor u
  · subst hW
    have h := card_accepts_tensor A b u fun hu => hno ⟨u, hu⟩
    omega
  · exact card_accepts_of_ne_tensor A b u W hW

/-- The number of all random triples. -/
theorem card_rand :
    Fintype.card (Rand ι κ) = 2 ^ (Fintype.card ι + Fintype.card ι + Fintype.card κ) := by
  rw [two_pow_triples, Fintype.card_prod, card_pairs, Fintype.card_fun, ZMod.card]

/-- **Completeness and soundness together.** A solvable system has a linear proof that is
always accepted; for an unsolvable system every linear proof is accepted on at most three
quarters of the random triples. -/
theorem accepts_dichotomy (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) :
    ((∃ u, IsSolution A b u) →
      ∃ u, ∀ p : Rand ι κ, Accepts A b (lin u) (linMat (tensor u)) p) ∧
    ((¬ ∃ u, IsSolution A b u) → ∀ u W,
      4 * #{p : Rand ι κ | Accepts A b (lin u) (linMat W) p} ≤ 3 * Fintype.card (Rand ι κ)) := by
  refine ⟨fun ⟨u, hu⟩ => ⟨u, fun p => completeness A b u hu p.1.1 p.1.2 p.2⟩, fun hno u W => ?_⟩
  rw [card_rand]
  exact soundness A b hno u W

/-! ### The same statements for vectors indexed by `Fin n` -/

section Fin

variable {n m : ℕ}

/-- **Random subsum principle**, for `Fin n`: a nonzero `v` has `∑ i, r i * v i ≠ 0` for
exactly half of the `2 ^ n` vectors `r`. -/
theorem two_mul_card_dot_ne_zero_fin (v : Fin n → ZMod 2) (hv : v ≠ 0) :
    2 * #{r : Fin n → ZMod 2 | ∑ i, r i * v i ≠ 0} = 2 ^ n := by
  have h := two_mul_card_dot_ne_zero v hv
  rwa [Fintype.card_fin] at h

/-- **Random subsum principle for matrices**, for `Fin n`: a nonzero `M` has
`∑ i j, r i * M i j * r' j ≠ 0` for at least a quarter of the `4 ^ n` pairs `(r, r')`. -/
theorem four_pow_le_card_bilin_ne_zero_fin (M : Fin n → Fin n → ZMod 2) (hM : M ≠ 0) :
    4 ^ n ≤ 4 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
      ∑ i, ∑ j, p.1 i * M i j * p.2 j ≠ 0} := by
  have h := four_pow_le_card_bilin_ne_zero M hM
  rwa [Fintype.card_fin] at h

/-- **Soundness of the tensor test**, for `Fin n`. -/
theorem tensorTest_fail_fin (u : Fin n → ZMod 2) (W : Fin n → Fin n → ZMod 2)
    (hW : W ≠ fun i j => u i * u j) :
    4 ^ n ≤ 4 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
      ¬ lin u p.1 * lin u p.2 = linMat W fun i j => p.1 i * p.2 j} := by
  have h := tensorTest_fail u W hW
  rwa [Fintype.card_fin] at h

/-- **Soundness of the equation test**, for `Fin n` and `Fin m`. -/
theorem equationTest_fail_fin (A : Fin m → Fin n → Fin n → ZMod 2) (b : Fin m → ZMod 2)
    (u : Fin n → ZMod 2) (hu : ¬ ∀ k, ∑ i, ∑ j, A k i j * u i * u j = b k) :
    2 * #{s : Fin m → ZMod 2 |
      ¬ linMat (fun i j => u i * u j) (fun i j => ∑ k, s k * A k i j) = ∑ k, s k * b k} =
      2 ^ m := by
  have h := equationTest_fail A b u hu
  rwa [Fintype.card_fin] at h

/-- **Completeness**, for `Fin n` and `Fin m`, with the tests written out. -/
theorem completeness_fin (A : Fin m → Fin n → Fin n → ZMod 2) (b : Fin m → ZMod 2)
    (u : Fin n → ZMod 2) (hu : ∀ k, ∑ i, ∑ j, A k i j * u i * u j = b k)
    (r r' : Fin n → ZMod 2) (s : Fin m → ZMod 2) :
    lin u r * lin u r' = linMat (fun i j => u i * u j) (fun i j => r i * r' j) ∧
      linMat (fun i j => u i * u j) (fun i j => ∑ k, s k * A k i j) = ∑ k, s k * b k :=
  completeness A b u hu r r' s

/-- **Soundness of the two tests on linear proofs**, for `Fin n` and `Fin m`, with the tests
written out: if the system `∑ i j, A k i j * u i * u j = b k` (`k : Fin m`) has no solution,
then for every `u` and `W` the proof `(lin u, linMat W)` passes both tests on at most three
quarters of the `2 ^ (n + n + m)` triples `(r, r', s)`. -/
theorem soundness_fin (A : Fin m → Fin n → Fin n → ZMod 2) (b : Fin m → ZMod 2)
    (hno : ¬ ∃ u : Fin n → ZMod 2, ∀ k, ∑ i, ∑ j, A k i j * u i * u j = b k)
    (u : Fin n → ZMod 2) (W : Fin n → Fin n → ZMod 2) :
    4 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2) |
      lin u p.1 * lin u p.2.1 = linMat W (fun i j => p.1 i * p.2.1 j) ∧
        linMat W (fun i j => ∑ k, p.2.2 k * A k i j) = ∑ k, p.2.2 k * b k} ≤
      3 * 2 ^ (n + n + m) := by
  have h := soundness A b hno u W
  rw [Fintype.card_fin, Fintype.card_fin] at h
  refine le_trans (Nat.mul_le_mul_left 4 (le_of_eq ?_)) h
  refine Finset.card_equiv (Equiv.prodAssoc _ _ _).symm fun p => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.prodAssoc_symm_apply]
  rfl

end Fin

/-! ## Part 3: self-corrected queries -/

/-- **Self-correction.** If `f` disagrees with an additive function `L` on at most `D` points
of a finite group, then for every `x` the self-corrected value `f (x + y) - f y` differs from
`L x` for at most `2 * D` choices of `y`. -/
theorem card_selfCorrect_ne {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [DecidableEq H]
    (f L : G → H) (hL : ∀ x y, L (x + y) = L x + L y) (D : ℕ)
    (hD : #{y : G | f y ≠ L y} ≤ D) (x : G) :
    #{y : G | f (x + y) - f y ≠ L x} ≤ 2 * D := by
  classical
  have hsub : (univ.filter fun y : G => f (x + y) - f y ≠ L x) ⊆
      (univ.filter fun y : G => f y ≠ L y) ∪ (univ.filter fun y : G => f (x + y) ≠ L (x + y)) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hy
    rw [h.1, h.2, hL, add_sub_cancel_right]
  have hshift : #(univ.filter fun y : G => f (x + y) ≠ L (x + y)) ≤
      #(univ.filter fun y : G => f y ≠ L y) := by
    refine Finset.card_le_card_of_injOn (fun y => x + y) (fun y hy => ?_)
      (fun a _ c _ h => add_left_cancel h)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact hy
  calc #(univ.filter fun y : G => f (x + y) - f y ≠ L x)
      ≤ #((univ.filter fun y : G => f y ≠ L y) ∪
          (univ.filter fun y : G => f (x + y) ≠ L (x + y))) := Finset.card_le_card hsub
    _ ≤ #(univ.filter fun y : G => f y ≠ L y) +
          #(univ.filter fun y : G => f (x + y) ≠ L (x + y)) := Finset.card_union_le _ _
    _ ≤ 2 * D := by omega

omit [DecidableEq ι] in
/-- `lin u` is additive. -/
theorem lin_add (u x y : ι → ZMod 2) : lin u (x + y) = lin u x + lin u y := by
  unfold lin
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul]

omit [DecidableEq ι] in
/-- `linMat W` is additive. -/
theorem linMat_add (W X Y : ι → ι → ZMod 2) : linMat W (X + Y) = linMat W X + linMat W Y := by
  unfold linMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, Pi.add_apply, add_mul]

/-- `lin u` at the `i`-th unit vector is `u i`; in particular `u` is determined by `lin u`. -/
theorem lin_single (u : ι → ZMod 2) (i : ι) : lin u (Pi.single i 1) = u i := by
  unfold lin
  simp [Pi.single_apply]

/-- Every additive function on vectors over `ZMod 2` is `lin u` for some `u`: the functions
`lin u` are exactly the linear functions. -/
theorem exists_lin_of_additive (L : (ι → ZMod 2) → ZMod 2)
    (hL : ∀ x y, L (x + y) = L x + L y) : ∃ u, L = lin u := by
  let φ : (ι → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk' L hL
  refine ⟨fun i => L (Pi.single i 1), funext fun x => ?_⟩
  have h0 : L 0 = 0 := map_zero φ
  have h1 : L x = ∑ i, L (Pi.single i (x i)) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    exact map_sum φ _ _
  rw [h1]
  unfold lin
  refine Finset.sum_congr rfl fun i _ => ?_
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (x i) with h | h
  · rw [h, Pi.single_zero, h0, zero_mul]
  · rw [h, one_mul]

/-- Every additive function on matrices over `ZMod 2` is `linMat W` for some `W`. -/
theorem exists_linMat_of_additive (L : (ι → ι → ZMod 2) → ZMod 2)
    (hL : ∀ X Y, L (X + Y) = L X + L Y) : ∃ W, L = linMat W := by
  obtain ⟨w, hw⟩ := exists_lin_of_additive (fun z : ι × ι → ZMod 2 => L fun i j => z (i, j))
    (fun x y => hL (fun i j => x (i, j)) (fun i j => y (i, j)))
  refine ⟨fun i j => w (i, j), funext fun Z => ?_⟩
  have h := congrFun hw fun p => Z p.1 p.2
  change L Z = lin w fun p => Z p.1 p.2 at h
  rw [h]
  unfold lin linMat
  rw [Fintype.sum_prod_type]

/-- **Self-corrected queries to `f`.** If `f` disagrees with `lin u` on at most `D` points,
then for every query point `x` the value `f (x + y) + f y` differs from `lin u x` for at most
`2 * D` choices of `y`. -/
theorem card_selfCorrect_lin_ne (f : (ι → ZMod 2) → ZMod 2) (u : ι → ZMod 2) (D : ℕ)
    (hD : #{y : ι → ZMod 2 | f y ≠ lin u y} ≤ D) (x : ι → ZMod 2) :
    #{y : ι → ZMod 2 | f (x + y) + f y ≠ lin u x} ≤ 2 * D := by
  simpa only [CharTwo.sub_eq_add] using card_selfCorrect_ne f (lin u) (lin_add u) D hD x

/-- **Self-corrected queries to `g`.** If `g` disagrees with `linMat W` on at most `D`
matrices, then for every query matrix `X` the value `g (X + Y) + g Y` differs from
`linMat W X` for at most `2 * D` choices of `Y`. -/
theorem card_selfCorrect_linMat_ne (g : (ι → ι → ZMod 2) → ZMod 2) (W : ι → ι → ZMod 2) (D : ℕ)
    (hD : #{Y : ι → ι → ZMod 2 | g Y ≠ linMat W Y} ≤ D) (X : ι → ι → ZMod 2) :
    #{Y : ι → ι → ZMod 2 | g (X + Y) + g Y ≠ linMat W X} ≤ 2 * D := by
  simpa only [CharTwo.sub_eq_add] using card_selfCorrect_ne g (linMat W) (linMat_add W) D hD X

/-! ### The verifier with self-corrected queries -/

/-- The self-corrected value of `f` at `x` with shift `y`: `f (x + y) + f y`. -/
def selfCorrect {G : Type*} [Add G] (f : G → ZMod 2) (x y : G) : ZMod 2 := f (x + y) + f y

/-- The random shifts that self-correct the four queries of the two tests: two vectors for
the queries to `f` and two matrices for the queries to `g`. -/
abbrev Shift (ι : Type*) :=
  ((ι → ZMod 2) × (ι → ZMod 2)) × ((ι → ι → ZMod 2) × (ι → ι → ZMod 2))

/-- The verifier with self-corrected queries accepts the proof `(f, g)` on the random triple
`p = ((r, r'), s)` and the shifts `q`: the tensor test and the equation test, with every
query `f x` replaced by `f (x + y) + f y` for a fresh shift `y`, and the same for `g`. -/
def AcceptsSC (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (p : Rand ι κ) (q : Shift ι) : Prop :=
  selfCorrect f p.1.1 q.1.1 * selfCorrect f p.1.2 q.1.2 =
      selfCorrect g (fun i j => p.1.1 i * p.1.2 j) q.2.1 ∧
    selfCorrect g (fun i j => ∑ k, p.2 k * A k i j) q.2.2 = ∑ k, p.2 k * b k

instance (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (p : Rand ι κ) (q : Shift ι) :
    Decidable (AcceptsSC A b f g p q) :=
  inferInstanceAs (Decidable (selfCorrect f p.1.1 q.1.1 * selfCorrect f p.1.2 q.1.2 =
      selfCorrect g (fun i j => p.1.1 i * p.1.2 j) q.2.1 ∧
    selfCorrect g (fun i j => ∑ k, p.2 k * A k i j) q.2.2 = ∑ k, p.2 k * b k))

/-- With the shifts `q`, the four self-corrected queries at `x`, `x'`, `X`, `X'` return the
values of the linear proof `(lin u, linMat W)`. -/
def Corrects (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2) (u : ι → ZMod 2)
    (W : ι → ι → ZMod 2) (x x' : ι → ZMod 2) (X X' : ι → ι → ZMod 2) (q : Shift ι) : Prop :=
  selfCorrect f x q.1.1 = lin u x ∧ selfCorrect f x' q.1.2 = lin u x' ∧
    selfCorrect g X q.2.1 = linMat W X ∧ selfCorrect g X' q.2.2 = linMat W X'

instance (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2) (u : ι → ZMod 2)
    (W : ι → ι → ZMod 2) (x x' : ι → ZMod 2) (X X' : ι → ι → ZMod 2) (q : Shift ι) :
    Decidable (Corrects f g u W x x' X X' q) :=
  inferInstanceAs (Decidable (selfCorrect f x q.1.1 = lin u x ∧
    selfCorrect f x' q.1.2 = lin u x' ∧
    selfCorrect g X q.2.1 = linMat W X ∧ selfCorrect g X' q.2.2 = linMat W X'))

omit [DecidableEq ι] [DecidableEq κ] in
/-- When the four self-corrected queries are right, the verifier with self-corrected queries
decides on `(f, g)` as the plain verifier decides on the linear proof. -/
theorem acceptsSC_iff_of_corrects (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2) (u : ι → ZMod 2)
    (W : ι → ι → ZMod 2) (p : Rand ι κ) (q : Shift ι)
    (h : Corrects f g u W p.1.1 p.1.2 (fun i j => p.1.1 i * p.1.2 j)
      (fun i j => ∑ k, p.2 k * A k i j) q) :
    AcceptsSC A b f g p q ↔ Accepts A b (lin u) (linMat W) p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold AcceptsSC Accepts TensorTest EquationTest
  rw [h1, h2, h3, h4]

/-- Counting pairs by their first coordinate. -/
theorem card_filter_fst_le {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop)
    [DecidablePred P] (c : ℕ) (h : #{a : α | P a} ≤ c) :
    #{q : α × β | P q.1} ≤ c * Fintype.card β := by
  rw [← univ_product_univ, Finset.filter_product_left, Finset.card_product, card_univ]
  exact Nat.mul_le_mul_right _ h

/-- Counting pairs by their second coordinate. -/
theorem card_filter_snd_le {α β : Type*} [Fintype α] [Fintype β] (P : β → Prop)
    [DecidablePred P] (c : ℕ) (h : #{a : β | P a} ≤ c) :
    #{q : α × β | P q.2} ≤ Fintype.card α * c := by
  rw [← univ_product_univ, Finset.filter_product_right, Finset.card_product, card_univ]
  exact Nat.mul_le_mul_left _ h

/-- Counting pairs fibre by fibre. -/
theorem card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    #{q : α × β | P q.1 q.2} = ∑ a, #{y : β | P a y} := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

/-- **Union bound for the four self-corrected queries.** If `f` disagrees with `lin u` on at
most `Df` vectors and `g` disagrees with `linMat W` on at most `Dg` matrices, then for any four
query points all but a few of the shifts correct all four queries. -/
theorem card_not_corrects_le (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2)
    (u : ι → ZMod 2) (W : ι → ι → ZMod 2) (Df Dg : ℕ)
    (hf : #{y : ι → ZMod 2 | f y ≠ lin u y} ≤ Df)
    (hg : #{Y : ι → ι → ZMod 2 | g Y ≠ linMat W Y} ≤ Dg)
    (x x' : ι → ZMod 2) (X X' : ι → ι → ZMod 2) :
    #{q : Shift ι | ¬ Corrects f g u W x x' X X' q} ≤
      4 * Df * (Fintype.card (ι → ZMod 2) *
          (Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2))) +
        4 * Dg * (Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2) *
          Fintype.card (ι → ι → ZMod 2)) := by
  classical
  have h1 : #{q : Shift ι | selfCorrect f x q.1.1 ≠ lin u x} ≤
      2 * Df * Fintype.card (ι → ZMod 2) *
        Fintype.card ((ι → ι → ZMod 2) × (ι → ι → ZMod 2)) :=
    card_filter_fst_le (fun a : (ι → ZMod 2) × (ι → ZMod 2) => selfCorrect f x a.1 ≠ lin u x) _
      (card_filter_fst_le (fun y : ι → ZMod 2 => selfCorrect f x y ≠ lin u x) _
        (card_selfCorrect_lin_ne f u Df hf x))
  have h2 : #{q : Shift ι | selfCorrect f x' q.1.2 ≠ lin u x'} ≤
      Fintype.card (ι → ZMod 2) * (2 * Df) *
        Fintype.card ((ι → ι → ZMod 2) × (ι → ι → ZMod 2)) :=
    card_filter_fst_le (fun a : (ι → ZMod 2) × (ι → ZMod 2) => selfCorrect f x' a.2 ≠ lin u x') _
      (card_filter_snd_le (fun y : ι → ZMod 2 => selfCorrect f x' y ≠ lin u x') _
        (card_selfCorrect_lin_ne f u Df hf x'))
  have h3 : #{q : Shift ι | selfCorrect g X q.2.1 ≠ linMat W X} ≤
      Fintype.card ((ι → ZMod 2) × (ι → ZMod 2)) *
        (2 * Dg * Fintype.card (ι → ι → ZMod 2)) :=
    card_filter_snd_le
      (fun a : (ι → ι → ZMod 2) × (ι → ι → ZMod 2) => selfCorrect g X a.1 ≠ linMat W X) _
      (card_filter_fst_le (fun Y : ι → ι → ZMod 2 => selfCorrect g X Y ≠ linMat W X) _
        (card_selfCorrect_linMat_ne g W Dg hg X))
  have h4 : #{q : Shift ι | selfCorrect g X' q.2.2 ≠ linMat W X'} ≤
      Fintype.card ((ι → ZMod 2) × (ι → ZMod 2)) *
        (Fintype.card (ι → ι → ZMod 2) * (2 * Dg)) :=
    card_filter_snd_le
      (fun a : (ι → ι → ZMod 2) × (ι → ι → ZMod 2) => selfCorrect g X' a.2 ≠ linMat W X') _
      (card_filter_snd_le (fun Y : ι → ι → ZMod 2 => selfCorrect g X' Y ≠ linMat W X') _
        (card_selfCorrect_linMat_ne g W Dg hg X'))
  have hsub : (univ.filter fun q : Shift ι => ¬ Corrects f g u W x x' X X' q) ⊆
      (univ.filter fun q : Shift ι => selfCorrect f x q.1.1 ≠ lin u x) ∪
        (univ.filter fun q : Shift ι => selfCorrect f x' q.1.2 ≠ lin u x') ∪
        (univ.filter fun q : Shift ι => selfCorrect g X q.2.1 ≠ linMat W X) ∪
        (univ.filter fun q : Shift ι => selfCorrect g X' q.2.2 ≠ linMat W X') := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and, mem_union] at hq ⊢
    by_contra hcon
    simp only [not_or, not_not] at hcon
    exact hq ⟨hcon.1.1.1, hcon.1.1.2, hcon.1.2, hcon.2⟩
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  rw [Fintype.card_prod] at h1 h2 h3 h4
  refine hcard.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4).trans_eq ?_)
  ring

/-- **The verifier with self-corrected queries against a proof close to linear.** If `f`
disagrees with `lin u` on at most `Df` vectors and `g` with `linMat W` on at most `Dg`
matrices, the number of accepting pairs (random triple, shifts) is at most the number of
triples accepted on the linear proof times the number of shifts, plus an error term. -/
theorem card_acceptsSC_le (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2) (u : ι → ZMod 2)
    (W : ι → ι → ZMod 2) (Df Dg : ℕ)
    (hf : #{y : ι → ZMod 2 | f y ≠ lin u y} ≤ Df)
    (hg : #{Y : ι → ι → ZMod 2 | g Y ≠ linMat W Y} ≤ Dg) :
    #{pq : Rand ι κ × Shift ι | AcceptsSC A b f g pq.1 pq.2} ≤
      #{p : Rand ι κ | Accepts A b (lin u) (linMat W) p} * Fintype.card (Shift ι) +
        Fintype.card (Rand ι κ) *
          (4 * Df * (Fintype.card (ι → ZMod 2) *
              (Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2))) +
            4 * Dg * (Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2) *
              Fintype.card (ι → ι → ZMod 2))) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * Df * (Fintype.card (ι → ZMod 2) *
      (Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2))) +
    4 * Dg * (Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2) *
      Fintype.card (ι → ι → ZMod 2)) := ⟨_, rfl⟩
  rw [← hB, card_filter_prod_eq_sum fun (p : Rand ι κ) (q : Shift ι) => AcceptsSC A b f g p q]
  have hp : ∀ p : Rand ι κ, #{q : Shift ι | AcceptsSC A b f g p q} ≤
      (if Accepts A b (lin u) (linMat W) p then Fintype.card (Shift ι) else 0) + B := by
    intro p
    split_ifs with hacc
    · exact Nat.le_add_right_of_le ((Finset.card_filter_le _ _).trans_eq card_univ)
    · rw [zero_add, hB]
      refine (Finset.card_le_card fun q hq => ?_).trans
        (card_not_corrects_le f g u W Df Dg hf hg p.1.1 p.1.2 (fun i j => p.1.1 i * p.1.2 j)
          (fun i j => ∑ k, p.2 k * A k i j))
      rw [mem_filter] at hq ⊢
      exact ⟨mem_univ _, fun hc =>
        hacc ((acceptsSC_iff_of_corrects A b f g u W p q hc).mp hq.2)⟩
  refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, smul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul]

/-- **Soundness of the verifier with self-corrected queries.** If the system has no solution
and the proof `(f, g)` is close to some linear proof `(lin u, linMat W)` (each of `f`, `g`
disagrees with its linear function on at most a `1/64` fraction of its domain), then the
verifier with self-corrected queries accepts on at most seven eighths of its random choices
(triples and shifts). -/
theorem soundness_selfCorrect (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, IsSolution A b u) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (u : ι → ZMod 2) (W : ι → ι → ZMod 2)
    (hf : 64 * #{y : ι → ZMod 2 | f y ≠ lin u y} ≤ Fintype.card (ι → ZMod 2))
    (hg : 64 * #{Y : ι → ι → ZMod 2 | g Y ≠ linMat W Y} ≤ Fintype.card (ι → ι → ZMod 2)) :
    8 * #{pq : Rand ι κ × Shift ι | AcceptsSC A b f g pq.1 pq.2} ≤
      7 * Fintype.card (Rand ι κ × Shift ι) := by
  have h := card_acceptsSC_le A b f g u W _ _ le_rfl le_rfl
  have hs := soundness A b hno u W
  rw [← card_rand] at hs
  have hSh : Fintype.card (Shift ι) = Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2) *
      (Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2)) := by
    simp only [Fintype.card_prod]
  rw [Fintype.card_prod (Rand ι κ) (Shift ι)]
  rw [hSh] at h ⊢
  generalize #{pq : Rand ι κ × Shift ι | AcceptsSC A b f g pq.1 pq.2} = acc at h ⊢
  generalize #{p : Rand ι κ | Accepts A b (lin u) (linMat W) p} = a at h hs
  generalize Fintype.card (Rand ι κ) = R at h hs ⊢
  generalize #{y : ι → ZMod 2 | f y ≠ lin u y} = Df at h hf
  generalize #{Y : ι → ι → ZMod 2 | g Y ≠ linMat W Y} = Dg at h hg
  generalize Fintype.card (ι → ZMod 2) = P at h hf ⊢
  generalize Fintype.card (ι → ι → ZMod 2) = Q at h hg ⊢
  have hB1 : 64 * Df * (P * (Q * Q)) ≤ P * (P * (Q * Q)) := Nat.mul_le_mul_right _ hf
  have hB2 : 64 * Dg * (P * P * Q) ≤ Q * (P * P * Q) := Nat.mul_le_mul_right _ hg
  have hB : 8 * (4 * Df * (P * (Q * Q)) + 4 * Dg * (P * P * Q)) ≤ P * P * (Q * Q) := by
    nlinarith
  have hRB := Nat.mul_le_mul_left R hB
  have hRa := Nat.mul_le_mul_right (P * P * (Q * Q)) hs
  nlinarith

/-- **Soundness of the verifier with self-corrected queries, for proofs close to additive
functions.** The same as `soundness_selfCorrect`, with the two linear functions given as
arbitrary additive functions `Lf`, `Lg` (the form in which a linearity test delivers them). -/
theorem soundness_selfCorrect_additive (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, IsSolution A b u) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (Lf : (ι → ZMod 2) → ZMod 2)
    (Lg : (ι → ι → ZMod 2) → ZMod 2) (hLf : ∀ x y, Lf (x + y) = Lf x + Lf y)
    (hLg : ∀ X Y, Lg (X + Y) = Lg X + Lg Y)
    (hf : 64 * #{y : ι → ZMod 2 | f y ≠ Lf y} ≤ Fintype.card (ι → ZMod 2))
    (hg : 64 * #{Y : ι → ι → ZMod 2 | g Y ≠ Lg Y} ≤ Fintype.card (ι → ι → ZMod 2)) :
    8 * #{pq : Rand ι κ × Shift ι | AcceptsSC A b f g pq.1 pq.2} ≤
      7 * Fintype.card (Rand ι κ × Shift ι) := by
  obtain ⟨u, rfl⟩ := exists_lin_of_additive Lf hLf
  obtain ⟨W, rfl⟩ := exists_linMat_of_additive Lg hLg
  exact soundness_selfCorrect A b hno f g u W hf hg

omit [DecidableEq ι] in
/-- Self-correcting a linear function does nothing. -/
theorem selfCorrect_lin (u x y : ι → ZMod 2) : selfCorrect (lin u) x y = lin u x := by
  unfold selfCorrect
  rw [lin_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [DecidableEq ι] in
/-- Self-correcting a linear function on matrices does nothing. -/
theorem selfCorrect_linMat (W X Y : ι → ι → ZMod 2) :
    selfCorrect (linMat W) X Y = linMat W X := by
  unfold selfCorrect
  rw [linMat_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Completeness of the verifier with self-corrected queries.** If `u` is a solution, the
proof `(lin u, linMat (u ⊗ u))` is accepted for all random triples and all shifts. -/
theorem completeness_selfCorrect (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (hu : IsSolution A b u) (p : Rand ι κ) (q : Shift ι) :
    AcceptsSC A b (lin u) (linMat (tensor u)) p q := by
  unfold AcceptsSC
  rw [selfCorrect_lin, selfCorrect_lin, selfCorrect_linMat, selfCorrect_linMat]
  exact completeness A b u hu p.1.1 p.1.2 p.2

/-- The closeness hypotheses of `soundness_selfCorrect` hold for a proof that is exactly
linear, so that theorem is not vacuous. -/
theorem soundness_selfCorrect_lin (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, IsSolution A b u) (u : ι → ZMod 2) (W : ι → ι → ZMod 2) :
    8 * #{pq : Rand ι κ × Shift ι | AcceptsSC A b (lin u) (linMat W) pq.1 pq.2} ≤
      7 * Fintype.card (Rand ι κ × Shift ι) :=
  soundness_selfCorrect A b hno (lin u) (linMat W) u W (by simp) (by simp)

/-- A system without a solution exists (the single equation `0 = 1`), so the hypothesis of
the soundness theorems is satisfiable. -/
example : ¬ ∃ u : Fin 1 → ZMod 2,
    IsSolution (fun _ : Fin 1 => (0 : Fin 1 → Fin 1 → ZMod 2)) (fun _ => 1) u := by
  rintro ⟨u, hu⟩
  have h := hu 0
  simp at h

/-! ## Part 4: 3-CNF formulas as systems of quadratic equations -/

/-- An affine form over `ZMod 2`: coefficients and a constant term. -/
structure Aff (ι : Type*) where
  /-- the coefficients -/
  coeff : ι → ZMod 2
  /-- the constant term -/
  const : ZMod 2

/-- The value `∑ i, coeff i * u i + const` of an affine form at `u`. -/
def Aff.eval (a : Aff ι) (u : ι → ZMod 2) : ZMod 2 := ∑ i, a.coeff i * u i + a.const

/-- The coefficient matrix of the equation `a₁ * a₂ + a₃ = 0` between affine forms. Linear
terms sit on the diagonal, because `u i * u i = u i` in `ZMod 2`. -/
def prodMat (a₁ a₂ a₃ : Aff ι) : ι → ι → ZMod 2 := fun i j =>
  a₁.coeff i * a₂.coeff j +
    if i = j then a₂.const * a₁.coeff i + a₁.const * a₂.coeff i + a₃.coeff i else 0

/-- The right-hand side of the equation `a₁ * a₂ + a₃ = 0` between affine forms. -/
def prodRhs (a₁ a₂ a₃ : Aff ι) : ZMod 2 := a₁.const * a₂.const + a₃.const

/-- The quadratic form of `prodMat` plus `prodRhs` is `a₁ * a₂ + a₃`. -/
theorem prodMat_eval (a₁ a₂ a₃ : Aff ι) (u : ι → ZMod 2) :
    ∑ i, ∑ j, prodMat a₁ a₂ a₃ i j * u i * u j + prodRhs a₁ a₂ a₃ =
      a₁.eval u * a₂.eval u + a₃.eval u := by
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  have h1 : ∑ i, ∑ j, prodMat a₁ a₂ a₃ i j * u i * u j =
      (∑ i, a₁.coeff i * u i) * (∑ j, a₂.coeff j * u j) +
        ∑ i, (a₂.const * a₁.coeff i + a₁.const * a₂.coeff i + a₃.coeff i) * u i := by
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ j, prodMat a₁ a₂ a₃ i j * u i * u j =
        ∑ j, (a₁.coeff i * u i * (a₂.coeff j * u j) +
          if i = j then (a₂.const * a₁.coeff i + a₁.const * a₂.coeff i + a₃.coeff i) * u i
          else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold prodMat
      split_ifs with hij
      · subst hij
        linear_combination (a₂.const * a₁.coeff i + a₁.const * a₂.coeff i + a₃.coeff i) *
          (hsq (u i))
      · ring
    rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
  rw [h1]
  unfold Aff.eval prodRhs
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The equation with matrix `prodMat` and right-hand side `prodRhs` says `a₁ * a₂ + a₃ = 0`. -/
theorem prodMat_eq_prodRhs_iff (a₁ a₂ a₃ : Aff ι) (u : ι → ZMod 2) :
    ∑ i, ∑ j, prodMat a₁ a₂ a₃ i j * u i * u j = prodRhs a₁ a₂ a₃ ↔
      a₁.eval u * a₂.eval u + a₃.eval u = 0 := by
  rw [← prodMat_eval, CharTwo.add_eq_zero]

section CNF

open PvsNP.SAT

variable {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Fintype K] [DecidableEq K]

/-- The value `1 - l` of the `p`-th literal `l` of the clause `c` being false, as a function
of the `0/1` values `x` of the variables; it is `1` if the clause has no `p`-th literal. -/
def litVal (x : V → ZMod 2) (cl : Clause V) (p : ℕ) : ZMod 2 :=
  match cl[p]? with
  | some l => x l.1 + if l.2 then 1 else 0
  | none => 1

/-- The affine form computing `litVal`, over the variables `V` and auxiliary variables `K`. -/
def litForm (K : Type) [DecidableEq K] (cl : Clause V) (p : ℕ) : Aff (V ⊕ K) :=
  match cl[p]? with
  | some l => ⟨Pi.single (Sum.inl l.1) 1, if l.2 then 1 else 0⟩
  | none => ⟨0, 1⟩

/-- The auxiliary variable `k` as an affine form. -/
def auxForm (V : Type) [DecidableEq V] (k : K) : Aff (V ⊕ K) := ⟨Pi.single (Sum.inr k) 1, 0⟩

/-- The affine form `0`. -/
def zeroForm (ι : Type*) : Aff ι := ⟨0, 0⟩

/-- The affine form of a literal computes `litVal`. -/
theorem litForm_eval (cl : Clause V) (p : ℕ) (u : V ⊕ K → ZMod 2) :
    (litForm K cl p).eval u = litVal (fun v => u (Sum.inl v)) cl p := by
  unfold litForm litVal Aff.eval
  cases cl[p]? with
  | none => simp
  | some l => simp [Pi.single_apply]

/-- The affine form of an auxiliary variable computes that variable. -/
theorem auxForm_eval (k : K) (u : V ⊕ K → ZMod 2) : (auxForm V k).eval u = u (Sum.inr k) := by
  unfold auxForm Aff.eval
  simp [Pi.single_apply]

omit [DecidableEq ι] in
/-- The affine form `0` computes `0`. -/
theorem zeroForm_eval (u : ι → ZMod 2) : (zeroForm ι).eval u = 0 := by
  unfold zeroForm Aff.eval
  simp

omit [Fintype V] [DecidableEq V] in
/-- A literal form vanishes exactly when the literal exists and is satisfied. -/
theorem litVal_eq_zero_iff (a : V → Bool) (cl : Clause V) (p : ℕ) :
    litVal (fun v => if a v then 1 else 0) cl p = 0 ↔ ∃ l, cl[p]? = some l ∧ a l.1 = l.2 := by
  unfold litVal
  cases h : cl[p]? with
  | none => simp
  | some l =>
    simp only [Option.some.injEq, exists_eq_left']
    cases a l.1 <;> cases l.2 <;> decide

/-- The coefficient matrices of the system of a CNF: for the `k`-th clause with literals
`l₀, l₁, l₂` and fresh variable `y k`, the equations `(1 - l₀) * (1 - l₁) + y k = 0`
(index `Sum.inl k`) and `y k * (1 - l₂) = 0` (index `Sum.inr k`). -/
def cnfA (φ : CNF V) :
    Fin φ.length ⊕ Fin φ.length → V ⊕ Fin φ.length → V ⊕ Fin φ.length → ZMod 2
  | Sum.inl k => prodMat (litForm _ φ[k] 0) (litForm _ φ[k] 1) (auxForm V k)
  | Sum.inr k => prodMat (auxForm V k) (litForm _ φ[k] 2) (zeroForm _)

/-- The right-hand sides of the system of a CNF. -/
def cnfB (φ : CNF V) : Fin φ.length ⊕ Fin φ.length → ZMod 2
  | Sum.inl k => prodRhs (litForm (Fin φ.length) φ[k] 0) (litForm _ φ[k] 1) (auxForm V k)
  | Sum.inr k => prodRhs (auxForm V k) (litForm _ φ[k] 2) (zeroForm _)

/-- What the system of a CNF says about `u`. -/
theorem isSolution_cnf_iff (φ : CNF V) (u : V ⊕ Fin φ.length → ZMod 2) :
    IsSolution (cnfA φ) (cnfB φ) u ↔ ∀ k : Fin φ.length,
      litVal (fun v => u (Sum.inl v)) φ[k] 0 * litVal (fun v => u (Sum.inl v)) φ[k] 1 +
        u (Sum.inr k) = 0 ∧
      u (Sum.inr k) * litVal (fun v => u (Sum.inl v)) φ[k] 2 = 0 := by
  unfold IsSolution
  rw [Sum.forall, ← forall_and]
  refine forall_congr' fun k => and_congr ?_ ?_
  · change ∑ i, ∑ j, prodMat _ _ _ i j * u i * u j = prodRhs _ _ _ ↔ _
    rw [prodMat_eq_prodRhs_iff, litForm_eval, litForm_eval, auxForm_eval]
  · change ∑ i, ∑ j, prodMat _ _ _ i j * u i * u j = prodRhs _ _ _ ↔ _
    rw [prodMat_eq_prodRhs_iff, litForm_eval, auxForm_eval, zeroForm_eval, add_zero]

/-- A solution of the system of a CNF gives a satisfying assignment (for clauses of any
width). -/
theorem satisfiable_of_isSolution (φ : CNF V) (u : V ⊕ Fin φ.length → ZMod 2)
    (hu : IsSolution (cnfA φ) (cnfB φ) u) : Satisfiable φ := by
  rw [isSolution_cnf_iff] at hu
  refine ⟨fun v => decide (u (Sum.inl v) = 1), fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hx : (fun v => u (Sum.inl v)) =
      fun v => if decide (u (Sum.inl v) = 1) then 1 else 0 := by
    funext v
    have h01 : ∀ z : ZMod 2, z = if decide (z = 1) then 1 else 0 := by decide
    exact h01 _
  obtain ⟨h1, h2⟩ := hu ⟨k, hk⟩
  rw [CharTwo.add_eq_zero] at h1
  rw [← h1, hx] at h2
  have hmul : ∀ z₀ z₁ z₂ : ZMod 2, z₀ * z₁ * z₂ = 0 → z₀ = 0 ∨ z₁ = 0 ∨ z₂ = 0 := by decide
  have hlit : ∀ p, litVal (fun v => if decide (u (Sum.inl v) = 1) then 1 else 0) φ[k] p = 0 →
      satClause (fun v => decide (u (Sum.inl v) = 1)) φ[k] := by
    intro p hp
    obtain ⟨l, hl, hal⟩ := (litVal_eq_zero_iff _ _ p).mp hp
    exact ⟨l, List.mem_of_getElem? hl, hal⟩
  rcases hmul _ _ _ h2 with h | h | h
  · exact hlit 0 h
  · exact hlit 1 h
  · exact hlit 2 h

/-- A satisfying assignment of a CNF with at most three literals per clause gives a solution
of its system: the variables take their truth values and `y k = (1 - l₀) * (1 - l₁)`. -/
theorem exists_isSolution_of_satisfiable (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3)
    (hsat : Satisfiable φ) : ∃ u, IsSolution (cnfA φ) (cnfB φ) u := by
  obtain ⟨a, ha⟩ := hsat
  let x : V → ZMod 2 := fun v => if a v then 1 else 0
  refine ⟨Sum.elim x fun k => litVal x φ[k] 0 * litVal x φ[k] 1, ?_⟩
  rw [isSolution_cnf_iff]
  intro k
  change litVal x φ[k] 0 * litVal x φ[k] 1 + litVal x φ[k] 0 * litVal x φ[k] 1 = 0 ∧
    litVal x φ[k] 0 * litVal x φ[k] 1 * litVal x φ[k] 2 = 0
  refine ⟨CharTwo.add_self_eq_zero _, ?_⟩
  obtain ⟨l, hl, hal⟩ := ha φ[k] (List.getElem_mem k.isLt)
  obtain ⟨p, hp, hpl⟩ := List.getElem_of_mem hl
  have hp3 : p < 3 := lt_of_lt_of_le hp (h3 _ (List.getElem_mem k.isLt))
  have hzero : litVal x φ[k] p = 0 :=
    (litVal_eq_zero_iff a φ[k] p).mpr ⟨l, by rw [List.getElem?_eq_getElem hp, hpl], hal⟩
  interval_cases p
  · rw [hzero, zero_mul, zero_mul]
  · rw [hzero, mul_zero, zero_mul]
  · rw [hzero, mul_zero]

/-- **3-SAT reduces to quadratic equations.** A CNF whose clauses have at most three literals
is satisfiable exactly when its system of quadratic equations over `ZMod 2` has a solution. -/
theorem satisfiable_iff_exists_isSolution (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ ∃ u, IsSolution (cnfA φ) (cnfB φ) u :=
  ⟨exists_isSolution_of_satisfiable φ h3, fun ⟨u, hu⟩ => satisfiable_of_isSolution φ u hu⟩

omit [DecidableEq V] in
/-- The system of a CNF has one variable per variable of the CNF and one per clause. -/
theorem card_cnf_vars (φ : CNF V) :
    Fintype.card (V ⊕ Fin φ.length) = Fintype.card V + φ.length := by
  rw [Fintype.card_sum, Fintype.card_fin]

omit [Fintype V] [DecidableEq V] in
/-- The system of a CNF has two equations per clause. -/
theorem card_cnf_eqs (φ : CNF V) :
    Fintype.card (Fin φ.length ⊕ Fin φ.length) = 2 * φ.length := by
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

/-- **The two tests for 3-SAT, on linear proofs.** For a CNF with at most three literals per
clause: if it is satisfiable, some linear proof is accepted on every random triple; if it is
not, every linear proof is accepted on at most three quarters of the random triples. -/
theorem cnf_accepts_dichotomy (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (Satisfiable φ → ∃ u, ∀ p : Rand (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length),
      Accepts (cnfA φ) (cnfB φ) (lin u) (linMat (tensor u)) p) ∧
    (¬ Satisfiable φ → ∀ u W,
      4 * #{p : Rand (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length) |
        Accepts (cnfA φ) (cnfB φ) (lin u) (linMat W) p} ≤
      3 * Fintype.card (Rand (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))) := by
  obtain ⟨hc, hs⟩ := accepts_dichotomy (cnfA φ) (cnfB φ)
  exact ⟨fun hsat => hc (exists_isSolution_of_satisfiable φ h3 hsat),
    fun hunsat => hs fun ⟨u, hu⟩ => hunsat (satisfiable_of_isSolution φ u hu)⟩

end CNF

end PvsNP.QuadPCP
