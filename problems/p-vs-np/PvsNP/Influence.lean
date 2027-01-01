import Mathlib
import PvsNP.Query
import PvsNP.Sensitivity

/-!
# Influences of Boolean functions: Fourier analysis in the query model

Fourier analysis on the cube `{0,1}ⁿ`, and what it says about influences, degree and decision
trees.

## Setting

Inputs are `x : Fin n → Bool`, as in `PvsNP.Query` and `PvsNP.Sens`; functions are
`f : (Fin n → Bool) → ℚ`. `sg b` is the sign of a bit (`false ↦ 1`, `true ↦ -1`),
`chi S x = ∏ i ∈ S, sg (x i)` the character of `S : Finset (Fin n)`, `Ex f` the average of `f`
and `hat f S = Ex (f * chi S)` the Fourier coefficient. A Boolean function
`g : (Fin n → Bool) → Bool` is studied through its `±1` version `pm g`; `IsSign f` says that
`f` is `±1`-valued. `flipAt x i` flips bit `i`. The integer-valued Fourier transform of
`PvsNP.BLR` (for `ZMod 2`-valued functions on `Fin n → ZMod 2`) is not reused, because
rational-valued functions (derivatives) on Boolean inputs (decision trees) are needed here.

## Part 1: influence, variance, degree

* `fourier_expansion`, `plancherel`, `parseval`, `hat_sum_chi` (uniqueness).
* `Inf i f = E[((f x - f (x ⊕ eᵢ)) / 2)²]`, which for `±1`-valued `f` is the probability that
  flipping bit `i` changes `f` (`IsSign.Inf_eq_card`, `Inf_pm`); `totalInf f = ∑ i, Inf i f`;
  `Var f = E[f²] - E[f]²`.
* `Inf_eq : Inf i f = ∑_{S ∋ i} f̂(S)²`, `totalInf_eq : I f = ∑ S, |S| * f̂(S)²`,
  `Var_eq : Var f = ∑_{S ≠ ∅} f̂(S)²`, `IsSign.Var_eq : Var f = 1 - f̂(∅)²`.
* `poincare : Var f ≤ totalInf f`, with equality exactly when all Fourier weight is on sets
  of size at most `1` (`poincare_eq_iff`).
* Degree: `DegLE d f` (all coefficients on sets larger than `d` vanish), `fdeg f` (the largest
  size of a set with nonzero coefficient), `degLE_iff`. `totalInf_le_deg_mul_Var`,
  `IsSign.totalInf_le_deg`, `IsSign.totalInf_le_fdeg`: `I f ≤ deg f`.
* Comparison with `PvsNP.Sens`: `totalInf_pm` (total influence is the average of the
  sensitivity `Sens.s`), `totalInf_le_sMax`, `degLE_deg` (the Fourier degree is at most the
  polynomial degree `Sens.deg`), `totalInf_le_deg`, `totalInf_le_D`.
* `edge_isoperimetric`: for a set `A` of vertices of the cube with `e` edges leaving it,
  `2 * |A| * (2ⁿ - |A|) ≤ 2ⁿ * e` (the Poincaré inequality for the indicator of `A`).

## Part 2: few relevant variables

* `schwartz_zippel`: a function of Fourier degree at most `d` that is not identically zero is
  nonzero on at least `2 ^ (n - d)` points. Proof by induction on `d`: the derivative in a
  direction where the function is not constant has degree at most `d - 1`, and every point
  where the derivative is nonzero has an endpoint of its edge where the function is nonzero.
* `IsSign.card_relevant_le`, `nisan_szegedy_junta`, `nisan_szegedy` (Nisan–Szegedy): a
  Boolean function of degree `d` has at most `d * 2 ^ (d - 1)` relevant variables, and it
  depends only on these. Each relevant variable has influence at least `2 ^ (-(d - 1))` by
  Schwartz–Zippel applied to the derivative, and the total influence is at most `d`.

## Part 3: decision trees

For a decision tree `t : DTree n` with depth `d` and `L = leaves t` leaves, and
`f = pm t.eval`:
* `degLE_tree` (Fourier degree at most `d`), `gran_tree` (`2 ^ d * f̂(S)` is an integer),
  `specNorm_tree` (`∑ S, |f̂(S)| ≤ L`), `card_supp_tree` and `card_supp_tree_le` (at most
  `L * 2 ^ d ≤ 4 ^ d` nonzero coefficients), `totalInf_tree` (`I f ≤ d`). All by induction on
  the tree from `hat_query`: a query of `i` with subtrees `F₀`, `F₁` computes
  `(F₀ + F₁) / 2 + χ_{i} * (F₀ - F₁) / 2`.
* `IsSign.weight_large_ge`, `card_large_coeffs`, `tree_concentration` (Kushilevitz–Mansour
  flavour): the coefficients with `|f̂(S)| ≥ ε / ‖f̂‖₁` carry Fourier weight at least `1 - ε`
  and there are at most `‖f̂‖₁² / ε` of them; for a tree, `‖f̂‖₁` can be replaced by `L`.

## Part 4: the OSSS inequality

* `osss : Var (pm t.eval) ≤ ∑ i, delta t i * Inf i (pm t.eval)`, where `delta t i` is the
  probability that `t` queries variable `i` on a uniform input (O'Donnell, Saks, Schramm,
  Servedio), and its two-function form `osss_cov`. Corollaries: `osss_max`
  (`Var ≤ depth * max influence`) and `exists_influential` (some variable has influence at
  least `Var g / D(g)`). Also `totalInf_le_sum_delta`.
* Proof: the hybrid argument. For independent uniform `x`, `y` let the hybrid `hyb` be `y`
  with the coordinates queried on `x` replaced by those of `x`. The tree gives the same answer
  on the hybrid as on `x` (`eval_hyb`), the hybrid is uniform (`sum_hyb`), and passing from
  `y` to the hybrid one query at a time costs the influence of the queried variable
  (`hybrid_bound`). Both are proved by induction on the tree for `x` ranging over a subcube
  `cube K ρ`, where queries of already fixed coordinates are free; this also covers trees
  that query a variable twice.

## What is not proved

The KKL theorem (every balanced function has a variable of influence `Ω(log n / n)`), which
needs hypercontractivity, is not proved, and neither is Friedgut's junta theorem. The
edge-isoperimetric inequality is the Poincaré form, not the sharp one. Only the inequality
"Fourier degree ≤ `Sens.deg`" is shown, not the equality. The Nisan–Szegedy bound is the
original `d * 2 ^ (d - 1)`, not the later improvements. No learning algorithm is formalised.
Everything here is about the decision tree (query) model; nothing concerns circuits, Turing
machines, or P versus NP.
-/

namespace PvsNP.Influence

open Finset
open scoped symmDiff

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## Signs, flips and characters -/

/-- The sign of a bit: `false ↦ 1`, `true ↦ -1`. -/
def sg (b : Bool) : ℚ := if b then -1 else 1

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

theorem sg_eq_or (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

theorem sg_injective : Function.Injective sg := by
  intro a b h
  cases a <;> cases b <;> simp [sg] at h ⊢ <;> linarith

/-- The input `x` with bit `i` flipped. -/
def flipAt (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := fun j => if j = i then !x j else x j

theorem flipAt_same (x : Fin n → Bool) (i : Fin n) : flipAt x i i = !x i := by simp [flipAt]

theorem flipAt_ne (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) : flipAt x i j = x j := by
  simp [flipAt, h]

theorem flipAt_flipAt (x : Fin n → Bool) (i : Fin n) : flipAt (flipAt x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

theorem flipAt_ne_self (x : Fin n → Bool) (i : Fin n) : flipAt x i ≠ x := by
  intro h
  have := congrFun h i
  rw [flipAt_same] at this
  cases hx : x i <;> simp [hx] at this

/-- `flipAt` is the single-position case of the block flip of `PvsNP.Sens`. -/
theorem flipAt_eq_sens (x : Fin n → Bool) (i : Fin n) : flipAt x i = Sens.flip x {i} := by
  funext j
  simp [flipAt, Sens.flip]

/-- Flipping bit `i`, as a permutation of the cube. -/
def flipEquiv (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := flipAt x i
  invFun x := flipAt x i
  left_inv x := flipAt_flipAt x i
  right_inv x := flipAt_flipAt x i

/-- Sums over the cube are invariant under flipping a bit. -/
theorem sum_flipAt {M : Type*} [AddCommMonoid M] (i : Fin n) (φ : (Fin n → Bool) → M) :
    ∑ x, φ (flipAt x i) = ∑ x, φ x :=
  Equiv.sum_comp (flipEquiv i) φ

/-- The character (parity function) `χ_S x = ∏ i ∈ S, (-1) ^ (x i)`. -/
def chi (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ := ∏ i ∈ S, sg (x i)

theorem chi_empty (x : Fin n → Bool) : chi ∅ x = 1 := prod_empty

theorem chi_singleton (i : Fin n) (x : Fin n → Bool) : chi {i} x = sg (x i) :=
  prod_singleton _ _

theorem chi_mul_self (S : Finset (Fin n)) (x : Fin n → Bool) : chi S x * chi S x = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => sg_mul_self _

theorem chi_ne_zero (S : Finset (Fin n)) (x : Fin n → Bool) : chi S x ≠ 0 := by
  intro h
  have := chi_mul_self S x
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem chi_eq_prod_univ (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = ∏ i, if i ∈ S then sg (x i) else 1 := by
  rw [prod_ite_mem, univ_inter, chi]

/-- The product of two characters is the character of the symmetric difference. -/
theorem chi_mul (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (S ∆ T) x := by
  simp only [chi_eq_prod_univ, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [mem_symmDiff, hS, hT, sg_mul_self]

/-- Flipping bit `i` negates exactly the characters `χ_S` with `i ∈ S`. -/
theorem chi_flipAt (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    chi S (flipAt x i) = if i ∈ S then -chi S x else chi S x := by
  split_ifs with hi
  · rw [chi, chi, ← mul_prod_erase S _ hi, ← mul_prod_erase S _ hi, flipAt_same, sg_not,
      neg_mul]
    congr 2
    refine prod_congr rfl fun j hj => ?_
    rw [flipAt_ne x (ne_of_mem_erase hj)]
  · refine prod_congr rfl fun j hj => ?_
    rw [flipAt_ne x (fun h : j = i => hi (h ▸ hj))]

/-! ## Averages and Fourier coefficients -/

/-- The average of `f` over the cube `{0,1}ⁿ`. -/
def Ex (f : (Fin n → Bool) → ℚ) : ℚ := (∑ x, f x) / 2 ^ n

/-- The Fourier coefficient `f̂(S) = E_x [f x * χ_S x]`. -/
def hat (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) : ℚ := Ex fun x => f x * chi S x

theorem card_cube : (Fintype.card (Fin n → Bool) : ℚ) = 2 ^ n := by simp

theorem Ex_const (c : ℚ) : Ex (fun _ : Fin n → Bool => c) = c := by
  simp [Ex]

theorem Ex_add (f g : (Fin n → Bool) → ℚ) : Ex (fun x => f x + g x) = Ex f + Ex g := by
  simp only [Ex, sum_add_distrib, add_div]

theorem Ex_sub (f g : (Fin n → Bool) → ℚ) : Ex (fun x => f x - g x) = Ex f - Ex g := by
  simp only [Ex, sum_sub_distrib, sub_div]

theorem Ex_const_mul (c : ℚ) (f : (Fin n → Bool) → ℚ) : Ex (fun x => c * f x) = c * Ex f := by
  simp only [Ex, ← mul_sum, mul_div_assoc]

theorem Ex_sum {κ : Type*} (s : Finset κ) (F : κ → (Fin n → Bool) → ℚ) :
    Ex (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, Ex (F a) := by
  simp only [Ex]
  rw [sum_comm, sum_div]

theorem Ex_nonneg {f : (Fin n → Bool) → ℚ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ Ex f :=
  div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

theorem Ex_le_Ex {f g : (Fin n → Bool) → ℚ} (h : ∀ x, f x ≤ g x) : Ex f ≤ Ex g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

/-- The average is invariant under flipping a bit of the argument. -/
theorem Ex_flipAt (i : Fin n) (f : (Fin n → Bool) → ℚ) : Ex (fun x => f (flipAt x i)) = Ex f := by
  simp only [Ex, sum_flipAt i f]

/-- The average of an indicator is the density of the set. -/
theorem Ex_indicator (p : (Fin n → Bool) → Prop) [DecidablePred p] :
    Ex (fun x => if p x then 1 else 0) = (#{x | p x} : ℚ) / 2 ^ n := by
  simp only [Ex, sum_boole]

theorem hat_add (f g : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => f x + g x) S = hat f S + hat g S := by
  simp only [hat, add_mul, Ex_add]

theorem hat_sub (f g : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => f x - g x) S = hat f S - hat g S := by
  simp only [hat, sub_mul, Ex_sub]

theorem hat_const_mul (c : ℚ) (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => c * f x) S = c * hat f S := by
  simp only [hat, mul_assoc, Ex_const_mul]

theorem hat_div (f : (Fin n → Bool) → ℚ) (c : ℚ) (S : Finset (Fin n)) :
    hat (fun x => f x / c) S = hat f S / c := by
  have h : (fun x => f x / c) = fun x => c⁻¹ * f x := by
    funext x
    rw [div_eq_inv_mul]
  rw [h, hat_const_mul, div_eq_inv_mul]

theorem hat_sum {κ : Type*} (s : Finset κ) (F : κ → (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => ∑ a ∈ s, F a x) S = ∑ a ∈ s, hat (F a) S := by
  simp only [hat, sum_mul, Ex_sum]

theorem hat_empty (f : (Fin n → Bool) → ℚ) : hat f ∅ = Ex f := by
  simp only [hat, chi_empty, mul_one]

/-- Orthogonality of characters, part 1: a nontrivial character sums to zero. -/
theorem sum_chi (S : Finset (Fin n)) : ∑ x, chi S x = if S = ∅ then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp only [chi_empty, sum_const, card_univ, nsmul_eq_mul, mul_one, card_cube]
  · obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp h
    have h1 : ∑ x, chi S (flipAt x i) = ∑ x, chi S x := sum_flipAt i _
    simp only [chi_flipAt, hi, ↓reduceIte, sum_neg_distrib] at h1
    linarith

/-- Orthogonality of characters. -/
theorem sum_chi_mul_chi (S T : Finset (Fin n)) :
    ∑ x, chi S x * chi T x = if S = T then 2 ^ n else 0 := by
  simp only [chi_mul, sum_chi, symmDiff_eq_empty]

/-- The Fourier coefficients of a character. -/
theorem hat_chi (T S : Finset (Fin n)) : hat (chi T) S = if S = T then 1 else 0 := by
  simp only [hat, Ex, sum_chi_mul_chi]
  by_cases h : S = T
  · subst h
    simp
  · have h' : ¬T = S := fun e => h e.symm
    simp [h, h']

/-- Dual orthogonality: summing over all characters detects equality of points. -/
theorem sum_chi_dual (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then 2 ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, sg (x i) * sg (y i) := fun S => by
    rw [chi, chi, prod_mul_distrib]
  simp only [h1]
  rw [← powerset_univ, ← prod_one_add]
  split_ifs with h
  · subst h
    simp only [sg_mul_self]
    rw [prod_const, card_univ, Fintype.card_fin]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact h (funext fun i => by_contra fun hne => hc ⟨i, hne⟩)
    refine prod_eq_zero (mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sg]

/-- **Fourier expansion.** Every function on the cube is the sum of its Fourier coefficients
times the characters. -/
theorem fourier_expansion (f : (Fin n → Bool) → ℚ) (x : Fin n → Bool) :
    f x = ∑ S, hat f S * chi S x := by
  have h1 : ∑ S, hat f S * chi S x = (∑ y, f y * ∑ S, chi S y * chi S x) / 2 ^ n := by
    simp only [hat, Ex, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun S _ => by ring
  rw [h1]
  simp only [sum_chi_dual, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

/-- A function is determined by its Fourier coefficients. -/
theorem eq_zero_of_hat_eq_zero {f : (Fin n → Bool) → ℚ} (h : ∀ S, hat f S = 0)
    (x : Fin n → Bool) : f x = 0 := by
  rw [fourier_expansion f x]
  exact sum_eq_zero fun S _ => by rw [h S, zero_mul]

/-- Uniqueness of the Fourier expansion: the coefficients of `∑ T, c T * χ_T` are `c`. -/
theorem hat_sum_chi (c : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => ∑ T, c T * chi T x) S = c S := by
  rw [hat_sum]
  simp only [hat_const_mul, hat_chi, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ↓reduceIte]

/-- **Plancherel.** `E[f g] = ∑ S, f̂(S) ĝ(S)`. -/
theorem plancherel (f g : (Fin n → Bool) → ℚ) :
    Ex (fun x => f x * g x) = ∑ S, hat f S * hat g S := by
  have h1 : (fun x => f x * g x) = fun x => ∑ S, hat g S * (f x * chi S x) := by
    funext x
    conv_lhs => rw [fourier_expansion g x]
    rw [mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [h1, Ex_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Ex_const_mul, mul_comm]
  rfl

/-- **Parseval.** `E[f²] = ∑ S, f̂(S)²`. -/
theorem parseval (f : (Fin n → Bool) → ℚ) : Ex (fun x => f x ^ 2) = ∑ S, hat f S ^ 2 := by
  simp only [sq]
  exact plancherel f f

/-! ## Influence, total influence, variance -/

/-- The discrete derivative `x ↦ (f x - f (x ⊕ eᵢ)) / 2`. -/
def dflip (i : Fin n) (f : (Fin n → Bool) → ℚ) : (Fin n → Bool) → ℚ :=
  fun x => (f x - f (flipAt x i)) / 2

theorem hat_comp_flipAt (i : Fin n) (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => f (flipAt x i)) S = if i ∈ S then -hat f S else hat f S := by
  have h : hat (fun x => f (flipAt x i)) S = Ex (fun x => f x * chi S (flipAt x i)) := by
    unfold hat
    rw [← Ex_flipAt i (fun x => f x * chi S (flipAt x i))]
    simp only [flipAt_flipAt]
  rw [h]
  split_ifs with hi
  · have h2 : (fun x => f x * chi S (flipAt x i)) = fun x => (-1) * (f x * chi S x) := by
      funext x
      rw [chi_flipAt]
      simp only [hi, ↓reduceIte]
      ring
    rw [h2, Ex_const_mul, neg_one_mul]
    rfl
  · have h2 : (fun x => f x * chi S (flipAt x i)) = fun x => f x * chi S x := by
      funext x
      rw [chi_flipAt]
      simp only [hi, ↓reduceIte]
    rw [h2]
    rfl

/-- The derivative in direction `i` keeps exactly the Fourier coefficients on sets containing
`i`. -/
theorem hat_dflip (i : Fin n) (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (dflip i f) S = if i ∈ S then hat f S else 0 := by
  unfold dflip
  rw [hat_div, hat_sub, hat_comp_flipAt]
  split_ifs <;> ring

/-- The influence of coordinate `i` on `f`: the mean square of the derivative,
`E[((f x - f (x ⊕ eᵢ)) / 2)²]`. For a `±1`-valued `f` this is the probability that flipping
bit `i` changes `f` (`IsSign.Inf_eq_card`). -/
def Inf (i : Fin n) (f : (Fin n → Bool) → ℚ) : ℚ := Ex fun x => dflip i f x ^ 2

/-- The total influence `I f = ∑ i, Inf i f`. -/
def totalInf (f : (Fin n → Bool) → ℚ) : ℚ := ∑ i, Inf i f

/-- The variance `E[f²] - E[f]²`. -/
def Var (f : (Fin n → Bool) → ℚ) : ℚ := Ex (fun x => f x ^ 2) - Ex f ^ 2

theorem Inf_nonneg (i : Fin n) (f : (Fin n → Bool) → ℚ) : 0 ≤ Inf i f :=
  Ex_nonneg fun _ => sq_nonneg _

/-- **Influence in terms of the Fourier coefficients**: `Inf i f = ∑_{S ∋ i} f̂(S)²`. -/
theorem Inf_eq (i : Fin n) (f : (Fin n → Bool) → ℚ) :
    Inf i f = ∑ S with i ∈ S, hat f S ^ 2 := by
  rw [Inf, parseval, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [hat_dflip]
  split_ifs <;> simp

/-- **Total influence in terms of the Fourier coefficients**: `I f = ∑ S, |S| * f̂(S)²`. -/
theorem totalInf_eq (f : (Fin n → Bool) → ℚ) : totalInf f = ∑ S, (#S : ℚ) * hat f S ^ 2 := by
  simp only [totalInf, Inf_eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]

/-- **Variance in terms of the Fourier coefficients**: `Var f = ∑_{S ≠ ∅} f̂(S)²`. -/
theorem Var_eq (f : (Fin n → Bool) → ℚ) : Var f = ∑ S with S ≠ ∅, hat f S ^ 2 := by
  rw [Var, parseval, ← hat_empty, filter_ne', ← add_sum_erase univ _ (mem_univ ∅)]
  ring

theorem Var_nonneg (f : (Fin n → Bool) → ℚ) : 0 ≤ Var f := by
  rw [Var_eq]
  exact sum_nonneg fun S _ => sq_nonneg _

/-- **Poincaré inequality**: `Var f ≤ I f`. -/
theorem poincare (f : (Fin n → Bool) → ℚ) : Var f ≤ totalInf f := by
  rw [Var_eq, totalInf_eq, sum_filter]
  refine sum_le_sum fun S _ => ?_
  split_ifs with h
  · have h1 : (1 : ℚ) ≤ #S := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h)
    nlinarith [sq_nonneg (hat f S)]
  · positivity

/-- **Equality in the Poincaré inequality** holds exactly when all Fourier weight is on the
levels `0` and `1`. -/
theorem poincare_eq_iff (f : (Fin n → Bool) → ℚ) :
    Var f = totalInf f ↔ ∀ S : Finset (Fin n), 2 ≤ #S → hat f S = 0 := by
  rw [Var_eq, totalInf_eq, sum_filter]
  have hle : ∀ S ∈ (univ : Finset (Finset (Fin n))),
      (if S ≠ ∅ then hat f S ^ 2 else 0) ≤ (#S : ℚ) * hat f S ^ 2 := by
    intro S _
    split_ifs with h
    · have h1 : (1 : ℚ) ≤ #S := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h)
      nlinarith [sq_nonneg (hat f S)]
    · positivity
  rw [sum_eq_sum_iff_of_le hle]
  constructor
  · intro h S hS
    have h1 := h S (mem_univ S)
    have hne : S ≠ ∅ := by
      rintro rfl
      simp at hS
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    have h2 : (2 : ℚ) ≤ #S := by exact_mod_cast hS
    have h3 : hat f S ^ 2 = 0 := by nlinarith [sq_nonneg (hat f S)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  · intro h S _
    by_cases hS : 2 ≤ #S
    · rw [h S hS]
      simp
    · by_cases he : S = ∅
      · subst he
        simp
      · have h1 : #S = 1 := by
          have := card_pos.mpr (ne_empty_iff_nonempty.mp he)
          omega
        simp [he, h1]

/-! ## Fourier degree -/

/-- `f` has Fourier degree at most `d`: every coefficient on a set of more than `d` elements
vanishes. Equivalently `f` is a multilinear polynomial of degree at most `d` in the signs. -/
def DegLE (d : ℕ) (f : (Fin n → Bool) → ℚ) : Prop := ∀ S : Finset (Fin n), d < #S → hat f S = 0

/-- The Fourier degree of `f`: the largest size of a set with nonzero Fourier coefficient
(and `0` for the zero function). -/
def fdeg (f : (Fin n → Bool) → ℚ) : ℕ := (univ.filter fun S => hat f S ≠ 0).sup card

theorem degLE_iff {d : ℕ} {f : (Fin n → Bool) → ℚ} : DegLE d f ↔ fdeg f ≤ d := by
  unfold DegLE fdeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS
    by_contra hc
    exact (mem_filter.mp hS).2 (h S (not_le.mp hc))
  · intro h S hS
    by_contra hc
    exact absurd (h S (mem_filter.mpr ⟨mem_univ S, hc⟩)) (not_le.mpr hS)

theorem degLE_fdeg (f : (Fin n → Bool) → ℚ) : DegLE (fdeg f) f := degLE_iff.mpr le_rfl

theorem DegLE.mono {d e : ℕ} {f : (Fin n → Bool) → ℚ} (h : DegLE d f) (hde : d ≤ e) :
    DegLE e f := fun S hS => h S (lt_of_le_of_lt hde hS)

/-- Every function on `n` bits has Fourier degree at most `n`. -/
theorem degLE_n (f : (Fin n → Bool) → ℚ) : DegLE n f := by
  intro S hS
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  omega

theorem fdeg_le_n (f : (Fin n → Bool) → ℚ) : fdeg f ≤ n := degLE_iff.mp (degLE_n f)

/-- **Total influence versus degree**: `I f ≤ d * Var f` when `f` has Fourier degree at most
`d`. -/
theorem totalInf_le_deg_mul_Var {d : ℕ} {f : (Fin n → Bool) → ℚ} (h : DegLE d f) :
    totalInf f ≤ d * Var f := by
  rw [totalInf_eq, Var_eq, sum_filter, mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases hS : d < #S
  · rw [h S hS]
    simp
  · by_cases he : S = ∅
    · subst he
      simp
    · have h1 : (#S : ℚ) ≤ d := by exact_mod_cast not_lt.mp hS
      simp only [he, ne_eq, not_false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-! ## `±1`-valued functions -/

/-- `f` takes only the values `1` and `-1`. -/
def IsSign (f : (Fin n → Bool) → ℚ) : Prop := ∀ x, f x = 1 ∨ f x = -1

/-- The `±1`-valued version of a Boolean function: `false ↦ 1`, `true ↦ -1`. -/
def pm (g : (Fin n → Bool) → Bool) : (Fin n → Bool) → ℚ := fun x => sg (g x)

theorem isSign_pm (g : (Fin n → Bool) → Bool) : IsSign (pm g) := fun x => sg_eq_or (g x)

theorem pm_eq_iff (g : (Fin n → Bool) → Bool) (x y : Fin n → Bool) :
    pm g x = pm g y ↔ g x = g y :=
  sg_injective.eq_iff

variable {f : (Fin n → Bool) → ℚ}

theorem IsSign.sq (hf : IsSign f) (x : Fin n → Bool) : f x ^ 2 = 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- **Parseval for `±1`-valued functions**: the squared Fourier coefficients sum to `1`. -/
theorem IsSign.parseval (hf : IsSign f) : ∑ S, hat f S ^ 2 = 1 := by
  rw [← Influence.parseval]
  simp only [hf.sq, Ex_const]

theorem IsSign.Var_eq (hf : IsSign f) : Var f = 1 - hat f ∅ ^ 2 := by
  rw [Var, hat_empty]
  simp only [hf.sq, Ex_const]

theorem IsSign.Var_le_one (hf : IsSign f) : Var f ≤ 1 := by
  rw [hf.Var_eq]
  nlinarith [sq_nonneg (hat f ∅)]

theorem IsSign.dflip_sq (hf : IsSign f) (i : Fin n) (x : Fin n → Bool) :
    dflip i f x ^ 2 = if f (flipAt x i) ≠ f x then 1 else 0 := by
  unfold dflip
  rcases hf x with h | h <;> rcases hf (flipAt x i) with h' | h' <;> rw [h, h'] <;> norm_num

/-- For a `±1`-valued function, the influence of `i` is the probability that flipping bit `i`
changes the value. -/
theorem IsSign.Inf_eq_card (hf : IsSign f) (i : Fin n) :
    Inf i f = (#{x | f (flipAt x i) ≠ f x} : ℚ) / 2 ^ n := by
  rw [Inf]
  simp only [hf.dflip_sq]
  exact Ex_indicator _

/-- **Total influence is at most the degree**, for `±1`-valued functions. -/
theorem IsSign.totalInf_le_deg (hf : IsSign f) {d : ℕ} (h : DegLE d f) : totalInf f ≤ d := by
  have h1 := totalInf_le_deg_mul_Var h
  have h2 := hf.Var_le_one
  have h3 : (0 : ℚ) ≤ d := by positivity
  nlinarith

/-- **Total influence is at most the Fourier degree** `fdeg f`, the largest `|S|` with
`f̂(S) ≠ 0`, for `±1`-valued functions. -/
theorem IsSign.totalInf_le_fdeg (hf : IsSign f) : totalInf f ≤ fdeg f :=
  hf.totalInf_le_deg (degLE_fdeg f)

/-! ## Total influence is average sensitivity -/

theorem Inf_pm (g : (Fin n → Bool) → Bool) (i : Fin n) :
    Inf i (pm g) = (#{x | g (flipAt x i) ≠ g x} : ℚ) / 2 ^ n := by
  have h : ({x | pm g (flipAt x i) ≠ pm g x} : Finset (Fin n → Bool))
      = ({x | g (flipAt x i) ≠ g x} : Finset (Fin n → Bool)) :=
    filter_congr fun x _ => not_congr (pm_eq_iff g _ _)
  rw [(isSign_pm g).Inf_eq_card, h]

/-- The sensitivity of `PvsNP.Sens` as a sum of indicators. -/
theorem s_eq_sum (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (Sens.s g x : ℚ) = ∑ i, if g (flipAt x i) ≠ g x then 1 else 0 := by
  have h : ({i | Sens.Sensitive g x {i}} : Finset (Fin n))
      = ({i | g (flipAt x i) ≠ g x} : Finset (Fin n)) :=
    filter_congr fun i _ => by simp only [Sens.Sensitive, flipAt_eq_sens]
  rw [sum_boole, Sens.s, h]

/-- **Total influence is the average sensitivity** (in the sense of `PvsNP.Sens.s`). -/
theorem totalInf_pm (g : (Fin n → Bool) → Bool) :
    totalInf (pm g) = Ex fun x => (Sens.s g x : ℚ) := by
  have h : ∀ i, Inf i (pm g) = Ex (fun x => if g (flipAt x i) ≠ g x then 1 else 0) := fun i => by
    rw [Inf_pm, Ex_indicator]
  simp only [totalInf, h, s_eq_sum]
  rw [Ex_sum]

/-- **Total influence is at most the maximum sensitivity** `PvsNP.Sens.sMax`. -/
theorem totalInf_le_sMax (g : (Fin n → Bool) → Bool) : totalInf (pm g) ≤ Sens.sMax g := by
  rw [totalInf_pm, ← Ex_const (n := n) (Sens.sMax g : ℚ)]
  exact Ex_le_Ex fun x => by exact_mod_cast Sens.s_le_sMax g x

/-! ## The edge-isoperimetric inequality -/

theorem card_pairs_eq_sum (P : (Fin n → Bool) → Fin n → Prop) [∀ x i, Decidable (P x i)] :
    #{p : (Fin n → Bool) × Fin n | P p.1 p.2} = ∑ i, #{x | P x i} := by
  simp only [card_filter]
  rw [Fintype.sum_prod_type, sum_comm]

theorem Ex_pm_mem (A : Finset (Fin n → Bool)) :
    Ex (pm fun x => decide (x ∈ A)) = 1 - 2 * (#A : ℚ) / 2 ^ n := by
  have h : pm (fun x => decide (x ∈ A)) = fun x => 1 - 2 * (if x ∈ A then (1 : ℚ) else 0) := by
    funext x
    by_cases hx : x ∈ A <;> simp [pm, sg, hx]
    norm_num
  rw [h, Ex_sub, Ex_const, Ex_const_mul, Ex_indicator, filter_mem_eq_inter, univ_inter]
  ring

/-- In each direction, the pairs `{x, x ⊕ eᵢ}` separated by `A` are counted twice. -/
theorem card_boundary_dir (A : Finset (Fin n → Bool)) (i : Fin n) :
    #{x | decide (flipAt x i ∈ A) ≠ decide (x ∈ A)} = 2 * #{x | x ∈ A ∧ flipAt x i ∉ A} := by
  have h1 : ({x | decide (flipAt x i ∈ A) ≠ decide (x ∈ A)} : Finset (Fin n → Bool))
      = ({x | x ∈ A ∧ flipAt x i ∉ A} : Finset (Fin n → Bool))
        ∪ ({x | x ∉ A ∧ flipAt x i ∈ A} : Finset (Fin n → Bool)) := by
    ext x
    simp only [ne_eq, decide_eq_decide, mem_filter, mem_univ, true_and, mem_union]
    tauto
  have h2 : #{x | x ∉ A ∧ flipAt x i ∈ A} = #{x | x ∈ A ∧ flipAt x i ∉ A} := by
    refine card_bij' (fun x _ => flipAt x i) (fun x _ => flipAt x i) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, flipAt_flipAt] at hx ⊢
      exact ⟨hx.2, hx.1⟩
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, flipAt_flipAt] at hx ⊢
      exact ⟨hx.2, hx.1⟩
    · intro x _
      exact flipAt_flipAt x i
    · intro x _
      exact flipAt_flipAt x i
  have h3 : Disjoint ({x | x ∈ A ∧ flipAt x i ∉ A} : Finset (Fin n → Bool))
      ({x | x ∉ A ∧ flipAt x i ∈ A} : Finset (Fin n → Bool)) := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_filter.mp hx').2.1 (mem_filter.mp hx).2.1
  rw [h1, card_union_of_disjoint h3, h2]
  ring

/-- **Edge-isoperimetric inequality on the cube (Poincaré form).** For a set `A` of vertices,
the number `e` of pairs `(x, i)` with `x ∈ A` and `x ⊕ eᵢ ∉ A` (the edges leaving `A`)
satisfies `2 * |A| * (2ⁿ - |A|) ≤ 2ⁿ * e`: a set of density `α` has edge boundary at least
`2 α (1 - α) 2ⁿ`. -/
theorem edge_isoperimetric (A : Finset (Fin n → Bool)) :
    2 * #A * (2 ^ n - #A) ≤
      2 ^ n * #{p : (Fin n → Bool) × Fin n | p.1 ∈ A ∧ flipAt p.1 p.2 ∉ A} := by
  have hP := poincare (pm fun x => decide (x ∈ A))
  have hV : Var (pm fun x => decide (x ∈ A)) = 1 - (1 - 2 * (#A : ℚ) / 2 ^ n) ^ 2 := by
    rw [(isSign_pm _).Var_eq, hat_empty, Ex_pm_mem]
  have hI : totalInf (pm fun x => decide (x ∈ A))
      = 2 * (#{p : (Fin n → Bool) × Fin n | p.1 ∈ A ∧ flipAt p.1 p.2 ∉ A} : ℚ) / 2 ^ n := by
    simp only [totalInf, Inf_pm]
    rw [← sum_div, card_pairs_eq_sum (fun x i => x ∈ A ∧ flipAt x i ∉ A)]
    congr 1
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    exact_mod_cast card_boundary_dir A i
  rw [hV, hI] at hP
  have hA : #A ≤ 2 ^ n := by
    have := card_le_univ A
    simpa using this
  obtain ⟨e, he⟩ : ∃ e, e = #{p : (Fin n → Bool) × Fin n | p.1 ∈ A ∧ flipAt p.1 p.2 ∉ A} :=
    ⟨_, rfl⟩
  rw [← he] at hP ⊢
  have hN : (0 : ℚ) < 2 ^ n := by positivity
  have key : (2 * (#A : ℚ) * (2 ^ n - #A)) ≤ 2 ^ n * e := by
    have h1 : 2 * (#A : ℚ) * (2 ^ n - #A)
        = ((2 : ℚ) ^ n) ^ 2 / 2 * (1 - (1 - 2 * (#A : ℚ) / 2 ^ n) ^ 2) := by
      field_simp
      ring
    have h2 : (2 : ℚ) ^ n * e = ((2 : ℚ) ^ n) ^ 2 / 2 * (2 * (e : ℚ) / 2 ^ n) := by
      field_simp
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have key' : ((2 * #A * (2 ^ n - #A) : ℕ) : ℚ) ≤ ((2 ^ n * e : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hA]
    exact key
  exact_mod_cast key'

/-! ## Part 3: the Fourier structure of decision trees -/

/-- The number of leaves of a decision tree. -/
def leaves : DTree n → ℕ
  | .leaf _ => 1
  | .query _ t₀ t₁ => leaves t₀ + leaves t₁

theorem leaves_pos (t : DTree n) : 0 < leaves t := by
  induction t with
  | leaf b => simp [leaves]
  | query i t₀ t₁ ih₀ _ => simp only [leaves]; omega

/-- A tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_le (t : DTree n) : leaves t ≤ 2 ^ t.depth := by
  induction t with
  | leaf b => simp [leaves, DTree.depth]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [leaves, DTree.depth]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega

/-- Multiplying by a character shifts the Fourier coefficients by a symmetric difference. -/
theorem hat_chi_mul (T : Finset (Fin n)) (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (fun x => chi T x * f x) S = hat f (S ∆ T) := by
  unfold hat
  congr 1
  funext x
  rw [← chi_mul]
  ring

theorem hat_const (c : ℚ) (S : Finset (Fin n)) :
    hat (fun _ : Fin n → Bool => c) S = if S = ∅ then c else 0 := by
  have h : (fun _ : Fin n → Bool => c) = fun x => c * chi ∅ x := by
    funext x
    rw [chi_empty, mul_one]
  rw [h, hat_const_mul, hat_chi]
  split_ifs <;> simp

theorem pm_leaf (b : Bool) : pm (DTree.leaf b : DTree n).eval = fun _ => sg b := rfl

/-- A query node as a function: `(F₀ + F₁) / 2 + χ_{i} * (F₀ - F₁) / 2`. -/
theorem pm_query (i : Fin n) (t₀ t₁ : DTree n) :
    pm (DTree.query i t₀ t₁).eval = fun x =>
      (pm t₀.eval x + pm t₁.eval x) / 2 + chi {i} x * ((pm t₀.eval x - pm t₁.eval x) / 2) := by
  funext x
  rw [chi_singleton]
  simp only [pm, DTree.eval]
  cases hx : x i <;> simp [sg] <;> ring

/-- The Fourier coefficients of a query node in terms of those of the two subtrees. -/
theorem hat_query (i : Fin n) (t₀ t₁ : DTree n) (S : Finset (Fin n)) :
    hat (pm (DTree.query i t₀ t₁).eval) S
      = (hat (pm t₀.eval) S + hat (pm t₁.eval) S) / 2
        + (hat (pm t₀.eval) (S ∆ {i}) - hat (pm t₁.eval) (S ∆ {i})) / 2 := by
  rw [pm_query, hat_add, hat_div, hat_add, hat_chi_mul, hat_div, hat_sub]

theorem card_le_card_symmDiff_singleton (S : Finset (Fin n)) (i : Fin n) :
    #S ≤ #(S ∆ {i}) + 1 := by
  have h : S ⊆ (S ∆ {i}) ∪ {i} := by
    intro j hj
    by_cases hji : j = i
    · exact mem_union_right _ (mem_singleton.mpr hji)
    · exact mem_union_left _ (mem_symmDiff.mpr (Or.inl ⟨hj, by simpa using hji⟩))
  calc #S ≤ #((S ∆ {i}) ∪ {i}) := card_le_card h
    _ ≤ #(S ∆ {i}) + #({i} : Finset (Fin n)) := card_union_le _ _
    _ = #(S ∆ {i}) + 1 := by rw [card_singleton]

/-- **Fourier degree is at most depth.** -/
theorem degLE_tree (t : DTree n) : DegLE t.depth (pm t.eval) := by
  induction t with
  | leaf b =>
    intro S hS
    rw [pm_leaf, hat_const]
    have hne : S ≠ ∅ := by
      rintro rfl
      simp at hS
    simp [hne]
  | query i t₀ t₁ ih₀ ih₁ =>
    intro S hS
    simp only [DTree.depth] at hS
    have h := card_le_card_symmDiff_singleton S i
    rw [hat_query, ih₀ S (by omega), ih₁ S (by omega), ih₀ (S ∆ {i}) (by omega),
      ih₁ (S ∆ {i}) (by omega)]
    norm_num

/-- `q` is an integer multiple of `2 ^ (-d)`. -/
def Gran (d : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q * 2 ^ d = z

theorem Gran.mono {d e : ℕ} {q : ℚ} (h : Gran d q) (hde : d ≤ e) : Gran e q := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z * 2 ^ (e - d), ?_⟩
  have he : (2 : ℚ) ^ e = 2 ^ d * 2 ^ (e - d) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, ← mul_assoc, hz]
  push_cast
  ring

theorem Gran.add {d : ℕ} {p q : ℚ} (hp : Gran d p) (hq : Gran d q) : Gran d (p + q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨a + b, by push_cast; rw [add_mul, ha, hb]⟩

theorem Gran.sub {d : ℕ} {p q : ℚ} (hp : Gran d p) (hq : Gran d q) : Gran d (p - q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨a - b, by push_cast; rw [sub_mul, ha, hb]⟩

theorem Gran.half {d : ℕ} {q : ℚ} (h : Gran d q) : Gran (d + 1) (q / 2) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [← hz, pow_succ]
  ring

/-- **Granularity.** Every Fourier coefficient of a function computed by a decision tree of
depth `d` is an integer multiple of `2 ^ (-d)`. -/
theorem gran_tree (t : DTree n) (S : Finset (Fin n)) : Gran t.depth (hat (pm t.eval) S) := by
  induction t generalizing S with
  | leaf b =>
    rw [pm_leaf, hat_const]
    by_cases hS : S = ∅
    · rcases sg_eq_or b with h | h
      · exact ⟨1, by simp [hS, h, DTree.depth]⟩
      · exact ⟨-1, by simp [hS, h, DTree.depth]⟩
    · exact ⟨0, by simp [hS]⟩
  | query i t₀ t₁ ih₀ ih₁ =>
    rw [hat_query]
    simp only [DTree.depth]
    have h0 : ∀ T, Gran (max t₀.depth t₁.depth) (hat (pm t₀.eval) T) := fun T =>
      (ih₀ T).mono (le_max_left _ _)
    have h1 : ∀ T, Gran (max t₀.depth t₁.depth) (hat (pm t₁.eval) T) := fun T =>
      (ih₁ T).mono (le_max_right _ _)
    exact (((h0 S).add (h1 S)).half).add (((h0 _).sub (h1 _)).half)

/-- Granularity, spelled out: `2 ^ depth * f̂(S)` is an integer. -/
theorem gran_tree' (t : DTree n) (S : Finset (Fin n)) :
    ∃ z : ℤ, hat (pm t.eval) S * 2 ^ t.depth = z :=
  gran_tree t S

/-- The spectral norm `∑ S, |f̂(S)|`. -/
def specNorm (f : (Fin n → Bool) → ℚ) : ℚ := ∑ S, |hat f S|

theorem specNorm_nonneg (f : (Fin n → Bool) → ℚ) : 0 ≤ specNorm f :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Sums over all subsets are invariant under toggling one element. -/
theorem sum_symmDiff_singleton {M : Type*} [AddCommMonoid M] (i : Fin n)
    (φ : Finset (Fin n) → M) : ∑ S, φ (S ∆ {i}) = ∑ S, φ S :=
  Equiv.sum_comp
    (Function.Involutive.toPerm _ (symmDiff_left_involutive ({i} : Finset (Fin n)))) φ

theorem abs_mix (a b c e : ℚ) :
    |(a + b) / 2 + (c - e) / 2| ≤ (|a| + |b|) / 2 + (|c| + |e|) / 2 := by
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self c,
      neg_abs_le c, le_abs_self e, neg_abs_le e]

/-- **Spectral norm is at most the number of leaves.** -/
theorem specNorm_tree (t : DTree n) : specNorm (pm t.eval) ≤ leaves t := by
  induction t with
  | leaf b =>
    unfold specNorm
    rw [pm_leaf]
    simp only [hat_const]
    rw [sum_eq_single ∅]
    · rcases sg_eq_or b with h | h <;> simp [h, leaves]
    · intro S _ hS
      simp [hS]
    · intro h
      exact absurd (mem_univ _) h
  | query i t₀ t₁ ih₀ ih₁ =>
    calc specNorm (pm (DTree.query i t₀ t₁).eval)
        ≤ ∑ S : Finset (Fin n), ((|hat (pm t₀.eval) S| + |hat (pm t₁.eval) S|) / 2
            + (|hat (pm t₀.eval) (S ∆ {i})| + |hat (pm t₁.eval) (S ∆ {i})|) / 2) := by
          refine sum_le_sum fun S _ => ?_
          rw [hat_query]
          exact abs_mix _ _ _ _
      _ = specNorm (pm t₀.eval) + specNorm (pm t₁.eval) := by
          rw [sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, sum_add_distrib,
            sum_symmDiff_singleton i (fun S => |hat (pm t₀.eval) S|),
            sum_symmDiff_singleton i (fun S => |hat (pm t₁.eval) S|)]
          unfold specNorm
          ring
      _ ≤ leaves t₀ + leaves t₁ := add_le_add ih₀ ih₁
      _ = (leaves (DTree.query i t₀ t₁) : ℚ) := by simp [leaves]

/-- The Fourier support of `f`. -/
def supp (f : (Fin n → Bool) → ℚ) : Finset (Finset (Fin n)) := univ.filter fun S => hat f S ≠ 0

theorem mem_supp {f : (Fin n → Bool) → ℚ} {S : Finset (Fin n)} : S ∈ supp f ↔ hat f S ≠ 0 := by
  simp [supp]

/-- **Sparsity.** A function computed by a decision tree with `L` leaves and depth `d` has at
most `L * 2 ^ d` nonzero Fourier coefficients. -/
theorem card_supp_tree (t : DTree n) : #(supp (pm t.eval)) ≤ leaves t * 2 ^ t.depth := by
  induction t with
  | leaf b =>
    have h : supp (pm (DTree.leaf b : DTree n).eval) ⊆ {∅} := by
      intro S hS
      rw [mem_supp, pm_leaf, hat_const] at hS
      by_contra hne
      rw [mem_singleton] at hne
      simp [hne] at hS
    simpa [leaves, DTree.depth] using card_le_card h
  | query i t₀ t₁ ih₀ ih₁ =>
    have h : supp (pm (DTree.query i t₀ t₁).eval) ⊆
        (supp (pm t₀.eval) ∪ supp (pm t₁.eval)) ∪
          ((supp (pm t₀.eval)).image (· ∆ {i}) ∪ (supp (pm t₁.eval)).image (· ∆ {i})) := by
      intro S hS
      rw [mem_supp, hat_query] at hS
      simp only [mem_union, mem_image, mem_supp]
      by_contra hc
      push Not at hc
      obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hc
      have h2' : hat (pm t₀.eval) (S ∆ {i}) = 0 := by
        by_contra hne
        exact h2 (S ∆ {i}) hne (symmDiff_symmDiff_cancel_right _ _)
      have h3' : hat (pm t₁.eval) (S ∆ {i}) = 0 := by
        by_contra hne
        exact h3 (S ∆ {i}) hne (symmDiff_symmDiff_cancel_right _ _)
      rw [h0, h1, h2', h3'] at hS
      norm_num at hS
    have hc := card_le_card h
    have hu := card_union_le (supp (pm t₀.eval) ∪ supp (pm t₁.eval))
      ((supp (pm t₀.eval)).image (· ∆ {i}) ∪ (supp (pm t₁.eval)).image (· ∆ {i}))
    have hu1 := card_union_le (supp (pm t₀.eval)) (supp (pm t₁.eval))
    have hu2 := card_union_le ((supp (pm t₀.eval)).image (· ∆ {i}))
      ((supp (pm t₁.eval)).image (· ∆ {i}))
    have hi0 := card_image_le (s := supp (pm t₀.eval)) (f := (· ∆ {i}))
    have hi1 := card_image_le (s := supp (pm t₁.eval)) (f := (· ∆ {i}))
    have hp0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hp1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have hm0 := Nat.mul_le_mul_left (leaves t₀) hp0
    have hm1 := Nat.mul_le_mul_left (leaves t₁) hp1
    simp only [leaves, DTree.depth]
    rw [pow_succ, add_mul]
    obtain ⟨u, hu'⟩ : ∃ u, u = 2 ^ max t₀.depth t₁.depth := ⟨_, rfl⟩
    rw [← hu'] at hm0 hm1 ⊢
    have e0 : leaves t₀ * (u * 2) = 2 * (leaves t₀ * u) := by ring
    have e1 : leaves t₁ * (u * 2) = 2 * (leaves t₁ * u) := by ring
    rw [e0, e1]
    omega

/-- **Sparsity** in terms of depth only: at most `4 ^ d` nonzero Fourier coefficients. -/
theorem card_supp_tree_le (t : DTree n) : #(supp (pm t.eval)) ≤ 4 ^ t.depth := by
  calc #(supp (pm t.eval)) ≤ leaves t * 2 ^ t.depth := card_supp_tree t
    _ ≤ 2 ^ t.depth * 2 ^ t.depth := Nat.mul_le_mul_right _ (leaves_le t)
    _ = 4 ^ t.depth := by
        rw [← mul_pow]
        norm_num

/-- **Total influence is at most depth.** -/
theorem totalInf_tree (t : DTree n) : totalInf (pm t.eval) ≤ t.depth :=
  (isSign_pm _).totalInf_le_deg (degLE_tree t)

/-! ## Small spectral norm implies concentration (Kushilevitz–Mansour flavour) -/

/-- The Fourier coefficients that are small compared with `ε / ‖f̂‖₁` carry weight at most
`ε`. -/
theorem weight_small_le (f : (Fin n → Bool) → ℚ) {ε : ℚ} (hε : 0 ≤ ε) :
    ∑ S with |hat f S| * specNorm f < ε, hat f S ^ 2 ≤ ε := by
  rcases (specNorm_nonneg f).eq_or_lt with h0 | hpos
  · have hz : ∀ S, hat f S = 0 := fun S => by
      have h := (sum_eq_zero_iff_of_nonneg fun S _ => abs_nonneg (hat f S)).mp h0.symm S
        (mem_univ S)
      exact abs_eq_zero.mp h
    rw [sum_eq_zero fun S _ => by rw [hz S]; norm_num]
    exact hε
  · have h1 : specNorm f * ∑ S with |hat f S| * specNorm f < ε, hat f S ^ 2
        ≤ specNorm f * ε := by
      rw [mul_sum]
      calc ∑ S with |hat f S| * specNorm f < ε, specNorm f * hat f S ^ 2
          ≤ ∑ S with |hat f S| * specNorm f < ε, ε * |hat f S| := by
            refine sum_le_sum fun S hS => ?_
            have hlt := (mem_filter.mp hS).2
            have hsq : hat f S ^ 2 = |hat f S| * |hat f S| := by rw [← sq, sq_abs]
            rw [hsq, ← mul_assoc, mul_comm (specNorm f)]
            exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
        _ ≤ ∑ S, ε * |hat f S| :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
              mul_nonneg hε (abs_nonneg _)
        _ = specNorm f * ε := by
            rw [← mul_sum, mul_comm]
            rfl
    exact le_of_mul_le_mul_left h1 hpos

/-- **Concentration from small spectral norm.** For a `±1`-valued `f` and `ε ≥ 0`, the
Fourier coefficients with `|f̂(S)| ≥ ε / ‖f̂‖₁` carry weight at least `1 - ε`. -/
theorem IsSign.weight_large_ge (hf : IsSign f) {ε : ℚ} (hε : 0 ≤ ε) :
    1 - ε ≤ ∑ S with ε ≤ |hat f S| * specNorm f, hat f S ^ 2 := by
  have h1 := weight_small_le f hε
  have h2 := sum_filter_add_sum_filter_not univ (fun S => ε ≤ |hat f S| * specNorm f)
    (fun S => hat f S ^ 2)
  rw [hf.parseval] at h2
  simp only [not_le] at h2
  linarith

/-- There are at most `‖f̂‖₁² / ε` Fourier coefficients with `|f̂(S)| ≥ ε / ‖f̂‖₁`. -/
theorem card_large_coeffs (f : (Fin n → Bool) → ℚ) (ε : ℚ) :
    (#{S | ε ≤ |hat f S| * specNorm f} : ℚ) * ε ≤ specNorm f ^ 2 := by
  calc (#{S | ε ≤ |hat f S| * specNorm f} : ℚ) * ε
      = ∑ S with ε ≤ |hat f S| * specNorm f, ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S with ε ≤ |hat f S| * specNorm f, |hat f S| * specNorm f :=
        sum_le_sum fun S hS => (mem_filter.mp hS).2
    _ ≤ ∑ S, |hat f S| * specNorm f :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (abs_nonneg _) (specNorm_nonneg f)
    _ = specNorm f ^ 2 := by
        rw [← sum_mul, sq]
        rfl

/-- **Concentration for decision trees.** For a tree with `L` leaves and `ε ≥ 0`, the
Fourier coefficients with `|f̂(S)| ≥ ε / L` carry weight at least `1 - ε`, and there are at
most `L² / ε` of them. -/
theorem tree_concentration (t : DTree n) {ε : ℚ} (hε : 0 ≤ ε) :
    1 - ε ≤ ∑ S with ε ≤ |hat (pm t.eval) S| * leaves t, hat (pm t.eval) S ^ 2 ∧
      (#{S | ε ≤ |hat (pm t.eval) S| * leaves t} : ℚ) * ε ≤ (leaves t : ℚ) ^ 2 := by
  have hL := specNorm_tree t
  constructor
  · refine ((isSign_pm t.eval).weight_large_ge hε).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => sq_nonneg _
    intro S hS
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.trans (mul_le_mul_of_nonneg_left hL (abs_nonneg _))⟩
  · calc (#{S | ε ≤ |hat (pm t.eval) S| * leaves t} : ℚ) * ε
        = ∑ S with ε ≤ |hat (pm t.eval) S| * leaves t, ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ S with ε ≤ |hat (pm t.eval) S| * leaves t, |hat (pm t.eval) S| * leaves t :=
          sum_le_sum fun S hS => (mem_filter.mp hS).2
      _ ≤ ∑ S, |hat (pm t.eval) S| * leaves t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
            mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      _ = specNorm (pm t.eval) * leaves t := by
          rw [← sum_mul]
          rfl
      _ ≤ (leaves t : ℚ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)

/-! ## Part 2: Schwartz–Zippel on the cube and the Nisan–Szegedy bound -/

/-- A function of Fourier degree `0` is constant. -/
theorem eq_hat_empty_of_degLE_zero {g : (Fin n → Bool) → ℚ} (h : DegLE 0 g)
    (x : Fin n → Bool) : g x = hat g ∅ := by
  rw [fourier_expansion g x, sum_eq_single ∅]
  · rw [chi_empty, mul_one]
  · intro S _ hS
    rw [h S (card_pos.mpr (ne_empty_iff_nonempty.mp hS)), zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem card_supp_of_degLE_zero {g : (Fin n → Bool) → ℚ} (h : DegLE 0 g)
    (hne : ∃ x, g x ≠ 0) : #{x | g x ≠ 0} = 2 ^ n := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hc := eq_hat_empty_of_degLE_zero h
  have hall : ({x | g x ≠ 0} : Finset (Fin n → Bool)) = univ := by
    refine filter_true_of_mem fun x _ => ?_
    rw [hc x, ← hc x₀]
    exact hx₀
  rw [hall, card_univ]
  simp

/-- The derivative in direction `i` with the factor `χ_{i}` divided out,
`x ↦ χ_{i}(x) * (g x - g (x ⊕ eᵢ)) / 2`. In the `±1` variables this is the formal partial
derivative of the multilinear polynomial `g`; it does not involve the variable `i` and its
degree is one less (`hat_Di`). -/
def Di (i : Fin n) (g : (Fin n → Bool) → ℚ) : (Fin n → Bool) → ℚ :=
  fun x => chi {i} x * dflip i g x

theorem hat_Di (i : Fin n) (g : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    hat (Di i g) S = if i ∈ S then 0 else hat g (insert i S) := by
  unfold Di
  rw [hat_chi_mul, hat_dflip]
  by_cases hi : i ∈ S
  · have h1 : i ∉ S ∆ {i} := by simp [mem_symmDiff, hi]
    simp [hi, h1]
  · have h2 : S ∆ {i} = insert i S := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [mem_symmDiff, hi]
      · simp [mem_symmDiff, hj]
    simp [hi, h2]

theorem DegLE.Di {d : ℕ} {g : (Fin n → Bool) → ℚ} (h : DegLE d g) (i : Fin n) :
    DegLE (d - 1) (Di i g) := by
  intro S hS
  rw [hat_Di]
  split_ifs with hi
  · rfl
  · exact h _ (by rw [card_insert_of_notMem hi]; omega)

theorem Di_ne_zero_iff (i : Fin n) (g : (Fin n → Bool) → ℚ) (x : Fin n → Bool) :
    Di i g x ≠ 0 ↔ g (flipAt x i) ≠ g x := by
  unfold Di dflip
  rw [mul_ne_zero_iff]
  constructor
  · rintro ⟨-, h⟩ he
    rw [he] at h
    simp at h
  · intro h
    refine ⟨chi_ne_zero _ _, ?_⟩
    intro h0
    apply h
    linarith

theorem card_filter_flipAt (i : Fin n) (p : (Fin n → Bool) → Prop) [DecidablePred p] :
    #{x | p (flipAt x i)} = #{x | p x} := by
  refine card_bij' (fun x _ => flipAt x i) (fun x _ => flipAt x i) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa [flipAt_flipAt] using hx
  · intro x _
    exact flipAt_flipAt x i
  · intro x _
    exact flipAt_flipAt x i

/-- A point where the derivative is nonzero has a nonzero value of `g` at one of the two ends
of its edge. -/
theorem card_Di_ne_zero_le (i : Fin n) (g : (Fin n → Bool) → ℚ) :
    #{x | g (flipAt x i) ≠ g x} ≤ 2 * #{x | g x ≠ 0} := by
  have h : ({x | g (flipAt x i) ≠ g x} : Finset (Fin n → Bool))
      ⊆ ({x | g x ≠ 0} : Finset (Fin n → Bool))
        ∪ ({x | g (flipAt x i) ≠ 0} : Finset (Fin n → Bool)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_contra hc
    push Not at hc
    exact hx (hc.2.trans hc.1.symm)
  have h2 := card_filter_flipAt i (fun x => g x ≠ 0)
  have h3 := (card_le_card h).trans (card_union_le _ _)
  omega

/-- **Schwartz–Zippel on the cube.** A function of Fourier degree at most `d` (a multilinear
polynomial of degree at most `d` in the signs) that is not identically zero is nonzero on at
least a `2 ^ (-d)` fraction of the cube. -/
theorem schwartz_zippel (d : ℕ) (g : (Fin n → Bool) → ℚ) (hg : DegLE d g)
    (hne : ∃ x, g x ≠ 0) : 2 ^ n ≤ 2 ^ d * #{x | g x ≠ 0} := by
  induction d generalizing g with
  | zero =>
    rw [card_supp_of_degLE_zero hg hne]
    simp
  | succ d ih =>
    by_cases hconst : ∀ i x, g (flipAt x i) = g x
    · have h0 : DegLE 0 g := by
        intro S hS
        obtain ⟨i, hi⟩ := card_pos.mp hS
        have h1 := hat_dflip i g S
        simp only [hi, ↓reduceIte] at h1
        have h2 : dflip i g = fun _ => 0 := by
          funext x
          simp [dflip, hconst i x]
        rw [← h1, h2, hat_const]
        simp
      rw [card_supp_of_degLE_zero h0 hne]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · push Not at hconst
      obtain ⟨i, x₁, hx₁⟩ := hconst
      have hDi : DegLE d (Di i g) := by simpa using hg.Di i
      have h1 := ih (Di i g) hDi ⟨x₁, (Di_ne_zero_iff i g x₁).mpr hx₁⟩
      have hset : ({x | Di i g x ≠ 0} : Finset (Fin n → Bool))
          = ({x | g (flipAt x i) ≠ g x} : Finset (Fin n → Bool)) :=
        filter_congr fun x _ => Di_ne_zero_iff i g x
      rw [hset] at h1
      calc 2 ^ n ≤ 2 ^ d * #{x | g (flipAt x i) ≠ g x} := h1
        _ ≤ 2 ^ d * (2 * #{x | g x ≠ 0}) := Nat.mul_le_mul_left _ (card_Di_ne_zero_le i g)
        _ = 2 ^ (d + 1) * #{x | g x ≠ 0} := by ring

/-- Coordinate `i` is relevant for `g`: flipping bit `i` changes the value at some point. -/
def Relevant (g : (Fin n → Bool) → ℚ) (i : Fin n) : Prop := ∃ x, g (flipAt x i) ≠ g x

instance (g : (Fin n → Bool) → ℚ) : DecidablePred (Relevant g) := fun i => by
  unfold Relevant
  infer_instance

/-- If `g` has Fourier degree at most `d` and coordinate `i` is relevant, then flipping bit
`i` changes `g` on at least a `2 ^ (-(d - 1))` fraction of the cube. -/
theorem card_sensitive_ge {d : ℕ} {g : (Fin n → Bool) → ℚ} (hg : DegLE d g) {i : Fin n}
    (hi : Relevant g i) : 2 ^ n ≤ 2 ^ (d - 1) * #{x | g (flipAt x i) ≠ g x} := by
  obtain ⟨x, hx⟩ := hi
  have h := schwartz_zippel (d - 1) (Di i g) (hg.Di i) ⟨x, (Di_ne_zero_iff i g x).mpr hx⟩
  have hset : ({x | Di i g x ≠ 0} : Finset (Fin n → Bool))
      = ({x | g (flipAt x i) ≠ g x} : Finset (Fin n → Bool)) :=
    filter_congr fun x _ => Di_ne_zero_iff i g x
  rwa [hset] at h

/-- A relevant coordinate of a `±1`-valued function of degree at most `d` has influence at
least `2 ^ (-(d - 1))`. -/
theorem IsSign.one_le_Inf (hf : IsSign f) {d : ℕ} (hd : DegLE d f) {i : Fin n}
    (hi : Relevant f i) : 1 ≤ 2 ^ (d - 1) * Inf i f := by
  have h := card_sensitive_ge hd hi
  have h' : ((2 : ℚ) ^ n) ≤ 2 ^ (d - 1) * (#{x | f (flipAt x i) ≠ f x} : ℚ) := by
    exact_mod_cast h
  rw [hf.Inf_eq_card, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact h'

/-- **Nisan–Szegedy.** A `±1`-valued function of Fourier degree at most `d` has at most
`d * 2 ^ (d - 1)` relevant variables. -/
theorem IsSign.card_relevant_le (hf : IsSign f) {d : ℕ} (hd : DegLE d f) :
    #{i | Relevant f i} ≤ d * 2 ^ (d - 1) := by
  have h1 : (#{i | Relevant f i} : ℚ) ≤ ∑ i with Relevant f i, 2 ^ (d - 1) * Inf i f := by
    calc (#{i | Relevant f i} : ℚ) = ∑ i with Relevant f i, (1 : ℚ) := by simp
      _ ≤ ∑ i with Relevant f i, 2 ^ (d - 1) * Inf i f :=
          sum_le_sum fun i hi => hf.one_le_Inf hd (mem_filter.mp hi).2
  have h2 : ∑ i with Relevant f i, 2 ^ (d - 1) * Inf i f ≤ 2 ^ (d - 1) * totalInf f := by
    rw [totalInf, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      mul_nonneg (by positivity) (Inf_nonneg i f)
  have h3 : (2 : ℚ) ^ (d - 1) * totalInf f ≤ 2 ^ (d - 1) * d :=
    mul_le_mul_of_nonneg_left (hf.totalInf_le_deg hd) (by positivity)
  have h4 : (#{i | Relevant f i} : ℚ) ≤ ((d * 2 ^ (d - 1) : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h4

/-- A function depends only on its relevant coordinates. -/
theorem eq_of_agree_on_relevant (g : (Fin n → Bool) → ℚ) (x y : Fin n → Bool)
    (h : ∀ i, Relevant g i → x i = y i) : g x = g y := by
  obtain ⟨m, hm⟩ : ∃ m, #{i | x i ≠ y i} = m := ⟨_, rfl⟩
  induction m generalizing x with
  | zero =>
    have hxy : x = y := by
      funext i
      by_contra hne
      have : i ∈ ({i | x i ≠ y i} : Finset (Fin n)) := mem_filter.mpr ⟨mem_univ i, hne⟩
      rw [card_eq_zero.mp hm] at this
      exact notMem_empty i this
    rw [hxy]
  | succ m ih =>
    obtain ⟨i, hi⟩ : ({i | x i ≠ y i} : Finset (Fin n)).Nonempty := by
      rw [← card_pos, hm]
      exact Nat.succ_pos m
    have hxi : x i ≠ y i := (mem_filter.mp hi).2
    have hirr : ¬Relevant g i := fun hr => hxi (h i hr)
    have hgx : g (flipAt x i) = g x := by
      by_contra hne
      exact hirr ⟨x, hne⟩
    have hset : ({j | flipAt x i j ≠ y j} : Finset (Fin n))
        = ({j | x j ≠ y j} : Finset (Fin n)).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, not_true_eq_false,
          false_and, iff_false, not_not, flipAt_same]
        cases hx : x j <;> cases hy : y j <;> simp_all
      · simp [flipAt_ne x hj, hj]
    rw [← hgx]
    refine ih (flipAt x i) (fun j hj => ?_) ?_
    · have hji : j ≠ i := fun e => hirr (e ▸ hj)
      rw [flipAt_ne x hji]
      exact h j hj
    · rw [hset, card_erase_of_mem hi, hm]
      rfl

/-- **Nisan–Szegedy, junta form.** A Boolean function whose `±1` version has Fourier degree
at most `d` depends on at most `d * 2 ^ (d - 1)` of its variables. -/
theorem nisan_szegedy_junta (g : (Fin n → Bool) → Bool) {d : ℕ} (hd : DegLE d (pm g)) :
    ∃ J : Finset (Fin n), #J ≤ d * 2 ^ (d - 1) ∧
      ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y := by
  refine ⟨univ.filter fun i => Relevant (pm g) i, (isSign_pm g).card_relevant_le hd,
    fun x y hxy => ?_⟩
  have h := eq_of_agree_on_relevant (pm g) x y fun i hi => hxy i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  exact (pm_eq_iff g x y).mp h

/-! ## Comparison with the measures of `PvsNP.Sens` -/

/-- A polynomial of total degree less than `|S|` is orthogonal to `χ_S`: every monomial misses
a variable of `S`, and its contribution cancels along that coordinate. -/
theorem sum_chi_mul_eval_eq_zero (P : MvPolynomial (Fin n) ℚ) (S : Finset (Fin n))
    (hS : P.totalDegree < #S) :
    ∑ x : Fin n → Bool,
      chi S x * MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P = 0 := by
  simp only [MvPolynomial.eval_eq', mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  have hex : ∃ i ∈ S, d i = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i, d i ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hd
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    have h2 : #S ≤ ∑ i, d i :=
      calc #S = ∑ _i ∈ S, 1 := by simp
        _ ≤ ∑ i ∈ S, d i := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (hcon i hi)
        _ ≤ ∑ i, d i := sum_le_sum_of_subset (subset_univ S)
    omega
  obtain ⟨i, hiS, hi⟩ := hex
  have hflip : ∀ x : Fin n → Bool,
      chi S (flipAt x i) * (P.coeff d * ∏ j, (if flipAt x i j then (1 : ℚ) else 0) ^ d j)
        = -(chi S x * (P.coeff d * ∏ j, (if x j then (1 : ℚ) else 0) ^ d j)) := by
    intro x
    have hprod : ∏ j, (if flipAt x i j then (1 : ℚ) else 0) ^ d j
        = ∏ j, (if x j then (1 : ℚ) else 0) ^ d j := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · rw [hj, hi, pow_zero, pow_zero]
      · rw [flipAt_ne x hj]
    rw [chi_flipAt, hprod]
    simp only [hiS, ↓reduceIte]
    ring
  have h := sum_flipAt i
    (fun x => chi S x * (P.coeff d * ∏ j, (if x j then (1 : ℚ) else 0) ^ d j))
  simp only [hflip, sum_neg_distrib] at h
  linarith

/-- If a polynomial `P` represents the Boolean function `g` on the cube (`PvsNP.Sens`), then
the Fourier degree of `g` is at most the total degree of `P`. -/
theorem degLE_of_represents {P : MvPolynomial (Fin n) ℚ} {g : (Fin n → Bool) → Bool}
    (hP : Sens.Represents P g) : DegLE P.totalDegree (pm g) := by
  intro S hS
  have hpm : pm g = fun x =>
      1 - 2 * MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P := by
    funext x
    rw [hP x]
    cases hg : g x <;> simp [pm, sg, hg]
    norm_num
  have hne : S ≠ ∅ := by
    rintro rfl
    simp at hS
  have h0 : hat (fun x => MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P) S = 0 := by
    have h := sum_chi_mul_eval_eq_zero P S hS
    simp only [hat, Ex]
    rw [sum_congr rfl fun x _ => mul_comm _ _, h, zero_div]
  rw [hpm, hat_sub, hat_const, hat_const_mul, h0]
  simp [hne]

/-- **The Fourier degree is at most the polynomial degree** `PvsNP.Sens.deg`. -/
theorem degLE_deg (g : (Fin n → Bool) → Bool) : DegLE (Sens.deg g) (pm g) := by
  obtain ⟨P, hP, hrep⟩ := Sens.deg_le_iff.mp (le_refl (Sens.deg g))
  exact (degLE_of_represents hrep).mono hP

theorem fdeg_le_deg (g : (Fin n → Bool) → Bool) : fdeg (pm g) ≤ Sens.deg g :=
  degLE_iff.mp (degLE_deg g)

/-- **Total influence is at most the degree**, with the degree of `PvsNP.Sens`. -/
theorem totalInf_le_deg (g : (Fin n → Bool) → Bool) : totalInf (pm g) ≤ Sens.deg g :=
  (isSign_pm g).totalInf_le_deg (degLE_deg g)

/-- **Total influence is at most the decision tree depth** `PvsNP.Sens.D`. -/
theorem totalInf_le_D (g : (Fin n → Bool) → Bool) : totalInf (pm g) ≤ Sens.D g :=
  (totalInf_le_deg g).trans (by exact_mod_cast Sens.deg_le_D g)

/-- **Nisan–Szegedy** with the degree of `PvsNP.Sens`: a Boolean function of degree `d`
depends on at most `d * 2 ^ (d - 1)` variables. -/
theorem nisan_szegedy (g : (Fin n → Bool) → Bool) :
    ∃ J : Finset (Fin n), #J ≤ Sens.deg g * 2 ^ (Sens.deg g - 1) ∧
      ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y :=
  nisan_szegedy_junta g (degLE_deg g)

/-! ## Part 4: the OSSS inequality -/

/-- The set of variables queried by the tree `t` on input `x`. -/
def qset : DTree n → (Fin n → Bool) → Finset (Fin n)
  | .leaf _, _ => ∅
  | .query i t₀ t₁, x => insert i (if x i then qset t₁ x else qset t₀ x)

theorem qset_query (i : Fin n) (t₀ t₁ : DTree n) (x : Fin n → Bool) :
    qset (DTree.query i t₀ t₁) x = insert i (qset (if x i then t₁ else t₀) x) := by
  cases hx : x i <;> simp [qset, hx]

/-- The subcube of inputs that agree with `ρ` on the coordinates in `K`. -/
def cube (K : Finset (Fin n)) (ρ : Fin n → Bool) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ j ∈ K, x j = ρ j

theorem mem_cube {K : Finset (Fin n)} {ρ x : Fin n → Bool} :
    x ∈ cube K ρ ↔ ∀ j ∈ K, x j = ρ j := by
  simp [cube]

theorem cube_empty (ρ : Fin n → Bool) : cube ∅ ρ = univ := by
  ext x
  simp [cube]

theorem mem_cube_insert {K : Finset (Fin n)} {i : Fin n} (hi : i ∉ K) {ρ x : Fin n → Bool}
    {b : Bool} : x ∈ cube (insert i K) (Function.update ρ i b) ↔ x i = b ∧ x ∈ cube K ρ := by
  simp only [mem_cube, mem_insert, forall_eq_or_imp, Function.update_self]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne hji]

/-- Splitting a subcube along a free coordinate. -/
theorem sum_cube_split {K : Finset (Fin n)} {i : Fin n} (hi : i ∉ K) (ρ : Fin n → Bool)
    (F : (Fin n → Bool) → ℚ) :
    ∑ x ∈ cube K ρ, F x = ∑ x ∈ cube (insert i K) (Function.update ρ i false), F x
      + ∑ x ∈ cube (insert i K) (Function.update ρ i true), F x := by
  have h0 : (cube K ρ).filter (fun x => x i = false)
      = cube (insert i K) (Function.update ρ i false) := by
    ext x
    rw [mem_filter, mem_cube_insert hi]
    tauto
  have h1 : (cube K ρ).filter (fun x => ¬x i = false)
      = cube (insert i K) (Function.update ρ i true) := by
    ext x
    rw [mem_filter, mem_cube_insert hi, Bool.not_eq_false]
    tauto
  rw [← h0, ← h1, sum_filter_add_sum_filter_not]

theorem card_cube_insert {K : Finset (Fin n)} {i : Fin n} (hi : i ∉ K) (ρ : Fin n → Bool) :
    #(cube (insert i K) (Function.update ρ i false))
      = #(cube (insert i K) (Function.update ρ i true)) := by
  have hmap : ∀ (b : Bool) (x : Fin n → Bool),
      x ∈ cube (insert i K) (Function.update ρ i b) →
        flipAt x i ∈ cube (insert i K) (Function.update ρ i (!b)) := by
    intro b x hx
    rw [mem_cube_insert hi] at hx ⊢
    refine ⟨by rw [flipAt_same, hx.1], ?_⟩
    rw [mem_cube] at hx ⊢
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [flipAt_ne x hji]
    exact hx.2 j hj
  refine card_bij' (fun x _ => flipAt x i) (fun x _ => flipAt x i) ?_ ?_ ?_ ?_
  · intro x hx
    exact hmap false x hx
  · intro x hx
    exact hmap true x hx
  · intro x _
    exact flipAt_flipAt x i
  · intro x _
    exact flipAt_flipAt x i

theorem card_cube_split {K : Finset (Fin n)} {i : Fin n} (hi : i ∉ K) (ρ : Fin n → Bool) :
    (#(cube K ρ) : ℚ) = 2 * #(cube (insert i K) (Function.update ρ i true)) := by
  have h := sum_cube_split hi ρ (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, card_cube_insert hi ρ]
  ring

theorem flipAt_eq_update (z : Fin n → Bool) (i : Fin n) :
    flipAt z i = Function.update z i (!z i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt]
  · simp [flipAt, hj]

/-- Setting bit `i` to `false` and to `true` gives `z` and its flip, in some order. -/
theorem update_pair (φ : (Fin n → Bool) → ℚ) (i : Fin n) (z : Fin n → Bool) :
    φ (Function.update z i false) + φ (Function.update z i true) = φ z + φ (flipAt z i) := by
  rw [flipAt_eq_update]
  cases hz : z i
  · have h : Function.update z i false = z := by
      rw [← hz]
      exact Function.update_eq_self i z
    simp [h]
  · have h : Function.update z i true = z := by
      rw [← hz]
      exact Function.update_eq_self i z
    simp [h, add_comm]

theorem sum_update_pair (φ : (Fin n → Bool) → ℚ) (i : Fin n) :
    ∑ z, φ (Function.update z i false) + ∑ z, φ (Function.update z i true) = 2 * ∑ z, φ z := by
  rw [← sum_add_distrib]
  simp only [update_pair]
  rw [sum_add_distrib, sum_flipAt]
  ring

/-- The hybrid input: `y`, with the coordinates queried by `t` on `x` (other than those in
`K`) replaced by the values of `x`. -/
def hyb (K : Finset (Fin n)) (t : DTree n) (x y : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ qset t x ∧ j ∉ K then x j else y j

theorem hyb_leaf (K : Finset (Fin n)) (b : Bool) (x y : Fin n → Bool) :
    hyb K (DTree.leaf b) x y = y := by
  funext j
  simp [hyb, qset]

theorem hyb_query_mem {K : Finset (Fin n)} {i : Fin n} (hi : i ∈ K) (t₀ t₁ : DTree n)
    (x y : Fin n → Bool) :
    hyb K (DTree.query i t₀ t₁) x y = hyb K (if x i then t₁ else t₀) x y := by
  funext j
  simp only [hyb, qset_query, mem_insert]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

theorem hyb_query_notMem {K : Finset (Fin n)} {i : Fin n} (hi : i ∉ K) (t₀ t₁ : DTree n)
    (x y : Fin n → Bool) :
    hyb K (DTree.query i t₀ t₁) x y
      = Function.update (hyb (insert i K) (if x i then t₁ else t₀) x y) i (x i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hyb, qset_query, hi]
  · rw [Function.update_of_ne hj]
    simp [hyb, qset_query, hj]

/-- **The hybrid is uniformly distributed.** For `x` uniform in a subcube and `y` uniform in
the whole cube, the hybrid input is uniform in the whole cube. -/
theorem sum_hyb (t : DTree n) (K : Finset (Fin n)) (ρ : Fin n → Bool)
    (φ : (Fin n → Bool) → ℚ) :
    ∑ x ∈ cube K ρ, ∑ y, φ (hyb K t x y) = #(cube K ρ) * ∑ z, φ z := by
  induction t generalizing K ρ φ with
  | leaf b => simp only [hyb_leaf, sum_const, nsmul_eq_mul]
  | query i t₀ t₁ ih₀ ih₁ =>
    have ihb : ∀ (b : Bool) (K : Finset (Fin n)) (ρ : Fin n → Bool) (φ : (Fin n → Bool) → ℚ),
        ∑ x ∈ cube K ρ, ∑ y, φ (hyb K (if b then t₁ else t₀) x y)
          = #(cube K ρ) * ∑ z, φ z := by
      intro b
      cases b
      · simpa using ih₀
      · simpa using ih₁
    by_cases hi : i ∈ K
    · have hx : ∀ x ∈ cube K ρ, ∑ y, φ (hyb K (DTree.query i t₀ t₁) x y)
          = ∑ y, φ (hyb K (if ρ i then t₁ else t₀) x y) := by
        intro x hx
        have hxi : x i = ρ i := mem_cube.mp hx i hi
        simp only [hyb_query_mem hi, hxi]
      rw [sum_congr rfl hx]
      exact ihb (ρ i) K ρ φ
    · have hb : ∀ b : Bool,
          ∑ x ∈ cube (insert i K) (Function.update ρ i b),
              ∑ y, φ (hyb K (DTree.query i t₀ t₁) x y)
            = #(cube (insert i K) (Function.update ρ i b))
              * ∑ z, φ (Function.update z i b) := by
        intro b
        have hx : ∀ x ∈ cube (insert i K) (Function.update ρ i b),
            ∑ y, φ (hyb K (DTree.query i t₀ t₁) x y)
              = ∑ y, (fun z => φ (Function.update z i b))
                  (hyb (insert i K) (if b then t₁ else t₀) x y) := by
          intro x hx
          have hxi : x i = b := ((mem_cube_insert hi).mp hx).1
          simp only [hyb_query_notMem hi, hxi]
        rw [sum_congr rfl hx]
        exact ihb b (insert i K) (Function.update ρ i b) (fun z => φ (Function.update z i b))
      rw [sum_cube_split hi, hb false, hb true, card_cube_insert hi ρ, ← mul_add,
        sum_update_pair, card_cube_split hi ρ]
      ring

/-- Half the total `L¹` variation of `f` in direction `j`, summed over the cube. -/
def Jsum (f : (Fin n → Bool) → ℚ) (j : Fin n) : ℚ := (∑ z, |f z - f (flipAt z j)|) / 2

theorem Jsum_nonneg (f : (Fin n → Bool) → ℚ) (j : Fin n) : 0 ≤ Jsum f j :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem sum_abs_update (f : (Fin n → Bool) → ℚ) (i : Fin n) :
    ∑ z, |f (Function.update z i false) - f z| + ∑ z, |f (Function.update z i true) - f z|
      = 2 * Jsum f i := by
  rw [← sum_add_distrib, Jsum, mul_div_cancel₀ _ (two_ne_zero)]
  refine sum_congr rfl fun z _ => ?_
  rw [flipAt_eq_update]
  cases hz : z i
  · have h : Function.update z i false = z := by
      rw [← hz]
      exact Function.update_eq_self i z
    simp [h, abs_sub_comm]
  · have h : Function.update z i true = z := by
      rw [← hz]
      exact Function.update_eq_self i z
    simp [h, abs_sub_comm]

/-- **The hybrid argument.** Replacing, in a uniform `y`, the coordinates that `t` queries on
`x` by those of `x` changes `f` by at most the sum over the coordinates `j` of (the number of
`x` on which `j` is queried) times (the `L¹` influence of `j` on `f`). -/
theorem hybrid_bound (f : (Fin n → Bool) → ℚ) (t : DTree n) (K : Finset (Fin n))
    (ρ : Fin n → Bool) :
    ∑ x ∈ cube K ρ, ∑ y, |f (hyb K t x y) - f y|
      ≤ ∑ j, (#{x ∈ cube K ρ | j ∈ qset t x ∧ j ∉ K} : ℚ) * Jsum f j := by
  induction t generalizing K ρ with
  | leaf b =>
    simp only [hyb_leaf, sub_self, abs_zero, sum_const_zero]
    exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (Jsum_nonneg f j)
  | query i t₀ t₁ ih₀ ih₁ =>
    have ihb : ∀ (b : Bool) (K : Finset (Fin n)) (ρ : Fin n → Bool),
        ∑ x ∈ cube K ρ, ∑ y, |f (hyb K (if b then t₁ else t₀) x y) - f y|
          ≤ ∑ j, (#{x ∈ cube K ρ | j ∈ qset (if b then t₁ else t₀) x ∧ j ∉ K} : ℚ)
              * Jsum f j := by
      intro b
      cases b
      · simpa using ih₀
      · simpa using ih₁
    by_cases hi : i ∈ K
    · have hx : ∀ x ∈ cube K ρ, ∑ y, |f (hyb K (DTree.query i t₀ t₁) x y) - f y|
          = ∑ y, |f (hyb K (if ρ i then t₁ else t₀) x y) - f y| := by
        intro x hx
        have hxi : x i = ρ i := mem_cube.mp hx i hi
        simp only [hyb_query_mem hi, hxi]
      have hc : ∀ j, ({x ∈ cube K ρ | j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K}
            : Finset (Fin n → Bool))
          = ({x ∈ cube K ρ | j ∈ qset (if ρ i then t₁ else t₀) x ∧ j ∉ K}
            : Finset (Fin n → Bool)) := by
        intro j
        refine filter_congr fun x hx => ?_
        have hxi : x i = ρ i := mem_cube.mp hx i hi
        rw [qset_query, hxi, mem_insert]
        constructor
        · rintro ⟨h | h, hK⟩
          · exact absurd (h ▸ hi) hK
          · exact ⟨h, hK⟩
        · rintro ⟨h, hK⟩
          exact ⟨Or.inr h, hK⟩
      rw [sum_congr rfl hx]
      simp only [hc]
      exact ihb (ρ i) K ρ
    · -- one half of the subcube
      have half : ∀ b : Bool,
          ∑ x ∈ cube (insert i K) (Function.update ρ i b),
              ∑ y, |f (hyb K (DTree.query i t₀ t₁) x y) - f y|
            ≤ #(cube (insert i K) (Function.update ρ i b))
                * ∑ z, |f (Function.update z i b) - f z|
              - #(cube (insert i K) (Function.update ρ i b)) * Jsum f i
              + ∑ j, (#{x ∈ cube (insert i K) (Function.update ρ i b) |
                  j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K} : ℚ) * Jsum f j := by
        intro b
        have hx : ∀ x ∈ cube (insert i K) (Function.update ρ i b),
            ∑ y, |f (hyb K (DTree.query i t₀ t₁) x y) - f y|
              ≤ ∑ y, (fun z => |f (Function.update z i b) - f z|)
                    (hyb (insert i K) (if b then t₁ else t₀) x y)
                + ∑ y, |f (hyb (insert i K) (if b then t₁ else t₀) x y) - f y| := by
          intro x hx
          have hxi : x i = b := ((mem_cube_insert hi).mp hx).1
          rw [← sum_add_distrib]
          refine sum_le_sum fun y _ => ?_
          simp only [hyb_query_notMem hi, hxi]
          exact abs_sub_le _ _ _
        have hcount : ∀ j, (#{x ∈ cube (insert i K) (Function.update ρ i b) |
              j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K} : ℚ)
            = (if j = i then (#(cube (insert i K) (Function.update ρ i b)) : ℚ) else 0)
              + #{x ∈ cube (insert i K) (Function.update ρ i b) |
                  j ∈ qset (if b then t₁ else t₀) x ∧ j ∉ insert i K} := by
          intro j
          by_cases hj : j = i
          · subst hj
            have e1 : ({x ∈ cube (insert j K) (Function.update ρ j b) |
                  j ∈ qset (DTree.query j t₀ t₁) x ∧ j ∉ K} : Finset (Fin n → Bool))
                = cube (insert j K) (Function.update ρ j b) := by
              refine filter_true_of_mem fun x _ => ?_
              rw [qset_query]
              exact ⟨mem_insert_self _ _, hi⟩
            have e2 : ({x ∈ cube (insert j K) (Function.update ρ j b) |
                  j ∈ qset (if b then t₁ else t₀) x ∧ j ∉ insert j K}
                  : Finset (Fin n → Bool)) = ∅ := by
              refine filter_false_of_mem fun x _ h => ?_
              exact h.2 (mem_insert_self _ _)
            rw [e1, e2]
            simp
          · have e1 : ({x ∈ cube (insert i K) (Function.update ρ i b) |
                  j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K} : Finset (Fin n → Bool))
                = ({x ∈ cube (insert i K) (Function.update ρ i b) |
                  j ∈ qset (if b then t₁ else t₀) x ∧ j ∉ insert i K}
                  : Finset (Fin n → Bool)) := by
              refine filter_congr fun x hx => ?_
              have hxi : x i = b := ((mem_cube_insert hi).mp hx).1
              rw [qset_query, hxi, mem_insert, mem_insert]
              tauto
            rw [e1]
            simp [hj]
        calc ∑ x ∈ cube (insert i K) (Function.update ρ i b),
              ∑ y, |f (hyb K (DTree.query i t₀ t₁) x y) - f y|
            ≤ ∑ x ∈ cube (insert i K) (Function.update ρ i b),
                (∑ y, (fun z => |f (Function.update z i b) - f z|)
                    (hyb (insert i K) (if b then t₁ else t₀) x y)
                  + ∑ y, |f (hyb (insert i K) (if b then t₁ else t₀) x y) - f y|) :=
              sum_le_sum hx
          _ = #(cube (insert i K) (Function.update ρ i b))
                  * ∑ z, |f (Function.update z i b) - f z|
                + ∑ x ∈ cube (insert i K) (Function.update ρ i b),
                    ∑ y, |f (hyb (insert i K) (if b then t₁ else t₀) x y) - f y| := by
              rw [sum_add_distrib, sum_hyb (if b then t₁ else t₀) (insert i K)
                (Function.update ρ i b) (fun z => |f (Function.update z i b) - f z|)]
          _ ≤ #(cube (insert i K) (Function.update ρ i b))
                  * ∑ z, |f (Function.update z i b) - f z|
                + ∑ j, (#{x ∈ cube (insert i K) (Function.update ρ i b) |
                    j ∈ qset (if b then t₁ else t₀) x ∧ j ∉ insert i K} : ℚ) * Jsum f j :=
              add_le_add_right (ihb b _ _) _
          _ = _ := by
              simp only [hcount, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
                mem_univ, ↓reduceIte]
              ring
      have hsplit : ∀ j, (#{x ∈ cube K ρ | j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K} : ℚ)
          = #{x ∈ cube (insert i K) (Function.update ρ i false) |
                j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K}
            + #{x ∈ cube (insert i K) (Function.update ρ i true) |
                j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K} := by
        intro j
        have h := sum_cube_split hi ρ
          (fun x => if j ∈ qset (DTree.query i t₀ t₁) x ∧ j ∉ K then (1 : ℚ) else 0)
        simp only [sum_boole] at h
        exact h
      have h0 := half false
      have h1 := half true
      have hU := sum_abs_update f i
      have hc := card_cube_insert hi ρ
      have hc2 := card_cube_split hi ρ
      rw [sum_cube_split hi]
      simp only [hsplit, add_mul, sum_add_distrib]
      rw [hc] at h0
      have hmul : (#(cube (insert i K) (Function.update ρ i true)) : ℚ)
            * (∑ z, |f (Function.update z i false) - f z|
              + ∑ z, |f (Function.update z i true) - f z|)
          = #(cube (insert i K) (Function.update ρ i true)) * (2 * Jsum f i) := by
        rw [hU]
      linarith

/-- The probability, over a uniform input, that the tree `t` queries variable `i`. -/
def delta (t : DTree n) (i : Fin n) : ℚ := (#{x | i ∈ qset t x} : ℚ) / 2 ^ n

theorem delta_nonneg (t : DTree n) (i : Fin n) : 0 ≤ delta t i :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- The `L¹` influence `E[|f x - f (x ⊕ eᵢ)|] / 2`; for `±1`-valued `f` it equals `Inf i f`. -/
def InfL1 (i : Fin n) (f : (Fin n → Bool) → ℚ) : ℚ := Ex fun x => |f x - f (flipAt x i)| / 2

theorem InfL1_eq_Jsum (i : Fin n) (f : (Fin n → Bool) → ℚ) : InfL1 i f = Jsum f i / 2 ^ n := by
  simp only [InfL1, Ex, Jsum, sum_div]

theorem IsSign.InfL1_eq (hf : IsSign f) (i : Fin n) : InfL1 i f = Inf i f := by
  unfold InfL1 Inf dflip
  congr 1
  funext x
  rcases hf x with h | h <;> rcases hf (flipAt x i) with h' | h' <;> rw [h, h'] <;> norm_num

/-- The answer of a decision tree depends only on the variables it queries. -/
theorem eval_eq_of_agree (t : DTree n) (x z : Fin n → Bool) (h : ∀ j ∈ qset t x, z j = x j) :
    t.eval z = t.eval x := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ =>
    have hi : z i = x i := h i (by rw [qset_query]; exact mem_insert_self _ _)
    simp only [DTree.eval, hi]
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih₀ fun j hj => h j (by simp [qset, hx, hj])
    · simp only [↓reduceIte]
      exact ih₁ fun j hj => h j (by simp [qset, hx, hj])

theorem eval_hyb (t : DTree n) (x y : Fin n → Bool) : t.eval (hyb ∅ t x y) = t.eval x :=
  eval_eq_of_agree t x _ fun j hj => by simp [hyb, hj]

/-- **The OSSS inequality, two-function form** (O'Donnell, Saks, Schramm, Servedio). For a
decision tree `t` computing `g` and an arbitrary `f`,
`|Cov(f, g)| ≤ ∑ i, δᵢ(t) * Infᵢ¹(f)`, where `δᵢ(t)` is the probability that `t` queries
variable `i` and `Infᵢ¹` is the `L¹` influence. -/
theorem osss_cov (t : DTree n) (f : (Fin n → Bool) → ℚ) :
    |Ex (fun x => f x * pm t.eval x) - Ex f * Ex (pm t.eval)| ≤ ∑ i, delta t i * InfL1 i f := by
  have hS : ∑ x, ∑ y, pm t.eval x * (f (hyb ∅ t x y) - f y)
      = 2 ^ n * ∑ x, f x * pm t.eval x - (∑ x, f x) * ∑ x, pm t.eval x := by
    have h1 : ∑ x, ∑ y, pm t.eval x * f (hyb ∅ t x y) = 2 ^ n * ∑ z, f z * pm t.eval z := by
      have h := sum_hyb t ∅ (fun _ => false) (fun z => f z * pm t.eval z)
      rw [cube_empty, card_univ, card_cube] at h
      rw [← h]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [pm, eval_hyb]
      ring
    have h2 : ∑ x, ∑ y, pm t.eval x * f y = (∑ x, f x) * ∑ x, pm t.eval x := by
      rw [sum_mul_sum, sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_comm _ _
    simp only [mul_sub, sum_sub_distrib]
    rw [h1, h2]
  have habs : |∑ x, ∑ y, pm t.eval x * (f (hyb ∅ t x y) - f y)|
      ≤ ∑ x, ∑ y, |f (hyb ∅ t x y) - f y| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    have h1 : |pm t.eval x| = 1 := by
      rcases isSign_pm t.eval x with h | h <;> rw [h] <;> norm_num
    rw [abs_mul, h1, one_mul]
  have hH := hybrid_bound f t ∅ (fun _ => false)
  rw [cube_empty] at hH
  simp only [notMem_empty, not_false_eq_true, and_true] at hH
  have e1 : Ex (fun x => f x * pm t.eval x) - Ex f * Ex (pm t.eval)
      = (∑ x, ∑ y, pm t.eval x * (f (hyb ∅ t x y) - f y)) / (2 ^ n * 2 ^ n) := by
    rw [hS]
    simp only [Ex]
    field_simp
  have e2 : ∑ i, delta t i * InfL1 i f
      = (∑ j, (#{x | j ∈ qset t x} : ℚ) * Jsum f j) / (2 ^ n * 2 ^ n) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [delta, InfL1_eq_Jsum]
    field_simp
  rw [e1, e2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n * 2 ^ n)]
  exact div_le_div_of_nonneg_right (habs.trans hH) (by positivity)

/-- **The OSSS inequality.** If the decision tree `t` computes `g` and queries variable `i`
with probability `δᵢ(t)` on a uniform input, then `Var g ≤ ∑ i, δᵢ(t) * Infᵢ(g)`. -/
theorem osss (t : DTree n) : Var (pm t.eval) ≤ ∑ i, delta t i * Inf i (pm t.eval) := by
  have h := osss_cov t (pm t.eval)
  have hv : Var (pm t.eval)
      = Ex (fun x => pm t.eval x * pm t.eval x) - Ex (pm t.eval) * Ex (pm t.eval) := by
    simp only [Var, sq]
  rw [hv]
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  exact sum_congr rfl fun i _ => by rw [(isSign_pm t.eval).InfL1_eq]

theorem card_qset_le (t : DTree n) (x : Fin n → Bool) : #(qset t x) ≤ t.depth := by
  induction t with
  | leaf b => simp [qset]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [DTree.depth]
    have hm0 := le_max_left t₀.depth t₁.depth
    have hm1 := le_max_right t₀.depth t₁.depth
    cases hx : x i
    · have e : qset (DTree.query i t₀ t₁) x = insert i (qset t₀ x) := by simp [qset, hx]
      have h := card_insert_le i (qset t₀ x)
      rw [e]
      omega
    · have e : qset (DTree.query i t₀ t₁) x = insert i (qset t₁ x) := by simp [qset, hx]
      have h := card_insert_le i (qset t₁ x)
      rw [e]
      omega

/-- The expected number of distinct variables queried is at most the depth. -/
theorem sum_delta_le_depth (t : DTree n) : ∑ i, delta t i ≤ t.depth := by
  have h1 : ∑ i, (#{x | i ∈ qset t x} : ℚ) = ∑ x, (#(qset t x) : ℚ) := by
    calc ∑ i, (#{x | i ∈ qset t x} : ℚ)
        = ∑ i, ∑ x, (if i ∈ qset t x then (1 : ℚ) else 0) := by simp only [sum_boole]
      _ = ∑ x, ∑ i, (if i ∈ qset t x then (1 : ℚ) else 0) := sum_comm
      _ = ∑ x, (#(qset t x) : ℚ) := by simp only [sum_boole, filter_mem_eq_inter, univ_inter]
  simp only [delta]
  rw [← sum_div, h1, div_le_iff₀ (by positivity)]
  calc ∑ x, (#(qset t x) : ℚ) ≤ ∑ _x : Fin n → Bool, (t.depth : ℚ) :=
        sum_le_sum fun x _ => by exact_mod_cast card_qset_le t x
    _ = t.depth * 2 ^ n := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_comm]

/-- A variable can only be influential where it is queried: `Infᵢ(g) ≤ δᵢ(t)`. -/
theorem Inf_le_delta (t : DTree n) (i : Fin n) : Inf i (pm t.eval) ≤ delta t i := by
  have hsub : ({x | t.eval (flipAt x i) ≠ t.eval x} : Finset (Fin n → Bool))
      ⊆ ({x | i ∈ qset t x} : Finset (Fin n → Bool)) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hni
    refine hx.2 (eval_eq_of_agree t x _ fun j hj => ?_)
    exact flipAt_ne x fun e : j = i => hni (e ▸ hj)
  rw [Inf_pm, delta]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)

/-- **Total influence is at most the expected number of queried variables**, which is at
most the average depth. -/
theorem totalInf_le_sum_delta (t : DTree n) : totalInf (pm t.eval) ≤ ∑ i, delta t i :=
  sum_le_sum fun i _ => Inf_le_delta t i

/-- **OSSS, maximum-influence form**: `Var g ≤ depth * max_i Infᵢ(g)`. -/
theorem osss_max (t : DTree n) {M : ℚ} (hM0 : 0 ≤ M) (hM : ∀ i, Inf i (pm t.eval) ≤ M) :
    Var (pm t.eval) ≤ t.depth * M := by
  calc Var (pm t.eval) ≤ ∑ i, delta t i * Inf i (pm t.eval) := osss t
    _ ≤ ∑ i, delta t i * M :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (delta_nonneg t i)
    _ = (∑ i, delta t i) * M := by rw [sum_mul]
    _ ≤ t.depth * M := mul_le_mul_of_nonneg_right (sum_delta_le_depth t) hM0

/-- **Every decision tree has an influential variable.** A Boolean function `g` of `n ≥ 1`
variables has a variable of influence at least `Var g / D(g)`, where `D` is the decision tree
depth of `PvsNP.Sens`. -/
theorem exists_influential (g : (Fin n → Bool) → Bool) (hn : 0 < n) :
    ∃ i, Var (pm g) ≤ Sens.D g * Inf i (pm g) := by
  obtain ⟨t, hd, ht⟩ := Sens.exists_dtree_depth_le_D g
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => Inf i (pm g)) univ_nonempty
  refine ⟨i, ?_⟩
  have h := osss_max t (Inf_nonneg i (pm t.eval)) fun j => by
    rw [ht]
    exact hi j (mem_univ j)
  rw [ht] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Inf_nonneg i (pm g)))

/-! ## Sanity checks: characters, dictators and parity -/

theorem isSign_chi (T : Finset (Fin n)) : IsSign (chi T) := fun x =>
  mul_self_eq_one_iff.mp (chi_mul_self T x)

/-- A dictator is the character of a singleton. -/
theorem pm_dictator (i : Fin n) : pm (fun x : Fin n → Bool => x i) = chi {i} := by
  funext x
  rw [chi_singleton]
  rfl

theorem degLE_chi (T : Finset (Fin n)) : DegLE #T (chi T) := by
  intro S hS
  have hne : S ≠ T := by
    rintro rfl
    exact lt_irrefl _ hS
  rw [hat_chi]
  simp [hne]

/-- The total influence of the parity on `T` is `|T|`: the bound `I f ≤ deg f` is attained. -/
theorem totalInf_chi (T : Finset (Fin n)) : totalInf (chi T) = #T := by
  rw [totalInf_eq]
  simp only [hat_chi]
  rw [sum_eq_single T]
  · simp
  · intro S _ hS
    simp [hS]
  · intro h
    exact absurd (mem_univ _) h

/-- A nonconstant character has variance `1`; so for a dictator `Var = I = 1` and the
Poincaré inequality is attained. -/
theorem Var_chi {T : Finset (Fin n)} (hT : T ≠ ∅) : Var (chi T) = 1 := by
  rw [(isSign_chi T).Var_eq, hat_chi]
  simp [hT.symm]

/-- The relevant variables of the parity on `T` are exactly the elements of `T`. -/
theorem relevant_chi (T : Finset (Fin n)) (j : Fin n) : Relevant (chi T) j ↔ j ∈ T := by
  unfold Relevant
  simp only [chi_flipAt]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hj
    simp [hj] at hx
  · intro hj
    refine ⟨fun _ => false, ?_⟩
    simp only [hj, ↓reduceIte]
    intro h
    have h0 := chi_ne_zero T (fun _ : Fin n => false)
    apply h0
    linarith

/-- The Nisan–Szegedy bound `d * 2 ^ (d - 1)` is attained for `d = 1`: a dictator has degree
`1` and exactly one relevant variable. -/
theorem card_relevant_dictator (i : Fin n) : #{j | Relevant (chi {i}) j} = 1 := by
  have h : ({j | Relevant (chi {i}) j} : Finset (Fin n)) = {i} := by
    ext j
    simp [relevant_chi]
  rw [h, card_singleton]

end PvsNP.Influence
