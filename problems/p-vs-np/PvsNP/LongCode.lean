import Mathlib

/-!
# Dictatorship testing with the long code: Håstad's three-query test

Points are `x : Fin n → ZMod 2`. A *table* is a function `f : (Fin n → ZMod 2) → ℝ` with
values `1` and `-1` (`IsSign`). The long code of the coordinate `i` is the dictator
`dictator i x = (-1) ^ (x i)`. This file contains the Fourier analysis of Håstad's test with
three queries, the gadget behind optimal inapproximability results. It is self-contained (the
Fourier analysis here is real-valued, normalised and indexed by sets of coordinates).

## Fourier analysis

`chi S x = ∏ i ∈ S, (-1) ^ (x i)` are the characters and
`hat f S = 2 ^ (-n) * ∑ x, f x * chi S x` the Fourier coefficients.
* `sum_chi_mul_chi`, `sum_chi_mul_chi'`: orthogonality in both variables.
* `inversion`: `f x = ∑ S, hat f S * chi S x`. `plancherel`, and `parseval`:
  `∑ S, hat f S ^ 2 = 1` for a table.

## Part 1: noise

`wt ε μ = ∏ i, if μ i = 1 then ε else 1 - ε` is the probability of the noise vector `μ` when
every coordinate is `1` with probability `ε` independently (`wt_nonneg`, `sum_wt`, `wt_eq`).
* `sum_wt_mul_chi`: `∑ μ, wt ε μ * chi S μ = (1 - 2ε) ^ |S|`.

## Part 2: the test

Pick `x`, `y` uniformly and `μ` with `ε`-noise, and accept iff `f x * f y * f (x + y + μ) = 1`.
`acceptProb ε f` is the probability of acceptance, as a weighted sum over `(x, y, μ)`.
* `corr_eq`: `E[f x * f y * f (x + y + μ)] = ∑ S, hat f S ^ 3 * (1 - 2ε) ^ |S|`, for every
  real function `f`.
* `acceptProb_eq`: for a table, `Pr[accept] = 1/2 + 1/2 * ∑ S, hat f S ^ 3 * (1 - 2ε) ^ |S|`.
* `acceptProb_dictator`: a dictator is accepted with probability `1 - ε`.
* `acceptProb_chi`, `acceptProb_chi_zero`: the character `χ_S` is accepted with probability
  `1/2 + (1 - 2ε) ^ |S| / 2`; without noise this is `1` for every `S`, which is why the noise is
  needed.
* `soundness`: if `Pr[accept] ≥ 1/2 + δ` with `δ > 0` and `0 ≤ ε ≤ 1/2`, there is `S` with
  `hat f S ≥ 2δ` and `(1 - 2ε) ^ |S| ≥ 2δ`. `soundness_explicit`: then
  `|S| ≤ log (1 / (2δ)) / (2ε)` (from `mul_le_log_of_le_pow`).
* `IsFolded f` means `f (x + 1) = -f x`. `hat_eq_zero_of_folded`: a folded function has no
  weight on sets of even size. `soundness_folded`: for a folded table the set `S` above is not
  empty and has odd size.

The proof of the formula: expand `f (x + y + μ)` by `inversion`; each term factors into
`hat f S` times two Fourier coefficients and the noise expectation. For soundness, bound
`∑ S, hat f S ^ 2 * (hat f S * (1 - 2ε) ^ |S|)` by the maximum of the second factor, using
`parseval`.

## Part 3: decoding

* `le_sum_sq_small`: if `Pr[accept] ≥ 1/2 + δ`, then
  `∑ hat f S ^ 2 ≥ δ` over the sets `S` with `(1 - 2ε) ^ |S| ≥ δ`
  (`le_sum_sq_small_nonempty`, `le_sum_sq_card_le`: for folded tables, over the nonempty such
  sets, and over the nonempty sets of size at most `k`, when `k ≥ log (1 / δ) / (2ε)`).
* `decodeProb f i = ∑ hat f S ^ 2 / |S|` over `S ∋ i` is the probability that the decoding
  "pick `S` with probability `hat f S ^ 2`, then a uniform element of `S`" outputs `i`
  (`sum_decodeProb`, `sum_decodeProb_of_folded`: a probability distribution for a folded table).
* `lowInf k f i = ∑ hat f S ^ 2` over `S ∋ i` with `|S| ≤ k`. `card_list_mul_le`: at most
  `k / τ` coordinates have `lowInf k f i ≥ τ`.
* `list_decoding`: for a folded table with `Pr[accept] ≥ 1/2 + δ`, noise rate `ε > 0` and
  `k ≥ log (1 / (2δ)) / (2ε)`, some coordinate has `lowInf k f i ≥ 4δ²`, and at most
  `k / (4δ²)` coordinates do. `exists_decodeProb_ge`: the decoding outputs such a coordinate
  with probability at least `4δ² / k`, a bound that does not depend on `n`.

## Part 4: linear equations with three variables

For a table `t` in additive notation the test checks the equation
`t x + t y + t (x + y + μ) = 0` between three entries. `linFrac ε t` is the weighted fraction
of satisfied equations.
* `linFrac_dictator`: the dictator `x ↦ x i` satisfies a `1 - ε` fraction.
* `linFrac_soundness`, `linFrac_soundness_folded`: a table satisfying a `1/2 + δ` fraction
  agrees on a `1/2 + δ` fraction of the points with the parity of a set `S` with
  `(1 - 2ε) ^ |S| ≥ 2δ` (nonempty and of odd size if `t (x + 1) = t x + 1`).
* Counting form for the noise rate `p / q`: the coins are `x`, `y` and a seed
  `r : Fin n → Fin q`, with noise `noiseOf p r`. `card_accepting`: the number of accepting
  coins is `acceptProb (p / q) f * (2 ^ n * 2 ^ n * q ^ n)`. `numSat_dictator`,
  `numSat_soundness`: the two statements above as counts of satisfied equations.

## What is not proved

This is the analysis of the long-code (dictatorship) test only. Label Cover, the parallel
repetition theorem (Raz), the PCP theorem, the composition of this test with Label Cover, and
Håstad's inapproximability theorem for linear equations and for MAX-3SAT are NOT proved here.
No NP-hardness statement is made, and nothing here says anything about P versus NP.
-/

namespace PvsNP.LongCode

open Finset

variable {n : ℕ}

/-! ## Signs and characters -/

/-- The sign `(-1) ^ u` of a bit `u`, as a real number. -/
def sgn (u : ZMod 2) : ℝ := if u = 0 then 1 else -1

/-- A bit is `0` or `1`. -/
theorem bit_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u
  decide

/-- The sign of the bit `0` is `1`. -/
@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- The sign of the bit `1` is `-1`. -/
@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn]

/-- The sign is multiplicative. -/
theorem sgn_add (u v : ZMod 2) : sgn (u + v) = sgn u * sgn v := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;> simp [h11]

/-- A sign squares to one. -/
theorem sgn_mul_self (u : ZMod 2) : sgn u * sgn u = 1 := by
  rcases bit_cases u with rfl | rfl <;> simp

/-- `1 + sgn u` is `2` for `u = 0` and `0` otherwise. -/
theorem one_add_sgn (u : ZMod 2) : 1 + sgn u = if u = 0 then 2 else 0 := by
  rcases bit_cases u with rfl | rfl <;> norm_num

/-- The character `χ_S(x) = (-1) ^ (∑ i ∈ S, x i)` of `(ZMod 2)^n`. -/
def chi (S : Finset (Fin n)) (x : Fin n → ZMod 2) : ℝ := ∏ i ∈ S, sgn (x i)

/-- The character of the empty set is constant one. -/
@[simp] theorem chi_empty (x : Fin n → ZMod 2) : chi ∅ x = 1 := prod_empty

/-- The character of a singleton reads one coordinate. -/
@[simp] theorem chi_singleton (i : Fin n) (x : Fin n → ZMod 2) : chi {i} x = sgn (x i) :=
  prod_singleton _ _

/-- Characters are multiplicative. -/
theorem chi_add (S : Finset (Fin n)) (x y : Fin n → ZMod 2) :
    chi S (x + y) = chi S x * chi S y := by
  simp only [chi, Pi.add_apply, sgn_add, prod_mul_distrib]

/-- A character squares to one. -/
theorem chi_mul_self (S : Finset (Fin n)) (x : Fin n → ZMod 2) : chi S x * chi S x = 1 := by
  rw [chi, ← prod_mul_distrib]
  simp [sgn_mul_self]

/-- A character takes the values `1` and `-1` only. -/
theorem chi_eq_or (S : Finset (Fin n)) (x : Fin n → ZMod 2) : chi S x = 1 ∨ chi S x = -1 := by
  have h := chi_mul_self S x
  have h' : (chi S x - 1) * (chi S x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The value of a character at the all-ones vector is the parity of its size. -/
theorem chi_ones (S : Finset (Fin n)) : chi S 1 = (-1) ^ #S := by
  simp [chi]

/-- A character is the sign of the parity of the coordinates in `S`. -/
theorem chi_eq_sgn_sum (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    chi S x = sgn (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [chi, prod_insert hi, sum_insert hi, sgn_add, ← ih, chi]

/-- A sum over the cube of a product of functions of single coordinates factors. -/
theorem sum_prod_coord (g : Fin n → ZMod 2 → ℝ) :
    ∑ x : Fin n → ZMod 2, ∏ i, g i (x i) = ∏ i, (g i 0 + g i 1) := by
  rw [← Fintype.prod_sum]
  refine prod_congr rfl fun i _ => ?_
  exact Fin.sum_univ_two (g i)

/-- There are `2 ^ n` points. -/
theorem card_points : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by
  simp [ZMod.card]

/-- **Orthogonality of characters.** -/
theorem sum_chi_mul_chi (S T : Finset (Fin n)) :
    ∑ x, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  have h : ∀ x : Fin n → ZMod 2, chi S x * chi T x =
      ∏ i, (if i ∈ S then sgn (x i) else 1) * (if i ∈ T then sgn (x i) else 1) := by
    intro x
    rw [prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem, chi, chi]
  simp only [h]
  rw [sum_prod_coord fun i u => (if i ∈ S then sgn u else 1) * (if i ∈ T then sgn u else 1)]
  split_ifs with hST
  · subst hST
    have : ∀ i : Fin n, ((if i ∈ S then sgn 0 else 1) * (if i ∈ S then sgn 0 else 1) +
        (if i ∈ S then sgn 1 else 1) * (if i ∈ S then sgn 1 else 1) : ℝ) = 2 := by
      intro i
      by_cases hi : i ∈ S <;> simp [hi] <;> norm_num
    refine (prod_congr rfl fun i _ => this i).trans ?_
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hc
      exact hST (Finset.ext fun i => not_not.mp fun hi => hc ⟨i, hi⟩)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

/-- **Orthogonality of characters, in the other variable.** -/
theorem sum_chi_mul_chi' (x y : Fin n → ZMod 2) :
    ∑ S, chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, sgn (x i + y i) := by
    intro S
    rw [← chi_add]
    rfl
  simp only [h]
  rw [← powerset_univ, ← prod_one_add]
  simp only [one_add_sgn]
  split_ifs with hxy
  · subst hxy
    simp [CharTwo.add_self_eq_zero]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact hxy (funext fun i => not_not.mp fun hi => hc ⟨i, hi⟩)
    refine prod_eq_zero (mem_univ i) ?_
    have : x i + y i ≠ 0 := fun h0 => hi (CharTwo.add_eq_zero.mp h0)
    simp [this]

/-! ## Fourier coefficients -/

/-- The Fourier coefficient `f̂(S) = 2 ^ (-n) * ∑ x, f x * χ_S x`. -/
noncomputable def hat (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x, f x * chi S x) / 2 ^ n

/-- The unnormalised form of the Fourier coefficient. -/
theorem sum_mul_chi (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n)) :
    ∑ x, f x * chi S x = 2 ^ n * hat f S := by
  rw [hat]
  field_simp

/-- **Fourier inversion**: `f x = ∑ S, f̂(S) * χ_S x`. -/
theorem inversion (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) :
    ∑ S, hat f S * chi S x = f x := by
  have h : ∀ S : Finset (Fin n), hat f S * chi S x =
      (∑ y, f y * (chi S y * chi S x)) / 2 ^ n := by
    intro S
    rw [hat, div_mul_eq_mul_div, sum_mul]
    simp only [mul_assoc]
  simp only [h]
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, sum_chi_mul_chi']
  simp

/-- **Plancherel**: `∑ S, f̂(S) * ĝ(S)` is the average of `f * g`. -/
theorem plancherel (f g : (Fin n → ZMod 2) → ℝ) :
    ∑ S, hat f S * hat g S = (∑ x, f x * g x) / 2 ^ n := by
  have h : ∀ S : Finset (Fin n), hat f S * hat g S =
      (∑ x, g x * (hat f S * chi S x)) / 2 ^ n := by
    intro S
    rw [hat, hat, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← hat]
    ring
  simp only [h]
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, inversion]
  congr 1
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- A table: a function on the cube with values `1` and `-1`. -/
def IsSign (f : (Fin n → ZMod 2) → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

/-- A table squares to one. -/
theorem IsSign.mul_self {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (x : Fin n → ZMod 2) :
    f x * f x = 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Characters are tables. -/
theorem isSign_chi (S : Finset (Fin n)) : IsSign (chi S) := chi_eq_or S

/-- **Parseval** for a table: `∑ S, f̂(S) ^ 2 = 1`. -/
theorem parseval {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) : ∑ S, hat f S ^ 2 = 1 := by
  have h := plancherel f f
  simp only [hf.mul_self, sum_const, card_univ, nsmul_eq_mul, mul_one, card_points] at h
  simp only [sq, h]
  exact div_self (by positivity)

/-- The Fourier coefficients of a table have square at most one. -/
theorem hat_sq_le_one {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (S : Finset (Fin n)) :
    hat f S ^ 2 ≤ 1 := by
  rw [← parseval hf]
  exact single_le_sum (f := fun T => hat f T ^ 2) (fun T _ => sq_nonneg _) (mem_univ S)

/-- The Fourier coefficients of a table have absolute value at most one. -/
theorem abs_hat_le_one {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (S : Finset (Fin n)) :
    |hat f S| ≤ 1 := by
  have h := hat_sq_le_one hf S
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

/-- The Fourier coefficients of a character: `1` at its own set and `0` elsewhere. -/
theorem hat_chi (T S : Finset (Fin n)) : hat (chi T) S = if S = T then 1 else 0 := by
  rw [hat, sum_chi_mul_chi]
  by_cases h : T = S
  · subst h
    simp
  · have h' : ¬ S = T := fun h' => h h'.symm
    simp [h, h']

/-! ## Part 1: noise -/

/-- The weight of a noise vector `μ`: every coordinate is `1` with probability `ε`,
independently. -/
def wt (ε : ℝ) (μ : Fin n → ZMod 2) : ℝ := ∏ i, if μ i = 1 then ε else 1 - ε

/-- The weights are nonnegative for `0 ≤ ε ≤ 1`. -/
theorem wt_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (μ : Fin n → ZMod 2) : 0 ≤ wt ε μ := by
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact h0
  · linarith

/-- The weight of `μ` is `ε ^ |μ| * (1 - ε) ^ (n - |μ|)`. -/
theorem wt_eq (ε : ℝ) (μ : Fin n → ZMod 2) :
    wt ε μ = ε ^ #{i | μ i = 1} * (1 - ε) ^ #{i | ¬ μ i = 1} := by
  rw [wt, prod_ite, prod_const, prod_const]

/-- The weights sum to one. -/
theorem sum_wt (ε : ℝ) : ∑ μ : Fin n → ZMod 2, wt ε μ = 1 := by
  unfold wt
  rw [sum_prod_coord fun _ u => if u = 1 then ε else 1 - ε]
  simp

/-- **The noise lemma**: the expectation of `χ_S` under `ε`-noise is `(1 - 2ε) ^ |S|`. -/
theorem sum_wt_mul_chi (ε : ℝ) (S : Finset (Fin n)) :
    ∑ μ, wt ε μ * chi S μ = (1 - 2 * ε) ^ #S := by
  have h : ∀ μ : Fin n → ZMod 2, wt ε μ * chi S μ =
      ∏ i, (if μ i = 1 then ε else 1 - ε) * (if i ∈ S then sgn (μ i) else 1) := by
    intro μ
    rw [prod_mul_distrib, Fintype.prod_ite_mem, wt, chi]
  simp only [h]
  rw [sum_prod_coord fun i u => (if u = 1 then ε else 1 - ε) * (if i ∈ S then sgn u else 1)]
  have h2 : ∀ i : Fin n, ((if (0 : ZMod 2) = 1 then ε else 1 - ε) * (if i ∈ S then sgn 0 else 1) +
      (if (1 : ZMod 2) = 1 then ε else 1 - ε) * (if i ∈ S then sgn 1 else 1) : ℝ) =
      if i ∈ S then 1 - 2 * ε else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
      ring
    · simp [hi]
  refine (prod_congr rfl fun i _ => h2 i).trans ?_
  rw [Fintype.prod_ite_mem, prod_const]

/-! ## Part 2: Håstad's test -/

/-- The expectation of `f x * f y * f (x + y + μ)` for uniform `x`, `y` and `ε`-noise `μ`. -/
noncomputable def corr (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  (∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * f (x + y + μ))) / (2 ^ n * 2 ^ n)

/-- The probability that Håstad's test accepts the table `f`: pick `x`, `y` uniformly and `μ`
with `ε`-noise, and accept iff `f x * f y * f (x + y + μ) = 1`. -/
noncomputable def acceptProb (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  (∑ x, ∑ y, ∑ μ, wt ε μ * (if f x * f y * f (x + y + μ) = 1 then 1 else 0)) / (2 ^ n * 2 ^ n)

/-- **The Fourier formula for the test**, valid for all real functions:
`E[f x * f y * f (x + y + μ)] = ∑ S, f̂(S) ^ 3 * (1 - 2ε) ^ |S|`. -/
theorem corr_eq (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    corr ε f = ∑ S, hat f S ^ 3 * (1 - 2 * ε) ^ #S := by
  -- expand the third factor by Fourier inversion
  have h1 : ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * f (x + y + μ)) =
      ∑ S, ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ))) := by
    symm
    calc ∑ S, ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ)))
        = ∑ x, ∑ S, ∑ y, ∑ μ, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ))) := sum_comm
      _ = ∑ x, ∑ y, ∑ S, ∑ μ, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ))) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ x, ∑ y, ∑ μ, ∑ S, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ))) :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm
      _ = ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * f (x + y + μ)) := by
          simp only [← mul_sum, inversion]
  -- each term factors
  have h2 : ∀ S : Finset (Fin n),
      ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ))) =
        2 ^ n * 2 ^ n * (hat f S ^ 3 * (1 - 2 * ε) ^ #S) := by
    intro S
    have h3 : (∑ x, f x * chi S x) * (∑ y, f y * chi S y) * (∑ μ, wt ε μ * chi S μ) =
        ∑ x, ∑ y, ∑ μ, (f x * chi S x) * (f y * chi S y) * (wt ε μ * chi S μ) := by
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
    calc ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * (hat f S * chi S (x + y + μ)))
        = hat f S *
            ∑ x, ∑ y, ∑ μ, (f x * chi S x) * (f y * chi S y) * (wt ε μ * chi S μ) := by
          simp only [mul_sum]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun μ _ => ?_
          rw [chi_add, chi_add]
          ring
      _ = 2 ^ n * 2 ^ n * (hat f S ^ 3 * (1 - 2 * ε) ^ #S) := by
          rw [← h3, sum_mul_chi, sum_wt_mul_chi]
          ring
  rw [corr, h1]
  simp only [h2]
  rw [← mul_sum]
  have hpos : (2 : ℝ) ^ n * 2 ^ n ≠ 0 := by positivity
  field_simp

/-- For a table, the acceptance probability is `1/2 + 1/2 * E[f x * f y * f (x + y + μ)]`. -/
theorem acceptProb_eq_corr (ε : ℝ) {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) :
    acceptProb ε f = 1 / 2 + 1 / 2 * corr ε f := by
  have hind : ∀ x y z : Fin n → ZMod 2,
      (if f x * f y * f z = 1 then (1 : ℝ) else 0) = 1 / 2 + 1 / 2 * (f x * f y * f z) := by
    intro x y z
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> rcases hf z with hz | hz <;>
      rw [hx, hy, hz] <;> norm_num
  have hsum : ∑ _x : Fin n → ZMod 2, ∑ _y : Fin n → ZMod 2, ∑ μ : Fin n → ZMod 2, wt ε μ =
      2 ^ n * 2 ^ n := by
    simp only [sum_wt, sum_const, card_univ, nsmul_eq_mul, mul_one, card_points]
  have hnum : ∑ x, ∑ y, ∑ μ, wt ε μ * (if f x * f y * f (x + y + μ) = 1 then (1 : ℝ) else 0) =
      1 / 2 * (2 ^ n * 2 ^ n) +
        1 / 2 * ∑ x, ∑ y, ∑ μ, wt ε μ * (f x * f y * f (x + y + μ)) := by
    rw [← hsum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun μ _ => ?_
    rw [hind]
    ring
  rw [acceptProb, corr, hnum]
  have hpos : (2 : ℝ) ^ n * 2 ^ n ≠ 0 := by positivity
  field_simp

/-- **The acceptance formula for Håstad's test.** For a table `f`,
`Pr[accept] = 1/2 + 1/2 * ∑ S, f̂(S) ^ 3 * (1 - 2ε) ^ |S|`. -/
theorem acceptProb_eq (ε : ℝ) {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) :
    acceptProb ε f = 1 / 2 + 1 / 2 * ∑ S, hat f S ^ 3 * (1 - 2 * ε) ^ #S := by
  rw [acceptProb_eq_corr ε hf, corr_eq]

/-- The acceptance probability is nonnegative. -/
theorem acceptProb_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (f : (Fin n → ZMod 2) → ℝ) :
    0 ≤ acceptProb ε f := by
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun μ _ => ?_)
    (by positivity)
  exact mul_nonneg (wt_nonneg h0 h1 μ) (by split_ifs <;> norm_num)

/-- The acceptance probability is at most one. -/
theorem acceptProb_le_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (f : (Fin n → ZMod 2) → ℝ) :
    acceptProb ε f ≤ 1 := by
  have hsum : ∑ _x : Fin n → ZMod 2, ∑ _y : Fin n → ZMod 2, ∑ μ : Fin n → ZMod 2, wt ε μ =
      2 ^ n * 2 ^ n := by
    simp only [sum_wt, sum_const, card_univ, nsmul_eq_mul, mul_one, card_points]
  rw [acceptProb, div_le_one (by positivity), ← hsum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun μ _ => ?_
  exact mul_le_of_le_one_right (wt_nonneg h0 h1 μ) (by split_ifs <;> norm_num)

/-! ### Completeness -/

/-- The dictator (long code) of the coordinate `i`: the table `x ↦ (-1) ^ (x i)`. -/
def dictator (i : Fin n) (x : Fin n → ZMod 2) : ℝ := sgn (x i)

/-- A dictator is the character of a singleton. -/
theorem dictator_eq_chi (i : Fin n) : dictator i = chi {i} := by
  funext x
  simp [dictator]

/-- A dictator is a table. -/
theorem isSign_dictator (i : Fin n) : IsSign (dictator i) := by
  rw [dictator_eq_chi]
  exact isSign_chi _

/-- **Acceptance probability of a character**: `1/2 + (1 - 2ε) ^ |S| / 2`. With noise, a
character of large support passes with probability about `1/2`. -/
theorem acceptProb_chi (ε : ℝ) (S : Finset (Fin n)) :
    acceptProb ε (chi S) = 1 / 2 + (1 - 2 * ε) ^ #S / 2 := by
  rw [acceptProb_eq ε (isSign_chi S)]
  simp [hat_chi]
  ring

/-- **Completeness**: a dictator is accepted with probability `1 - ε`. -/
theorem acceptProb_dictator (ε : ℝ) (i : Fin n) : acceptProb ε (dictator i) = 1 - ε := by
  rw [dictator_eq_chi, acceptProb_chi, card_singleton]
  ring

/-- **Without noise every character passes**: for `ε = 0` every `χ_S`, of any size, is
accepted with probability one. This is why the noise is needed. -/
theorem acceptProb_chi_zero (S : Finset (Fin n)) : acceptProb 0 (chi S) = 1 := by
  rw [acceptProb_chi]
  norm_num

/-! ### Soundness -/

/-- If a table is accepted with probability at least `1/2 + δ`, some coefficient is large
after damping: `2δ ≤ f̂(S) * (1 - 2ε) ^ |S|`. -/
theorem exists_hat_mul_pow_ge (ε : ℝ) {δ : ℝ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) : ∃ S, 2 * δ ≤ hat f S * (1 - 2 * ε) ^ #S := by
  obtain ⟨S, -, hmax⟩ := exists_max_image (univ : Finset (Finset (Fin n)))
    (fun S => hat f S * (1 - 2 * ε) ^ #S) ⟨∅, mem_univ _⟩
  refine ⟨S, ?_⟩
  rw [acceptProb_eq ε hf] at hacc
  have hle : ∑ T, hat f T ^ 3 * (1 - 2 * ε) ^ #T ≤ hat f S * (1 - 2 * ε) ^ #S := by
    calc ∑ T, hat f T ^ 3 * (1 - 2 * ε) ^ #T
        = ∑ T, hat f T ^ 2 * (hat f T * (1 - 2 * ε) ^ #T) :=
          sum_congr rfl fun T _ => by ring
      _ ≤ ∑ T, hat f T ^ 2 * (hat f S * (1 - 2 * ε) ^ #S) :=
          sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hmax T (mem_univ T)) (sq_nonneg _)
      _ = hat f S * (1 - 2 * ε) ^ #S := by rw [← sum_mul, parseval hf, one_mul]
  linarith

/-- **Soundness of Håstad's test.** If a table is accepted with probability at least
`1/2 + δ`, there is a set `S` with `f̂(S) ≥ 2δ` which is small: `(1 - 2ε) ^ |S| ≥ 2δ`. -/
theorem soundness {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hacc : 1 / 2 + δ ≤ acceptProb ε f) :
    ∃ S, 2 * δ ≤ hat f S ∧ 2 * δ ≤ (1 - 2 * ε) ^ #S := by
  obtain ⟨S, hS⟩ := exists_hat_mul_pow_ge ε hf hacc
  have hρ0 : 0 ≤ (1 - 2 * ε) ^ #S := pow_nonneg (by linarith) _
  have hρ1 : (1 - 2 * ε) ^ #S ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hh := abs_le.mp (abs_hat_le_one hf S)
  have hh0 : 0 ≤ hat f S := by
    by_contra hneg
    have : hat f S * (1 - 2 * ε) ^ #S ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) hρ0
    linarith
  refine ⟨S, ?_, ?_⟩
  · calc 2 * δ ≤ hat f S * (1 - 2 * ε) ^ #S := hS
      _ ≤ hat f S * 1 := mul_le_mul_of_nonneg_left hρ1 hh0
      _ = hat f S := mul_one _
  · calc 2 * δ ≤ hat f S * (1 - 2 * ε) ^ #S := hS
      _ ≤ 1 * (1 - 2 * ε) ^ #S := mul_le_mul_of_nonneg_right hh.2 hρ0
      _ = (1 - 2 * ε) ^ #S := one_mul _

/-- The multiplicative size bound `(1 - 2ε) ^ k ≥ η` in explicit form:
`k * 2ε ≤ log (1 / η)`. -/
theorem mul_le_log_of_le_pow {ε η : ℝ} (hε : ε ≤ 1 / 2) (hη : 0 < η) {k : ℕ}
    (h : η ≤ (1 - 2 * ε) ^ k) : (k : ℝ) * (2 * ε) ≤ Real.log (1 / η) := by
  have h1 : (1 - 2 * ε) ^ k ≤ Real.exp (-(2 * ε)) ^ k :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) k
  rw [← Real.exp_natCast_mul] at h1
  have h2 : η ≤ Real.exp (k * -(2 * ε)) := h.trans h1
  have h3 : Real.log η ≤ k * -(2 * ε) := by
    have := Real.log_le_log hη h2
    rwa [Real.log_exp] at this
  rw [one_div, Real.log_inv]
  linarith

/-- **Soundness, explicit size bound.** If a table is accepted with probability at least
`1/2 + δ` at noise rate `ε > 0`, there is a set `S` with `f̂(S) ≥ 2δ` and
`|S| ≤ log (1 / (2δ)) / (2ε)`. -/
theorem soundness_explicit {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hacc : 1 / 2 + δ ≤ acceptProb ε f) :
    ∃ S, 2 * δ ≤ hat f S ∧ (#S : ℝ) ≤ Real.log (1 / (2 * δ)) / (2 * ε) := by
  obtain ⟨S, h1, h2⟩ := soundness hε0.le hε hδ hf hacc
  refine ⟨S, h1, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_log_of_le_pow hε (by positivity) h2

/-! ### Folding -/

/-- A folded (odd) table: `f (x + 1) = -f x`, where `1` is the all-ones vector. -/
def IsFolded (f : (Fin n → ZMod 2) → ℝ) : Prop := ∀ x, f (x + 1) = -f x

/-- A folded function has no Fourier weight on sets of even size. -/
theorem hat_eq_zero_of_folded {f : (Fin n → ZMod 2) → ℝ} (hf : IsFolded f)
    {S : Finset (Fin n)} (hS : Even #S) : hat f S = 0 := by
  have h1 : ∑ x, f x * chi S x = ∑ x, f (x + 1) * chi S (x + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin n → ZMod 2)) fun x => f x * chi S x).symm
  have h2 : ∑ x, f (x + 1) * chi S (x + 1) = -∑ x, f x * chi S x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hf x, chi_add, chi_ones, hS.neg_one_pow]
    ring
  have h3 : ∑ x, f x * chi S x = 0 := by linarith
  rw [hat, h3, zero_div]

/-- A folded function has no constant term. -/
theorem hat_empty_of_folded {f : (Fin n → ZMod 2) → ℝ} (hf : IsFolded f) : hat f ∅ = 0 :=
  hat_eq_zero_of_folded hf (by simp)

/-- A set carrying Fourier weight of a folded function has odd size; it is not empty. -/
theorem odd_of_hat_ne_zero {f : (Fin n → ZMod 2) → ℝ} (hf : IsFolded f) {S : Finset (Fin n)}
    (h : hat f S ≠ 0) : Odd #S :=
  Nat.not_even_iff_odd.mp fun he => h (hat_eq_zero_of_folded hf he)

/-- Characters of odd size are folded. -/
theorem isFolded_chi {S : Finset (Fin n)} (hS : Odd #S) : IsFolded (chi S) := by
  intro x
  rw [chi_add, chi_ones, hS.neg_one_pow]
  ring

/-- Dictators are folded. -/
theorem isFolded_dictator (i : Fin n) : IsFolded (dictator i) := by
  rw [dictator_eq_chi]
  exact isFolded_chi (by simp)

/-- **Soundness for folded tables.** If a folded table is accepted with probability at least
`1/2 + δ`, there is a nonempty set `S` of odd size with `f̂(S) ≥ 2δ` and
`(1 - 2ε) ^ |S| ≥ 2δ`, hence `|S| * 2ε ≤ log (1 / (2δ))`. -/
theorem soundness_folded {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hfold : IsFolded f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Odd #S ∧ 2 * δ ≤ hat f S ∧
      2 * δ ≤ (1 - 2 * ε) ^ #S ∧ (#S : ℝ) * (2 * ε) ≤ Real.log (1 / (2 * δ)) := by
  obtain ⟨S, h1, h2⟩ := soundness hε0 hε hδ hf hacc
  have hodd : Odd #S := odd_of_hat_ne_zero hfold (by linarith)
  exact ⟨S, card_pos.mp hodd.pos, hodd, h1, h2, mul_le_log_of_le_pow hε (by positivity) h2⟩

/-! ## Part 3: decoding to a short list -/

/-- **Fourier weight on small sets.** If a table is accepted with probability at least
`1/2 + δ`, the sets `S` with `(1 - 2ε) ^ |S| ≥ δ` carry Fourier weight at least `δ`. -/
theorem le_sum_sq_small {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hacc : 1 / 2 + δ ≤ acceptProb ε f) :
    δ ≤ ∑ S with δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 2 := by
  rw [acceptProb_eq ε hf] at hacc
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n)))
    (fun S => δ ≤ (1 - 2 * ε) ^ #S) (fun S => hat f S ^ 3 * (1 - 2 * ε) ^ #S)
  have hterm : ∀ S : Finset (Fin n), hat f S * (1 - 2 * ε) ^ #S ≤ (1 - 2 * ε) ^ #S := by
    intro S
    have hρ0 : 0 ≤ (1 - 2 * ε) ^ #S := pow_nonneg (by linarith) _
    calc hat f S * (1 - 2 * ε) ^ #S ≤ 1 * (1 - 2 * ε) ^ #S :=
          mul_le_mul_of_nonneg_right (abs_le.mp (abs_hat_le_one hf S)).2 hρ0
      _ = (1 - 2 * ε) ^ #S := one_mul _
  have hgood : ∑ S with δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 3 * (1 - 2 * ε) ^ #S ≤
      ∑ S with δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 2 := by
    refine sum_le_sum fun S _ => ?_
    have hρ1 : (1 - 2 * ε) ^ #S ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc hat f S ^ 3 * (1 - 2 * ε) ^ #S
        = hat f S ^ 2 * (hat f S * (1 - 2 * ε) ^ #S) := by ring
      _ ≤ hat f S ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ((hterm S).trans hρ1) (sq_nonneg _)
      _ = hat f S ^ 2 := mul_one _
  have hbad : ∑ S with ¬ δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 3 * (1 - 2 * ε) ^ #S ≤ δ := by
    calc ∑ S with ¬ δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 3 * (1 - 2 * ε) ^ #S
        ≤ ∑ S with ¬ δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 2 * δ := by
          refine sum_le_sum fun S hS => ?_
          rw [mem_filter] at hS
          calc hat f S ^ 3 * (1 - 2 * ε) ^ #S
              = hat f S ^ 2 * (hat f S * (1 - 2 * ε) ^ #S) := by ring
            _ ≤ hat f S ^ 2 * δ :=
                mul_le_mul_of_nonneg_left ((hterm S).trans (not_le.mp hS.2).le) (sq_nonneg _)
      _ = (∑ S with ¬ δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 2) * δ := by rw [sum_mul]
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          rw [← parseval hf]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => sq_nonneg _
      _ = δ := one_mul _
  linarith

/-- **Fourier weight on small nonempty sets**, for folded tables: with probability at least
`δ` a set drawn with probability `f̂(S) ^ 2` is nonempty and has `(1 - 2ε) ^ |S| ≥ δ`. -/
theorem le_sum_sq_small_nonempty {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hfold : IsFolded f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) :
    δ ≤ ∑ S with S.Nonempty ∧ δ ≤ (1 - 2 * ε) ^ #S, hat f S ^ 2 := by
  refine (le_sum_sq_small hε0 hε hδ hf hacc).trans (le_of_eq ?_)
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hne : S.Nonempty
  · simp [hne]
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [hat_empty_of_folded hfold]

/-- **Fourier weight on nonempty sets of bounded size**, for folded tables: with probability
at least `δ` a set drawn with probability `f̂(S) ^ 2` is nonempty and has at most `k`
elements, for every `k ≥ log (1 / δ) / (2ε)`. -/
theorem le_sum_sq_card_le {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hfold : IsFolded f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) (k : ℕ) (hk : Real.log (1 / δ) / (2 * ε) ≤ k) :
    δ ≤ ∑ S with S.Nonempty ∧ #S ≤ k, hat f S ^ 2 := by
  refine (le_sum_sq_small_nonempty hε0.le hε hδ hf hfold hacc).trans ?_
  refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => sq_nonneg _
  rw [mem_filter] at hS ⊢
  refine ⟨hS.1, hS.2.1, ?_⟩
  have h1 : (#S : ℝ) ≤ Real.log (1 / δ) / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_log_of_le_pow hε hδ hS.2.2
  exact Nat.cast_le.mp (h1.trans hk)

/-- The probability that the decoding outputs the coordinate `i`: pick a set `S` with
probability `f̂(S) ^ 2`, then a uniformly random element of `S`. -/
noncomputable def decodeProb (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) : ℝ :=
  ∑ S with i ∈ S, hat f S ^ 2 / #S

/-- Decoding probabilities are nonnegative. -/
theorem decodeProb_nonneg (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) : 0 ≤ decodeProb f i :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Double counting of pairs `i ∈ S`. -/
theorem sum_sum_mem (g : Finset (Fin n) → ℝ) :
    ∑ i, ∑ S with i ∈ S, g S = ∑ S, (#S : ℝ) * g S := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp

/-- The decoding outputs some coordinate exactly when the chosen set is not empty. -/
theorem sum_decodeProb (f : (Fin n → ZMod 2) → ℝ) :
    ∑ i, decodeProb f i = ∑ S with S.Nonempty, hat f S ^ 2 := by
  unfold decodeProb
  rw [sum_sum_mem, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hne : S.Nonempty
  · have h0 : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
    simp only [hne, ↓reduceIte]
    field_simp
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- For a folded table the decoding probabilities form a probability distribution on the
coordinates. -/
theorem sum_decodeProb_of_folded {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f)
    (hfold : IsFolded f) : ∑ i, decodeProb f i = 1 := by
  rw [sum_decodeProb, ← parseval hf, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hne : S.Nonempty
  · simp [hne]
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [hat_empty_of_folded hfold]

/-- The influence of the coordinate `i` on `f` through sets of size at most `k`:
`∑ f̂(S) ^ 2` over the sets `S ∋ i` with `|S| ≤ k`. -/
noncomputable def lowInf (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) : ℝ :=
  ∑ S with i ∈ S ∧ #S ≤ k, hat f S ^ 2

/-- Influences are nonnegative. -/
theorem lowInf_nonneg (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) : 0 ≤ lowInf k f i :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The influences through sets of size at most `k` sum to at most `k`. -/
theorem sum_lowInf_le {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (k : ℕ) :
    ∑ i, lowInf k f i ≤ k := by
  have h1 : ∀ i : Fin n, lowInf k f i =
      ∑ S with i ∈ S, if #S ≤ k then hat f S ^ 2 else 0 := by
    intro i
    simp only [lowInf, sum_filter, ite_and]
  simp only [h1]
  rw [sum_sum_mem]
  calc ∑ S : Finset (Fin n), (#S : ℝ) * (if #S ≤ k then hat f S ^ 2 else 0)
      ≤ ∑ S : Finset (Fin n), (k : ℝ) * hat f S ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        split_ifs with hS
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (sq_nonneg _)
        · rw [mul_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    _ = k := by rw [← mul_sum, parseval hf, mul_one]

/-- **The list of candidate coordinates is short**: at most `k / τ` coordinates have influence
at least `τ` through sets of size at most `k`. -/
theorem card_list_mul_le {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (k : ℕ) (τ : ℝ) :
    (#{i | τ ≤ lowInf k f i} : ℝ) * τ ≤ k := by
  calc (#{i | τ ≤ lowInf k f i} : ℝ) * τ = ∑ i with τ ≤ lowInf k f i, τ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i with τ ≤ lowInf k f i, lowInf k f i :=
        sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, lowInf k f i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => lowInf_nonneg k f i
    _ ≤ k := sum_lowInf_le hf k

/-- The decoding outputs `i` with probability at least `lowInf k f i / k`. -/
theorem lowInf_le_mul_decodeProb (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    lowInf k f i ≤ k * decodeProb f i := by
  unfold lowInf decodeProb
  rw [mul_sum]
  calc ∑ S with i ∈ S ∧ #S ≤ k, hat f S ^ 2
      ≤ ∑ S with i ∈ S ∧ #S ≤ k, (k : ℝ) * (hat f S ^ 2 / #S) := by
        refine sum_le_sum fun S hS => ?_
        rw [mem_filter] at hS
        have hpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hS.2.1⟩)
        rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS.2.2) (sq_nonneg _)
    _ ≤ ∑ S with i ∈ S, (k : ℝ) * (hat f S ^ 2 / #S) := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        rw [mem_filter] at hS ⊢
        exact ⟨hS.1, hS.2.1⟩

/-- **List decoding.** If a folded table is accepted with probability at least `1/2 + δ` at
noise rate `ε > 0` and `k ≥ log (1 / (2δ)) / (2ε)`, then some coordinate has influence at
least `4δ²` through sets of size at most `k`, and at most `k / (4δ²)` coordinates do. -/
theorem list_decoding {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hfold : IsFolded f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) (k : ℕ)
    (hk : Real.log (1 / (2 * δ)) / (2 * ε) ≤ k) :
    (∃ i, 4 * δ ^ 2 ≤ lowInf k f i) ∧
      (#{i | 4 * δ ^ 2 ≤ lowInf k f i} : ℝ) * (4 * δ ^ 2) ≤ k := by
  refine ⟨?_, card_list_mul_le hf k _⟩
  obtain ⟨S, ⟨i, hi⟩, -, h1, -, h3⟩ := soundness_folded hε0.le hε hδ hf hfold hacc
  have hSk : #S ≤ k := by
    have h4 : (#S : ℝ) ≤ Real.log (1 / (2 * δ)) / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      exact h3
    exact Nat.cast_le.mp (h4.trans hk)
  refine ⟨i, ?_⟩
  calc 4 * δ ^ 2 = (2 * δ) ^ 2 := by ring
    _ ≤ hat f S ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ lowInf k f i :=
        single_le_sum (f := fun T => hat f T ^ 2) (fun T _ => sq_nonneg _)
          (mem_filter.mpr ⟨mem_univ S, hi, hSk⟩)

/-- **List decoding, with the explicit size bound** `k = ⌈log (1 / (2δ)) / (2ε)⌉`. -/
theorem list_decoding_ceil {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hfold : IsFolded f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) :
    ∃ i, 4 * δ ^ 2 ≤ lowInf ⌈Real.log (1 / (2 * δ)) / (2 * ε)⌉₊ f i :=
  (list_decoding hε0 hε hδ hf hfold hacc _ (Nat.le_ceil _)).1

/-- **Decoding succeeds with probability independent of `n`.** Under the hypotheses of
`list_decoding`, some coordinate is output by the decoding with probability at least
`4δ² / k`. -/
theorem exists_decodeProb_ge {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsSign f) (hfold : IsFolded f)
    (hacc : 1 / 2 + δ ≤ acceptProb ε f) (k : ℕ)
    (hk : Real.log (1 / (2 * δ)) / (2 * ε) ≤ k) :
    ∃ i, 4 * δ ^ 2 ≤ k * decodeProb f i := by
  obtain ⟨i, hi⟩ := (list_decoding hε0 hε hδ hf hfold hacc k hk).1
  exact ⟨i, hi.trans (lowInf_le_mul_decodeProb k f i)⟩

/-! ## Part 4: the test as a system of linear equations with three variables -/

/-- The weighted fraction of the equations `t x + t y + t (x + y + μ) = 0` satisfied by the
table `t` (in additive notation), for uniform `x`, `y` and `ε`-noise `μ`. -/
noncomputable def linFrac (ε : ℝ) (t : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  (∑ x, ∑ y, ∑ μ, wt ε μ * (if t x + t y + t (x + y + μ) = 0 then 1 else 0)) /
    (2 ^ n * 2 ^ n)

/-- The sign of a bit is one exactly for the bit zero. -/
theorem sgn_eq_one_iff (u : ZMod 2) : sgn u = 1 ↔ u = 0 := by
  rcases bit_cases u with rfl | rfl <;> norm_num

/-- The sign of a table in additive notation is a table. -/
theorem isSign_sgn (t : (Fin n → ZMod 2) → ZMod 2) : IsSign fun x => sgn (t x) := by
  intro x
  rcases bit_cases (t x) with h | h <;> simp [h]

/-- The equations of the test are the acceptance condition of Håstad's test. -/
theorem linFrac_eq_acceptProb (ε : ℝ) (t : (Fin n → ZMod 2) → ZMod 2) :
    linFrac ε t = acceptProb ε fun x => sgn (t x) := by
  unfold linFrac acceptProb
  simp only [← sgn_add, sgn_eq_one_iff]

/-- **Completeness for the equations**: the dictator table `x ↦ x i` satisfies a `1 - ε`
fraction. -/
theorem linFrac_dictator (ε : ℝ) (i : Fin n) : linFrac ε (fun x => x i) = 1 - ε := by
  rw [linFrac_eq_acceptProb]
  exact acceptProb_dictator ε i

/-- The Fourier coefficient at `S` of a table in additive notation measures its agreement
with the parity of the coordinates in `S`. -/
theorem hat_sgn (t : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) :
    hat (fun x => sgn (t x)) S = 2 * (#{x | t x = ∑ i ∈ S, x i} : ℝ) / 2 ^ n - 1 := by
  have h : ∀ x : Fin n → ZMod 2, sgn (t x) * chi S x =
      2 * (if t x = ∑ i ∈ S, x i then (1 : ℝ) else 0) - 1 := by
    intro x
    rw [chi_eq_sgn_sum, ← sgn_add]
    by_cases hx : t x = ∑ i ∈ S, x i
    · simp [hx, CharTwo.add_self_eq_zero]
      norm_num
    · have hne : t x + ∑ i ∈ S, x i ≠ 0 := fun h0 => hx (CharTwo.add_eq_zero.mp h0)
      simp [hx, sgn, hne]
  rw [hat]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one, card_points]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- **Soundness for the equations.** If a table satisfies at least a `1/2 + δ` fraction of
the equations, it agrees on at least a `1/2 + δ` fraction of the points with the parity of a
set `S` of coordinates which is small: `(1 - 2ε) ^ |S| ≥ 2δ`. -/
theorem linFrac_soundness {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    (t : (Fin n → ZMod 2) → ZMod 2) (hacc : 1 / 2 + δ ≤ linFrac ε t) :
    ∃ S : Finset (Fin n), 2 * δ ≤ (1 - 2 * ε) ^ #S ∧
      (1 / 2 + δ) * 2 ^ n ≤ #{x | t x = ∑ i ∈ S, x i} := by
  rw [linFrac_eq_acceptProb] at hacc
  obtain ⟨S, h1, h2⟩ := soundness hε0 hε hδ (isSign_sgn t) hacc
  refine ⟨S, h2, ?_⟩
  rw [hat_sgn, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h1
  linarith

/-- **Soundness for the equations, folded tables.** If moreover `t (x + 1) = t x + 1`, the
set `S` is not empty and has odd size. -/
theorem linFrac_soundness_folded {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    (t : (Fin n → ZMod 2) → ZMod 2) (hfold : ∀ x, t (x + 1) = t x + 1)
    (hacc : 1 / 2 + δ ≤ linFrac ε t) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Odd #S ∧ 2 * δ ≤ (1 - 2 * ε) ^ #S ∧
      (1 / 2 + δ) * 2 ^ n ≤ #{x | t x = ∑ i ∈ S, x i} := by
  rw [linFrac_eq_acceptProb] at hacc
  have hfold' : IsFolded fun x => sgn (t x) := by
    intro x
    change sgn (t (x + 1)) = -sgn (t x)
    rw [hfold x, sgn_add, sgn_one]
    ring
  obtain ⟨S, hne, hodd, h1, h2, -⟩ :=
    soundness_folded hε0 hε hδ (isSign_sgn t) hfold' hacc
  refine ⟨S, hne, hodd, h2, ?_⟩
  rw [hat_sgn, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h1
  linarith

/-! ## Counting form for a rational noise rate -/

/-- The noise vector of a seed `r : Fin n → Fin q` at rate `p / q`: the coordinate `i` is `1`
exactly when `r i < p`. -/
def noiseOf (p : ℕ) {q : ℕ} (r : Fin n → Fin q) : Fin n → ZMod 2 :=
  fun i => if (r i : ℕ) < p then 1 else 0

/-- The number of seeds with noise vector `μ` is `q ^ n` times the weight of `μ`. -/
theorem card_noiseOf_eq {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) (μ : Fin n → ZMod 2) :
    (#{r : Fin n → Fin q | noiseOf p r = μ} : ℝ) = (q : ℝ) ^ n * wt (p / q) μ := by
  classical
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hlt : #{a : Fin q | (a : ℕ) < p} = p := by
    rw [Fin.card_filter_val_lt, min_eq_right hp]
  have hge : #{a : Fin q | ¬ (a : ℕ) < p} = q - p := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
      (fun a : Fin q => (a : ℕ) < p)
    rw [hlt, card_univ, Fintype.card_fin] at h
    omega
  have hset : ({r : Fin n → Fin q | noiseOf p r = μ} : Finset (Fin n → Fin q)) =
      Fintype.piFinset fun i =>
        ({a : Fin q | (if (a : ℕ) < p then (1 : ZMod 2) else 0) = μ i} : Finset (Fin q)) := by
    ext r
    simp [noiseOf, funext_iff, Fintype.mem_piFinset]
  have hq_pow : (q : ℝ) ^ n = ∏ _i : Fin n, (q : ℝ) := by simp
  rw [hset, Fintype.card_piFinset, Nat.cast_prod, wt, hq_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases bit_cases (μ i) with h | h
  · have hfil : ({a : Fin q | (if (a : ℕ) < p then (1 : ZMod 2) else 0) = μ i} :
        Finset (Fin q)) = ({a : Fin q | ¬ (a : ℕ) < p} : Finset (Fin q)) := by
      ext a
      simp [h]
    rw [hfil, hge, h, Nat.cast_sub hp]
    simp only [zero_ne_one, ↓reduceIte]
    field_simp
  · have hfil : ({a : Fin q | (if (a : ℕ) < p then (1 : ZMod 2) else 0) = μ i} :
        Finset (Fin q)) = ({a : Fin q | (a : ℕ) < p} : Finset (Fin q)) := by
      ext a
      by_cases ha : (a : ℕ) < p <;> simp [ha, h]
    rw [hfil, hlt, h]
    simp only [↓reduceIte]
    field_simp

/-- **The acceptance probability counts accepting coins.** For the noise rate `p / q`, let the
coins be `x`, `y` and a seed `r : Fin n → Fin q`, all uniform, with noise `noiseOf p r`. The
number of accepting coins is `acceptProb (p / q) f` times the number `2 ^ n * 2 ^ n * q ^ n`
of all coins. -/
theorem card_accepting {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) (f : (Fin n → ZMod 2) → ℝ) :
    (#{c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → Fin q) |
        f c.1 * f c.2.1 * f (c.1 + c.2.1 + noiseOf p c.2.2) = 1} : ℝ) =
      acceptProb (p / q) f * (2 ^ n * 2 ^ n * q ^ n) := by
  classical
  have h1 : (#{c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → Fin q) |
        f c.1 * f c.2.1 * f (c.1 + c.2.1 + noiseOf p c.2.2) = 1} : ℝ) =
      ∑ x, ∑ y, ∑ r : Fin n → Fin q,
        (if f x * f y * f (x + y + noiseOf p r) = 1 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  have h2 : ∀ x y : Fin n → ZMod 2, ∑ r : Fin n → Fin q,
      (if f x * f y * f (x + y + noiseOf p r) = 1 then (1 : ℝ) else 0) =
        (q : ℝ) ^ n * ∑ μ, wt (p / q) μ * (if f x * f y * f (x + y + μ) = 1 then 1 else 0) := by
    intro x y
    rw [← sum_fiberwise' univ (noiseOf p)
      (fun μ => if f x * f y * f (x + y + μ) = 1 then (1 : ℝ) else 0), mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_const, nsmul_eq_mul, card_noiseOf_eq hp hq, mul_assoc]
  rw [h1, acceptProb]
  simp only [h2, ← mul_sum]
  have hpos : (2 : ℝ) ^ n * 2 ^ n ≠ 0 := by positivity
  field_simp

/-- The number of coins `(x, y, r)` whose equation `t x + t y + t (x + y + μ) = 0`, with
`μ = noiseOf p r`, is satisfied by the table `t`. -/
def numSat (p q : ℕ) (t : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  #{c : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → Fin q) |
    t c.1 + t c.2.1 + t (c.1 + c.2.1 + noiseOf p c.2.2) = 0}

/-- The number of satisfied equations is `linFrac (p / q) t` times the number of coins. -/
theorem numSat_eq {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) (t : (Fin n → ZMod 2) → ZMod 2) :
    (numSat p q t : ℝ) = linFrac (p / q) t * (2 ^ n * 2 ^ n * q ^ n) := by
  rw [linFrac_eq_acceptProb, ← card_accepting hp hq, numSat]
  simp only [← sgn_add, sgn_eq_one_iff]

/-- **The 3-LIN gadget, completeness.** A dictator table satisfies exactly a `(q - p) / q`
fraction of the equations. -/
theorem numSat_dictator {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) (i : Fin n) :
    (numSat p q (fun x : Fin n → ZMod 2 => x i) : ℝ) * q =
      (q - p) * (2 ^ n * 2 ^ n * q ^ n) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [numSat_eq hp hq, linFrac_dictator]
  field_simp

/-- **The 3-LIN gadget, soundness.** A table satisfying at least a `1/2 + δ` fraction of the
equations agrees on at least a `1/2 + δ` fraction of the points with the parity of a set `S`
of coordinates with `(1 - 2p/q) ^ |S| ≥ 2δ`. -/
theorem numSat_soundness {p q : ℕ} (hp : 2 * p ≤ q) (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ)
    (t : (Fin n → ZMod 2) → ZMod 2)
    (h : (1 / 2 + δ) * (2 ^ n * 2 ^ n * q ^ n) ≤ numSat p q t) :
    ∃ S : Finset (Fin n), 2 * δ ≤ (1 - 2 * ((p : ℝ) / q)) ^ #S ∧
      (1 / 2 + δ) * 2 ^ n ≤ #{x | t x = ∑ i ∈ S, x i} := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp' : (p : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_iff₀ hq']
    have : ((2 * p : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr hp
    push_cast at this
    linarith
  rw [numSat_eq (by omega) hq] at h
  have hpos : (0 : ℝ) < 2 ^ n * 2 ^ n * q ^ n := by positivity
  exact linFrac_soundness (by positivity) hp' hδ t (le_of_mul_le_mul_right h hpos)

/-! ## Sanity checks -/

/-- The decoding of a dictator outputs its coordinate with probability one. -/
theorem decodeProb_dictator (i j : Fin n) :
    decodeProb (dictator i) j = if j = i then 1 else 0 := by
  rw [decodeProb, dictator_eq_chi, sum_filter]
  simp only [hat_chi]
  rw [sum_eq_single {i}]
  · by_cases hji : j = i <;> simp [hji]
  · intro S _ hS
    simp [hS]
  · simp

/-- The hypotheses of the soundness and decoding theorems are satisfiable: a dictator is a
folded table accepted with probability `1/2 + δ` for `δ = 1/2 - ε`. -/
example {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) (i : Fin n) (k : ℕ)
    (hk : Real.log (1 / (2 * (1 / 2 - ε))) / (2 * ε) ≤ k) :
    ∃ j, 4 * (1 / 2 - ε) ^ 2 ≤ lowInf k (dictator i) j :=
  (list_decoding hε0 hε.le (by linarith) (isSign_dictator i) (isFolded_dictator i)
    (by rw [acceptProb_dictator]; linarith) k hk).1

end PvsNP.LongCode
