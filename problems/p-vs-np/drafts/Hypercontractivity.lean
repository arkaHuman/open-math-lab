import Mathlib
import PvsNP.LongCode

namespace PvsNP.Hyper

open Finset PvsNP.LongCode

variable {n : ℕ}

/-! ## Polynomials, averages and flips -/

/-- The multilinear polynomial `∑ S, c S * χ_S` with coefficient table `c`. -/
noncomputable def poly (c : Finset (Fin n) → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  ∑ S, c S * chi S x

/-- The average `E f = 2 ^ (-n) * ∑ x, f x` of a function on the cube. -/
noncomputable def E (f : (Fin n → ZMod 2) → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

/-- The unit vector `e_a`; adding it flips coordinate `a`. -/
def e (a : Fin n) : Fin n → ZMod 2 := Pi.single a 1

/-- Pairing a function with a polynomial. -/
theorem sum_mul_poly (f : (Fin n → ZMod 2) → ℝ) (c : Finset (Fin n) → ℝ) :
    ∑ x, f x * poly c x = 2 ^ n * ∑ S, hat f S * c S := by
  simp only [poly, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have h := sum_mul_chi f S
  calc ∑ x, f x * (c S * chi S x) = c S * ∑ x, f x * chi S x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h]; ring

/-- The Fourier coefficients of a polynomial are its coefficients. -/
theorem hat_poly (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : hat (poly c) S = c S := by
  have h : ∑ x, poly c x * chi S x = 2 ^ n * c S := by
    simp only [poly, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi]
    simp [mul_comm]
  rw [hat, h]
  field_simp

/-- Fourier inversion as an identity of functions. -/
theorem poly_hat (f : (Fin n → ZMod 2) → ℝ) : poly (hat f) = f :=
  funext fun x => inversion f x

/-- **Parseval** for a polynomial. -/
theorem sum_sq_poly (c : Finset (Fin n) → ℝ) :
    ∑ x, poly c x ^ 2 = 2 ^ n * ∑ S, c S ^ 2 := by
  have h := sum_mul_poly (poly c) c
  simp only [hat_poly] at h
  simp only [sq, h]

/-- Flipping a coordinate twice does nothing. -/
theorem add_e_add_e (a : Fin n) (x : Fin n → ZMod 2) : x + e a + e a = x := by
  ext j
  simp [add_assoc, CharTwo.add_self_eq_zero]

/-- The character of a unit vector. -/
theorem chi_e (S : Finset (Fin n)) (a : Fin n) : chi S (e a) = if a ∈ S then -1 else 1 := by
  classical
  have h : ∀ j, sgn (e a j) = if a = j then -1 else 1 := by
    intro j
    by_cases hj : a = j
    · subst hj; simp [e]
    · have : j ≠ a := fun h => hj h.symm
      simp [e, Pi.single_eq_of_ne this, hj]
  simp only [chi, h]
  rw [prod_ite_eq]
  simp

/-- Flipping coordinate `a` negates its sign. -/
theorem sgn_add_e (a : Fin n) (x : Fin n → ZMod 2) : sgn ((x + e a) a) = -sgn (x a) := by
  simp [Pi.add_apply, sgn_add, e]

/-- A function that ignores coordinate `a` is uncorrelated with the sign of `x a`. -/
theorem sum_sgn_mul_eq_zero (a : Fin n) (F : (Fin n → ZMod 2) → ℝ)
    (hF : ∀ x, F (x + e a) = F x) : ∑ x, sgn (x a) * F x = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (e a)) (fun x => sgn (x a) * F x)
  simp only [Equiv.coe_addRight, sgn_add_e, hF, neg_mul, sum_neg_distrib] at h
  linarith

end PvsNP.Hyper
