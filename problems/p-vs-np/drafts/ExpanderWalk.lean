import Mathlib

/-!
# Expander walks (draft)
-/

open Finset Matrix

namespace PvsNP.Expander

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A random-walk operator: a symmetric, entrywise nonnegative matrix whose rows sum to `1`. -/
structure IsWalk (P : Matrix V V ℝ) : Prop where
  symm : ∀ u v, P u v = P v u
  nonneg : ∀ u v, 0 ≤ P u v
  row_sum : ∀ u, ∑ v, P u v = 1

/-- `P` is a spectral `lam`-expander: a walk operator that shrinks the `ℓ²` norm of every
mean-zero vector by the factor `lam ≥ 0`. -/
structure IsExpander (P : Matrix V V ℝ) (lam : ℝ) : Prop extends IsWalk P where
  lam_nonneg : 0 ≤ lam
  contract : ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ v, (P *ᵥ f) v ^ 2 ≤ lam ^ 2 * ∑ v, f v ^ 2

namespace IsWalk

variable {P : Matrix V V ℝ}

lemma mulVec_apply (f : V → ℝ) (u : V) : (P *ᵥ f) u = ∑ v, P u v * f v := rfl

/-- Columns of a walk operator also sum to `1` (by symmetry). -/
lemma col_sum (hP : IsWalk P) (v : V) : ∑ u, P u v = 1 := by
  simp_rw [hP.symm _ v]; exact hP.row_sum v

/-- A walk operator fixes constant vectors: `P 1 = 1`, and more generally `P c = c`. -/
lemma mulVec_const (hP : IsWalk P) (c : ℝ) : P *ᵥ (fun _ => c) = fun _ => c := by
  funext u
  rw [mulVec_apply, ← Finset.sum_mul, hP.row_sum, one_mul]

/-- A walk operator preserves the total sum of a vector. -/
lemma sum_mulVec (hP : IsWalk P) (f : V → ℝ) : ∑ u, (P *ᵥ f) u = ∑ u, f u := by
  simp_rw [mulVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, hP.col_sum, one_mul]

/-- A walk operator preserves mean zero. -/
lemma sum_mulVec_eq_zero (hP : IsWalk P) {f : V → ℝ} (hf : ∑ u, f u = 0) :
    ∑ u, (P *ᵥ f) u = 0 := by rw [hP.sum_mulVec, hf]

/-- Pointwise Jensen: `(P f)(u)² ≤ ∑ P u v f(v)²`. -/
lemma sq_mulVec_le (hP : IsWalk P) (f : V → ℝ) (u : V) :
    (P *ᵥ f) u ^ 2 ≤ ∑ v, P u v * f v ^ 2 := by
  rw [mulVec_apply]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun v => P u v * f v) (f := fun v => P u v) (g := fun v => P u v * f v ^ 2)
    (fun v _ => hP.nonneg u v) (fun v _ => mul_nonneg (hP.nonneg u v) (sq_nonneg _))
    (fun v _ => le_of_eq (by ring))
  simpa [hP.row_sum u] using h

/-- A walk operator does not increase the `ℓ²` norm: `∑ (P f)² ≤ ∑ f²`. -/
lemma sum_sq_mulVec_le (hP : IsWalk P) (f : V → ℝ) :
    ∑ u, (P *ᵥ f) u ^ 2 ≤ ∑ u, f u ^ 2 := by
  calc ∑ u, (P *ᵥ f) u ^ 2 ≤ ∑ u, ∑ v, P u v * f v ^ 2 :=
        Finset.sum_le_sum fun u _ => hP.sq_mulVec_le f u
    _ = ∑ v, f v ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul, hP.col_sum, one_mul]

end IsWalk

end PvsNP.Expander
