import Mathlib
import PvsNP.ResWidthDag

/-!
# Nullstellensatz degree lower bounds for Tseitin formulas

Test file.
-/

namespace PvsNP.NS

open Finset
open scoped symmDiff

variable {K : Type*} [Field K] {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W]
  [DecidableEq W]

/-! ## The model -/

/-- The multilinear monomial `y^A`, as its coefficient vector. -/
def mono (K : Type*) [Field K] (A : Finset E) : Finset E → K := fun B => if B = A then 1 else 0

/-- The combination `∑ v, ∑ S, g v S • (y^S * y^(inc v) - σ v • y^S)` of the Tseitin axioms. -/
def combo (inc : W → Finset E) (σ : W → K) (g : W → Finset E → K) : Finset E → K :=
  ∑ v, ∑ S, g v S • (mono K (S ∆ inc v) - σ v • mono K S)

/-- `g` is a Nullstellensatz refutation with multipliers of degree at most `d`. -/
def Refutes (inc : W → Finset E) (σ : W → K) (d : ℕ) (g : W → Finset E → K) : Prop :=
  (∀ v S, d < S.card → g v S = 0) ∧ combo inc σ g = mono K ∅

/-! ## Part 1: the dual criterion -/

/-- Pairing a polynomial with a functional `D` on monomials. -/
def pairL (D : Finset E → K) : (Finset E → K) →ₗ[K] K where
  toFun p := ∑ B, D B * p B
  map_add' p q := by simp [mul_add, sum_add_distrib]
  map_smul' c p := by simp [mul_sum, mul_left_comm]

theorem pairL_mono (D : Finset E → K) (A : Finset E) : pairL D (mono K A) = D A := by
  simp [pairL, mono]

/-- **Dual criterion.** -/
theorem not_refutes_of_design {inc : W → Finset E} {σ : W → K} {d : ℕ}
    (D : Finset E → K) (hD0 : D ∅ = 1)
    (hD : ∀ v S, S.card ≤ d → D (S ∆ inc v) = σ v * D S) (g : W → Finset E → K) :
    ¬ Refutes inc σ d g := by
  rintro ⟨hdeg, hcombo⟩
  have h := congrArg (pairL D) hcombo
  rw [pairL_mono, hD0] at h
  have h0 : pairL D (combo inc σ g) = 0 := by
    simp only [combo, map_sum, map_smul, map_sub, pairL_mono, smul_eq_mul]
    refine sum_eq_zero fun v _ => sum_eq_zero fun S _ => ?_
    by_cases hS : d < S.card
    · simp [hdeg v S hS]
    · rw [hD v S (by omega)]; ring
  rw [h0] at h
  exact zero_ne_one h

end PvsNP.NS
