import PvsNP.CountingGap
import PvsNP.Complement

/-!
# A time lower bound for one explicit language and what would suffice for P ≠ NP

Here we combine the finite counting proof with the machine simulation. The
lower bound applies to arbitrary time functions, without monotonicity. The
upper bound required to place the counting language in NP is open.
-/

namespace PvsNP.CountingGap

open Simulation Filter

theorem hard_no_poly : ¬ HasPolyCircuits hardLanguage := by
  rintro ⟨p, h⟩
  obtain ⟨n, hn⟩ := no_poly_circuits p
  obtain ⟨s, hs, C, hC⟩ := h n
  exact hn s hs C hC

theorem hard_not_inP : ¬ InP hardLanguage := fun h => hard_no_poly h.hasPolyCircuits

theorem sample_not_inP : ¬ InP (Sample.language budget) :=
  fun h => Sample.no_poly_at_budget h.hasPolyCircuits

theorem time_gate_bound {M : Decider} {T : ℕ → ℕ} (h : M.DecidesWithin hardLanguage T)
    (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n ≤ (costBound M.toVerifier (T n) + 2) * (2 * n + 1) := by
  obtain ⟨s, hs, C, hC⟩ := h.circuits n
  by_contra! hlt
  apply finite_lower_bound n hn s _ C hC
  exact hs.trans ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * n + 1)).mpr (by omega))

private theorem quadratic (V : Verifier) (t : ℕ) :
    costBound V t + 2 ≤ (width V.tm (probes V) (popBound V.tm) + 30) * (t + 1) ^ 2 := by
  have h : width V.tm (probes V) (t * popBound V.tm) ≤
      width V.tm (probes V) (popBound V.tm) * (t + 1) := by
    unfold width
    ring_nf
    omega
  unfold costBound
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left t h) _) _)
  generalize width V.tm (probes V) (popBound V.tm) = k
  ring_nf
  omega

/-- The constant depends only on the machine. At every positive length the
worst-case time is at least sqrt(2^n / (K (2n+1))) - 1. -/
theorem exponential_time_lower_bound (M : Decider) :
    ∃ K : ℕ, 0 < K ∧ ∀ T : ℕ → ℕ, M.DecidesWithin hardLanguage T →
      ∀ n ≥ 1, 2 ^ n ≤ K * (T n + 1) ^ 2 * (2 * n + 1) := by
  refine ⟨width M.toVerifier.tm (probes M.toVerifier) (popBound M.toVerifier.tm) + 30,
    by omega, fun T h n hn => ?_⟩
  exact (time_gate_bound h n hn).trans (Nat.mul_le_mul_right _ (quadratic _ _))

/-- Agreement on an unbounded sequence of complete lengths would suffice.
No efficient way to get such agreement is asserted. -/
theorem separation_of_agreement {L : Lang} (hl : L ∈ NP ∪ coNP)
    (ha : ∃ᶠ n : ℕ in atTop, ∀ x : Bits n, List.ofFn x ∈ L ↔ List.ofFn x ∈ hardLanguage) :
    PNeNP := by
  intro heq
  have hP : InP L := by
    rcases hl with h | h
    · exact p_eq_np_iff.mp heq _ h
    · exact inP_compl_iff.mp (p_eq_np_iff.mp heq _ h)
  obtain ⟨p, hp⟩ := hP.hasPolyCircuits
  obtain ⟨n, ha, hn⟩ := (ha.and_eventually (eventually_no_poly_circuits p)).exists
  obtain ⟨s, hs, C, hC⟩ := hp n
  exact hn s hs C fun x => (ha x).symm.trans (hC x)

end PvsNP.CountingGap
