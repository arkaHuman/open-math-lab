import PvsNP.CircuitSupport
import PvsNP.SignalSubstitution

/-!
# A polynomial bound on witness elimination gives circuits for NP

At each input length, use one verifier circuit per possible witness
length, project out that circuit's witness inputs, then OR the answers.
The empty witness has its own circuit. No padding convention is needed.
-/

namespace PvsNP.Projection
open Simulation

private theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using Nat.add_le_add hf hg
  | monomial i c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- Copy a circuit into any computation using the same input wires. -/
private theorem copy_cost {n s : ℕ} (C : Circuit n s) :
    Cost (emptyCircuit n) s C.eval := by
  intro t D _
  obtain ⟨E, he, hw⟩ := substitute_signals D C id (avail_input D)
  exact ⟨_, le_rfl, E, he, hw (n+s-1)⟩

/-- Select among finitely many alternatives using NAND gates. -/
private theorem alternatives {n b : ℕ} (P : ℕ → Bits n → Prop)
    (h : ∀ i, ∃ s ≤ b, ∃ C : Circuit n s, ∀ x, P i x ↔ C.eval x = true)
    (k : ℕ) :
    ∃ t ≤ k * (3 * b + 5) + 2, ∃ D : Circuit n t,
      ∀ x, (∃ i < k, P i x) ↔ D.eval x = true := by
  classical
  have hc : Cost (emptyCircuit n) (k * (3 * b + 5))
      (fun x => decide (∃ i < k, P i x)) := by
    induction k with
    | zero => simpa using (avail_false (emptyCircuit n)).free
    | succ k ih =>
      obtain ⟨s, hs, C, hC⟩ := h k
      have step := (copy_cost C).mux (cost_const (emptyCircuit n) true) ih
      rw [Nat.succ_mul]
      convert step.weaken (b := k * (3 * b + 5) + (3 * b + 5)) (by omega) using 1
      funext x
      have he : (∃ i < k+1, P i x) ↔ P k x ∨ ∃ i < k, P i x := by
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
          · exact Or.inl hx
          · exact Or.inr ⟨i, hlt, hx⟩
        · rintro (hx | ⟨i, hi, hx⟩)
          · exact ⟨k, by omega, hx⟩
          · exact ⟨i, by omega, hx⟩
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, he, hC]
      cases C.eval x <;> simp
  obtain ⟨t, ht, C, hC⟩ := hc.realize
  exact ⟨t, ht, C, by simp [hC]⟩

theorem np_poly_of_bound
    (h : ∃ p : Polynomial ℕ, ∀ {n m s : ℕ} (C : Circuit (n+m) s),
      ∃ t ≤ p.eval s, ∃ D : Circuit n t, ∀ x, accepts C x ↔ D.eval x = true)
    {L : Lang} (hn : InNP L) : HasPolyCircuits L := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨V, a, q, r, hV, hc⟩ := hn.verifier_circuits
  refine ⟨(q + 1) * (3 * p.comp r + 5) + 2, fun n => ?_⟩
  let P (m : ℕ) (x : Bits n) : Prop :=
    ∃ w : Bits m, V.AcceptsInTime (List.ofFn x) (List.ofFn w) (a.eval n)
  have one (m : ℕ) : ∃ s ≤ p.eval (r.eval n), ∃ C : Circuit n s,
      ∀ x, P m x ↔ C.eval x = true := by
    obtain ⟨s, hs, C, hC⟩ := hc n m
    obtain ⟨t, ht, D, hD⟩ := hp C
    refine ⟨t, ht.trans (eval_mono p hs), D, fun x => ?_⟩
    exact (exists_congr fun w => hC x w).trans (hD x)
  obtain ⟨t, ht, D, hD⟩ := alternatives P one (q.eval n + 1)
  refine ⟨t, ?_, D, fun x => ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_mul, Polynomial.eval_comp] using ht
  · rw [hV, List.length_ofFn, ← hD]
    constructor
    · rintro ⟨w, hw, ha⟩
      exact ⟨w.length, Nat.lt_succ_of_le hw, w.get, by simpa only [List.ofFn_get] using ha⟩
    · rintro ⟨m, hm, w, hw⟩
      exact ⟨List.ofFn w, by rw [List.length_ofFn]; omega, hw⟩

end PvsNP.Projection
