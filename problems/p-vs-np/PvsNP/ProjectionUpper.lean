import PvsNP.CircuitSupport
import PvsNP.SignalSubstitution

/-!
# Eliminating existential inputs by exhaustive search

Generate true once and use it for all witness bits set to true. For each
witness, copy the original circuit with constants on its witness wires.
The new output is ORed with the previous answer using three NAND gates.
-/

namespace PvsNP.Projection
open Simulation

variable {n m s : ℕ}

/-- Maintain both the constant and the disjunction as available signals.
For a nonempty set of witnesses, the disjunction is the last gate. -/
private theorem accumulate (C : Circuit (n+m) s) (S : Finset (Bits m)) :
    ∃ t ≤ S.card * (s+3) + 1, ∃ D : Circuit n t, Avail D (fun _ => true) ∧
      ∃ f : Signal n, Avail D f ∧ (S.Nonempty → D.eval = f) ∧
        ∀ x, (∃ w ∈ S, C.eval (Fin.append x w) = true) ↔ f x = true := by
  induction S using Finset.induction_on with
  | empty =>
    have hf := avail_false (emptyCircuit n)
    obtain ⟨D, _, hD⟩ := add_gate hf hf
    have ht : D.eval = fun _ => true := hD
    exact ⟨_, by simp, D, ht ▸ avail_eval D, _, avail_false D, by simp, by simp⟩
  | @insert w S hw ih =>
    obtain ⟨t, ht, D, htrue, f, hf, _, hspec⟩ := ih
    have hin (j : Fin (n+m)) : Avail D (fun x => Fin.append x w j) := by
      induction j using Fin.addCases with
      | left i => simpa only [Fin.append_left] using avail_input D i
      | right i =>
        simp only [Fin.append_right]
        cases w i
        · exact avail_false D
        · exact htrue
    obtain ⟨E, he, hc⟩ := substitute_signals D C (fun x => Fin.append x w) hin
    have hx : Avail E (fun x => C.eval (Fin.append x w)) := hc (n+m+s-1)
    obtain ⟨F, hF, eF⟩ := add_gate hx hx
    obtain ⟨G, hG, eG⟩ := add_gate (hF (he hf)) (hF (he hf))
    obtain ⟨H, hH, eH⟩ := add_gate (hG (avail_eval F)) (avail_eval G)
    refine ⟨_, ?_, H, hH (hG (hF (he htrue))), _, avail_eval H, fun _ => rfl, fun x => ?_⟩
    · rw [Finset.card_insert_of_notMem hw, Nat.succ_mul]
      omega
    · simp only [Finset.exists_mem_insert, hspec, eH, eF, eG]
      cases C.eval (Fin.append x w) <;> cases f x <;> simp

/-- Every projection has some deterministic circuit, including when
the witness or the input is empty. The bound is exponential in m. -/
theorem exhaustive_upper (C : Circuit (n+m) s) :
    ∃ t ≤ 2^m * (s+3) + 1, ∃ D : Circuit n t, ∀ x, accepts C x ↔ D.eval x = true := by
  obtain ⟨t, ht, D, _, f, _, he, hspec⟩ := accumulate C Finset.univ
  refine ⟨t, ?_, D, fun x => ?_⟩
  · simpa [Bits] using ht
  · rw [he Finset.univ_nonempty]
    simpa only [accepts, Finset.mem_univ, true_and] using hspec x

end PvsNP.Projection
