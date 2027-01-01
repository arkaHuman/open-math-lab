import PvsNP.CircuitSimulation

/-!
# Substituting available signals for circuit inputs

Reuse a signal wherever the original circuit reads its input. Each gate is
copied once. Reading a wire before it has been written still returns false.
-/

namespace PvsNP.Simulation

/-- A circuit can be appended to any computation that already provides its
inputs. The resulting circuit retains all the old and new signals. -/
theorem substitute_signals {n m r s : ℕ} (B : Circuit n r) (C : Circuit m s)
    (f : Bits n → Bits m) (h : ∀ j : Fin m, Avail B (fun x => f x j)) :
    ∃ D : Circuit n (r + s), Extends B D ∧
      ∀ j : ℕ, Avail D (fun x => wires C (f x) s j) := by
  suffices ∀ t ≤ s, ∃ D : Circuit n (r + t), Extends B D ∧
      ∀ j : ℕ, Avail D (fun x => wires C (f x) t j) from this s le_rfl
  intro t ht
  induction t with
  | zero =>
    refine ⟨B, Extends.refl _, fun j => ?_⟩
    by_cases hj : j < m
    · simpa only [wires, dite_eq_left hj] using h ⟨j, hj⟩
    · simpa only [wires, dite_eq_right hj] using avail_false B
  | succ t ih =>
    have hts : t < s := ht
    obtain ⟨D, hD, hw⟩ := ih hts.le
    obtain ⟨E, he, ho⟩ := add_gate (hw (C ⟨t, hts⟩).1) (hw (C ⟨t, hts⟩).2)
    refine ⟨E, hD.trans he, fun j => ?_⟩
    by_cases hj : j = m + t
    · simp only [wires, dite_eq_left (And.intro hts hj)]
      rw [← ho]
      exact avail_eval E
    · simpa only [wires, hj, and_false, dite_false] using he (hw j)

/-- Permuting, duplicating, or dropping inputs and substituting false
requires at most two extra gates to place the result on the last wire. -/
theorem rewire {n m s : ℕ} (C : Circuit m s) (f : Bits n → Bits m)
    (h : ∀ j : Fin m, Avail (emptyCircuit n) (fun x => f x j)) :
    ∃ t ≤ s + 2, ∃ D : Circuit n t, ∀ x, D.eval x = C.eval (f x) := by
  obtain ⟨E, _, hw⟩ := substitute_signals (emptyCircuit n) C f h
  obtain ⟨D, hd⟩ := finish (hw (m + s - 1))
  exact ⟨_, by omega, D, congrFun hd⟩

end PvsNP.Simulation

#print axioms PvsNP.Simulation.rewire
