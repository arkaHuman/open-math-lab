import PvsNP.ProjectionUpper
import PvsNP.EssentialInputs

/-!
# Exhaustive search restricted to relevant witness bits

Only witness positions in S need independent choices. Every omitted
position can be replaced by false. Input positions are left untouched.
-/

namespace PvsNP.Projection
open Simulation

theorem hidden_upper {n m s : ℕ} (C : Circuit (n+m) s) (S : Finset ℕ)
    (h : ∀ (x : Bits n) (u v : Bits m), (∀ i : Fin m, n+i.val ∈ S → u i = v i) →
      C.eval (Fin.append x u) = C.eval (Fin.append x v)) :
    ∃ t ≤ 2^S.card * (s+5) + 1, ∃ D : Circuit n t, ∀ x, accepts C x ↔ D.eval x = true := by
  let f : Bits (n + S.card) → Bits (n + m) := fun z =>
    Fin.append (fun i => z (Fin.castAdd S.card i))
      (expand S n m fun i => z (Fin.natAdd n i))
  have ha (j : Fin (n + m)) : Avail (emptyCircuit (n + S.card)) (fun z => f z j) := by
    induction j using Fin.addCases with
    | left i =>
      simp only [f, Fin.append_left]
      exact avail_input _ _
    | right i =>
      by_cases hi : n + i.val ∈ S
      · simp only [f, Fin.append_right, expand, dite_eq_left hi]
        exact avail_input _ _
      · simp only [f, Fin.append_right, expand, dite_eq_right hi]
        exact avail_false _
  obtain ⟨u, hu, B, hb⟩ := rewire C f ha
  obtain ⟨t, ht, D, hd⟩ := exhaustive_upper (n := n) (m := S.card) B
  refine ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _),
    D, fun x => ?_⟩
  rw [← hd]
  simp only [accepts, hb, f, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨compress S n w, ?_⟩
    exact (h x _ w (fun i hi => recover n w i hi)).trans hw
  · rintro ⟨w, hw⟩
    exact ⟨expand S n m w, hw⟩

end PvsNP.Projection

#print axioms PvsNP.Projection.hidden_upper
