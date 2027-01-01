import PvsNP.LinearVerifier

/-!
# Total halting on a padded input

An original computation may diverge. The checked machine takes at most
one extra step after using the last clock symbol, to report timeout.
-/

open Turing
namespace PvsNP.Padding

/-- From any wrapped configuration the simulation halts in at most a+1 steps.
The extra step is needed only for rejection after time runs out. -/
theorem clock_halts (V : Verifier) (p : Fin 3 → Instr V) (c : Cfg V.tm) (a : ℕ) :
    ∃ t ≤ a + 1, ∃ d : Config V,
      runP (program V p (clock V)) (wrap V a c) t = some d ∧ d.l = none := by
  induction a generalizing c with
  | zero =>
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => exact ⟨0, by omega, _, rfl, rfl⟩
    | some l => exact ⟨1, le_rfl, _, rfl, rfl⟩
  | succ a ih =>
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => exact ⟨0, by omega, _, rfl, rfl⟩
    | some l =>
      have hstep : TM2.step (program V p (clock V)) (wrap V (a + 1) ⟨some l, v, S⟩) =
          some (wrap V a (TM2.stepAux (V.tm.m l) v S)) :=
        congrArg some (clock_step V a l v S)
      obtain ⟨t, ht, d, hd, hh⟩ := ih (TM2.stepAux (V.tm.m l) v S)
      refine ⟨t + 1, by omega, d, ?_, hh⟩
      rw [runP_succ', hstep]
      exact hd

/-- The same linear deadline works for every padded input and every
witness, including witnesses longer than the declared bound. -/
theorem checked_halts (V : Verifier) (x w : Word) (a b : ℕ) :
    ∃ t ≤ 2 * (pack x a b).length, ∃ c,
      run (checked V).tm ((checked V).init (pack x a b) w) t = some c ∧ c.l = none := by
  obtain ⟨i, hi, c, hr, hcase⟩ := parse_spec V (clock V) x w a b
  rcases hcase with ⟨_, rfl⟩ | ⟨_, hh, _⟩
  · obtain ⟨t, ht, d, hd, hh⟩ := clock_halts V (parse V) (V.init x w) a
    refine ⟨i + t, by rw [length_pack]; omega, d, ?_, hh⟩
    rw [run_eq_runP]
    exact runP_trans hr hd
  · refine ⟨i, by rw [length_pack]; omega, c, ?_, hh⟩
    rw [run_eq_runP]
    exact hr

end PvsNP.Padding

#print axioms PvsNP.Padding.checked_halts
