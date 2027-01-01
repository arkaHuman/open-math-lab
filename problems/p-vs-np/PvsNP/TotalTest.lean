import PvsNP.WitnessLimits

/-!
# A total enumeration of polynomial-time decisions

Realizing a bounded description gives an actual verifier, even for
ill-formed program tables. Fix its witness to the empty word and allow
one extra step to report the output. A failed decode always rejects.
The polynomial running time is specific to each fixed description.
-/

namespace PvsNP.TotalTest
open UniformDiagonal ProgramSound

abbrev Code := DCode × ℕ

def run (d : Code) (x : Word) : Bool :=
  VerifierCode.accepts (VerifierCode.realize d.1.1 d.2) x [] (ticks d.1.2 x.length + 1)

def answer (i : ℕ) (x : Word) : Bool :=
  ((Encodable.decode i).map (fun d => run d x)).getD false

theorem sound (i : ℕ) : InP {x | answer i x = true} := by
  unfold answer
  cases (Encodable.decode i : Option Code) with
  | none => simpa using inP_empty
  | some d =>
    simpa [run, VerifierCode.accepts_iff, Verifier.atWord, eval_clockPoly] using
      (VerifierCode.realize d.1.1 d.2).inP_atWord (clockPoly d.1.2 + 1) 0 []

theorem complete {L : Lang} (h : InP L) :
    ∃ i, ∀ x, answer i x = true ↔ x ∈ L := by
  obtain ⟨M, p, hM⟩ := h
  let d : Code := ((compile M.toVerifier, coeffs p), cap M.toVerifier)
  refine ⟨Encodable.encode d, fun x => ?_⟩
  simp only [answer, Encodable.encodek, Option.map_some, Option.getD_some, run, d,
    VerifierCode.accepts_iff, ticks_coeffs, VerifierCode.realize_iff]
  exact lift_accepts_iff hM x

theorem empty (x : Word) : answer 0 x = false := by
  have he : (Encodable.decode 0 : Option Code) = none := by
    apply Option.isNone_iff_eq_none.mp
    decide +kernel
  simp [answer, he]

end PvsNP.TotalTest

#print axioms PvsNP.TotalTest.sound
#print axioms PvsNP.TotalTest.complete
#print axioms PvsNP.TotalTest.empty
