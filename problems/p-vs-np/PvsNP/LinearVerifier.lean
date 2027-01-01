import PvsNP.ClockRun
import PvsNP.ClockParse
import PvsNP.VerifierPrecomp

/-!
# A linear verifier with internal time and witness limits

On a well-formed padded word the two unary blocks impose the exact limits
of the original verifier. All later time bounds give the same answer.
In particular no extra witness or extra simulation time supplied by a
reduction can create a false positive.
-/

open Turing

namespace PvsNP.Padding

variable (V : Verifier)

def checked := machine V (parse V) (clock V)

theorem from_iff (c : Config V) (t : ℕ) :
    (checked V).From c t ↔ Accept V (parse V) (clock V) c t := by
  unfold Verifier.From Accept
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun d => ?_
  exact and_congr (iff_of_eq (congrArg (· = some d) (run_eq_runP (checked V).tm c i))) Iff.rfl

theorem checked_iff (x w : Word) (a b t : ℕ) (ht : 2*a + 2*b + 3 ≤ t) :
    (checked V).AcceptsInTime (pack x a b) w t ↔
      w.length ≤ b ∧ V.AcceptsInTime x w a := by
  obtain ⟨i,hi,d,hd,hcase⟩ := parse_spec V (clock V) x w a b
  have hr : run (checked V).tm ((checked V).init (pack x a b) w) i = some d := by
    rw [run_eq_runP]
    exact hd
  have he : (checked V).AcceptsInTime (pack x a b) w t ↔ (checked V).From d (t-i) := by
    have h := Verifier.shift (V := checked V) hr (t-i)
    rw [Nat.add_sub_of_le (by omega : i ≤ t)] at h
    exact h
  rw [he]
  rcases hcase with ⟨hw, rfl⟩ | ⟨hw,hl,ho⟩
  · rw [from_iff, clock_iff V (parse V) x w a (t-i) (by omega), and_iff_right hw]
  · refine iff_of_false ?_ (fun h => hw.not_ge h.1)
    rintro ⟨j,_,e,he',hh,ha⟩
    have hd0 : run (checked V).tm d 0 = some d := rfl
    obtain ⟨_, rfl⟩ := halted_unique hd0 hl he' hh
    exact ho ha

theorem checked_sound (x w : Word) (a b t : ℕ)
    (h : (checked V).AcceptsInTime (pack x a b) w t) :
    w.length ≤ b ∧ V.AcceptsInTime x w a :=
  (checked_iff V x w a b (max (2*a+2*b+3) t) (le_max_left _ _)).mp
    (Verifier.mono (le_max_right _ _) h)

/-- The same resource polynomials 2X and X apply to every V. -/
def language : Lang := {z | ∃ w : Word, w.length ≤ z.length ∧
  (checked V).AcceptsInTime z w (2*z.length)}

theorem inNP : InNP (language V) := by
  refine ⟨checked V, 2*Polynomial.X, Polynomial.X, fun z => ?_⟩
  simp only [language, Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]

theorem pack_iff (x : Word) (a b : ℕ) :
    pack x a b ∈ language V ↔ ∃ w : Word, w.length ≤ b ∧ V.AcceptsInTime x w a := by
  constructor
  · rintro ⟨w,_,ha⟩
    exact ⟨w,checked_sound V x w a b _ ha⟩
  · rintro ⟨w,hw,ha⟩
    refine ⟨w,by rw [length_pack]; omega, ?_⟩
    exact (checked_iff V x w a b _ (by rw [length_pack]; omega)).mpr ⟨hw,ha⟩

/-- A reduction using well-formed queries can be pulled back without
having to enforce the outer polynomial as a second new clock. -/
theorem preimage {L : Lang} {f : Word → Word} {a b : Word → ℕ}
    (h : PolyTime (fun x => pack (f x) (a x) (b x)))
    (hl : ∀ x, x ∈ L ↔ ∃ w : Word, w.length ≤ b x ∧
        V.AcceptsInTime (f x) w (a x)) : InNP L := by
  apply h.verifier_preimage (checked V) (2*Polynomial.X) Polynomial.X
  · intro x hx
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    exact (pack_iff V _ _ _).mpr ((hl x).mp hx)
  · intro x w t hw
    exact (hl x).mpr ⟨w, checked_sound V _ _ _ _ _ hw⟩

end PvsNP.Padding
