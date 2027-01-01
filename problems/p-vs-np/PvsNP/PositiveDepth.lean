import PvsNP.TotalTest
import PvsNP.BitObserver
import PvsNP.DirectSearch
import PvsNP.DefeatMany

/-!
# A finite positive-witness challenge for every depth

Even indices read a fixed bit of the search question. Odd indices
enumerate every polynomial-time language, with no validity predicate.
Use each language as a proposed answer rule for a sequence of witness
extension questions. A certificate supplies one accepting instruction
tape and one witness. A failure of every proposal takes just one more
tape evaluation per rule. No negative instance is part of a certificate.
-/

namespace PvsNP.Universal.Positive
open Advice FiniteChallenge UniformDiagonal Polynomial

def reply (j : ℕ) (x : Word) : Bool :=
  if j % 2 = 0 then decide (x[j/2]? = some false) else TotalTest.answer (j/2) x

theorem reply_inP (j : ℕ) : InP {x | reply j x = true} := by
  by_cases hj : j % 2 = 0
  · have e : {x | reply j x = true} = codeLang (Flag.flagAt (j/2)) := by
      ext x
      change reply j x = true ↔ testD (Flag.flagAt (j/2)) x = true
      simp [reply,hj,Flag.testAt_iff]
    rw [e]
    exact ProgramSound.sound (Flag.validAt _)
  · simpa only [reply,hj,ite_false] using TotalTest.sound (j/2)

theorem reply_complete {L : Lang} (h : InP L) : ∃ j, ∀ x, reply j x = true ↔ x ∈ L := by
  obtain ⟨i,hi⟩ := TotalTest.complete h
  refine ⟨2*i+1,fun x => ?_⟩
  rw [reply,ite_eq_right (by omega),show (2*i+1)/2 = i by omega,hi]

def input (x : Word) := Padding.pack x ((x.length+3)^2) x.length

def guess (j : ℕ) (x : Word) := Advice.seek (reply j) (input x)

theorem guess_poly (j : ℕ) : PolyTime (guess j) :=
  (seek_poly _ (reply_inP j)).comp timed_poly

/-- A successful certificate is positive and requires exactly k failed
proposals. The same k is a lower bound on the number of instructions. -/
def miss (k : ℕ) (t : List Op) (w : Word) : Bool :=
  decide (k ≤ t.length ∧ w.length ≤ t.length) && result t w &&
    (List.range k).all fun j => !(result t (guess j (encode t)))

theorem miss_iff (k : ℕ) (t : List Op) (w : Word) :
    miss k t w = true ↔ k ≤ t.length ∧ w.length ≤ t.length ∧ result t w = true ∧
      ∀ j < k, result t (guess j (encode t)) = false := by
  simp only [miss,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',and_assoc]

theorem downward {i k : ℕ} (hi : i ≤ k) {t : List Op} {w : Word}
    (h : miss k t w = true) : miss i t w = true := by
  obtain ⟨ht,hw,ha,hf⟩ := (miss_iff _ _ _).mp h
  exact (miss_iff _ _ _).mpr ⟨hi.trans ht,hw,ha,fun j hj => hf j (hj.trans_le hi)⟩

/-- If P equals NP one specific odd index suffices for every
positive tape, even when the supplied witness is very long. -/
theorem winner (h : P = NP) :
    ∃ j, ∀ t : List Op, ∀ w : Word, result t w = true → result t (guess j (encode t)) = true := by
  let p : Polynomial ℕ := (X+3)^2
  let W := Padding.checked Runner.verifier
  obtain ⟨B,hB,hQ⟩ := extension W
  obtain ⟨j,hj⟩ := reply_complete (p_eq_np_iff.mp h _ hB)
  refine ⟨j,fun t w hw => ?_⟩
  let x := encode t
  let y := input x
  have hy : x ∈ witnessLang Runner.verifier p X := by
    simpa only [witnessLang,language,Set.mem_ofPred_eq,p,eval_add,eval_X,eval_ofNat,eval_pow]
      using (tape_yes t).mpr ⟨w,hw⟩
  have he : y = Padding.pack x (p.eval x.length) (X.eval x.length) := by simp [p,y,input]
  have fit : 2*p.eval x.length + 2*X.eval x.length + 3 ≤ 2*y.length := by
    rw [he,Padding.length_pack]
    omega
  have halts (u : Word) (s : ℕ) (hu : W.AcceptsInTime y u s) :
      W.AcceptsInTime y u (2*y.length) := by
    rw [he] at hu
    nth_rw 1 [he]
    exact (Padding.checked_iff _ _ _ _ _ _ fit).mpr (Padding.checked_sound _ _ _ _ _ _ hu)
  have hl : y ∈ Padding.language Runner.verifier := by
    rw [he]
    exact (Padding.pack_iff _ _ _ _).mpr hy
  have ha := seek_correct W (reply j) y
    (fun u hu => (hj _).trans (hQ _ _ hu halts)) hl
  have hr : Runner.verifier.AcceptsInTime x (guess j x) (p.eval x.length) := by
    change W.AcceptsInTime y (guess j x) (2*y.length) at ha
    nth_rw 1 [he] at ha
    exact (Padding.checked_sound _ _ _ _ _ _ ha).2
  simp only [p,x,eval_pow,eval_add,eval_X,eval_ofNat,Runner.accepts_iff] at hr
  exact hr

theorem late (hne : PNeNP) (k b : ℕ) :
    ∃ t w, b ≤ List.length t ∧ miss k t w = true := by
  obtain ⟨t,w,ht,hw,ha,hf⟩ := defeat_plain hne
    (fun j : Fin k => guess j) (fun j => guess_poly j) (k+b)
  exact ⟨t,w,by omega,(miss_iff _ _ _).mpr ⟨by omega,hw,ha,fun j hj => hf ⟨j,hj⟩⟩⟩

theorem every_depth :
    (∀ k, Solved fixed k) ↔ ∀ k, ∃ t w, miss k t w = true := by
  refine every_depth_iff.trans ?_
  constructor
  · intro h k
    obtain ⟨t,w,_,he⟩ := late h k 0
    exact ⟨t,w,he⟩
  · intro h he
    obtain ⟨j,hj⟩ := winner he
    obtain ⟨t,w,hm⟩ := h (j+1)
    obtain ⟨_,_,ha,hf⟩ := (miss_iff _ _ _).mp hm
    exact Bool.false_ne_true ((hf j (Nat.lt_succ_self j)).symm.trans (hj t w ha))

end PvsNP.Universal.Positive
