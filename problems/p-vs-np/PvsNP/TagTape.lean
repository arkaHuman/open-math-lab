import PvsNP.PolyAppend
import PvsNP.TapeSearch

/-!
# A freely chosen tag on a universal program

Each tag bit is a push immediately followed by a pop. This returns
the actual interpreter to its initial state, including the unread
witness. Different tags of one length occupy disjoint payload prefixes.
-/

namespace PvsNP.Universal.Slice
open Padding.Unary UniformDiagonal

private def unitOps (b : Bool) : List Op := [.action (.push (some b)),.action .pop]
def tagOps (v : Word) := v.flatMap unitOps

def tag (v : Word) : Word := encode (tagOps v)

theorem tag_cons (b : Bool) (v : Word) :
    tag (b::v) = false :: false :: true :: b :: false :: false :: false :: true :: tag v := rfl

theorem tag_length (v : Word) : (tag v).length = 8*v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [tag_cons]; simp only [List.length_cons,ih]; omega

theorem tag_injective : Function.Injective tag := by
  intro x
  induction x with
  | nil =>
    rintro (_|⟨b,y⟩) h
    · rfl
    · contradiction
  | cons a x ih =>
    rintro (_|⟨b,y⟩) h
    · contradiction
    · simp only [tag_cons,List.cons.injEq, true_and] at h
      rw [h.1,ih h.2]

private theorem tag_flat (v : Word) :
    tag v = v.flatMap (fun b => encode (unitOps b)) := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [List.flatMap_cons,← ih]; rfl

private theorem reverse_poly : PolyTime (fun x : Word => x.reverse) := by
  have h := repeatTape [] [] [] [] [] [] (fun b => [b])
  simpa using h

theorem tag_poly : PolyTime tag := by
  have h := repeatTape [] [] [] [] [] [] (fun b => encode (unitOps b))
  simpa [Function.comp_def,← tag_flat] using h.comp reverse_poly

private theorem untouched (v w : Word) : runOps (tagOps v) (init w) = init w := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change runOps (unitOps b ++ tagOps v) (init w) = _
    rw [run_append]
    exact ih

theorem result_tag (v : Word) (p : List Op) (w : Word) :
    result (tagOps v ++ p) w = result p w := by rw [result,run_append,untouched,result]

theorem timed_tag (v : Word) (p : List Op) (i : ℕ) :
    List.replicate i true ++ timed (tag v ++ encode p) ∈ FixedClocks.language fixed ↔
      encode p ∈ language := by
  rw [tag,← encode_append,timed_more,tape_yes,tape_yes]
  simp only [result_tag]

/-- Neither the choice of tag nor the extra time affects the answer.
The same reduction f works for every tag, including the empty one. -/
theorem tagged_map {L : Lang} (h : InNP L) :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ x y : Word, x.length = y.length → (f x).length = (f y).length) ∧
      ∀ (x v : Word) (i : ℕ),
        List.replicate i true ++ timed (tag v ++ f x) ∈ FixedClocks.language fixed ↔ x ∈ L := by
  obtain ⟨V,p,q,hV⟩ := h
  let g := fun x : Word => Padding.pack x (p.eval x.length) (q.eval x.length)
  obtain ⟨f,hf,hl,hcode,hr⟩ := tape_map (Padding.checked V).double
  refine ⟨_,hf.comp (Padding.compute p q),?_,?_⟩
  · intro x y he
    have hg : (g x).length = (g y).length := by simp only [g,Padding.length_pack,he]
    exact hl _ _ hg
  · intro x v i
    obtain ⟨t,ht⟩ := hcode (g x)
    change List.replicate i true ++ timed (tag v ++ f (g x)) ∈ _ ↔ _
    rw [ht,timed_tag,← ht,← hr]
    have he : x ∈ L ↔ g x ∈ Padding.language V :=
      (hV x).trans (Padding.pack_iff V x _ _).symm
    simpa only [Padding.language,witnessLang,Set.mem_ofPred_eq,Polynomial.eval_X,
      Verifier.double_iff] using he.symm

end PvsNP.Universal.Slice
