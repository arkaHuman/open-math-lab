import PvsNP.UniversalComplete

/-!
# Reductions whose output can be extended by any number of ones

Only the outer unary time budget changes. On an encoded instruction
tape the interpreter always halts by its ordinary deadline. No acceptance
depends on the amount of extra time.
-/

namespace PvsNP.Universal
open UniformDiagonal

theorem extra_time (p : List Op) (w : Word) (i : ℕ) :
    Runner.verifier.AcceptsInTime (encode p) w (i+((encode p).length+3)^2) ↔
    Runner.verifier.AcceptsInTime (encode p) w (((encode p).length+3)^2) := by
  refine ⟨?_,Verifier.mono (Nat.le_add_left _ _)⟩
  rintro ⟨t,_,c,hr,hl,ho⟩
  obtain ⟨u,hu,he⟩ := Runner.bounded_run p w
  have ht := (halted_unique hr hl he rfl).1
  exact ⟨t,ht.le.trans hu,c,hr,hl,ho⟩

def timed (x : Word) : Word := Padding.pack x ((x.length+3)^2) x.length

theorem timed_poly : PolyTime timed := by
  convert Padding.compute ((Polynomial.X+3)^2) Polynomial.X using 1
  funext x
  simp [timed]

theorem timed_more (p : List Op) (i : ℕ) :
    List.replicate i true ++ timed (encode p) ∈ FixedClocks.language fixed ↔
    encode p ∈ language := by
  have he : List.replicate i true ++ timed (encode p) =
      Padding.pack (encode p) (i+((encode p).length+3)^2) (encode p).length := by
    simp only [timed,Padding.pack,List.replicate_add,List.append_assoc]
  rw [he,fixed,FixedClocks.at_packed]
  simp only [language, Set.mem_ofPred_eq,extra_time]

/-- A many-one reduction that works unchanged after any number of
leading ones, with the original output length constant on each slice. -/
theorem payload_map {L : Lang} (h : InNP L) :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ x y : Word, x.length = y.length → (f x).length = (f y).length) ∧
      ∀ (x : Word) (i : ℕ), List.replicate i true ++ timed (f x) ∈ FixedClocks.language fixed ↔
        x ∈ L := by
  obtain ⟨V,p,q,hV⟩ := h
  let g := fun x : Word => Padding.pack x (p.eval x.length) (q.eval x.length)
  obtain ⟨f,hf,hl,hcode,hr⟩ := tape_map (Padding.checked V).double
  refine ⟨_,hf.comp (Padding.compute p q),?_,?_⟩
  · intro x y he
    have hg : (g x).length = (g y).length := by simp only [g,Padding.length_pack,he]
    exact hl _ _ hg
  · intro x i
    obtain ⟨t,ht⟩ := hcode (g x)
    change List.replicate i true ++ timed (f (g x)) ∈ _ ↔ _
    rw [ht,timed_more,← ht,← hr]
    have he : x ∈ L ↔ g x ∈ Padding.language V :=
      (hV x).trans (Padding.pack_iff V x _ _).symm
    simpa only [Padding.language,witnessLang,Set.mem_ofPred_eq,Polynomial.eval_X,
      Verifier.double_iff] using he.symm

theorem pad_map {L : Lang} (h : InNP L) :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ x y : Word, x.length = y.length → (f x).length = (f y).length) ∧
      ∀ (x : Word) (i : ℕ), List.replicate i true ++ f x ∈ FixedClocks.language fixed ↔
        x ∈ L := by
  obtain ⟨f,hf,hl,hr⟩ := payload_map h
  refine ⟨_,timed_poly.comp hf,fun x y he => ?_,hr⟩
  simp only [Function.comp_apply,timed,Padding.length_pack,hl x y he]

end PvsNP.Universal
