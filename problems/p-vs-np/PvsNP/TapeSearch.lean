import PvsNP.AdviceCollapse
import PvsNP.SliceDepth

/-!
# A witness-only target for the fixed program

To prove separation it would suffice to defeat each polynomial-time
transducer on one finite instruction tape. The counterexample consists
only of the tape and one accepting witness. Verify the two runs directly.
No assertion that a different tape rejects all witnesses is required.

The converse allows polynomially many proposals, arbitrarily long
outputs, and an arbitrary minimum size of the counterexample.
-/

namespace PvsNP
open UniformDiagonal Polynomial Padding.Unary

/-- Under P = NP, every verifier has a deterministic polynomial-time
witness finder, with the original time and length constraints intact. -/
theorem Verifier.finder_of_equal (V : Verifier) (p q : Polynomial ℕ) (h : P = NP) :
    ∃ f : Word → Word, PolyTime f ∧
      ∀ x ∈ witnessLang V p q, x ∈ V.atWord p q (f x) := by
  let W := Padding.checked V
  obtain ⟨B,hB,hQ⟩ := Advice.extension W
  obtain ⟨f,hf,hf'⟩ := Advice.search W (p_eq_np_iff.mp h _ hB)
  refine ⟨_,hf.comp (Padding.compute p q),fun x hx => ?_⟩
  let y := Padding.pack x (p.eval x.length) (q.eval x.length)
  have ht : 2*p.eval x.length+2*q.eval x.length+3 ≤ 2*y.length := by
    unfold y
    rw [Padding.length_pack]
    omega
  have halts (w : Word) (t : ℕ) (hw : W.AcceptsInTime y w t) :
      W.AcceptsInTime y w (2*y.length) :=
    (Padding.checked_iff V x w _ _ _ ht).mpr (Padding.checked_sound V x w _ _ t hw)
  have hy : y ∈ Padding.language V := (Padding.pack_iff V x _ _).mpr hx
  have hw := hf' y (fun u hu => hQ y u hu halts) hy
  exact Padding.checked_sound V x (f y) _ _ _ hw

namespace Universal

/-- A decision procedure need only be correct on valid instruction
encodings to decide every NP language by reduction. -/
theorem collapse_on_tapes {A : Lang} (ha : InP A)
    (h : ∀ t : List Op, encode t ∈ A ↔ encode t ∈ language) : P = NP := by
  apply p_eq_np_iff.mpr
  intro L hL
  obtain ⟨V,hV⟩ := hL.reduces_linear
  obtain ⟨g,hg,_,ht,hr⟩ := tape_map (Padding.checked V).double
  apply hV.inP
  refine Reduces.inP ⟨g,hg,fun x => ?_⟩ ha
  obtain ⟨t,he⟩ := ht x
  have heq : x ∈ Padding.language V ↔ g x ∈ language := by
    simpa only [Padding.language,witnessLang,Set.mem_ofPred_eq,eval_X,
      Verifier.double_iff] using hr x
  rw [heq,he]
  exact (h t).symm

theorem tape_yes (t : List Op) : encode t ∈ language ↔ ∃ w, result t w = true := by
  rw [accepts_program]
  exact ⟨fun ⟨w,_,hw⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ =>
    ⟨w.take t.length, by simp; omega, (result_take t w _ le_rfl).trans hw⟩⟩

/-- Polynomially many input-dependent proposals can all be checked
deterministically. Outputs longer than the tape are allowed. -/
theorem check_list {f : Word → Word} (hf : PolyTime f) (r : Polynomial ℕ) :
    ∃ A : Lang, InP A ∧ ∀ t : List Op, encode t ∈ A ↔
      ∃ i ≤ r.eval (encode t).length, result t (f (block i (encode t))) = true := by
  obtain ⟨M,p,hM⟩ := hf
  let b := r + 1 + X
  let q := b + C (pushBound M.tm) * p.comp b
  have hp : PolyTime f := ⟨M,p,hM⟩
  have h := Runner.verifier.inP_proposed_on ((X+3)^2) q cut_poly hp
  refine ⟨_,h.exists_unary r,fun t => ?_⟩
  simp only [Set.mem_ofPred_eq,cut_block,Verifier.atWord,eval_pow,eval_add,eval_ofNat,eval_X,
    Runner.accepts_iff]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply and_iff_right
  have hb : (block i (encode t)).length ≤ b.eval (encode t).length := by
    simp only [block,List.length_append,List.length_replicate,List.length_cons,
      b,eval_add,eval_X,eval_one]
    omega
  rw [show q = b + C (pushBound M.tm) * p.comp b from rfl, eval_add,eval_mul,eval_C,eval_comp]
  exact (hM.length_le _).trans (Nat.add_le_add hb
    (Nat.mul_le_mul_left _ (poly_eval_mono p hb)))

theorem defeat_list (h : PNeNP) {f : Word → Word} (hf : PolyTime f)
    (r : Polynomial ℕ) (b : ℕ) :
    ∃ (t : List Op) (w : Word), b ≤ t.length ∧ w.length ≤ t.length ∧
      result t w = true ∧ ∀ i ≤ r.eval (encode t).length, result t (f (block i (encode t))) = false := by
  obtain ⟨A,ha,hA⟩ := check_list hf r
  let D := Runner.verifier.short ((X+3)^2) X b
  have hd : InP D := Runner.verifier.inP_short _ _ _
  have small (t : List Op) : encode t ∈ D ↔
      ∃ w : Word, w.length ≤ b ∧ w.length ≤ (encode t).length ∧ result t w = true := by
    simp only [D,Verifier.short,Verifier.atWord,Set.mem_ofPred_eq,eval_pow,eval_add,
      eval_ofNat,eval_X,Runner.accepts_iff]
  by_contra bad
  apply h
  apply collapse_on_tapes (ha.union hd)
  intro t
  rw [Set.mem_union,hA,small,tape_yes]
  constructor
  · rintro (⟨i,_,he⟩|⟨w,_,_,he⟩)
    · exact ⟨_,he⟩
    · exact ⟨_,he⟩
  · rintro ⟨w,hw⟩
    have he := (result_take t w _ le_rfl).trans hw
    have hl : (w.take t.length).length ≤ t.length := by simp
    by_cases hb : b ≤ t.length
    · left
      by_contra hn
      apply bad
      refine ⟨t,_,hb,hl,he,fun i hi => (Bool.not_eq_true _).mp ?_⟩
      exact fun h => hn ⟨i,hi,h⟩
    · exact Or.inr ⟨_,by omega,by rw [length_encode]; omega,he⟩

theorem positive_only_iff :
    (∀ f : Word → Word, PolyTime f → ∃ (t : List Op) (w : Word), w.length ≤ t.length ∧
      result t w = true ∧ result t (f (encode t)) = false) ↔ PNeNP := by
  constructor
  · intro h he
    obtain ⟨f,hf,hc⟩ := Runner.verifier.finder_of_equal ((X+3)^2) X he
    obtain ⟨t,w,_,hw,hno⟩ := h f hf
    have hy : encode t ∈ witnessLang Runner.verifier ((X+3)^2) X := by
      simpa only [witnessLang,language,Set.mem_ofPred_eq,eval_add,eval_X,eval_pow,eval_ofNat]
        using (tape_yes t).mpr ⟨w,hw⟩
    have ha := (hc _ hy).2
    simp only [eval_add,eval_pow,eval_ofNat,eval_X,Runner.accepts_iff] at ha
    exact Bool.false_ne_true (hno.symm.trans ha)
  · intro h f hf
    obtain ⟨t,w,_,hl,hw,hn⟩ := defeat_list h (hf.comp cut_poly) 0 0
    exact ⟨t,w,hl,hw,by simpa using hn 0 (Nat.zero_le _)⟩

theorem fixed_search_iff : (∀ k, FiniteChallenge.Solved fixed k) ↔
    ∀ f : Word → Word, PolyTime f → ∃ (t : List Op) (w : Word), w.length ≤ t.length ∧
      result t w = true ∧ result t (f (encode t)) = false :=
  every_depth_iff.trans positive_only_iff.symm

end Universal
end PvsNP
