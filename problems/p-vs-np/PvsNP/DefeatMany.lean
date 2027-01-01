import PvsNP.TapeSearch
import PvsNP.FiniteObservers

/-!
# Simultaneous failure of finitely many witness finders

Under separation every sound polynomial-time test misses arbitrarily
large positive tapes. This applies to the union of all the tests for
success of polynomially many proposals from each of finitely many
transducers, with no restriction on how long their outputs can be.
-/

namespace PvsNP.Universal
open Polynomial Padding.Unary

/-- Soundness is needed only on tape encodings. A bounded set of
possible exceptions could be handled by a short-witness search. -/
theorem defeat_subset (h : PNeNP) {A : Lang} (ha : InP A)
    (hs : ∀ t : List Op, encode t ∈ A → encode t ∈ language) (b : ℕ) :
    ∃ (t : List Op) (w : Word), b ≤ t.length ∧ w.length ≤ t.length ∧
      result t w = true ∧ encode t ∉ A := by
  let D := Runner.verifier.short ((X+3)^2) X b
  have hd : InP D := Runner.verifier.inP_short _ _ _
  have small (t : List Op) : encode t ∈ D ↔
      ∃ w : Word, w.length ≤ b ∧ w.length ≤ (encode t).length ∧ result t w = true := by
    simp only [D, Verifier.short, Verifier.atWord, Set.mem_ofPred_eq, eval_pow, eval_add,
      eval_ofNat, eval_X, Runner.accepts_iff]
  by_contra bad
  apply h
  apply collapse_on_tapes (ha.union hd)
  intro t
  rw [Set.mem_union, small]
  constructor
  · rintro (ht | ⟨w,_,_,hw⟩)
    · exact hs t ht
    · exact (tape_yes t).mpr ⟨w,hw⟩
  · intro ht
    obtain ⟨w,hw⟩ := (tape_yes t).mp ht
    have he := (result_take t w _ le_rfl).trans hw
    have hl : (w.take t.length).length ≤ t.length := by simp
    by_cases hb : b ≤ t.length
    · exact Or.inl (by_contra fun hn => bad ⟨t,_,hb,hl,he,hn⟩)
    · exact Or.inr ⟨_,by omega,by rw [length_encode]; omega,he⟩

/-- One positive tape defeats every indexed proposal of every member
of a fixed finite family, including an empty family. -/
theorem defeat_many (h : PNeNP) {I : Type} [Fintype I] (f : I → Word → Word)
    (hf : ∀ j, PolyTime (f j)) (r : Polynomial ℕ) (b : ℕ) :
    ∃ (t : List Op) (w : Word), b ≤ t.length ∧ w.length ≤ t.length ∧
      result t w = true ∧ ∀ j : I, ∀ i ≤ r.eval (encode t).length,
        result t (f j (block i (encode t))) = false := by
  choose A ha hA using fun j => check_list (hf j) r
  have hU := inP_any Finset.univ A ha
  have hs (t : List Op) (ht : ∃ j ∈ Finset.univ, encode t ∈ A j) :
      encode t ∈ language := by
    obtain ⟨j,_,hj⟩ := ht
    obtain ⟨i,_,hi⟩ := (hA j t).mp hj
    exact (tape_yes t).mpr ⟨_,hi⟩
  obtain ⟨t,w,hb,hw,hy,hn⟩ := defeat_subset h hU hs b
  refine ⟨t,w,hb,hw,hy,fun j i hi => (Bool.not_eq_true _).mp ?_⟩
  exact fun hx => hn ⟨j, Finset.mem_univ _, (hA j t).mpr ⟨i,hi,hx⟩⟩

/-- A finite family of transducers may instead receive the unmarked tape. -/
theorem defeat_plain (h : PNeNP) {I : Type} [Fintype I] (f : I → Word → Word)
    (hf : ∀ j, PolyTime (f j)) (b : ℕ) :
    ∃ (t : List Op) (w : Word), b ≤ t.length ∧ w.length ≤ t.length ∧
      result t w = true ∧ ∀ j : I, result t (f j (encode t)) = false := by
  obtain ⟨t,w,hb,hw,hy,hn⟩ := defeat_many h _ (fun j => (hf j).comp cut_poly) 0 b
  exact ⟨t,w,hb,hw,hy,fun j => by simpa using hn j 0 (Nat.zero_le _)⟩

end PvsNP.Universal
