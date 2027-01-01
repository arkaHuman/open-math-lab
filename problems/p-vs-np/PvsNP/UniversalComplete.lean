import PvsNP.UniversalCompiler
import PvsNP.UniversalLayout
import PvsNP.UniversalLoop
import PvsNP.UniversalPrefix
import PvsNP.FiniteChallenge

/-!
# A single NP-complete candidate for every depth

Every verifier with time and witness bounds equal to input length can be
translated into a fixed initialization, transition and report tree. The
reduction emits these as a binary instruction tape, repeating the
transition once per input bit. Padding first gives the general case.

The candidate code is fixed independently of the hypothesized separation.
The last equivalence leaves an unconditional lower bound to prove.
-/

open Turing
namespace PvsNP.Universal
open UniformDiagonal FiniteChallenge

attribute [local instance] FinTM2.σFin FinTM2.kFin FinTM2.ΛFin

theorem simulation (V : Verifier) :
    ∃ (aux : ℕ) (pre tick post : List Op), ∀ x w : Word,
      result (tape aux pre tick post x) w = true ↔
        V.AcceptsInTime x (w.take x.length).reverse x.length := by
  obtain ⟨L,aux,hobs,hout,hinit⟩ := layout_exists V
  obtain ⟨c,n,hi,hl,_⟩ := exists_code (Control V)
  obtain ⟨tick,ht⟩ := tick_exists V L c n hi hl hobs
  obtain ⟨post,hf⟩ := post_exists V L c n hi hl hout
  let pre := pushWord (c (some V.tm.main,V.tm.initialState))
  have hp (x w z : Word) :
      pre.eval ⟨w.map some ++ [none] ++ x.map some ++
        List.replicate (aux+1) none, [], z⟩ = view V L c (V.init x w) z := by
    rw [view,hinit]
    rfl
  refine ⟨aux,pre.emit,tick.emit,post.emit,fun x w => ?_⟩
  rw [tape_sim aux pre tick post (view V L c) V.init (advance V) (verdict V) hp ht hf]
  exact verdict_init V _ _ _

theorem tape_map (V : Verifier) :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ x y : Word, x.length = y.length → (f x).length = (f y).length) ∧
      (∀ x : Word, ∃ prog, f x = encode prog) ∧
      ∀ x : Word, x ∈ witnessLang V Polynomial.X Polynomial.X ↔ f x ∈ language := by
  obtain ⟨aux,pre,tick,post,h⟩ := simulation V
  refine ⟨_, tape_poly aux pre tick post, ?_, fun _ => ⟨_,rfl⟩, fun x => ?_⟩
  · intro x y h
    simp only [length_encode,tape,List.length_append,List.length_map,List.length_reverse,h]
  simp only [witnessLang, Polynomial.eval_X, Set.mem_ofPred_eq, accepts_program, h]
  constructor
  · rintro ⟨w,hw,ha⟩
    refine ⟨w.reverse, ?_, ?_⟩
    · rw [List.length_reverse]
      exact hw.trans (tape_long _ _ _ _ x)
    · rwa [List.take_of_length_le (by simpa using hw : w.reverse.length ≤ x.length),
        List.reverse_reverse]
  · rintro ⟨w,_,ha⟩
    exact ⟨_,by rw [List.length_reverse,List.length_take]; exact min_le_left _ _,ha⟩

theorem linear_map (V : Verifier) :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ x y : Word, x.length = y.length → (f x).length = (f y).length) ∧
      ∀ x : Word, x ∈ witnessLang V Polynomial.X Polynomial.X ↔ f x ∈ language := by
  obtain ⟨f,hf,hl,_,hr⟩ := tape_map V
  exact ⟨f,hf,hl,hr⟩

theorem linear_reduction (V : Verifier) :
    witnessLang V Polynomial.X Polynomial.X ≤ₚ language := by
  obtain ⟨f,hf,_,he⟩ := linear_map V
  exact ⟨f,hf,he⟩

theorem complete : NPComplete language := by
  refine ⟨inNP,fun L h => ?_⟩
  obtain ⟨V,hV⟩ := h.reduces_linear
  have he : Padding.language V =
      witnessLang (Padding.checked V).double Polynomial.X Polynomial.X := by
    ext x
    simp only [Padding.language,witnessLang,Set.mem_ofPred_eq,Verifier.double_iff,
      Polynomial.eval_X]
  rw [he] at hV
  exact hV.trans (linear_reduction _)

theorem to_fixed : language ≤ₚ FixedClocks.language fixed := by
  refine ⟨_,Padding.compute ((Polynomial.X + 3)^2) Polynomial.X,fun x => ?_⟩
  simp only [language, Set.mem_ofPred_eq, fixed, FixedClocks.at_packed,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_ofNat]

theorem fixed_complete : NPComplete (FixedClocks.language fixed) :=
  complete.of_reduces (FixedClocks.inNP fixed) to_fixed

theorem every_depth_iff :
    (∀ k, ∃ r, check fixed k r = true) ↔ PNeNP :=
  (total_iff fixed).trans fixed_complete.pNeNP_iff.symm

/-- The same code works whenever any code can pass every depth. -/
theorem fixed_of_any (h : ∃ e, ∀ k, Solved e k) : ∀ k, Solved fixed k :=
  every_depth_iff.mpr (FiniteChallenge.separation_iff.mpr h)

end PvsNP.Universal
