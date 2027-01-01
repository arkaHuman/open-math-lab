import PvsNP.ColorTests
import PvsNP.FirstDiff
import PvsNP.SliceWindow

/-!
# Neither endpoint can be computed from the other by a fixed fast rule

Fix any polynomial-time function. Two Boolean tests in P distinguish
every nontrivial edge of the function whose endpoints have equal length.
Once both tests occur, a same-length mixed pair cannot be such an edge,
in either direction. The threshold depends on the function.
-/

namespace PvsNP.Coloring

theorem two_tests {f : Word → Word} (hf : PolyTime f) :
    ∃ A B : Lang, InP A ∧ InP B ∧ ∀ x, (f x).length = x.length → x ≠ f x →
      ¬ ((x ∈ A ↔ f x ∈ A) ∧ (x ∈ B ↔ f x ∈ B)) := by
  classical
  let g := fun x : Word => if (f x).length = x.length then f x else x
  have hg : PolyTime g := by
    convert (hf.length_eq polyTime_id).branch hf polyTime_id using 1
    funext x
    by_cases h : (f x).length = x.length <;> simp [g,h]
  have hl (x : Word) : (g x).length = x.length := by
    unfold g
    split <;> simp_all only
  obtain ⟨c,hb,he,hc⟩ := local_colors hg hl
  obtain ⟨A,B,ha,hb,hs⟩ := tests_of_labels hg hl c hb he hc
  refine ⟨A,B,ha,hb,fun x h hx => ?_⟩
  have eq : g x = f x := ite_eq_left h
  rw [← eq] at hx ⊢
  exact hs x hx

end PvsNP.Coloring

namespace PvsNP.Universal
open FiniteChallenge

theorem transformation_barrier {f : Word → Word} (hf : PolyTime f) :
    ∃ K, ∀ k ≥ K, ∀ x y : Word, x.length = y.length → x ≠ y →
      profile fixed k x = profile fixed k y → f x ≠ y ∧ f y ≠ x := by
  obtain ⟨A,B,ha,hb,hs⟩ := Coloring.two_tests hf
  obtain ⟨a,ha⟩ := profile_agrees_inP ha
  obtain ⟨b,hb⟩ := profile_agrees_inP hb
  refine ⟨max a b,fun k hk x y hl hn he => ?_⟩
  have h₁ := ha k (by omega) x y he
  have h₂ := hb k (by omega) x y he
  constructor
  · rintro rfl
    exact hs _ hl.symm hn ⟨h₁,h₂⟩
  · rintro rfl
    exact hs _ hl hn.symm ⟨h₁.symm,h₂.symm⟩

/-- The same assertion for an arbitrary finite collection. -/
theorem avoid_transformations {I : Type} [Finite I] (f : I → Word → Word)
    (hf : ∀ i, PolyTime (f i)) :
    ∃ K, ∀ k ≥ K, ∀ x y : Word, x.length = y.length → x ≠ y →
      profile fixed k x = profile fixed k y → ∀ i, f i x ≠ y ∧ f i y ≠ x := by
  classical
  let _ := Fintype.ofFinite I
  choose bound property using fun i => transformation_barrier (hf i)
  refine ⟨Finset.univ.sup bound,fun k hk x y hl hn he i => ?_⟩
  exact property i k ((Finset.le_sup (f := bound) (Finset.mem_univ i)).trans hk) x y hl hn he

namespace Slice

theorem no_transfer {f : Word → Word} (hf : PolyTime f) :
    ∃ K, ∀ k ≥ K, ∀ d m x y, Pair k d m x y →
      f (word m x) ≠ word m y ∧ f (word m y) ≠ word m x := by
  obtain ⟨K,hK⟩ := transformation_barrier hf
  refine ⟨K,fun k hk d m x y hp => ?_⟩
  obtain ⟨he,_,ht,hx,hy,h⟩ := hp
  have ht' : (timed y).length ≤ m := by simpa only [timed_length,he] using ht
  refine hK k hk _ _ ((length_word ht).trans (length_word ht').symm) ?_ h.sound
  intro eq
  have hh := (label_iff m x).mp hx
  rw [eq] at hh
  exact Bool.false_ne_true (hy.symm.trans ((label_iff m y).mpr hh))

/-- A generator receiving just a unary length cannot even output one
of the full padded words of an arbitrarily deep successful pair. -/
theorem no_length_generator {f : Word → Word} (hf : PolyTime f) :
    ∃ K, ∀ k ≥ K, ∀ d m x y, Pair k d m x y →
      f (List.replicate m false) ≠ word m x ∧ f (List.replicate m false) ≠ word m y := by
  have unary : PolyTime (fun x : Word => List.replicate x.length false) := by
    have h := repeatTape [] [] [] [] [] [] (fun _ => [false])
    have he (x : Word) : (x.flatMap fun _ => [false]) = List.replicate x.length false := by
      induction x <;> simp_all [List.replicate_succ]
    simpa [he] using h
  obtain ⟨K,hK⟩ := no_transfer (hf.comp unary)
  refine ⟨K,fun k hk d m x y hp => ?_⟩
  have ht := hp.2.2.1
  have ht' : (timed y).length ≤ m := by simpa only [timed_length,hp.1] using ht
  simpa only [Function.comp_apply,length_word ht,length_word ht'] using (hK k hk d m x y hp).symm

end Slice
end PvsNP.Universal
