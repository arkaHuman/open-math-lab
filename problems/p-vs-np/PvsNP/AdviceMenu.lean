import PvsNP.UniversalPadding
import PvsNP.PatternCollision

/-!
# When one of finitely many deciders is correct at each length

The choice of decider can be an arbitrary function of length. A reduction
whose output length depends only on the input length preserves this
property. The fixed complete program admits such reductions from all of NP.
-/

namespace PvsNP.Advice
open UniformDiagonal FiniteChallenge PairSearch

def Menu (L : Lang) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : I → Lang), (∀ i, InP (A i)) ∧
    ∀ n : ℕ, ∃ i, ∀ x : Word, x.length = n → (x ∈ A i ↔ x ∈ L)

theorem Menu.pull {B L : Lang} (h : Menu B) {f : Word → Word} (hf : PolyTime f)
    (hlen : ∀ x y : Word, x.length = y.length → (f x).length = (f y).length)
    (hs : ∀ x : Word, x ∈ L ↔ f x ∈ B) : Menu L := by
  obtain ⟨I,hI,A,ha,h⟩ := h
  refine ⟨I,hI,fun i => {x | f x ∈ A i}, fun i =>
    Reduces.inP ⟨f,hf,fun _ => Iff.rfl⟩ (ha i), fun n => ?_⟩
  obtain ⟨i,hi⟩ := h (f (List.replicate n false)).length
  exact ⟨i,fun x hx => (hi _ (hlen _ _ (by simpa using hx))).trans (hs x).symm⟩

theorem Menu.all_np (h : Menu (FixedClocks.language Universal.fixed)) {L : Lang}
    (hL : InNP L) : Menu L := by
  obtain ⟨f,hf,hlen,hr⟩ := Universal.pad_map hL
  exact h.pull hf hlen (fun x => (hr x 0).symm)

private theorem short_inP (L : Lang) (b : ℕ) : InP {x | x.length < b ∧ x ∈ L} := by
  have hv : Visible {x | x.length < b ∧ x ∈ L} b := by
    intro x
    by_cases hx : x.length ≤ b
    · rw [List.take_of_length_le hx]
    · simp [List.length_take,min_eq_left (le_of_not_ge hx),show ¬x.length < b by omega]
  obtain ⟨M,hM⟩ := hv.oneStep
  exact ⟨M,1,hM⟩

/-- A single finite family of Boolean tables suffices on every
length with no collision, regardless of how sparse those lengths are. -/
theorem tables (e k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Lang), (∀ i, InP (A i)) ∧
      ∀ n : ℕ, ¬ Mixed e k n → ∃ i, ∀ x : Word, x.length = n →
        (x ∈ A i ↔ x ∈ FixedClocks.language e) := by
  classical
  let L := FixedClocks.language e
  let T := (ValidIndex e k → Bool) → Bool
  refine ⟨T,inferInstance,fun t => {x | t (profile e k x) = true},?_,?_⟩
  · intro t
    have hp : ∀ i : ValidIndex e k, InP {x | (scheme e).test i.val x = true} :=
      fun i => observers_inP (valid := ProgramSound.ValidAt)
        (fun _ hv => ProgramSound.sound hv) i.val i.property
    apply inP_of_finite_tests _ hp
    intro x hx y he
    have eq : profile e k x = profile e k y := funext he
    change t (profile e k y) = true
    rw [← eq]
    exact hx
  · intro n hn
    let t : T := fun a => decide (∃ x : Word, x.length = n ∧ x ∈ L ∧ profile e k x = a)
    refine ⟨t,fun x hx => ?_⟩
    change t (profile e k x) = true ↔ _
    unfold t
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,ha,he⟩
      by_contra hb
      exact hn ⟨y,x,hy,hx,ha,hb,he⟩
    · exact fun ha => ⟨x,hx,ha,rfl⟩

theorem menu_of_unmixed {e k b : ℕ} (h : ∀ n ≥ b, ¬ Mixed e k n) :
    Menu (FixedClocks.language e) := by
  obtain ⟨I,hI,A,hp,ha⟩ := tables e k
  let B : Option I → Lang := fun
    | none => {x | x.length < b ∧ x ∈ FixedClocks.language e}
    | some i => A i
  refine ⟨Option I,inferInstance,B,?_,?_⟩
  · rintro (_|i)
    · exact short_inP _ b
    · exact hp i
  · intro n
    by_cases hn : n < b
    · exact ⟨none,fun x hx => and_iff_right (hx ▸ hn : x.length < b)⟩
    obtain ⟨i,hi⟩ := ha n (h n (le_of_not_gt hn))
    exact ⟨some i,hi⟩

end PvsNP.Advice
