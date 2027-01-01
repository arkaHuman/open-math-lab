import PvsNP.FiniteObservers
import PvsNP.ProgramSound

/-!
# One executable pair sequence characterizes membership in P within NP

All P languages eventually classify the two words alike. Conversely each
NP language outside P, if any, accepts the first word and rejects the second
at infinitely many stages. A separate diagonal ensures nontrivial pairs exist
infinitely often unconditionally.

None of these assertions supplies a polynomial-time method for generating
the comparisons or recognizing which side a given word came from.
-/

namespace PvsNP.PairCriterion
open PairSearch ProgramSound UniformDiagonal Filter

def inputs : ℕ → Word × Word := pair (setup ValidAt)

def Agree (L : Lang) : Prop :=
  ∀ᶠ n in atTop, ((inputs n).1 ∈ L ↔ (inputs n).2 ∈ L)

def Distinguish (L : Lang) : Prop :=
  ∃ᶠ n in atTop, (inputs n).1 ∈ L ∧ (inputs n).2 ∉ L

theorem agree {L : Lang} (h : InP L) : Agree L :=
  certified_covers ValidAt (complete h)

theorem outside {L : Lang} (h : Distinguish L) : ¬ InP L := by
  intro hp
  obtain ⟨_, ⟨hx, hy⟩, he⟩ := (h.and_eventually (agree hp)).exists
  exact hy (he.mp hx)

theorem distinguish_iff {L : Lang} (h : InNP L) : Distinguish L ↔ ¬ InP L :=
  ⟨outside, fun hn => often_yes_no (a := setup ValidAt) hn (fun _ _ _ _ => rfl) (observers_inP (fun _ ht => sound ht))
    (covers_NP ValidAt h)⟩

theorem inP_iff_agree {L : Lang} (h : InNP L) : InP L ↔ Agree L := by
  refine ⟨agree, fun ha => ?_⟩
  by_contra hn
  obtain ⟨_, ⟨hx, hy⟩, he⟩ := (((distinguish_iff h).mpr hn).and_eventually ha).exists
  exact hy (he.mp hx)

/-- Exact equivalence for these two specific, fixed input streams. -/
theorem separation_iff : PNeNP ↔ ∃ L, InNP L ∧ Distinguish L := by
  rw [pNeNP_iff]
  exact ⟨fun ⟨L, h, hn⟩ => ⟨L, h, (distinguish_iff h).mpr hn⟩,
    fun ⟨L, h, hd⟩ => ⟨L, h, outside hd⟩⟩

/-- The characterization makes no reference to a deterministic decider
in the remaining verifier condition. -/
theorem verifier_iff : PNeNP ↔ ∃ (V : Verifier) (p q : Polynomial ℕ),
    ∃ᶠ n in atTop,
      (∃ w : Word, w.length ≤ q.eval (inputs n).1.length ∧
        V.AcceptsInTime (inputs n).1 w (p.eval (inputs n).1.length)) ∧
      (∀ w : Word, w.length ≤ q.eval (inputs n).2.length →
        ¬ V.AcceptsInTime (inputs n).2 w (p.eval (inputs n).2.length)) := by
  rw [separation_iff]
  constructor
  · rintro ⟨L, ⟨V, p, q, h⟩, hd⟩
    exact ⟨V, p, q, hd.mono fun n hn =>
      ⟨(h _).mp hn.1, fun w hw ha => hn.2 ((h _).mpr ⟨w, hw, ha⟩)⟩⟩
  · rintro ⟨V, p, q, hd⟩
    refine ⟨witnessLang V p q, ⟨V, p, q, fun _ => Iff.rfl⟩, hd.mono ?_⟩
    rintro n ⟨hx, hy⟩
    exact ⟨hx, fun ⟨w, hw, ha⟩ => hy w hw ha⟩

/-- The sequence is not eventually a list of identical word pairs. -/
theorem diagonal_distinguishes : Distinguish detDiagonal :=
  often_yes_no (a := setup ValidAt) det_not_inP (fun _ _ _ _ => rfl) (observers_inP (fun _ ht => sound ht))
    ⟨0, fun _ => Iff.rfl⟩

theorem infinitely_many_different : ∃ᶠ n in atTop, (inputs n).1 ≠ (inputs n).2 :=
  diagonal_distinguishes.mono fun _ hn he => hn.2 (he ▸ hn.1)

/-- Even the first b bits of each pair agree eventually for any fixed b.
This remains true after *any* fixed polynomial-time transformation. -/
theorem common_prefix {f : Word → Word} (hf : PolyTime f) (b : ℕ) :
    ∀ᶠ n in atTop, (f (inputs n).1).take b = (f (inputs n).2).take b := by
  have ht (u : Word) : InP {x | (f x).take b = u} := by
    have hv : Visible {x | x.take b = u} b := fun x => by simp [List.take_take]
    obtain ⟨M, hM⟩ := hv.oneStep
    exact Reduces.inP (L' := {x | x.take b = u}) ⟨f, hf, fun _ => Iff.rfl⟩ ⟨M, 1, hM⟩
  have H : ∀ᶠ n in atTop, ∀ u ∈ (witnesses b).toFinset,
      ((f (inputs n).1).take b = u ↔ (f (inputs n).2).take b = u) :=
    (eventually_all_finset _).mpr fun u _ => agree (ht u)
  filter_upwards [H] with n hn
  exact ((hn _ (by simp : (f (inputs n).1).take b ∈ (witnesses b).toFinset)).mp rfl).symm

theorem long_when_different (b : ℕ) :
    ∀ᶠ n in atTop, (inputs n).1 ≠ (inputs n).2 →
      b ≤ (inputs n).1.length ∧ b ≤ (inputs n).2.length := by
  filter_upwards [common_prefix polyTime_id b] with n he
  change (inputs n).1.take b = (inputs n).2.take b at he
  intro h
  have hl := congrArg List.length he
  simp only [List.length_take] at hl
  by_contra! hbad
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at he
  exact h he

end PvsNP.PairCriterion
