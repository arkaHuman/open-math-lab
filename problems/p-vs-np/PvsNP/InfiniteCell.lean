import PvsNP.FiniteObservers

/-!
# Some cell of each finite partition contains arbitrarily long words of both kinds

A finite partition by P tests has a cell on which the yes language remains
outside P. The no language in that same cell is outside P too, since the
cell itself belongs to P. Both sides must therefore have unbounded lengths.
-/

namespace PvsNP.PairSearch
open UniformDiagonal

/-- A length bound on every accepted word gives a finite input decision tree. -/
theorem unbounded_of_not_inP {L : Lang} (h : ¬ InP L) (b : ℕ) :
    ∃ x ∈ L, b ≤ x.length := by
  by_contra! hb
  have hv : Visible L b := by
    intro x
    by_cases hx : x.length ≤ b
    · rw [List.take_of_length_le hx]
    · have hn : x ∉ L := fun he => hx (hb x he).le
      have ht : x.take b ∉ L := by
        intro he
        have hlt := hb _ he
        rw [List.length_take, min_eq_left (le_of_not_ge hx)] at hlt
        omega
      exact iff_of_false hn ht
  obtain ⟨M, hm⟩ := hv.oneStep
  exact h ⟨M, 1, hm⟩

/-- Retaining a single pattern of answers to finitely many P tests
can preserve hardness on both sides of that pattern. -/
theorem hard_cell {ι : Type} [Fintype ι] (obs : ι → Word → Bool)
    (hs : ∀ j, InP {x | obs j x = true}) {L : Lang} (h : ¬ InP L) :
    ∃ E : Lang, (∀ x ∈ E, ∀ y ∈ E, ∀ j, obs j x = obs j y) ∧
      ¬ InP (E ∩ L) ∧ ¬ InP (E ∩ Lᶜ) := by
  classical
  let cell (f : ι → Bool) : Lang := {x | ∀ j, obs j x = f j}
  have bad : ∃ f, ¬ InP (cell f ∩ L) := by
    by_contra! hall
    apply h
    have hu := inP_any Finset.univ (fun f => cell f ∩ L) hall
    convert hu using 1
    ext x
    exact ⟨fun hx => ⟨fun j => obs j x, Finset.mem_univ _, fun _ => rfl, hx⟩,
      fun ⟨_, _, _, hx⟩ => hx⟩
  obtain ⟨f, hf⟩ := bad
  have hp : InP (cell f) :=
    inP_of_finite_tests obs hs fun x hx y he j => (he j).symm.trans (hx j)
  refine ⟨cell f, fun x hx y hy j => (hx j).trans (hy j).symm, hf, fun hc => hf ?_⟩
  have he : cell f ∩ L = cell f ∩ (cell f ∩ Lᶜ)ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [he]
  exact hp.inter hc.compl

theorem infinite_cell {a : Scheme} {L : Lang} (h : ¬ InP L)
    (hc : ∀ j, Certified a j → InP {x | a.test j x = true}) (k : ℕ) :
    ∃ z : Word, ∀ (b : ℕ) (v : Bool), ∃ x : Word, b ≤ x.length ∧
      (x ∈ L ↔ v = true) ∧ ∀ j < k, Certified a j → a.test j x = a.test j z := by
  classical
  let I := {j : Fin k // Certified a j}
  obtain ⟨E, he, hy, hn⟩ := hard_cell (fun j : I => a.test j.val)
    (fun j => hc _ j.property) h
  obtain ⟨z, hz, _⟩ := unbounded_of_not_inP hy 0
  refine ⟨z, fun b v => ?_⟩
  cases v with
  | false =>
    obtain ⟨x, hx, hb⟩ := unbounded_of_not_inP hn b
    exact ⟨x, hb, iff_of_false hx.2 Bool.false_ne_true,
      fun j hj hcert => he x hx.1 z hz.1 ⟨⟨j, hj⟩, hcert⟩⟩
  | true =>
    obtain ⟨x, hx, hb⟩ := unbounded_of_not_inP hy b
    exact ⟨x, hb, iff_of_true hx.2 rfl,
      fun j hj hcert => he x hx.1 z hz.1 ⟨⟨j, hj⟩, hcert⟩⟩

end PvsNP.PairSearch
