import PvsNP.PSubsetNP

/-!
# Sanity checks

The definitions are not vacuous: the empty language and the full language are in P (and so
in NP), each decided by a one-step machine.
-/

open Turing

namespace PvsNP

/-- A machine with an input stack and an output stack that halts at once, after pushing
`true` to the output when `b` is set. -/
def constTM (b : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => bif b then .push true (fun _ => true) .halt else .halt

/-- The decider built on `constTM b`. -/
def constDecider (b : Bool) : Decider where
  tm := constTM b
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

theorem inP_empty : InP (∅ : Lang) := by
  refine ⟨constDecider false, 1, fun x => ⟨1, by simp, _, rfl, rfl, False.elim, fun h => ?_⟩⟩
  have h' : (none : Option Bool) = some true := h
  cases h'

theorem inP_univ : InP (Set.univ : Lang) := by
  exact ⟨constDecider true, 1, fun x => ⟨1, by simp, _, rfl, rfl, fun _ => rfl, fun _ => trivial⟩⟩

theorem inNP_empty : InNP (∅ : Lang) := inP_empty.inNP

theorem inNP_univ : InNP (Set.univ : Lang) := inP_univ.inNP

end PvsNP
