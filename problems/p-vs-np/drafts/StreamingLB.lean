import Mathlib
import PvsNP.Comm

/-!
# Memory lower bounds for deterministic streaming algorithms

draft
-/

namespace PvsNP.StreamingLB

/-- A deterministic one-pass streaming algorithm with state space `S`, reading tokens of type
`T` and answering in `Z`. -/
structure Algo (S T Z : Type) where
  /-- the initial state -/
  init : S
  /-- the state update on reading one token -/
  step : S → T → S
  /-- the answer read off the final state -/
  out : S → Z

namespace Algo

variable {S T Z : Type}

/-- The state reached from `s` after reading the stream `w`. -/
def feed (A : Algo S T Z) (s : S) (w : List T) : S := w.foldl A.step s

/-- The state after reading the stream `w` from the initial state. -/
def state (A : Algo S T Z) (w : List T) : S := A.feed A.init w

/-- The answer of the algorithm on the stream `w`. -/
def run (A : Algo S T Z) (w : List T) : Z := A.out (A.state w)

theorem feed_append (A : Algo S T Z) (s : S) (u v : List T) :
    A.feed s (u ++ v) = A.feed (A.feed s u) v := by
  simp [feed]

theorem state_append (A : Algo S T Z) (u v : List T) :
    A.state (u ++ v) = A.feed (A.state u) v := A.feed_append _ _ _

end Algo

/-! ## Part 1: the fooling lemma -/

variable {S T Z ι : Type}

/-- The prefixes `u i` are pairwise separated for `f`: for `i ≠ j` some common suffix `v`
gives different values of `f`. -/
def Separated (f : List T → Z) (u : ι → List T) : Prop :=
  ∀ i j, i ≠ j → ∃ v, f (u i ++ v) ≠ f (u j ++ v)

/-- An algorithm computing `f` reaches pairwise different states on separated prefixes. -/
theorem state_injective (A : Algo S T Z) (f : List T → Z) (hA : ∀ w, A.run w = f w)
    (u : ι → List T) (hu : Separated f u) : Function.Injective fun i => A.state (u i) := by
  intro i j hij
  by_contra hne
  obtain ⟨v, hv⟩ := hu i j hne
  apply hv
  rw [← hA, ← hA, Algo.run, Algo.run, A.state_append, A.state_append]
  exact congrArg (fun s => A.out (A.feed s v)) hij

/-- **Fooling lemma.** If the algorithm computes `f` and the `u i` are separated for `f`, then
the algorithm has at least as many states as there are prefixes. -/
theorem card_le_of_separated [Fintype S] [Fintype ι] (A : Algo S T Z) (f : List T → Z)
    (hA : ∀ w, A.run w = f w) (u : ι → List T) (hu : Separated f u) :
    Fintype.card ι ≤ Fintype.card S :=
  Fintype.card_le_of_injective _ (state_injective A f hA u hu)

end PvsNP.StreamingLB
