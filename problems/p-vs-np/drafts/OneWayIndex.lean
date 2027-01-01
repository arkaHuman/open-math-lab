import Mathlib

namespace PvsNP.OneWay

open Finset

/-- A one-way protocol: Alice sends `enc x ∈ M`, Bob outputs `dec m y`. -/
structure Protocol (X Y Z M : Type*) where
  /-- Alice's message as a function of her input. -/
  enc : X → M
  /-- Bob's output as a function of the message and his input. -/
  dec : M → Y → Z

/-- The protocol computes `f` exactly on every input pair. -/
def Protocol.Computes {X Y Z M : Type*} (P : Protocol X Y Z M) (f : X → Y → Z) : Prop :=
  ∀ x y, P.dec (P.enc x) y = f x y

/-- The set of distinct rows `f x : Y → Z` of the matrix `f`. -/
def rows {X Y Z : Type*} [Fintype X] [DecidableEq (Y → Z)] (f : X → Y → Z) :
    Finset (Y → Z) :=
  univ.image f

/-- Part 1: a one-way protocol with message set `M` exists iff `#rows f ≤ card M`. -/
theorem exists_protocol_iff {X Y Z M : Type*} [Fintype X] [Nonempty X] [Fintype M]
    [DecidableEq (Y → Z)] (f : X → Y → Z) :
    (∃ P : Protocol X Y Z M, P.Computes f) ↔ #(rows f) ≤ Fintype.card M := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    have hsub : rows f ⊆ univ.image P.dec := by
      intro g hg
      simp only [rows, mem_image, mem_univ, true_and] at hg ⊢
      obtain ⟨x, rfl⟩ := hg
      exact ⟨P.enc x, funext (hP x)⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  · intro h
    have h' : Fintype.card (rows f) ≤ Fintype.card M := by simpa using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h'
    obtain ⟨x0⟩ := ‹Nonempty X›
    have : Nonempty (rows f) := ⟨⟨f x0, by simp [rows]⟩⟩
    refine ⟨⟨fun x => e ⟨f x, by simp [rows]⟩, fun m => ((Function.invFun e m : rows f) : Y → Z)⟩, ?_⟩
    intro x y
    simp only
    rw [Function.leftInverse_invFun e.injective]

/-- If `f` has pairwise distinct rows then `#rows f = card X`. -/
theorem card_rows_of_injective {X Y Z : Type*} [Fintype X] [DecidableEq (Y → Z)]
    {f : X → Y → Z} (hf : Function.Injective f) : #(rows f) = Fintype.card X := by
  rw [rows, card_image_of_injective _ hf, card_univ]

end PvsNP.OneWay
