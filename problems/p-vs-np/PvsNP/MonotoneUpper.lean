import PvsNP.Andreev

/-!
# Monotone circuits: sanity checks and an upper bound

`Andreev.lean` proves that every monotone circuit for the polynomial function has at least
`2 ^ (d - 1)` gates. This file checks that the circuit model is the intended one.

* `MProg.monotone`: every function computed at a node of a monotone circuit is monotone.
* `MProg.append`: circuits can be put side by side; the gate counts add.
* `exists_mprog_dnf`: every DNF `𝒜` has a monotone circuit with at most `∑ A ∈ 𝒜, (|A| + 1)`
  gates.
* `polyFun_upper`: the polynomial function has a monotone circuit with at most
  `q ^ d * (q + 1)` gates. So its monotone complexity lies between `2 ^ (d - 1)` and
  `q ^ d * (q + 1)`, and the lower bound of `Andreev.lean` is not vacuous.
-/

namespace PvsNP.Monotone

open Finset

set_option linter.unusedSectionVars false

section General

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Monotone circuits compute monotone functions. -/
theorem MProg.monotone {t : ℕ} {L : List (Finset V → Prop)} (hL : MProg t L) :
    ∀ g ∈ L, ∀ x y : Finset V, x ⊆ y → g x → g y := by
  induction hL with
  | nil =>
    intro g hg
    cases hg
  | var i _ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hxy hgx
    · exact ih g hg x y hxy hgx
  | tt _ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with rfl | hg
    · trivial
    · exact ih g hg x y hxy hgx
  | ff _ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hgx
    · exact ih g hg x y hxy hgx
  | @and t L g h _ hg hh ih =>
    intro g' hg' x y hxy hgx
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact ⟨ih g hg x y hxy hgx.1, ih h hh x y hxy hgx.2⟩
    · exact ih g' hg' x y hxy hgx
  | @or t L g h _ hg hh ih =>
    intro g' hg' x y hxy hgx
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact hgx.imp (ih g hg x y hxy) (ih h hh x y hxy)
    · exact ih g' hg' x y hxy hgx

/-- Two circuits side by side. -/
theorem MProg.append {t₁ t₂ : ℕ} {L₁ L₂ : List (Finset V → Prop)} (h₁ : MProg t₁ L₁)
    (h₂ : MProg t₂ L₂) : MProg (t₁ + t₂) (L₁ ++ L₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | var i _ ih => exact MProg.var i ih
  | tt _ ih => exact MProg.tt ih
  | ff _ ih => exact MProg.ff ih
  | @and t L g h _ hg hh ih =>
    have h3 := MProg.and ih (List.mem_append_left L₂ hg) (List.mem_append_left L₂ hh)
    rw [Nat.add_right_comm] at h3
    exact h3
  | @or t L g h _ hg hh ih =>
    have h3 := MProg.or ih (List.mem_append_left L₂ hg) (List.mem_append_left L₂ hh)
    rw [Nat.add_right_comm] at h3
    exact h3

/-- A monomial with `|A|` gates. -/
theorem exists_mprog_monomial (A : Finset V) :
    ∃ (t : ℕ) (L : List (Finset V → Prop)), MProg t L ∧ (fun x => A ⊆ x) ∈ L ∧ t ≤ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, [fun _ => True], MProg.tt MProg.nil, ?_, Nat.zero_le _⟩
    have he : (fun x : Finset V => (∅ : Finset V) ⊆ x) = fun _ => True :=
      funext fun x => propext ⟨fun _ => trivial, fun _ => empty_subset x⟩
    rw [he]
    exact List.mem_cons.mpr (Or.inl rfl)
  | insert a A ha ih =>
    obtain ⟨t, L, hL, hmem, ht⟩ := ih
    have h1 : MProg t ((fun x => a ∈ x) :: L) := MProg.var a hL
    have h2 := MProg.and (g := fun x => a ∈ x) (h := fun x => A ⊆ x) h1
      (List.mem_cons.mpr (Or.inl rfl)) (List.mem_cons_of_mem _ hmem)
    refine ⟨t + 1, _, h2, ?_, ?_⟩
    · have he : (fun x : Finset V => insert a A ⊆ x) = fun x => a ∈ x ∧ A ⊆ x :=
        funext fun x => propext insert_subset_iff
      rw [he]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [card_insert_of_notMem ha]
      omega

/-- Every DNF has a monotone circuit of about its size. -/
theorem exists_mprog_dnf (𝒜 : Finset (Finset V)) :
    ∃ (t : ℕ) (L : List (Finset V → Prop)), MProg t L ∧ dnf 𝒜 ∈ L ∧
      t ≤ ∑ A ∈ 𝒜, (A.card + 1) := by
  induction 𝒜 using Finset.induction_on with
  | empty =>
    refine ⟨0, [fun _ => False], MProg.ff MProg.nil, ?_, Nat.zero_le _⟩
    have he : dnf (∅ : Finset (Finset V)) = fun _ => False :=
      funext fun x => propext ⟨fun h => by
        obtain ⟨A, hA, -⟩ := h
        exact absurd hA (notMem_empty A), False.elim⟩
    rw [he]
    exact List.mem_cons.mpr (Or.inl rfl)
  | insert A 𝒜 hA ih =>
    obtain ⟨t, L, hL, hmem, ht⟩ := ih
    obtain ⟨t', L', hL', hmem', ht'⟩ := exists_mprog_monomial A
    have h1 := hL'.append hL
    have h2 := MProg.or (g := fun x => A ⊆ x) (h := dnf 𝒜) h1
      (List.mem_append_left _ hmem') (List.mem_append_right _ hmem)
    refine ⟨t' + t + 1, _, h2, ?_, ?_⟩
    · have he : dnf (insert A 𝒜) = fun x => A ⊆ x ∨ dnf 𝒜 x := by
        funext x
        apply propext
        unfold dnf
        constructor
        · rintro ⟨B, hB, hBx⟩
          rcases mem_insert.mp hB with hBA | hB
          · rw [hBA] at hBx
            exact Or.inl hBx
          · exact Or.inr ⟨B, hB, hBx⟩
        · rintro (h | ⟨B, hB, hBx⟩)
          · exact ⟨A, mem_insert_self _ _, h⟩
          · exact ⟨B, mem_insert_of_mem hB, hBx⟩
      rw [he]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [sum_insert hA]
      omega

end General

section Poly

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem card_graph {d : ℕ} (c : Fin d → F) : (graph c).card = Fintype.card F := by
  unfold graph
  rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ]

/-- The polynomial function is the DNF whose monomials are the graphs. -/
theorem polyFun_eq_dnf (d : ℕ) :
    (polyFun d : Finset (F × F) → Prop) = dnf (univ.image fun c : Fin d → F => graph c) := by
  funext x
  apply propext
  unfold polyFun dnf
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨graph c, mem_image_of_mem _ (mem_univ c), hc⟩
  · rintro ⟨A, hA, hAx⟩
    obtain ⟨c, -, rfl⟩ := mem_image.mp hA
    exact ⟨c, hAx⟩

/-- **An upper bound.** The polynomial function has a monotone circuit with at most
`q ^ d * (q + 1)` gates. -/
theorem polyFun_upper (d : ℕ) :
    ∃ (t : ℕ) (L : List (Finset (F × F) → Prop)), MProg t L ∧ polyFun d ∈ L ∧
      t ≤ Fintype.card F ^ d * (Fintype.card F + 1) := by
  obtain ⟨t, L, hL, hmem, ht⟩ := exists_mprog_dnf (univ.image fun c : Fin d → F => graph c)
  refine ⟨t, L, hL, ?_, ht.trans ?_⟩
  · rw [polyFun_eq_dnf]
    exact hmem
  · calc ∑ A ∈ univ.image fun c : Fin d → F => graph c, (A.card + 1)
        ≤ ∑ _A ∈ univ.image fun c : Fin d → F => graph c, (Fintype.card F + 1) :=
          sum_le_sum fun A hA => by
            obtain ⟨c, -, rfl⟩ := mem_image.mp hA
            exact le_of_eq (by rw [card_graph])
      _ = (univ.image fun c : Fin d → F => graph c).card * (Fintype.card F + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ Fintype.card F ^ d * (Fintype.card F + 1) :=
          Nat.mul_le_mul_right _ (card_image_le.trans
            (le_of_eq (by rw [card_univ, Fintype.card_fun, Fintype.card_fin])))

/-- The polynomial function is monotone. -/
theorem polyFun_monotone (d : ℕ) (x y : Finset (F × F)) (hxy : x ⊆ y) (hx : polyFun d x) :
    polyFun d y := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, hc.trans hxy⟩

end Poly

end PvsNP.Monotone
