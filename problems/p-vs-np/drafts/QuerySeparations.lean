import Mathlib
import PvsNP.Query
import PvsNP.Sensitivity
import PvsNP.Evasive

/-!
# Query separations (draft)
-/

namespace PvsNP.QuerySep

open Finset PvsNP.Sens

/-! ## General helpers -/

/-- `k` distinct sensitive positions give sensitivity at least `k`. -/
theorem le_s_of_injective {n k : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (d : Fin k → Fin n) (hd : Function.Injective d) (h : ∀ i, Sensitive f x {d i}) :
    k ≤ s f x := by
  have := card_le_card_of_injOn (s := (univ : Finset (Fin k)))
    (t := ({i | Sensitive f x {i}} : Finset (Fin n))) d
    (fun i _ => by simpa using h i) (fun a _ b _ hab => hd hab)
  simpa [s] using this

/-- Flipping a single position of the all-`false` input gives the spike there. -/
theorem flip_zero_singleton {n : ℕ} (p : Fin n) : flip (fun _ => false) {p} = spike p := by
  funext j
  by_cases hj : j = p <;> simp [flip, spike, hj]

/-- The grid of positions: `Fin a × Fin b` numbered as `Fin (a * b)`. -/
abbrev grid (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv

/-- Row `i` of an input on a `k × k` grid. -/
def row {k : ℕ} (x : Fin (k * k) → Bool) (i : Fin k) : Fin k → Bool := fun j => x (grid k k (i, j))

/-- Flipping one grid position changes only its row, and there only that position. -/
theorem row_flip {k : ℕ} (x : Fin (k * k) → Bool) (i i' j' : Fin k) :
    row (flip x {grid k k (i', j')}) i =
      if i = i' then flip (row x i) {j'} else row x i := by
  funext j
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j' <;> simp [row, flip, hj]
  · have hne : grid k k (i, j) ≠ grid k k (i', j') := fun h => hi (by
      have := (grid k k).injective h
      exact (Prod.ext_iff.mp this).1)
    simp [row, flip, hi, hne]

/-! ## Part 1: AND of ORs -/

/-- AND of `k` ORs of `k` bits each, on the `k × k` grid. -/
def andOr (k : ℕ) (x : Fin (k * k) → Bool) : Bool := decide (∀ i, ∃ j, row x i j = true)

/-- The same function with inputs indexed by pairs. -/
def andOrProd (k : ℕ) (y : Fin k × Fin k → Bool) : Bool := decide (∀ i, ∃ j, y (i, j) = true)

theorem andOr_eq_true {k : ℕ} (x : Fin (k * k) → Bool) :
    andOr k x = true ↔ ∀ i, ∃ j, row x i j = true := by
  simp [andOr]

/-- Every input of `andOr k` has a certificate of size at most `k`. -/
theorem andOr_cert (k : ℕ) (x : Fin (k * k) → Bool) :
    ∃ S : Finset (Fin (k * k)), #S ≤ k ∧ IsCert (andOr k) S x := by
  by_cases hx : andOr k x = true
  · choose j hj using (andOr_eq_true x).mp hx
    refine ⟨univ.image (fun i => grid k k (i, j i)), card_image_le.trans (by simp), ?_⟩
    intro y hy
    rw [hx, andOr_eq_true]
    intro i
    exact ⟨j i, (hy _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).trans (hj i)⟩
  · have h : ∃ i, ∀ j, row x i j = false := by
      by_contra hcon
      push Not at hcon
      exact hx ((andOr_eq_true x).mpr fun i => by
        obtain ⟨j, hj⟩ := hcon i
        exact ⟨j, by simpa using hj⟩)
    obtain ⟨i₀, hi₀⟩ := h
    refine ⟨univ.image (fun j => grid k k (i₀, j)), card_image_le.trans (by simp), ?_⟩
    intro y hy
    have hy' : andOr k y ≠ true := fun hyt => by
      obtain ⟨j, hj⟩ := (andOr_eq_true y).mp hyt i₀
      have h1 : row y i₀ j = row x i₀ j := hy _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      rw [h1, hi₀] at hj
      cases hj
    simp only [Bool.not_eq_true] at hx hy'
    rw [hx, hy']

/-- The diagonal input: row `i` has its only `true` in column `i`. -/
def diagInput (k : ℕ) : Fin (k * k) → Bool := fun p => decide (((grid k k).symm p).1 = ((grid k k).symm p).2)

theorem row_diagInput {k : ℕ} (i j : Fin k) : row (diagInput k) i j = decide (i = j) := by
  simp [row, diagInput]

/-- At the diagonal input every diagonal position is sensitive for `andOr k`. -/
theorem andOr_sensitive_diag (k : ℕ) (i : Fin k) :
    Sensitive (andOr k) (diagInput k) {grid k k (i, i)} := by
  have h1 : andOr k (diagInput k) = true :=
    (andOr_eq_true _).mpr fun i' => ⟨i', by simp [row_diagInput]⟩
  have h2 : andOr k (flip (diagInput k) {grid k k (i, i)}) = false := by
    have : ¬ ∃ j, row (flip (diagInput k) {grid k k (i, i)}) i j = true := by
      rintro ⟨j, hj⟩
      rw [row_flip] at hj
      by_cases hij : i = j
      · subst hij
        simp [flip, row_diagInput] at hj
      · simp [flip, row_diagInput, hij, Ne.symm hij] at hj
    simpa [andOr] using fun h => this (h i)
  show andOr k _ ≠ andOr k _
  rw [h1, h2]
  simp

/-- `andOr k` has sensitivity at least `k`. -/
theorem k_le_sMax_andOr (k : ℕ) : k ≤ sMax (andOr k) := by
  refine (le_s_of_injective (fun i => grid k k (i, i)) (fun a b h => ?_)
    (andOr_sensitive_diag k)).trans (s_le_sMax _ _)
  exact (Prod.ext_iff.mp ((grid k k).injective h)).1

theorem CMax_andOr_le (k : ℕ) : CMax (andOr k) ≤ k :=
  Finset.sup_le fun x _ => C_le_iff.mpr (andOr_cert k x)

end PvsNP.QuerySep
