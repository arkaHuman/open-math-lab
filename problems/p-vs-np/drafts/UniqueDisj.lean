import Mathlib

/-!
# Unique disjointness: the Kaibel–Weltge rectangle bound

PLACEHOLDER
-/

namespace PvsNP.UDisj

open Finset

section Families

variable {α : Type*} [DecidableEq α]

/-- Weighted count of disjoint pairs of subsets of `U`, weighted by `f s * g t`. -/
def D (U : Finset α) (f g : Finset α → ℕ) : ℕ :=
  ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, if Disjoint s t then f s * g t else 0

/-- `f, g` form a valid pair on `U`: no pair `s, t ⊆ U` with `|s ∩ t| = 1` has weight. -/
def ValidOn (U : Finset α) (f g : Finset α → ℕ) : Prop :=
  ∀ s ⊆ U, ∀ t ⊆ U, #(s ∩ t) = 1 → f s * g t = 0

/-- Splitting the disjoint pairs of subsets of `insert x U` according to where `x` goes. -/
theorem D_insert {x : α} {U : Finset α} (hx : x ∉ U) (f g : Finset α → ℕ) :
    D (insert x U) f g =
      D U f g + D U (fun s => f (insert x s)) g + D U f (fun t => g (insert x t)) := by
  unfold D
  rw [sum_powerset_insert hx]
  simp_rw [sum_powerset_insert hx]
  have h1 : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset,
      (if Disjoint (insert x s) (insert x t) then f (insert x s) * g (insert x t) else 0) = 0 := by
    intro s _ t _
    simp [disjoint_insert_left]
  have h2 : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset,
      (if Disjoint (insert x s) t then f (insert x s) * g t else 0) =
        if Disjoint s t then f (insert x s) * g t else 0 := by
    intro s _ t ht
    have : x ∉ t := fun h => hx (mem_powerset.1 ht h)
    simp [disjoint_insert_left, this]
  have h3 : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset,
      (if Disjoint s (insert x t) then f s * g (insert x t) else 0) =
        if Disjoint s t then f s * g (insert x t) else 0 := by
    intro s hs t _
    have : x ∉ s := fun h => hx (mem_powerset.1 hs h)
    simp [disjoint_insert_right, this]
  rw [sum_add_distrib, sum_add_distrib,
    sum_congr rfl fun s hs => sum_congr rfl fun t ht => h1 s hs t ht,
    sum_congr rfl fun s hs => sum_congr rfl fun t ht => h2 s hs t ht,
    sum_congr rfl fun s hs => sum_congr rfl fun t ht => h3 s hs t ht]
  simp only [sum_const_zero, add_zero]
  ring

/-- The elementary inequality behind the induction step. -/
theorem key_ineq (a0 a1 b0 b1 : ℕ) (h : a1 * b1 = 0) :
    a0 * b0 + a1 * b0 + a0 * b1 ≤ a0 * max b0 b1 + max a0 a1 * b0 := by
  rcases Nat.mul_eq_zero.mp h with h | h <;> subst h
  · have : a0 * b1 ≤ a0 * max b0 b1 := Nat.mul_le_mul_left _ (le_max_right _ _)
    have : a0 * b0 ≤ max a0 0 * b0 := Nat.mul_le_mul_right _ (le_max_left _ _)
    linarith
  · have : a0 * b0 ≤ a0 * max b0 0 := Nat.mul_le_mul_left _ (le_max_left _ _)
    have : a1 * b0 ≤ max a0 a1 * b0 := Nat.mul_le_mul_right _ (le_max_right _ _)
    linarith

/-- Part 1, weighted form: valid `{0,1}`-weights on subsets of `U` weigh at most
`2 ^ #U` disjoint pairs. -/
theorem D_le_two_pow (U : Finset α) :
    ∀ f g : Finset α → ℕ, (∀ s, f s ≤ 1) → (∀ t, g t ≤ 1) → ValidOn U f g →
      D U f g ≤ 2 ^ #U := by
  induction U using Finset.induction_on with
  | empty =>
    intro f g hf hg _
    simp only [D, powerset_empty, sum_singleton, disjoint_self, bot_eq_empty, ↓reduceIte,
      card_empty, pow_zero]
    calc f ∅ * g ∅ ≤ 1 * 1 := Nat.mul_le_mul (hf _) (hg _)
      _ = 1 := rfl
  | @insert x U hx ih =>
    intro f g hf hg hv
    have hsub : ∀ s ⊆ U, s ⊆ insert x U := fun s hs => hs.trans (subset_insert _ _)
    have hxs : ∀ s ⊆ U, x ∉ s := fun s hs h => hx (hs h)
    -- the two new valid pairs over `U`
    have hv1 : ValidOn U f (fun t => max (g t) (g (insert x t))) := by
      intro s hs t ht hst
      have h1 := hv s (hsub s hs) t (hsub t ht) hst
      have h2 : f s * g (insert x t) = 0 := by
        apply hv s (hsub s hs) (insert x t) (insert_subset_insert x ht)
        rw [inter_insert_of_notMem (hxs s hs)]; exact hst
      rcases max_choice (g t) (g (insert x t)) with h | h <;> simp only [h, h1, h2]
    have hv2 : ValidOn U (fun s => max (f s) (f (insert x s))) g := by
      intro s hs t ht hst
      have h1 := hv s (hsub s hs) t (hsub t ht) hst
      have h2 : f (insert x s) * g t = 0 := by
        apply hv (insert x s) (insert_subset_insert x hs) t (hsub t ht)
        rw [inter_comm, inter_insert_of_notMem (hxs t ht), inter_comm]; exact hst
      rcases max_choice (f s) (f (insert x s)) with h | h <;> simp only [h, h1, h2]
    have hle : D (insert x U) f g ≤
        D U f (fun t => max (g t) (g (insert x t))) +
          D U (fun s => max (f s) (f (insert x s))) g := by
      rw [D_insert hx]
      simp only [D, ← sum_add_distrib]
      refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
      have hs' := mem_powerset.1 hs
      have ht' := mem_powerset.1 ht
      split_ifs with hd
      · apply key_ineq
        apply hv _ (insert_subset_insert x hs') _ (insert_subset_insert x ht')
        rw [← insert_inter_distrib, disjoint_iff_inter_eq_empty.1 hd]
        rfl
      · simp
    have b1 := ih f (fun t => max (g t) (g (insert x t))) hf
      (fun t => max_le (hg _) (hg _)) hv1
    have b2 := ih (fun s => max (f s) (f (insert x s))) g
      (fun s => max_le (hf _) (hf _)) hg hv2
    rw [card_insert_of_notMem hx, pow_succ]
    omega

/-- Part 2, weighted form: there are exactly `3 ^ #U` disjoint pairs of subsets of `U`. -/
theorem D_one_one (U : Finset α) : D U (fun _ => 1) (fun _ => 1) = 3 ^ #U := by
  induction U using Finset.induction_on with
  | empty => simp [D]
  | @insert x U hx ih =>
    rw [D_insert hx, ih, card_insert_of_notMem hx, pow_succ]
    ring

/-- Covering form (weighted): if the disjoint pairs of subsets of `U` are all covered by
`card ι` valid `{0,1}`-rectangles, then `3 ^ #U ≤ card ι * 2 ^ #U`. -/
theorem cover_bound_fun {ι : Type*} [Fintype ι] (U : Finset α)
    (f g : ι → Finset α → ℕ) (hf : ∀ i s, f i s ≤ 1) (hg : ∀ i t, g i t ≤ 1)
    (hv : ∀ i, ValidOn U (f i) (g i))
    (hcov : ∀ s ⊆ U, ∀ t ⊆ U, Disjoint s t → ∃ i, 0 < f i s * g i t) :
    3 ^ #U ≤ Fintype.card ι * 2 ^ #U := by
  rw [← D_one_one]
  calc D U (fun _ => 1) (fun _ => 1) ≤ ∑ i, D U (f i) (g i) := by
        simp only [D]
        rw [sum_comm]
        refine sum_le_sum fun s hs => ?_
        rw [sum_comm]
        refine sum_le_sum fun t ht => ?_
        split_ifs with hd
        · obtain ⟨i, hi⟩ := hcov s (mem_powerset.1 hs) t (mem_powerset.1 ht) hd
          calc 1 * 1 ≤ f i s * g i t := hi
            _ ≤ ∑ j, f j s * g j t :=
              single_le_sum (f := fun j => f j s * g j t) (fun _ _ => Nat.zero_le _)
                (mem_univ i)
        · exact Nat.zero_le _
    _ ≤ ∑ _i : ι, 2 ^ #U := sum_le_sum fun i _ =>
        D_le_two_pow U (f i) (g i) (hf i) (hg i) (hv i)
    _ = Fintype.card ι * 2 ^ #U := by simp

end Families

end PvsNP.UDisj
