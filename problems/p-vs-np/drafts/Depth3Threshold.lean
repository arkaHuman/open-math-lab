import Mathlib
import PvsNP.Discrepancy
import PvsNP.MultipartyGIP
import PvsNP.SymAnd

/-!
# Depth-3 circuits `THR ∘ SYM ∘ AND` with small bottom fan-in and the generalized inner product

PLACEHOLDER
-/

namespace PvsNP.Depth3

open PvsNP.Discrepancy PvsNP.NOF PvsNP.SymAnd

/-- A bit as an integer: `1 ↦ 1` and `0 ↦ 0`. -/
def val01 (b : ZMod 2) : ℤ := if b = 1 then 1 else 0

theorem sgn_eq_one_sub_two_mul (b : ZMod 2) : sgn b = 1 - 2 * val01 b := by
  revert b
  decide

theorem zmod_two_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

theorem abs_val01_le (b : ZMod 2) : |val01 b| ≤ 1 := by
  rcases zmod_two_cases b with h | h <;> simp [val01, h]

/-- A count, as an integer, is a sum of indicators. -/
theorem card_filter_eq_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  rfl

/-! ## Part 1: the discriminator lemma -/

section Discriminator

variable {α ι : Type} [Fintype α] [Fintype ι]

/-- If `c ≤ ∑ j, w j * d j`, then some single term is large: `c ≤ (∑ |w j|) * |d j|`. -/
theorem exists_le_mul_abs [Nonempty ι] (w d : ι → ℤ) (c : ℤ) (h : c ≤ ∑ j, w j * d j) :
    ∃ j, c ≤ (∑ j, |w j|) * |d j| := by
  obtain ⟨j₀, -, hj₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |d j|) Finset.univ_nonempty
  refine ⟨j₀, h.trans ?_⟩
  calc ∑ j, w j * d j ≤ ∑ j, |w j| * |d j₀| := Finset.sum_le_sum fun j _ => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ _)) (abs_nonneg _)
    _ = (∑ j, |w j|) * |d j₀| := (Finset.sum_mul _ _ _).symm

/-- Summing a sign representation: if `1 ≤ F x * ∑ j, w j * G j x` for every `x`, then the
weighted correlations of the `G j` with `F` add up to at least the number of points. -/
theorem card_le_sum_mul_corr (F : α → ℤ) (G : ι → α → ℤ) (w : ι → ℤ)
    (h : ∀ x, 1 ≤ F x * ∑ j, w j * G j x) :
    (Fintype.card α : ℤ) ≤ ∑ j, w j * ∑ x, F x * G j x := by
  calc (Fintype.card α : ℤ) = ∑ _x : α, (1 : ℤ) := by simp
    _ ≤ ∑ x, F x * ∑ j, w j * G j x := Finset.sum_le_sum fun x _ => h x
    _ = ∑ j, w j * ∑ x, F x * G j x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Discriminator lemma, correlation form (Hajnal–Maass–Pudlák–Szegedy–Turán).** If the
functions `G j` with integer weights `w j` sign-represent `F` with margin one, then some `G j`
has correlation with `F` at least a `1 / W` fraction of the number of points, where
`W = ∑ |w j|`. -/
theorem discriminator [Nonempty α] (F : α → ℤ) (G : ι → α → ℤ) (w : ι → ℤ)
    (h : ∀ x, 1 ≤ F x * ∑ j, w j * G j x) :
    ∃ j, (Fintype.card α : ℤ) ≤ (∑ j, |w j|) * |∑ x, F x * G j x| := by
  have hsum := card_le_sum_mul_corr F G w h
  have hι : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    omega
  exact exists_le_mul_abs w _ _ hsum

/-- **Discriminator lemma, set form (Hajnal–Maass–Pudlák–Szegedy–Turán).** Let a threshold gate
with integer weights `w j` and threshold `θ` over the bits `g j x` compute `f`. Let
`A = f⁻¹(1)`, `B = f⁻¹(0)`, and let `a j`, `b j` be the numbers of points of `A` and of `B`
where `g j` is `1`. Then some `g j` discriminates `A` from `B` by `1 / W`, `W = ∑ |w j|`:
`|a j / #A - b j / #B| ≥ 1 / W`, written as `#A #B ≤ W |#B a j - #A b j|`. -/
theorem discriminator_sets [Nonempty ι] (f : α → ZMod 2) (g : ι → α → ZMod 2) (w : ι → ℤ)
    (θ : ℤ) (h : ∀ x, f x = 1 ↔ θ ≤ ∑ j, w j * val01 (g j x)) :
    ∃ j, ((Finset.univ.filter fun x => f x = 1).card : ℤ) *
        (Finset.univ.filter fun x => f x = 0).card ≤
      (∑ j, |w j|) *
        |((Finset.univ.filter fun x => f x = 0).card : ℤ) *
            (Finset.univ.filter fun x => f x = 1 ∧ g j x = 1).card -
          ((Finset.univ.filter fun x => f x = 1).card : ℤ) *
            (Finset.univ.filter fun x => f x = 0 ∧ g j x = 1).card| := by
  set nA : ℤ := ((Finset.univ.filter fun x => f x = 1).card : ℤ) with hnA
  set nB : ℤ := ((Finset.univ.filter fun x => f x = 0).card : ℤ) with hnB
  -- the signed weights: `nB` on `A`, `-nA` on `B`
  set F : α → ℤ := fun x => if f x = 1 then nB else -nA with hF
  set S : α → ℤ := fun x => ∑ j, w j * val01 (g j x) with hS
  have hpt : ∀ x, (if f x = 0 then nA else 0) ≤ F x * (S x - θ) := fun x => by
    rcases zmod_two_cases (f x) with hf | hf
    · have hlt : S x < θ := not_le.mp fun hle => by
        have := (h x).mpr hle
        rw [hf] at this
        exact absurd this (by decide)
      have hnA0 : 0 ≤ nA := by positivity
      simp only [hF, hf, ite_true, show (0 : ZMod 2) ≠ 1 by decide, ite_false]
      nlinarith
    · have hle : θ ≤ S x := (h x).mp hf
      have hnB0 : 0 ≤ nB := by positivity
      simp only [hF, hf, ite_true, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
      nlinarith
  have hsumF : ∑ x, F x = 0 := by
    have : ∀ x, F x = nB * (if f x = 1 then 1 else 0) - nA * (if f x = 0 then 1 else 0) :=
      fun x => by
        rcases zmod_two_cases (f x) with hf | hf <;> simp [hF, hf]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← card_filter_eq_sum, ← hnA,
      ← hnB]
    ring
  have hcorr : ∀ j, ∑ x, F x * val01 (g j x) =
      nB * (Finset.univ.filter fun x => f x = 1 ∧ g j x = 1).card -
        nA * (Finset.univ.filter fun x => f x = 0 ∧ g j x = 1).card := fun j => by
    rw [card_filter_eq_sum, card_filter_eq_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases zmod_two_cases (f x) with hf | hf <;> rcases zmod_two_cases (g j x) with hg | hg <;>
      simp [hF, hf, hg, val01]
  have hmain : nA * nB ≤ ∑ j, w j * (nB * (Finset.univ.filter fun x => f x = 1 ∧ g j x = 1).card -
      nA * (Finset.univ.filter fun x => f x = 0 ∧ g j x = 1).card) := by
    calc nA * nB = ∑ x, (if f x = 0 then nA else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hnB]
          ring
      _ ≤ ∑ x, F x * (S x - θ) := Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ x, F x * S x - θ * ∑ x, F x := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ j, w j * ∑ x, F x * val01 (g j x) := by
          rw [hsumF, mul_zero, sub_zero]
          simp_rw [hS, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [hcorr j]
  exact exists_le_mul_abs w _ _ hmain

end Discriminator

end PvsNP.Depth3
