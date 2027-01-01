import PvsNP.Khrapchenko

/-!
# Khrapchenko's argument is a "natural proof"

Razborov and Rudich observed that the known circuit lower bound proofs share a shape: they
exhibit a property of Boolean functions that

* no easy function has (**useful**),
* a large fraction of all functions have (**large**), and
* can be checked efficiently from the truth table (**constructive**).

Such a property is a statistical test telling the easy functions apart from random ones. So
if the easy class contained pseudorandom functions, no such proof could exist. That is the
natural-proofs barrier.

This file checks the shape on the one formula lower bound in this project. The property is
"at least half of the pairs (input, coordinate) change the value of `f` when the coordinate
is flipped".

* **Useful** (`large_cut_needs_quadratic`): by Khrapchenko's inequality, a function with the
  property has no De Morgan formula with fewer than `n² / 4` leaves.
* **Large** (`card_khrLarge`): at least half of all functions have it. Adding parity to `f`
  swaps the pairs that change the value with the pairs that do not, so of `f` and
  `f ⊕ parity` at least one has the property.
* Constructive: the property counts over the truth table. (Not formalized as a statement
  about running time.)

`natural_distinguisher` puts these together: the test rejects every member of any family of
functions with formulas of fewer than `n² / 4` leaves, and accepts at least half of all
functions. So formulas that small cannot compute a pseudorandom family, and the lower bound
argument is itself the distinguisher.
-/

namespace PvsNP.Natural

open PvsNP

variable {n : ℕ}

/-- A Boolean function on `n` bits. -/
abbrev BFun (n : ℕ) := Pt n → Bool

/-- The pairs (input, coordinate) at which flipping the coordinate changes `f`. -/
def cut (f : BFun n) : Finset (Pt n × Fin n) :=
  Finset.univ.filter fun p => f p.1 ≠ f (flipAt p.1 p.2)

/-- The inputs where `f` is `false`. -/
def zeros (f : BFun n) : Finset (Pt n) := Finset.univ.filter fun x => f x = false

/-- The inputs where `f` is `true`. -/
def ones (f : BFun n) : Finset (Pt n) := Finset.univ.filter fun x => f x = true

/-- Add parity to `f`. -/
def twist (f : BFun n) : BFun n := fun x => xor (f x) (parity x)

theorem twist_twist (f : BFun n) : twist (twist f) = f := by
  funext x
  simp [twist]

theorem twist_injective : Function.Injective (twist (n := n)) :=
  Function.LeftInverse.injective twist_twist

theorem mem_cut_twist (f : BFun n) (p : Pt n × Fin n) : p ∈ cut (twist f) ↔ p ∉ cut f := by
  simp only [cut, twist, Finset.mem_filter, Finset.mem_univ, true_and, parity_flipAt]
  cases f p.1 <;> cases f (flipAt p.1 p.2) <;> cases parity p.1 <;> simp

/-- Every pair changes the value of exactly one of `f` and `f ⊕ parity`. -/
theorem cut_card_add (f : BFun n) : (cut f).card + (cut (twist f)).card = n * 2 ^ n := by
  have h : cut (twist f) =
      Finset.univ.filter fun p : Pt n × Fin n => ¬ f p.1 ≠ f (flipAt p.1 p.2) := by
    ext p
    rw [mem_cut_twist]
    simp [cut]
  rw [h, cut, Finset.card_filter_add_card_filter_not]
  simp [mul_comm]

/-- Each pair in the cut gives an adjacent pair between the zeros and the ones, at most two
pairs for each. -/
theorem cut_card_le (f : BFun n) : (cut f).card ≤ 2 * (edges (zeros f) (ones f)).card := by
  have h₀ : (Finset.univ.filter fun p : Pt n × Fin n =>
      f p.1 = false ∧ f (flipAt p.1 p.2) = true).card ≤ (edges (zeros f) (ones f)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, flipAt p.1 p.2)) (fun p hp => ?_)
      (fun p _ q _ hpq => ?_)
    · have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact Finset.mem_coe.mpr (mem_edges.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, adj_flipAt _ _⟩)
    · have hpq' : (p.1, flipAt p.1 p.2) = (q.1, flipAt q.1 q.2) := hpq
      obtain ⟨e1, e2⟩ := Prod.mk.inj hpq'
      rw [← e1] at e2
      exact Prod.ext e1 (flipAt_injective p.1 e2)
  have h₁ : (Finset.univ.filter fun p : Pt n × Fin n =>
      f p.1 = true ∧ f (flipAt p.1 p.2) = false).card ≤ (edges (zeros f) (ones f)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (flipAt p.1 p.2, p.1)) (fun p hp => ?_)
      (fun p _ q _ hpq => ?_)
    · have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact Finset.mem_coe.mpr (mem_edges.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩, adj_symm (adj_flipAt _ _)⟩)
    · have hpq' : (flipAt p.1 p.2, p.1) = (flipAt q.1 q.2, q.1) := hpq
      obtain ⟨e2, e1⟩ := Prod.mk.inj hpq'
      rw [← e1] at e2
      exact Prod.ext e1 (flipAt_injective p.1 e2)
  have hsub : cut f ⊆
      (Finset.univ.filter fun p : Pt n × Fin n => f p.1 = false ∧ f (flipAt p.1 p.2) = true) ∪
        Finset.univ.filter fun p : Pt n × Fin n =>
          f p.1 = true ∧ f (flipAt p.1 p.2) = false := by
    intro p hp
    have hne : f p.1 ≠ f (flipAt p.1 p.2) := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : f p.1 <;> cases h' : f (flipAt p.1 p.2) <;> simp_all
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem zeros_card_add_ones_card (f : BFun n) : (zeros f).card + (ones f).card = 2 ^ n := by
  have h : ones f = Finset.univ.filter fun x : Pt n => ¬ f x = false := by
    ext x
    simp [ones]
  rw [h, zeros, Finset.card_filter_add_card_filter_not]
  simp

theorem four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h : (4 * ((a : ℤ) * b)) ≤ ((a : ℤ) + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast h

/-- **Useful.** If flipping a coordinate changes `f` at half of all (input, coordinate) pairs
or more, every De Morgan formula for `f` has at least `n² / 4` leaves. -/
theorem large_cut_needs_quadratic (f : BFun n) (hf : n * 2 ^ n ≤ 2 * (cut f).card)
    (F : Formula n) (hF : ∀ x, F.eval x = f x) : n ^ 2 ≤ 4 * F.leaves := by
  have hK := F.khrapchenko (zeros f) (ones f)
    (fun a ha => by rw [hF]; exact (Finset.mem_filter.mp ha).2)
    (fun b hb => by rw [hF]; exact (Finset.mem_filter.mp hb).2)
  have hcut := cut_card_le f
  have hZO : 4 * ((zeros f).card * (ones f).card) ≤ (2 ^ n) ^ 2 := by
    rw [← zeros_card_add_ones_card f]
    exact four_mul_le_sq_add _ _
  obtain ⟨E, hE⟩ : ∃ E, E = (edges (zeros f) (ones f)).card := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (zeros f).card * (ones f).card := ⟨_, rfl⟩
  rw [← hE] at hK hcut
  rw [← hZ] at hK hZO
  have h1 : (n * 2 ^ n) ^ 2 ≤ (4 * E) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (4 * E) ^ 2 = 16 * E ^ 2 := by ring
  have h3 : 16 * E ^ 2 ≤ 16 * (F.leaves * Z) := Nat.mul_le_mul_left 16 hK
  have h4 : 16 * (F.leaves * Z) = 4 * F.leaves * (4 * Z) := by ring
  have h5 : 4 * F.leaves * (4 * Z) ≤ 4 * F.leaves * (2 ^ n) ^ 2 := Nat.mul_le_mul_left _ hZO
  have h6 : n ^ 2 * (2 ^ n) ^ 2 ≤ 4 * F.leaves * (2 ^ n) ^ 2 := by
    calc n ^ 2 * (2 ^ n) ^ 2 = (n * 2 ^ n) ^ 2 := by ring
      _ ≤ (4 * E) ^ 2 := h1
      _ = 16 * E ^ 2 := h2
      _ ≤ 16 * (F.leaves * Z) := h3
      _ = 4 * F.leaves * (4 * Z) := h4
      _ ≤ 4 * F.leaves * (2 ^ n) ^ 2 := h5
  exact Nat.le_of_mul_le_mul_right h6 (by positivity)

/-- The property: flipping a coordinate changes `f` at half of all pairs or more. -/
def khrLarge (n : ℕ) : Finset (BFun n) :=
  Finset.univ.filter fun f => n * 2 ^ n ≤ 2 * (cut f).card

/-- **Large.** At least half of all Boolean functions have the property. -/
theorem card_khrLarge (n : ℕ) : Fintype.card (BFun n) ≤ 2 * (khrLarge n).card := by
  have hsplit : (khrLarge n).card +
      (Finset.univ.filter fun f : BFun n => ¬ n * 2 ^ n ≤ 2 * (cut f).card).card =
        Fintype.card (BFun n) := by
    rw [khrLarge, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hinj : (Finset.univ.filter fun f : BFun n => ¬ n * 2 ^ n ≤ 2 * (cut f).card).card ≤
      (khrLarge n).card := by
    refine Finset.card_le_card_of_injOn twist (fun f hf => ?_)
      (fun f _ g _ h => twist_injective h)
    have hf' := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    have hadd := cut_card_add f
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  omega

/-- **The lower bound argument as a distinguisher.** Take any family `g` of functions that
all have De Morgan formulas with at most `s` leaves, where `4 * s < n²`. The test `khrLarge`
rejects every member of the family, and accepts at least half of all functions. -/
theorem natural_distinguisher {K : Type} [Fintype K] (g : K → BFun n) (s : ℕ)
    (hs : 4 * s < n ^ 2)
    (hg : ∀ k, ∃ F : Formula n, F.leaves ≤ s ∧ ∀ x, F.eval x = g k x) :
    (Finset.univ.filter fun k => g k ∈ khrLarge n).card = 0 ∧
      Fintype.card (BFun n) ≤ 2 * (khrLarge n).card := by
  refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ hk => ?_),
    card_khrLarge n⟩
  obtain ⟨F, hFs, hF⟩ := hg k
  have h := large_cut_needs_quadratic (g k) (Finset.mem_filter.mp hk).2 F hF
  omega

end PvsNP.Natural
