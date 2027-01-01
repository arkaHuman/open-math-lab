import PvsNP.Khrapchenko

/-!
# A quadratic formula lower bound for majority and all threshold functions

`threshold_formula_lower_bound`: every De Morgan formula computing "at least `k + 1` of the
`n` inputs are `true`" has at least `(k + 1) * (n - k)` leaves.

`majority_formula_lower_bound`: every formula for majority of `2 m + 1` bits has at least
`(m + 1) ^ 2` leaves, about `n ^ 2 / 4`.

Both are Khrapchenko's bound applied to two neighbouring layers of the cube: every input of
weight `k` has `n - k` neighbours of weight `k + 1`, and every input of weight `k + 1` has
`k + 1` neighbours of weight `k`. Unlike parity, majority is monotone and has polynomial-size
formulas of logarithmic depth, so this is a lower bound for a function at the heart of `NC¹`.
-/

namespace PvsNP.Majority

open PvsNP

variable {n : ℕ}

/-- The number of `true` bits. -/
def weight (x : Pt n) : ℕ := ∑ i, (x i).toNat

theorem weight_flipAt_add (x : Pt n) (i : Fin n) :
    weight (flipAt x i) + (x i).toNat = weight x + (!x i).toNat := by
  unfold weight
  have h1 := Finset.add_sum_erase Finset.univ (fun j => (flipAt x i j).toNat)
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => (x j).toNat) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (flipAt x i j).toNat =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat :=
    Finset.sum_congr rfl fun j hj => by rw [flipAt_of_ne x (Finset.ne_of_mem_erase hj)]
  rw [← h1, ← h2, h3, flipAt_same]
  omega

theorem weight_flipAt_of_false (x : Pt n) (i : Fin n) (h : x i = false) :
    weight (flipAt x i) = weight x + 1 := by
  have := weight_flipAt_add x i
  simp only [h, Bool.toNat_false, Bool.not_false, Bool.toNat_true] at this
  omega

theorem weight_flipAt_of_true (x : Pt n) (i : Fin n) (h : x i = true) :
    weight (flipAt x i) + 1 = weight x := by
  have := weight_flipAt_add x i
  simp only [h, Bool.toNat_true, Bool.not_true, Bool.toNat_false] at this
  omega

theorem card_true (x : Pt n) : (Finset.univ.filter fun i => x i = true).card = weight x := by
  unfold weight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

theorem card_false (x : Pt n) : (Finset.univ.filter fun i => x i = false).card = n - weight x := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = true)
  rw [card_true] at h
  have e : (Finset.univ.filter fun i => ¬ x i = true) = Finset.univ.filter fun i => x i = false :=
    Finset.filter_congr fun i _ => by simp
  rw [e] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Every weight from `0` to `n` occurs. -/
theorem exists_weight (j : ℕ) (hj : j ≤ n) : ∃ x : Pt n, weight x = j := by
  induction j with
  | zero => exact ⟨fun _ => false, by simp [weight]⟩
  | succ j ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    have hc := card_false x
    have hpos : 0 < (Finset.univ.filter fun i => x i = false).card := by
      rw [hc]
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨flipAt x i, by rw [weight_flipAt_of_false x i (Finset.mem_filter.mp hi).2, hx]⟩

/-- The threshold function: at least `k` inputs are `true`. -/
def thr (k : ℕ) (x : Pt n) : Bool := decide (k ≤ weight x)

/-- **Khrapchenko for thresholds.** A formula for "at least `k + 1` of `n`" has at least
`(k + 1) * (n - k)` leaves. -/
theorem threshold_formula_lower_bound (k : ℕ) (hk : k < n) (F : Formula n)
    (hF : ∀ x, F.eval x = thr (k + 1) x) : (k + 1) * (n - k) ≤ F.leaves := by
  classical
  have hK := F.khrapchenko (Finset.univ.filter fun x : Pt n => weight x = k)
    (Finset.univ.filter fun x : Pt n => weight x = k + 1)
    (fun a ha => by
      rw [hF]
      have : weight a = k := (Finset.mem_filter.mp ha).2
      simp [thr, this])
    (fun b hb => by
      rw [hF]
      have : weight b = k + 1 := (Finset.mem_filter.mp hb).2
      simp [thr, this])
  set A := Finset.univ.filter fun x : Pt n => weight x = k with hAdef
  set B := Finset.univ.filter fun x : Pt n => weight x = k + 1 with hBdef
  have hwA : ∀ a ∈ A, weight a = k := fun a ha => (Finset.mem_filter.mp ha).2
  have hwB : ∀ b ∈ B, weight b = k + 1 := fun b hb => (Finset.mem_filter.mp hb).2
  -- every point of `A` has `n - k` neighbours in `B`
  have hEA : (n - k) * A.card ≤ (edges A B).card := by
    have hdom : (A.sigma fun a => Finset.univ.filter fun i => a i = false).card =
        (n - k) * A.card := by
      rw [Finset.card_sigma]
      rw [Finset.sum_congr rfl fun a ha => by rw [card_false, hwA a ha]]
      simp [mul_comm]
    rw [← hdom]
    refine Finset.card_le_card_of_injOn (fun p => (p.1, flipAt p.1 p.2)) (fun p hp => ?_)
      (fun p _ q _ hpq => ?_)
    · obtain ⟨ha, hi⟩ := Finset.mem_sigma.mp hp
      have hi' : p.1 p.2 = false := (Finset.mem_filter.mp hi).2
      exact mem_edges.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [weight_flipAt_of_false _ _ hi', hwA _ ha]⟩, adj_flipAt _ _⟩
    · have hpq' : (p.1, flipAt p.1 p.2) = (q.1, flipAt q.1 q.2) := hpq
      obtain ⟨e1, e2⟩ := Prod.mk.inj hpq'
      obtain ⟨a, i⟩ := p
      obtain ⟨a', i'⟩ := q
      obtain rfl : a = a' := e1
      obtain rfl : i = i' := flipAt_injective a e2
      rfl
  -- every point of `B` has `k + 1` neighbours in `A`
  have hEB : (k + 1) * B.card ≤ (edges A B).card := by
    have hdom : (B.sigma fun b => Finset.univ.filter fun i => b i = true).card =
        (k + 1) * B.card := by
      rw [Finset.card_sigma]
      rw [Finset.sum_congr rfl fun b hb => by rw [card_true, hwB b hb]]
      simp [mul_comm]
    rw [← hdom]
    refine Finset.card_le_card_of_injOn (fun p => (flipAt p.1 p.2, p.1)) (fun p hp => ?_)
      (fun p _ q _ hpq => ?_)
    · obtain ⟨hb, hi⟩ := Finset.mem_sigma.mp hp
      have hi' : p.1 p.2 = true := (Finset.mem_filter.mp hi).2
      have hw := weight_flipAt_of_true _ _ hi'
      have hwb := hwB _ hb
      have hwa : weight (flipAt p.1 p.2) = k := by omega
      exact mem_edges.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩, hb,
        adj_symm (adj_flipAt _ _)⟩
    · have hpq' : (flipAt p.1 p.2, p.1) = (flipAt q.1 q.2, q.1) := hpq
      obtain ⟨e2, e1⟩ := Prod.mk.inj hpq'
      obtain ⟨b, i⟩ := p
      obtain ⟨b', i'⟩ := q
      obtain rfl : b = b' := e1
      obtain rfl : i = i' := flipAt_injective b e2
      rfl
  have hApos : 0 < A.card := by
    obtain ⟨x, hx⟩ := exists_weight (n := n) k (by omega)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hBpos : 0 < B.card := by
    obtain ⟨x, hx⟩ := exists_weight (n := n) (k + 1) (by omega)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hsq : (k + 1) * (n - k) * (A.card * B.card) ≤ F.leaves * (A.card * B.card) := by
    calc (k + 1) * (n - k) * (A.card * B.card)
        = ((n - k) * A.card) * ((k + 1) * B.card) := by ring
      _ ≤ (edges A B).card * (edges A B).card := Nat.mul_le_mul hEA hEB
      _ = (edges A B).card ^ 2 := (sq _).symm
      _ ≤ F.leaves * (A.card * B.card) := hK
  exact Nat.le_of_mul_le_mul_right hsq (Nat.mul_pos hApos hBpos)

/-- **Majority needs quadratic formulas.** Every De Morgan formula for the majority of
`2 m + 1` bits has at least `(m + 1) ^ 2` leaves. -/
theorem majority_formula_lower_bound (m : ℕ) (F : Formula (2 * m + 1))
    (hF : ∀ x, F.eval x = thr (m + 1) x) : (m + 1) ^ 2 ≤ F.leaves := by
  have h := threshold_formula_lower_bound m (by omega) F hF
  have e : 2 * m + 1 - m = m + 1 := by omega
  rw [e] at h
  rw [sq]
  exact h

end PvsNP.Majority
