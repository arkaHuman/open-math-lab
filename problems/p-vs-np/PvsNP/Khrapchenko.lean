import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Khrapchenko's quadratic lower bound for formulas

A superlinear lower bound for an explicit function in a model weaker than circuits:
every De Morgan formula (AND and OR over literals) computing the parity of `n` bits has at
least `n ^ 2` leaves (`parity_formula_lower_bound`).

The argument: if a formula is `false` on a set `A` of inputs and `true` on a set `B`, and
`E` is the set of pairs in `A × B` that differ in exactly one bit, then
`|E| ^ 2 ≤ leaves * |A| * |B|` (`Formula.khrapchenko`). For parity take `A` the even inputs and
`B` the odd ones; every input has `n` neighbours on the other side.

The same file proves the limit of the method: `|E| ^ 2 ≤ n ^ 2 * |A| * |B|` for every choice
of `A` and `B` (`edges_sq_le`), so this measure can never show more than `n ^ 2` for any
function. The best formula bound known by any method is about `n ^ 3`.
-/

namespace PvsNP

/-- De Morgan formulas on `n` variables: constants, literals, AND, OR. -/
inductive Formula (n : ℕ)
  /-- a constant -/
  | const : Bool → Formula n
  /-- `lit i c` is true when variable `i` has value `c` -/
  | lit : Fin n → Bool → Formula n
  /-- conjunction -/
  | and : Formula n → Formula n → Formula n
  /-- disjunction -/
  | or : Formula n → Formula n → Formula n

namespace Formula

variable {n : ℕ}

/-- The value of a formula on an input. -/
def eval : Formula n → (Fin n → Bool) → Bool
  | const c, _ => c
  | lit i c, x => x i == c
  | and F G, x => F.eval x && G.eval x
  | or F G, x => F.eval x || G.eval x

/-- The number of literal leaves. -/
def leaves : Formula n → ℕ
  | const _ => 0
  | lit _ _ => 1
  | and F G => F.leaves + G.leaves
  | or F G => F.leaves + G.leaves

end Formula

variable {n : ℕ}

/-- Inputs: assignments to `n` Boolean variables. -/
abbrev Pt (n : ℕ) := Fin n → Bool

/-- Flip bit `i`. -/
def flipAt (x : Pt n) (i : Fin n) : Pt n := Function.update x i (!x i)

theorem flipAt_same (x : Pt n) (i : Fin n) : flipAt x i i = !x i := by
  simp [flipAt]

theorem flipAt_of_ne (x : Pt n) {i j : Fin n} (h : j ≠ i) : flipAt x i j = x j := by
  simp [flipAt, h]

theorem flipAt_injective (x : Pt n) : Function.Injective (flipAt x) := by
  intro i j h
  by_contra hij
  have h1 := congrFun h i
  rw [flipAt_same, flipAt_of_ne x hij] at h1
  cases hx : x i <;> simp [hx] at h1

/-- Two inputs are adjacent when they differ in exactly one bit. -/
def Adj (a b : Pt n) : Prop := (Finset.univ.filter fun j => a j ≠ b j).card = 1

instance (a b : Pt n) : Decidable (Adj a b) := by
  unfold Adj
  infer_instance

theorem adj_symm {a b : Pt n} (h : Adj a b) : Adj b a := by
  unfold Adj at h ⊢
  have : (Finset.univ.filter fun j => b j ≠ a j) = Finset.univ.filter fun j => a j ≠ b j :=
    Finset.filter_congr fun j _ => ne_comm
  rw [this]
  exact h

theorem adj_flipAt (a : Pt n) (i : Fin n) : Adj a (flipAt a i) := by
  unfold Adj
  have : (Finset.univ.filter fun j => a j ≠ flipAt a i j) = {i} := by
    ext j
    by_cases h : j = i
    · subst h
      simp [flipAt_same]
    · simp [flipAt_of_ne a h, h]
  rw [this]
  rfl

theorem exists_flipAt_of_adj {a b : Pt n} (h : Adj a b) : ∃ i, b = flipAt a i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    have hmem : j ∈ Finset.univ.filter fun j => a j ≠ b j := by
      rw [hi]
      simp
    have hne : a j ≠ b j := (Finset.mem_filter.mp hmem).2
    rw [flipAt_same]
    cases ha : a j <;> cases hb : b j <;> simp_all
  · have hnot : j ∉ Finset.univ.filter fun j => a j ≠ b j := by
      rw [hi]
      simpa using hj
    have heq : a j = b j := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [flipAt_of_ne a hj, heq]

/-- An adjacent pair that differs at `i` differs only at `i`. -/
theorem eq_flipAt_of_adj_of_ne {a b : Pt n} (h : Adj a b) {i : Fin n} (hne : a i ≠ b i) :
    b = flipAt a i := by
  obtain ⟨j, rfl⟩ := exists_flipAt_of_adj h
  by_cases hij : i = j
  · rw [hij]
  · exact absurd (flipAt_of_ne a hij).symm hne

/-- The adjacent pairs between two sets of inputs. -/
def edges (A B : Finset (Pt n)) : Finset (Pt n × Pt n) :=
  (A ×ˢ B).filter fun p => Adj p.1 p.2

theorem mem_edges {A B : Finset (Pt n)} {p : Pt n × Pt n} :
    p ∈ edges A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ Adj p.1 p.2 := by
  simp [edges, and_assoc]

/-- The arithmetic step: a Cauchy–Schwarz inequality in the natural numbers. -/
theorem sq_add_le_of_sq_le (h₁ h₂ l₁ l₂ x₁ x₂ : ℕ) (H₁ : h₁ ^ 2 ≤ l₁ * x₁)
    (H₂ : h₂ ^ 2 ≤ l₂ * x₂) : (h₁ + h₂) ^ 2 ≤ (l₁ + l₂) * (x₁ + x₂) := by
  have key : 2 * (h₁ * h₂) ≤ l₁ * x₂ + l₂ * x₁ := by
    by_contra hlt
    have hlt' : l₁ * x₂ + l₂ * x₁ < 2 * (h₁ * h₂) := Nat.lt_of_not_le hlt
    have h3 : (l₁ * x₂ + l₂ * x₁) ^ 2 < (2 * (h₁ * h₂)) ^ 2 :=
      Nat.pow_lt_pow_left hlt' (by norm_num)
    have h4 : h₁ ^ 2 * h₂ ^ 2 ≤ l₁ * x₁ * (l₂ * x₂) := Nat.mul_le_mul H₁ H₂
    have h5 : 4 * (l₁ * x₂ * (l₂ * x₁)) ≤ (l₁ * x₂ + l₂ * x₁) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((l₁ : ℤ) * x₂ - l₂ * x₁)]
    have h6 : (2 * (h₁ * h₂)) ^ 2 = 4 * (h₁ ^ 2 * h₂ ^ 2) := by ring
    have h7 : l₁ * x₁ * (l₂ * x₂) = l₁ * x₂ * (l₂ * x₁) := by ring
    omega
  have e1 : (h₁ + h₂) ^ 2 = h₁ ^ 2 + 2 * (h₁ * h₂) + h₂ ^ 2 := by ring
  have e2 : (l₁ + l₂) * (x₁ + x₂) = l₁ * x₁ + (l₁ * x₂ + l₂ * x₁) + l₂ * x₂ := by ring
  omega

/-- Khrapchenko's inequality. If `F` is `false` on `A` and `true` on `B`, then the number of
adjacent pairs between `A` and `B`, squared, is at most `leaves * |A| * |B|`. -/
theorem Formula.khrapchenko (F : Formula n) (A B : Finset (Pt n))
    (hA : ∀ a ∈ A, F.eval a = false) (hB : ∀ b ∈ B, F.eval b = true) :
    (edges A B).card ^ 2 ≤ F.leaves * (A.card * B.card) := by
  induction F generalizing A B with
  | const c =>
    cases c
    · have hBe : B = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
        simpa [Formula.eval] using hB b hb
      subst hBe
      simp [edges]
    · have hAe : A = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
        simpa [Formula.eval] using hA a ha
      subst hAe
      simp [edges]
  | lit i c =>
    have hA' : ∀ a ∈ A, a i ≠ c := fun a ha => by
      simpa [Formula.eval] using hA a ha
    have hB' : ∀ b ∈ B, b i = c := fun b hb => by
      simpa [Formula.eval] using hB b hb
    have h1 : (edges A B).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => (mem_edges.mp hp).1) ?_
      intro p hp q hq hpq
      obtain ⟨hpa, hpb, hpadj⟩ := mem_edges.mp hp
      obtain ⟨hqa, hqb, hqadj⟩ := mem_edges.mp hq
      have e1 : p.2 = flipAt p.1 i :=
        eq_flipAt_of_adj_of_ne hpadj (by rw [hB' _ hpb]; exact hA' _ hpa)
      have e2 : q.2 = flipAt q.1 i :=
        eq_flipAt_of_adj_of_ne hqadj (by rw [hB' _ hqb]; exact hA' _ hqa)
      exact Prod.ext hpq (by rw [e1, e2, hpq])
    have h2 : (edges A B).card ≤ B.card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => (mem_edges.mp hp).2.1) ?_
      intro p hp q hq hpq
      obtain ⟨hpa, hpb, hpadj⟩ := mem_edges.mp hp
      obtain ⟨hqa, hqb, hqadj⟩ := mem_edges.mp hq
      have e1 : p.1 = flipAt p.2 i :=
        eq_flipAt_of_adj_of_ne (adj_symm hpadj)
          (by rw [hB' _ hpb]; exact (hA' _ hpa).symm)
      have e2 : q.1 = flipAt q.2 i :=
        eq_flipAt_of_adj_of_ne (adj_symm hqadj)
          (by rw [hB' _ hqb]; exact (hA' _ hqa).symm)
      exact Prod.ext (by rw [e1, e2, hpq]) hpq
    calc (edges A B).card ^ 2 = (edges A B).card * (edges A B).card := sq _
      _ ≤ A.card * B.card := Nat.mul_le_mul h1 h2
      _ = (Formula.lit i c).leaves * (A.card * B.card) := by simp [Formula.leaves]
  | and F G ihF ihG =>
    -- Split `A` by which conjunct is false.
    have h1 := ihF (A.filter fun a => F.eval a = false) B
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun b hb => by
        have := hB b hb
        simp only [Formula.eval, Bool.and_eq_true] at this
        exact this.1)
    have h2 := ihG (A.filter fun a => ¬ F.eval a = false) B
      (fun a ha => by
        obtain ⟨haA, hF⟩ := Finset.mem_filter.mp ha
        have := hA a haA
        simp only [Formula.eval, Bool.and_eq_false_iff] at this
        exact this.resolve_left hF)
      (fun b hb => by
        have := hB b hb
        simp only [Formula.eval, Bool.and_eq_true] at this
        exact this.2)
    have hE : (edges (A.filter fun a => F.eval a = false) B).card +
        (edges (A.filter fun a => ¬ F.eval a = false) B).card = (edges A B).card := by
      have e1 : edges (A.filter fun a => F.eval a = false) B =
          (edges A B).filter fun p => F.eval p.1 = false := by
        ext p
        simp only [mem_edges, Finset.mem_filter]
        tauto
      have e2 : edges (A.filter fun a => ¬ F.eval a = false) B =
          (edges A B).filter fun p => ¬ F.eval p.1 = false := by
        ext p
        simp only [mem_edges, Finset.mem_filter]
        tauto
      rw [e1, e2]
      exact Finset.card_filter_add_card_filter_not _
    have hAc : (A.filter fun a => F.eval a = false).card +
        (A.filter fun a => ¬ F.eval a = false).card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have := sq_add_le_of_sq_le _ _ _ _ _ _ h1 h2
    rw [hE, ← Nat.add_mul, hAc] at this
    exact this
  | or F G ihF ihG =>
    -- Split `B` by which disjunct is true.
    have h1 := ihF A (B.filter fun b => F.eval b = true)
      (fun a ha => by
        have := hA a ha
        simp only [Formula.eval, Bool.or_eq_false_iff] at this
        exact this.1)
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have h2 := ihG A (B.filter fun b => ¬ F.eval b = true)
      (fun a ha => by
        have := hA a ha
        simp only [Formula.eval, Bool.or_eq_false_iff] at this
        exact this.2)
      (fun b hb => by
        obtain ⟨hbB, hF⟩ := Finset.mem_filter.mp hb
        have := hB b hbB
        simp only [Formula.eval, Bool.or_eq_true] at this
        exact this.resolve_left hF)
    have hE : (edges A (B.filter fun b => F.eval b = true)).card +
        (edges A (B.filter fun b => ¬ F.eval b = true)).card = (edges A B).card := by
      have e1 : edges A (B.filter fun b => F.eval b = true) =
          (edges A B).filter fun p => F.eval p.2 = true := by
        ext p
        simp only [mem_edges, Finset.mem_filter]
        tauto
      have e2 : edges A (B.filter fun b => ¬ F.eval b = true) =
          (edges A B).filter fun p => ¬ F.eval p.2 = true := by
        ext p
        simp only [mem_edges, Finset.mem_filter]
        tauto
      rw [e1, e2]
      exact Finset.card_filter_add_card_filter_not _
    have hBc : (B.filter fun b => F.eval b = true).card +
        (B.filter fun b => ¬ F.eval b = true).card = B.card :=
      Finset.card_filter_add_card_filter_not _
    have := sq_add_le_of_sq_le _ _ _ _ _ _ h1 h2
    rw [hE, ← Nat.mul_add, hBc] at this
    exact this

/-! ## The limit of the method -/

theorem edges_card_le_left (A B : Finset (Pt n)) : (edges A B).card ≤ n * A.card := by
  have hsub : edges A B ⊆
      (A ×ˢ (Finset.univ : Finset (Fin n))).image fun p => (p.1, flipAt p.1 p.2) := by
    intro p hp
    obtain ⟨ha, -, hadj⟩ := mem_edges.mp hp
    obtain ⟨i, hi⟩ := exists_flipAt_of_adj hadj
    exact Finset.mem_image.mpr ⟨(p.1, i), by simp [ha], Prod.ext rfl hi.symm⟩
  calc (edges A B).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (A ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
    _ = n * A.card := by simp [Finset.card_product, mul_comm]

theorem edges_card_le_right (A B : Finset (Pt n)) : (edges A B).card ≤ n * B.card := by
  have hsub : edges A B ⊆
      (B ×ˢ (Finset.univ : Finset (Fin n))).image fun p => (flipAt p.1 p.2, p.1) := by
    intro p hp
    obtain ⟨-, hb, hadj⟩ := mem_edges.mp hp
    obtain ⟨i, hi⟩ := exists_flipAt_of_adj (adj_symm hadj)
    exact Finset.mem_image.mpr ⟨(p.2, i), by simp [hb], Prod.ext hi.symm rfl⟩
  calc (edges A B).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (B ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
    _ = n * B.card := by simp [Finset.card_product, mul_comm]

/-- Whatever sets `A` and `B` are chosen, Khrapchenko's measure is at most `n ^ 2`. So this
method cannot prove a formula lower bound above `n ^ 2` for any function. -/
theorem edges_sq_le (A B : Finset (Pt n)) :
    (edges A B).card ^ 2 ≤ n ^ 2 * (A.card * B.card) := by
  calc (edges A B).card ^ 2 = (edges A B).card * (edges A B).card := sq _
    _ ≤ n * A.card * (n * B.card) :=
        Nat.mul_le_mul (edges_card_le_left A B) (edges_card_le_right A B)
    _ = n ^ 2 * (A.card * B.card) := by ring

/-! ## Parity -/

/-- The parity of the number of `true` bits. -/
def parity (x : Pt n) : Bool := decide (Odd (∑ i, (x i).toNat))

theorem parity_flipAt (x : Pt n) (i : Fin n) : parity (flipAt x i) = !parity x := by
  unfold parity
  have h1 := Finset.add_sum_erase Finset.univ (fun j => (flipAt x i j).toNat)
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => (x j).toNat) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (flipAt x i j).toNat =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat :=
    Finset.sum_congr rfl fun j hj => by rw [flipAt_of_ne x (Finset.ne_of_mem_erase hj)]
  rw [← h1, ← h2, h3, flipAt_same]
  have key : Odd ((!x i).toNat + ∑ j ∈ Finset.univ.erase i, (x j).toNat) ↔
      ¬ Odd ((x i).toNat + ∑ j ∈ Finset.univ.erase i, (x j).toNat) := by
    cases x i <;> simp [Nat.odd_iff] <;> omega
  by_cases h : Odd ((x i).toNat + ∑ j ∈ Finset.univ.erase i, (x j).toNat) <;> simp [key, h]

/-- Every De Morgan formula computing parity on `n` bits has at least `n ^ 2` leaves. -/
theorem parity_formula_lower_bound (F : Formula n) (hF : ∀ x, F.eval x = parity x) :
    n ^ 2 ≤ F.leaves := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hK := F.khrapchenko (Finset.univ.filter fun x : Pt n => parity x = false)
    (Finset.univ.filter fun x : Pt n => parity x = true)
    (fun a ha => by rw [hF]; exact (Finset.mem_filter.mp ha).2)
    (fun b hb => by rw [hF]; exact (Finset.mem_filter.mp hb).2)
  set A := Finset.univ.filter fun x : Pt n => parity x = false with hAdef
  set B := Finset.univ.filter fun x : Pt n => parity x = true with hBdef
  have hEA : n * A.card ≤ (edges A B).card := by
    have h := Finset.card_le_card_of_injOn
      (s := A ×ˢ (Finset.univ : Finset (Fin n))) (t := edges A B)
      (fun p => (p.1, flipAt p.1 p.2))
      (fun p hp => by
        have ha : p.1 ∈ A := (Finset.mem_product.mp hp).1
        have hpar : parity p.1 = false := (Finset.mem_filter.mp ha).2
        exact mem_edges.mpr ⟨ha, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [parity_flipAt, hpar]; rfl⟩, adj_flipAt _ _⟩)
      (fun p _ q _ hpq => by
        have hpq' : (p.1, flipAt p.1 p.2) = (q.1, flipAt q.1 q.2) := hpq
        obtain ⟨e1, e2⟩ := Prod.mk.inj hpq'
        rw [← e1] at e2
        exact Prod.ext e1 (flipAt_injective p.1 e2))
    simpa [Finset.card_product, mul_comm] using h
  have hEB : n * B.card ≤ (edges A B).card := by
    have h := Finset.card_le_card_of_injOn
      (s := B ×ˢ (Finset.univ : Finset (Fin n))) (t := edges A B)
      (fun p => (flipAt p.1 p.2, p.1))
      (fun p hp => by
        have hb : p.1 ∈ B := (Finset.mem_product.mp hp).1
        have hpar : parity p.1 = true := (Finset.mem_filter.mp hb).2
        exact mem_edges.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [parity_flipAt, hpar]; rfl⟩, hb,
          adj_symm (adj_flipAt _ _)⟩)
      (fun p _ q _ hpq => by
        have hpq' : (flipAt p.1 p.2, p.1) = (flipAt q.1 q.2, q.1) := hpq
        obtain ⟨e2, e1⟩ := Prod.mk.inj hpq'
        rw [← e1] at e2
        exact Prod.ext e1 (flipAt_injective p.1 e2))
    simpa [Finset.card_product, mul_comm] using h
  have hA0 : (fun _ => false : Pt n) ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [parity]⟩
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨_, hA0⟩
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨flipAt (fun _ => false) ⟨0, hn⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [parity_flipAt, (Finset.mem_filter.mp hA0).2]; rfl⟩⟩
  have h1 : n * A.card * (n * B.card) ≤ (edges A B).card ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hEA hEB
  have h2 : n ^ 2 * (A.card * B.card) ≤ F.leaves * (A.card * B.card) := by
    calc n ^ 2 * (A.card * B.card) = n * A.card * (n * B.card) := by ring
      _ ≤ (edges A B).card ^ 2 := h1
      _ ≤ F.leaves * (A.card * B.card) := hK
  exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hApos hBpos)

end PvsNP
