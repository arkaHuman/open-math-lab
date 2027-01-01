import Mathlib
import PvsNP.Comm

/-!
# The discrepancy method: inner product needs linear communication

Alice holds `x`, Bob holds `y`, both vectors of `n` bits, and they want the inner product
`ip x y = ∑ i, x i * y i` modulo 2. This file proves, with the protocols of `PvsNP.Comm`, that
about `n` bits of communication are necessary, for deterministic protocols and also for
protocols that are allowed to err: on a quarter of the inputs, or with probability `1/4` over
shared random bits.

This is the *discrepancy method*, carried out for one function in the two-party model. The
method itself is stated for any function (`discrepancy_bound`); the only function it is applied
to here is inner product.

## Main results

* `lindsey` (Lindsey's lemma): with `H x y = (-1) ^ ip x y`, every rectangle `A × B` satisfies
  `(∑ x ∈ A, ∑ y ∈ B, H x y) ^ 2 ≤ |A| * |B| * 2 ^ n`. It is a special case of
  `lindsey_of_orthogonal`, the same bound for any integer matrix with orthogonal columns.
* `card_mul_card_le_of_ip_const`: a rectangle on which `ip` is constant has at most `2 ^ n`
  points (and `card_mul_card_le_of_ip_const_tight`: this is attained).
* `ip_cost`: every protocol computing `ip` has at least `2 ^ n` leaves and cost at least `n`.
  `ip_cost_tight` adds the obvious protocol of cost `n + 1`.
* `agree_bound`: for *any* protocol `p`, correct or not, the number `agree ip p` of inputs on
  which it answers `ip` satisfies `(2 * agree ip p - 4 ^ n) ^ 2 ≤ p.leaves * 8 ^ n`.
* `leaves_ge_of_advantage`, `cost_of_three_quarters`: a protocol that is right on a
  `1/2 + c/(2d)` fraction of the inputs has at least `(c/d)² 2 ^ n` leaves; if it is right on
  three quarters of the inputs its cost is at least `n - 2`.
* `randomized_ip_cost`: a protocol with shared random bits (a finite family of deterministic
  protocols, one of which is drawn uniformly) that answers `ip` with probability at least `3/4`
  on every input contains a protocol of cost at least `n - 2`.
  `randomized_leaves_ge_of_advantage` is the same for any success probability `1/2 + c/(2d)`.
* `ip_cover_card`, `ip_cover_card_zero`: a prover does not help either. Any cover (as in
  `Comm.Cover`) of the inputs with inner product `1` by rectangles has at least
  `(2 ^ n - 1) / 2` rectangles, and for inner product `0` at least `(2 ^ n + 1) / 2`.
  `ip_cover` is a cover of the first kind with `2 ^ n - 1` rectangles.

## Idea of the proofs

The columns of `H` are orthogonal (`sum_H_mul_H`): for `y ≠ y'`, adding a unit vector `e_j`
with `y j ≠ y' j` to `x` flips the sign of `H x y * H x y'`. Lindsey's lemma is then
Cauchy–Schwarz over the rows in `A`, followed by extending the sum to all rows and expanding
the square. A rectangle on which `ip` is constant has `|∑ H| = |A| |B|`, hence at most `2 ^ n`
points; the leaves of a correct protocol cut the `4 ^ n` inputs into such rectangles
(`card_mul_card_le_leaves_of_mono`, by induction on the protocol, restricting the current
rectangle at each node), which gives `ip_cost`.

For a protocol that may err, write `2 * agree - 4 ^ n` as the sum over all inputs of `±1`. By
induction on the protocol, generalized to the rectangle reached so far (`corr_sq_le_of_rect`),
its square is at most `leaves * |A| * |B| * 2 ^ n`: a leaf is Lindsey's lemma, and an inner node
is the weighted Cauchy–Schwarz inequality `add_sq_le_add_mul_add`. The randomized bound follows
by averaging over the random string (`exists_agree_of_randomized`). The bounds on covers count
the inputs with each value (`card_ip_eq_one`, `card_ip_eq_zero`) and divide by the largest size
`2 ^ n` of a rectangle on which `ip` is constant.

## What is not proved

This says nothing about P versus NP. It is a lower bound for one explicit function in the
two-party communication model, where both players have unlimited computing power and only the
exchanged bits are counted. Nothing is proved here about Turing machines or circuits, about
more than two players (in particular not the number-on-forehead model), about distributions
other than the uniform one, or about random strings that are not drawn uniformly from a finite
set.
-/

namespace PvsNP.Discrepancy

open PvsNP.Comm

/-! ## Signs -/

/-- The sign of a bit: `0 ↦ 1` and `1 ↦ -1`. -/
def sgn (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b
  decide

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  revert a
  decide

theorem sgn_sq (a : ZMod 2) : sgn a ^ 2 = 1 := by
  rw [sq, sgn_mul_self]

theorem sgn_mul_sgn_of_ne {a b : ZMod 2} (h : a ≠ b) : sgn a * sgn b = -1 := by
  revert a b
  decide

theorem sgn_mul_sgn (a b : ZMod 2) : sgn a * sgn b = if a = b then 1 else -1 := by
  revert a b
  decide

/-! ## Lindsey's lemma for a matrix with orthogonal columns -/

section Orthogonal

variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- If the columns of `M` are orthogonal with squared norm `N`, then the sum over all rows of
the squared sum of the entries in the columns `B` is `|B| * N`. -/
theorem sum_sq_sum_of_orthogonal (M : X → Y → ℤ) (N : ℤ)
    (hM : ∀ y y', ∑ x, M x y * M x y' = if y = y' then N else 0) (B : Finset Y) :
    ∑ x, (∑ y ∈ B, M x y) ^ 2 = (B.card : ℤ) * N := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := B), hM]
  simp

/-- **Lindsey's lemma, general form.** If the columns of the integer matrix `M` are pairwise
orthogonal and all have squared norm `N`, then the entries of `M` in any rectangle `A × B` sum
to at most `√(|A| |B| N)` in absolute value. -/
theorem lindsey_of_orthogonal (M : X → Y → ℤ) (N : ℤ)
    (hM : ∀ y y', ∑ x, M x y * M x y' = if y = y' then N else 0)
    (A : Finset X) (B : Finset Y) :
    (∑ x ∈ A, ∑ y ∈ B, M x y) ^ 2 ≤ (A.card : ℤ) * B.card * N := by
  have h1 : (∑ x ∈ A, ∑ y ∈ B, M x y) ^ 2 ≤ (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, M x y) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ A, (∑ y ∈ B, M x y) ^ 2 ≤ ∑ x, (∑ y ∈ B, M x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_sq_sum_of_orthogonal M N hM] at h2
  calc (∑ x ∈ A, ∑ y ∈ B, M x y) ^ 2
      ≤ (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, M x y) ^ 2 := h1
    _ ≤ (A.card : ℤ) * ((B.card : ℤ) * N) :=
        mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg _)
    _ = (A.card : ℤ) * B.card * N := by ring

end Orthogonal

/-! ## Protocols cut the inputs into rectangles -/

/-- **The rectangle size bound.** Suppose every rectangle on which `f` is constant has at most
`K` points. If a protocol computes `f` on the rectangle `A × B`, its leaves split `A × B` into
rectangles on which `f` is constant, so `|A| |B| ≤ leaves * K`. -/
theorem card_mul_card_le_leaves_of_mono {X Y Z : Type} (f : X → Y → Z) (K : ℕ)
    (hmono : ∀ (A : Finset X) (B : Finset Y) (c : Z),
      (∀ x ∈ A, ∀ y ∈ B, f x y = c) → A.card * B.card ≤ K)
    (p : Prot X Y Z) :
    ∀ (A : Finset X) (B : Finset Y), (∀ x ∈ A, ∀ y ∈ B, p.eval x y = f x y) →
      A.card * B.card ≤ p.leaves * K := by
  induction p with
  | leaf c =>
    intro A B h
    simpa [Prot.leaves] using hmono A B c fun x hx y hy => (h x hx y hy).symm
  | alice a l r ihl ihr =>
    intro A B h
    have hsplit : (A.filter fun x => a x = true).card +
        (A.filter fun x => ¬ a x = true).card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have h₁ := ihr (A.filter fun x => a x = true) B fun x hx y hy => by
      obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
      have := h x hxA y hy
      simpa [Prot.eval, hax] using this
    have h₀ := ihl (A.filter fun x => ¬ a x = true) B fun x hx y hy => by
      obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
      have := h x hxA y hy
      simpa [Prot.eval, hax] using this
    simp only [Prot.leaves]
    rw [← hsplit, add_mul, add_mul]
    linarith
  | bob b l r ihl ihr =>
    intro A B h
    have hsplit : (B.filter fun y => b y = true).card +
        (B.filter fun y => ¬ b y = true).card = B.card :=
      Finset.card_filter_add_card_filter_not _
    have h₁ := ihr A (B.filter fun y => b y = true) fun x hx y hy => by
      obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
      have := h x hx y hyB
      simpa [Prot.eval, hby] using this
    have h₀ := ihl A (B.filter fun y => ¬ b y = true) fun x hx y hy => by
      obtain ⟨hyB, hby⟩ := Finset.mem_filter.mp hy
      have := h x hx y hyB
      simpa [Prot.eval, hby] using this
    simp only [Prot.leaves]
    rw [← hsplit, mul_add, add_mul]
    linarith

/-! ## The discrepancy method -/

/-- Cauchy–Schwarz with weights, for two terms and without division: if `a² ≤ l₁ m₁` and
`b² ≤ l₂ m₂` then `(a + b)² ≤ (l₁ + l₂) (m₁ + m₂)`. -/
theorem add_sq_le_add_mul_add {a b l₁ m₁ l₂ m₂ : ℤ} (hl₁ : 0 ≤ l₁) (hm₁ : 0 ≤ m₁)
    (hl₂ : 0 ≤ l₂) (hm₂ : 0 ≤ m₂) (ha : a ^ 2 ≤ l₁ * m₁) (hb : b ^ 2 ≤ l₂ * m₂) :
    (a + b) ^ 2 ≤ (l₁ + l₂) * (m₁ + m₂) := by
  have h1 : a ^ 2 * b ^ 2 ≤ (l₁ * m₁) * (l₂ * m₂) :=
    mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hl₁ hm₁)
  have h2 : (2 * a * b) ^ 2 ≤ (l₁ * m₂ + l₂ * m₁) ^ 2 := by
    nlinarith [sq_nonneg (l₁ * m₂ - l₂ * m₁), h1]
  have h3 : 2 * a * b ≤ l₁ * m₂ + l₂ * m₁ :=
    le_of_sq_le_sq h2 (add_nonneg (mul_nonneg hl₁ hm₂) (mul_nonneg hl₂ hm₁))
  nlinarith [ha, hb, h3]

/-- **Small rectangle sums give small correlation.** Let `M` be an integer matrix whose
entries in any rectangle `A × B` sum to at most `√(|A| |B| K)` in absolute value. Then for any
protocol `p` with one-bit answers and any rectangle `A × B`, the sum over the rectangle of
`± M x y`, the sign being the answer of `p`, is at most `√(leaves * |A| |B| K)`. -/
theorem corr_sq_le_of_rect {X Y : Type} (M : X → Y → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (hM : ∀ (A : Finset X) (B : Finset Y),
      (∑ x ∈ A, ∑ y ∈ B, M x y) ^ 2 ≤ (A.card : ℤ) * B.card * K)
    (p : Prot X Y (ZMod 2)) :
    ∀ (A : Finset X) (B : Finset Y),
      (∑ x ∈ A, ∑ y ∈ B, sgn (p.eval x y) * M x y) ^ 2 ≤
        (p.leaves : ℤ) * ((A.card : ℤ) * B.card * K) := by
  induction p with
  | leaf c =>
    intro A B
    have hsum : ∑ x ∈ A, ∑ y ∈ B, sgn c * M x y = sgn c * ∑ x ∈ A, ∑ y ∈ B, M x y := by
      simp_rw [Finset.mul_sum]
    simp only [Prot.eval, Prot.leaves, Nat.cast_one, one_mul]
    rw [hsum, mul_pow, sgn_sq, one_mul]
    exact hM A B
  | alice a l r ihl ihr =>
    intro A B
    have hsplit : ((A.filter fun x => a x = true).card : ℤ) +
        (A.filter fun x => ¬ a x = true).card = A.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun x => a x = true)
    have hsum : ∑ x ∈ A, ∑ y ∈ B, sgn ((Prot.alice a l r).eval x y) * M x y =
        ∑ x ∈ A.filter (fun x => a x = true), ∑ y ∈ B, sgn (r.eval x y) * M x y +
        ∑ x ∈ A.filter (fun x => ¬ a x = true), ∑ y ∈ B, sgn (l.eval x y) * M x y := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun x => a x = true)]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hax := (Finset.mem_filter.mp hx).2
        simp [Prot.eval, hax]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hax := (Finset.mem_filter.mp hx).2
        simp [Prot.eval, hax]
    rw [hsum]
    have hr := ihr (A.filter fun x => a x = true) B
    have hl := ihl (A.filter fun x => ¬ a x = true) B
    have h := add_sq_le_add_mul_add (Int.natCast_nonneg r.leaves) (by positivity)
      (Int.natCast_nonneg l.leaves) (by positivity) hr hl
    refine h.trans (le_of_eq ?_)
    simp only [Prot.leaves]
    push_cast
    rw [← hsplit]
    ring
  | bob b l r ihl ihr =>
    intro A B
    have hsplit : ((B.filter fun y => b y = true).card : ℤ) +
        (B.filter fun y => ¬ b y = true).card = B.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) (fun y => b y = true)
    have hsum : ∑ x ∈ A, ∑ y ∈ B, sgn ((Prot.bob b l r).eval x y) * M x y =
        ∑ x ∈ A, ∑ y ∈ B.filter (fun y => b y = true), sgn (r.eval x y) * M x y +
        ∑ x ∈ A, ∑ y ∈ B.filter (fun y => ¬ b y = true), sgn (l.eval x y) * M x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not B (fun y => b y = true)]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hby := (Finset.mem_filter.mp hy).2
        simp [Prot.eval, hby]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hby := (Finset.mem_filter.mp hy).2
        simp [Prot.eval, hby]
    rw [hsum]
    have hr := ihr A (B.filter fun y => b y = true)
    have hl := ihl A (B.filter fun y => ¬ b y = true)
    have h := add_sq_le_add_mul_add (Int.natCast_nonneg r.leaves) (by positivity)
      (Int.natCast_nonneg l.leaves) (by positivity) hr hl
    refine h.trans (le_of_eq ?_)
    simp only [Prot.leaves]
    push_cast
    rw [← hsplit]
    ring

section Agree

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The number of inputs `(x, y)` on which the protocol `p` answers `f x y`. -/
def agree (f : X → Y → ZMod 2) (p : Prot X Y (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun xy : X × Y => p.eval xy.1 xy.2 = f xy.1 xy.2).card

theorem agree_le (f : X → Y → ZMod 2) (p : Prot X Y (ZMod 2)) :
    agree f p ≤ Fintype.card X * Fintype.card Y := by
  rw [← Fintype.card_prod, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

theorem agree_of_eval_eq (f : X → Y → ZMod 2) (p : Prot X Y (ZMod 2)) (hp : p.eval = f) :
    agree f p = Fintype.card X * Fintype.card Y := by
  simp [agree, hp]

/-- Agreements minus disagreements, written with `agree`. -/
theorem sum_sgn_mul_sgn (f : X → Y → ZMod 2) (p : Prot X Y (ZMod 2)) :
    ∑ x, ∑ y, sgn (p.eval x y) * sgn (f x y) =
      2 * (agree f p : ℤ) - (Fintype.card X : ℤ) * Fintype.card Y := by
  have h1 : ∀ x y, sgn (p.eval x y) * sgn (f x y) =
      2 * (if p.eval x y = f x y then 1 else 0) - 1 := by
    intro x y
    rw [sgn_mul_sgn]
    split_ifs <;> norm_num
  simp_rw [h1]
  rw [← Fintype.sum_prod_type'
    (f := fun x y => 2 * (if p.eval x y = f x y then (1 : ℤ) else 0) - 1)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [agree]

/-- **The discrepancy bound.** Suppose the signs `(-1) ^ f x y` in any rectangle `A × B` sum to
at most `√(|A| |B| K)` in absolute value. Then any protocol `p`, correct or not, agrees with
`f` on `|X| |Y| / 2 ± √(leaves * |X| |Y| K) / 2` inputs. -/
theorem discrepancy_bound (f : X → Y → ZMod 2) (K : ℤ) (hK : 0 ≤ K)
    (hf : ∀ (A : Finset X) (B : Finset Y),
      (∑ x ∈ A, ∑ y ∈ B, sgn (f x y)) ^ 2 ≤ (A.card : ℤ) * B.card * K)
    (p : Prot X Y (ZMod 2)) :
    (2 * (agree f p : ℤ) - (Fintype.card X : ℤ) * Fintype.card Y) ^ 2 ≤
      (p.leaves : ℤ) * ((Fintype.card X : ℤ) * Fintype.card Y * K) := by
  have h := corr_sq_le_of_rect (fun x y => sgn (f x y)) K hK hf p Finset.univ Finset.univ
  rwa [sum_sgn_mul_sgn, Finset.card_univ, Finset.card_univ] at h

/-- **Averaging over the random string.** Let `p r` be a family of protocols indexed by a
finite nonempty set `R` of random strings. If on every input at least an `a / b` fraction of
the random strings give the answer `f x y`, then some single protocol `p r` agrees with `f` on
at least an `a / b` fraction of the inputs. -/
theorem exists_agree_of_randomized {R : Type} [Fintype R] [Nonempty R]
    (f : X → Y → ZMod 2) (p : R → Prot X Y (ZMod 2)) (a b : ℕ)
    (h : ∀ x y, a * Fintype.card R ≤
      b * (Finset.univ.filter fun r => (p r).eval x y = f x y).card) :
    ∃ r, a * (Fintype.card X * Fintype.card Y) ≤ b * agree f (p r) := by
  by_contra hcon
  have hcon' : ∀ r, b * agree f (p r) < a * (Fintype.card X * Fintype.card Y) := fun r =>
    not_le.mp fun hr => hcon ⟨r, hr⟩
  have hlt : b * ∑ r : R, agree f (p r) <
      ∑ _r : R, a * (Fintype.card X * Fintype.card Y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hcon' r
  have hsw : ∑ r : R, agree f (p r) = ∑ xy : X × Y,
      (Finset.univ.filter fun r => (p r).eval xy.1 xy.2 = f xy.1 xy.2).card := by
    simp only [agree, Finset.card_filter]
    exact Finset.sum_comm
  have hge : ∑ _xy : X × Y, a * Fintype.card R ≤ b * ∑ r : R, agree f (p r) := by
    rw [hsw, Finset.mul_sum]
    exact Finset.sum_le_sum fun xy _ => h xy.1 xy.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul] at hge hlt
  have hcomm : Fintype.card X * Fintype.card Y * (a * Fintype.card R) =
      Fintype.card R * (a * (Fintype.card X * Fintype.card Y)) := by ring
  omega

end Agree

/-! ## Inner product modulo 2 -/

/-- The `n`-bit vectors, with entries in the field with two elements. -/
abbrev V (n : ℕ) : Type := Fin n → ZMod 2

variable {n : ℕ}

/-- The inner product modulo 2 of two bit vectors. -/
def ip (x y : V n) : ZMod 2 := ∑ i, x i * y i

/-- The Hadamard matrix of inner product: `1` where the inner product is `0`, else `-1`. -/
def H (x y : V n) : ℤ := if ip x y = 0 then 1 else -1

theorem H_eq_sgn (x y : V n) : H x y = sgn (ip x y) := rfl

theorem ip_add_left (x z y : V n) : ip (x + z) y = ip x y + ip z y := by
  simp [ip, add_mul, Finset.sum_add_distrib]

theorem ip_single (j : Fin n) (y : V n) : ip (Pi.single j 1) y = y j := by
  simp [ip, Pi.single_apply]

theorem card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by
  simp

/-- Two different columns of `H` are orthogonal: adding the unit vector `e_j` to `x`, where
the two columns differ at `j`, flips the sign of exactly one of the two entries. -/
theorem sum_H_mul_H_of_ne {y y' : V n} (h : y ≠ y') : ∑ x, H x y * H x y' = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have key : ∀ x : V n,
      H (x + Pi.single j 1) y * H (x + Pi.single j 1) y' = -(H x y * H x y') := by
    intro x
    simp only [H_eq_sgn, ip_add_left, ip_single, sgn_add]
    have hs : sgn (y j) * sgn (y' j) = -1 := sgn_mul_sgn_of_ne hj
    linear_combination (sgn (ip x y) * sgn (ip x y')) * hs
  have hsum : ∑ x : V n, H x y * H x y' = ∑ x : V n, -(H x y * H x y') := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single j (1 : ZMod 2)))
      fun x : V n => H x y * H x y']
    exact Finset.sum_congr rfl fun x _ => key x
  rw [Finset.sum_neg_distrib] at hsum
  linarith

theorem sum_H_mul_H_self (y : V n) : ∑ x, H x y * H x y = 2 ^ n := by
  simp [H_eq_sgn, sgn_mul_self]

/-- **Orthogonality.** The columns of `H` are pairwise orthogonal and have squared norm
`2 ^ n`. -/
theorem sum_H_mul_H (y y' : V n) : ∑ x, H x y * H x y' = if y = y' then 2 ^ n else 0 := by
  split_ifs with h
  · rw [h, sum_H_mul_H_self]
  · exact sum_H_mul_H_of_ne h

/-- **Lindsey's lemma.** The entries of the Hadamard matrix in any rectangle `A × B` sum to
at most `√(|A| |B| 2 ^ n)` in absolute value. -/
theorem lindsey (A B : Finset (V n)) :
    (∑ x ∈ A, ∑ y ∈ B, H x y) ^ 2 ≤ (A.card : ℤ) * B.card * 2 ^ n :=
  lindsey_of_orthogonal H (2 ^ n) sum_H_mul_H A B

/-! ### Monochromatic rectangles are small -/

/-- **Monochromatic rectangles are small.** If the inner product takes the single value `c`
on the rectangle `A × B`, then the rectangle has at most `2 ^ n` points. -/
theorem card_mul_card_le_of_ip_const (A B : Finset (V n)) (c : ZMod 2)
    (h : ∀ x ∈ A, ∀ y ∈ B, ip x y = c) : A.card * B.card ≤ 2 ^ n := by
  have hsum : ∑ x ∈ A, ∑ y ∈ B, H x y = sgn c * ((A.card : ℤ) * B.card) := by
    have hconst : ∀ x ∈ A, ∑ y ∈ B, H x y = (B.card : ℤ) * sgn c := by
      intro x hx
      rw [Finset.sum_congr rfl fun y hy => show H x y = sgn c by rw [H_eq_sgn, h x hx y hy]]
      simp
    rw [Finset.sum_congr rfl hconst]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hl := lindsey A B
  rw [hsum, mul_pow, sgn_sq, one_mul] at hl
  have hnat : (A.card * B.card) * (A.card * B.card) ≤ (A.card * B.card) * 2 ^ n := by
    have : (((A.card * B.card) * (A.card * B.card) : ℕ) : ℤ) ≤
        (((A.card * B.card) * 2 ^ n : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (A.card * B.card) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_left hnat hpos

/-- The bound `2 ^ n` is attained: the inner product is `0` on the rectangle `{0} × V n`. -/
theorem card_mul_card_le_of_ip_const_tight (n : ℕ) :
    ∃ A B : Finset (V n), (∀ x ∈ A, ∀ y ∈ B, ip x y = 0) ∧ A.card * B.card = 2 ^ n := by
  refine ⟨{0}, Finset.univ, fun x hx y _ => ?_, by simp⟩
  rw [Finset.mem_singleton.mp hx]
  simp [ip]

/-! ### The deterministic lower bound -/

/-- **Deterministic lower bound for inner product.** Every protocol that computes the inner
product modulo 2 of two `n`-bit vectors has at least `2 ^ n` leaves, and so exchanges at
least `n` bits. -/
theorem ip_cost (n : ℕ) (p : Prot (V n) (V n) (ZMod 2)) (hp : p.eval = ip) :
    2 ^ n ≤ p.leaves ∧ n ≤ p.cost := by
  have h := card_mul_card_le_leaves_of_mono ip (2 ^ n) card_mul_card_le_of_ip_const p
    Finset.univ Finset.univ fun x _ y _ => by rw [hp]
  rw [Finset.card_univ, card_V] at h
  have hl : 2 ^ n ≤ p.leaves := Nat.le_of_mul_le_mul_right h (by positivity)
  exact ⟨hl, (Nat.pow_le_pow_iff_right (by norm_num)).mp (hl.trans p.leaves_le_two_pow_cost)⟩

/-! ### The distributional bound -/

/-- **Distributional bound for inner product.** Any protocol, correct or not, agrees with the
inner product on `4 ^ n / 2 ± √(leaves * 8 ^ n) / 2` of the `4 ^ n` inputs: with few leaves it
is barely better (or worse) than a coin. -/
theorem agree_bound (p : Prot (V n) (V n) (ZMod 2)) :
    (2 * (agree ip p : ℤ) - 4 ^ n) ^ 2 ≤ (p.leaves : ℤ) * 8 ^ n := by
  have h := discrepancy_bound ip (2 ^ n) (by positivity) (fun A B => lindsey A B) p
  rw [card_V] at h
  push_cast at h
  have h4 : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have h8 : (8 : ℤ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [h4, h8]
  exact h

/-- **Advantage costs leaves.** If a protocol agrees with the inner product on at least a
`1/2 + c/(2d)` fraction of the inputs, then it has at least `(c/d)² 2 ^ n` leaves. -/
theorem leaves_ge_of_advantage (p : Prot (V n) (V n) (ZMod 2)) (c d : ℕ)
    (h : (c + d) * 4 ^ n ≤ 2 * d * agree ip p) : c ^ 2 * 2 ^ n ≤ d ^ 2 * p.leaves := by
  have hz : (c : ℤ) * 4 ^ n ≤ d * (2 * (agree ip p : ℤ) - 4 ^ n) := by
    have : (((c + d) * 4 ^ n : ℕ) : ℤ) ≤ ((2 * d * agree ip p : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hsq : ((c : ℤ) * 4 ^ n) ^ 2 ≤ (d * (2 * (agree ip p : ℤ) - 4 ^ n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hz 2
  have hb := agree_bound p
  have h16 : ((4 : ℤ) ^ n) ^ 2 = 2 ^ n * 8 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, ← mul_pow]
    norm_num
  have hmul : ((c : ℤ) ^ 2 * 2 ^ n) * 8 ^ n ≤ ((d : ℤ) ^ 2 * p.leaves) * 8 ^ n := by
    calc ((c : ℤ) ^ 2 * 2 ^ n) * 8 ^ n = ((c : ℤ) * 4 ^ n) ^ 2 := by rw [mul_pow, h16]; ring
      _ ≤ (d * (2 * (agree ip p : ℤ) - 4 ^ n)) ^ 2 := hsq
      _ = (d : ℤ) ^ 2 * (2 * (agree ip p : ℤ) - 4 ^ n) ^ 2 := by ring
      _ ≤ (d : ℤ) ^ 2 * ((p.leaves : ℤ) * 8 ^ n) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = ((d : ℤ) ^ 2 * p.leaves) * 8 ^ n := by ring
  have hz' : (c : ℤ) ^ 2 * 2 ^ n ≤ (d : ℤ) ^ 2 * p.leaves :=
    le_of_mul_le_mul_right hmul (by positivity)
  exact_mod_cast hz'

/-- **Error `1/4` on average still costs `n - 2` bits.** A protocol that agrees with the
inner product on at least three quarters of all inputs has at least `2 ^ n / 4` leaves, and so
exchanges at least `n - 2` bits. -/
theorem cost_of_three_quarters (p : Prot (V n) (V n) (ZMod 2))
    (h : 3 * 4 ^ n ≤ 4 * agree ip p) : 2 ^ n ≤ 4 * p.leaves ∧ n ≤ p.cost + 2 := by
  have hl : 2 ^ n ≤ 4 * p.leaves := by
    have := leaves_ge_of_advantage p 1 2 (by linarith)
    simpa using this
  refine ⟨hl, ?_⟩
  have h2 : 2 ^ n ≤ 2 ^ (p.cost + 2) := by
    have := p.leaves_le_two_pow_cost
    rw [pow_add]
    linarith
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-! ### Randomized protocols with shared random bits -/

/-- **Randomized protocols: advantage costs leaves.** A randomized protocol with shared random
bits is a family `p r` of deterministic protocols, one for each value `r` of the random string,
drawn uniformly from a finite set `R`. If on every input at least a `1/2 + c/(2d)` fraction of
the random strings lead to the right answer, then one of the protocols `p r` has at least
`(c/d)² 2 ^ n` leaves. -/
theorem randomized_leaves_ge_of_advantage {R : Type} [Fintype R] [Nonempty R]
    (p : R → Prot (V n) (V n) (ZMod 2)) (c d : ℕ)
    (h : ∀ x y, (c + d) * Fintype.card R ≤
      2 * d * (Finset.univ.filter fun r => (p r).eval x y = ip x y).card) :
    ∃ r, c ^ 2 * 2 ^ n ≤ d ^ 2 * (p r).leaves := by
  obtain ⟨r, hr⟩ := exists_agree_of_randomized ip p (c + d) (2 * d) h
  refine ⟨r, leaves_ge_of_advantage (p r) c d ?_⟩
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  simpa [card_V] using hr

/-- **Randomized lower bound for inner product.** If a randomized protocol with shared random
bits answers the inner product with probability at least `3/4` on every input, then one of its
deterministic protocols has at least `2 ^ n / 4` leaves and exchanges at least `n - 2` bits. -/
theorem randomized_ip_cost {R : Type} [Fintype R] [Nonempty R]
    (p : R → Prot (V n) (V n) (ZMod 2))
    (h : ∀ x y, 3 * Fintype.card R ≤
      4 * (Finset.univ.filter fun r => (p r).eval x y = ip x y).card) :
    ∃ r, 2 ^ n ≤ 4 * (p r).leaves ∧ n ≤ (p r).cost + 2 := by
  obtain ⟨r, hr⟩ := exists_agree_of_randomized ip p 3 4 h
  refine ⟨r, cost_of_three_quarters (p r) ?_⟩
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  simpa [card_V] using hr

/-! ### A prover does not help -/

/-- Column sums of `H`: the column `y = 0` is constant `1`, every other column sums to `0`. -/
theorem sum_H_left (y : V n) : ∑ x, H x y = if y = 0 then 2 ^ n else 0 := by
  have h0 : ∀ x : V n, H x 0 = 1 := fun x => by simp [H, ip]
  have h := sum_H_mul_H y 0
  simpa [h0] using h

theorem sum_sum_H (n : ℕ) : ∑ x : V n, ∑ y : V n, H x y = 2 ^ n := by
  rw [Finset.sum_comm]
  simp [sum_H_left]

/-- The inner product is `1` on exactly `(4 ^ n - 2 ^ n) / 2` inputs. -/
theorem card_ip_eq_one (n : ℕ) :
    2 * (Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = 1).card + 2 ^ n = 4 ^ n := by
  have h1 : ∀ x y : V n, H x y = 1 - 2 * (if ip x y = 1 then 1 else 0) := by
    intro x y
    rw [H_eq_sgn]
    generalize ip x y = b
    revert b
    decide
  have h := sum_sum_H n
  simp_rw [h1] at h
  rw [← Fintype.sum_prod_type'
    (f := fun x y : V n => 1 - 2 * (if ip x y = 1 then (1 : ℤ) else 0))] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_V, nsmul_eq_mul,
    mul_one] at h
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  have hz : (2 : ℤ) * ((Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = 1).card : ℤ) +
      2 ^ n = 2 ^ n * 2 ^ n := by
    push_cast at h
    linarith
  exact_mod_cast hz

/-- The inner product is `0` on exactly `(4 ^ n + 2 ^ n) / 2` inputs. -/
theorem card_ip_eq_zero (n : ℕ) :
    2 * (Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = 0).card = 4 ^ n + 2 ^ n := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (V n × V n))) (fun xy => ip xy.1 xy.2 = 0)
  have hne : (Finset.univ.filter fun xy : V n × V n => ¬ ip xy.1 xy.2 = 0) =
      Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = 1 := by
    refine Finset.filter_congr fun xy _ => ?_
    generalize ip xy.1 xy.2 = b
    revert b
    decide
  have h1 := card_ip_eq_one n
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [hne, Finset.card_univ, Fintype.card_prod, card_V, ← h4] at hsplit
  omega

/-- If rectangles on which the inner product is `c` cover all inputs with inner product `c`,
then there are at least `#{ip = c} / 2 ^ n` of them. -/
theorem card_ip_eq_le_of_cover {ι : Type} [Fintype ι] (c : ZMod 2) (A B : ι → V n → Prop)
    (hmono : ∀ j x y, A j x → B j y → ip x y = c)
    (hcov : ∀ x y, ip x y = c → ∃ j, A j x ∧ B j y) :
    (Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = c).card ≤
      Fintype.card ι * 2 ^ n := by
  classical
  have hsub : (Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = c) ⊆
      Finset.univ.biUnion fun j : ι =>
        (Finset.univ.filter (A j)) ×ˢ (Finset.univ.filter (B j)) := by
    intro xy hxy
    obtain ⟨j, hA, hB⟩ := hcov xy.1 xy.2 (Finset.mem_filter.mp hxy).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩⟩
  calc (Finset.univ.filter fun xy : V n × V n => ip xy.1 xy.2 = c).card
      ≤ (Finset.univ.biUnion fun j : ι =>
          (Finset.univ.filter (A j)) ×ˢ (Finset.univ.filter (B j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : ι, ((Finset.univ.filter (A j)) ×ˢ (Finset.univ.filter (B j))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : ι, 2 ^ n := Finset.sum_le_sum fun j _ => by
        rw [Finset.card_product]
        exact card_mul_card_le_of_ip_const _ _ c fun x hx y hy =>
          hmono j x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    _ = Fintype.card ι * 2 ^ n := by simp

/-- **A prover does not help for inner product.** Any cover (in the sense of `Comm.Cover`) of
the inputs with inner product `1` by rectangles needs at least `(2 ^ n - 1) / 2` rectangles.
Compare `Comm.neq_cover`: inequality of strings has a cover by `2 n` rectangles. -/
theorem ip_cover_card {ι : Type} [Fintype ι] (A B : ι → V n → Prop)
    (h : Cover (fun x y : V n => decide (ip x y = 1)) A B) :
    2 ^ n ≤ 2 * Fintype.card ι + 1 := by
  have hle := card_ip_eq_le_of_cover 1 A B
    (fun j x y hA hB => by simpa using h.1 j x y hA hB)
    (fun x y hxy => h.2 x y (by simpa using hxy))
  have h1 := card_ip_eq_one n
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have hmul : 2 ^ n * 2 ^ n ≤ (2 * Fintype.card ι + 1) * 2 ^ n := by
    rw [add_mul, one_mul, mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **Nor does a prover help for the complement.** Any cover of the inputs with inner product
`0` by rectangles needs at least `(2 ^ n + 1) / 2` rectangles. -/
theorem ip_cover_card_zero {ι : Type} [Fintype ι] (A B : ι → V n → Prop)
    (h : Cover (fun x y : V n => decide (ip x y = 0)) A B) :
    2 ^ n + 1 ≤ 2 * Fintype.card ι := by
  have hle := card_ip_eq_le_of_cover 0 A B
    (fun j x y hA hB => by simpa using h.1 j x y hA hB)
    (fun x y hxy => h.2 x y (by simpa using hxy))
  have h0 := card_ip_eq_zero n
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have hmul : (2 ^ n + 1) * 2 ^ n ≤ (2 * Fintype.card ι) * 2 ^ n := by
    rw [add_mul, one_mul, mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- The bound of `ip_cover_card` is right up to a factor `2`: the `2 ^ n - 1` rectangles
`{x} × {y | ip x y = 1}`, one for each `x ≠ 0`, cover the inputs with inner product `1`. -/
theorem ip_cover (n : ℕ) :
    Cover (fun x y : V n => decide (ip x y = 1)) (ι := {x : V n // x ≠ 0})
      (fun j x => x = j.1) (fun j y => ip j.1 y = 1) := by
  refine ⟨fun j x y hx hy => ?_, fun x y hxy => ?_⟩
  · rw [hx]
    simpa using hy
  · have hip : ip x y = 1 := by simpa using hxy
    have hx : x ≠ 0 := by
      intro h0
      rw [h0] at hip
      simp [ip] at hip
    exact ⟨⟨x, hx⟩, rfl, hip⟩

/-- The number of rectangles in the cover `ip_cover`. -/
theorem card_ip_cover (n : ℕ) : Fintype.card {x : V n // x ≠ 0} = 2 ^ n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_V]

/-! ### A matching upper bound -/

/-- Alice announces the `k` bits `σ x`, then the players run the protocol `cont (σ x)`. -/
def tell {X Y Z : Type} :
    (k : ℕ) → (X → Fin k → Bool) → ((Fin k → Bool) → Prot X Y Z) → Prot X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, σ, cont =>
    Prot.alice (fun x => σ x 0)
      (tell k (fun x => Fin.tail (σ x)) fun t => cont (Fin.cons false t))
      (tell k (fun x => Fin.tail (σ x)) fun t => cont (Fin.cons true t))

theorem tell_eval {X Y Z : Type} : ∀ (k : ℕ) (σ : X → Fin k → Bool)
    (cont : (Fin k → Bool) → Prot X Y Z) (x : X) (y : Y),
    (tell k σ cont).eval x y = (cont (σ x)).eval x y
  | 0, σ, cont, x, y => by
    have h0 : σ x = Fin.elim0 := Subsingleton.elim _ _
    rw [tell, h0]
  | k + 1, σ, cont, x, y => by
    have hc : (Fin.cons (σ x 0) (Fin.tail (σ x)) : Fin (k + 1) → Bool) = σ x :=
      Fin.cons_self_tail _
    rw [tell]
    simp only [Prot.eval]
    split_ifs with h
    · rw [tell_eval k]
      conv_rhs => rw [← hc, h]
    · rw [tell_eval k]
      have h' : σ x 0 = false := by simpa using h
      conv_rhs => rw [← hc, h']

theorem tell_cost {X Y Z : Type} (c : ℕ) : ∀ (k : ℕ) (σ : X → Fin k → Bool)
    (cont : (Fin k → Bool) → Prot X Y Z),
    (∀ t, (cont t).cost ≤ c) → (tell k σ cont).cost ≤ k + c
  | 0, σ, cont, h => by simpa [tell] using h _
  | k + 1, σ, cont, h => by
    have h0 := tell_cost c k (fun x => Fin.tail (σ x)) (fun t => cont (Fin.cons false t))
      fun t => h _
    have h1 := tell_cost c k (fun x => Fin.tail (σ x)) (fun t => cont (Fin.cons true t))
      fun t => h _
    rw [tell]
    simp only [Prot.cost]
    omega

/-- The obvious protocol for inner product: Alice sends all her bits, then Bob, who now knows
both inputs, sends the answer. -/
def ipProt (n : ℕ) : Prot (V n) (V n) (ZMod 2) :=
  tell n (fun x i => decide (x i = 1)) fun t =>
    Prot.bob (fun y => decide (∑ i, (if t i = true then (1 : ZMod 2) else 0) * y i = 1))
      (Prot.leaf 0) (Prot.leaf 1)

theorem ipProt_eval (n : ℕ) : (ipProt n).eval = ip := by
  funext x y
  rw [ipProt, tell_eval]
  have hx : ∀ i, (if decide (x i = 1) = true then (1 : ZMod 2) else 0) = x i := by
    intro i
    generalize x i = b
    revert b
    decide
  simp only [Prot.eval, hx]
  show (if decide (ip x y = 1) = true then (1 : ZMod 2) else 0) = ip x y
  generalize ip x y = b
  revert b
  decide

theorem ipProt_cost (n : ℕ) : (ipProt n).cost ≤ n + 1 :=
  tell_cost 1 n _ _ fun t => by simp [Prot.cost]

/-- **The deterministic communication complexity of inner product is `n` or `n + 1`.** Some
protocol computes it with `n + 1` bits, and no protocol computes it with fewer than `n`. -/
theorem ip_cost_tight (n : ℕ) :
    (∃ p : Prot (V n) (V n) (ZMod 2), p.eval = ip ∧ p.cost ≤ n + 1) ∧
      ∀ p : Prot (V n) (V n) (ZMod 2), p.eval = ip → n ≤ p.cost :=
  ⟨⟨ipProt n, ipProt_eval n, ipProt_cost n⟩, fun p hp => (ip_cost n p hp).2⟩

/-- The hypothesis of `cost_of_three_quarters` can be met: the protocol `ipProt n` agrees with
the inner product on all `4 ^ n` inputs. -/
theorem agree_ipProt (n : ℕ) : agree ip (ipProt n) = 4 ^ n := by
  rw [agree_of_eval_eq ip (ipProt n) (ipProt_eval n), card_V, ← mul_pow]
  norm_num

/-- The hypothesis of `randomized_ip_cost` can be met: a protocol that ignores its random
string and runs `ipProt n` is right for every random string. -/
theorem randomized_ip_cost_hyp (n : ℕ) (x y : V n) :
    3 * Fintype.card Unit ≤
      4 * (Finset.univ.filter fun _r : Unit => (ipProt n).eval x y = ip x y).card := by
  simp [ipProt_eval]

end PvsNP.Discrepancy
