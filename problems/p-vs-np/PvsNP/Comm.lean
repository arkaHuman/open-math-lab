import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Nondeterminism versus determinism in communication complexity

Alice holds `x`, Bob holds `y`, and they want `f x y` while exchanging as few bits as
possible. This is a third model (after decision trees and finite automata) in which the
analogue of "P ≠ NP" is a theorem.

* `fooling_le_leaves`: the fooling set method. If `S` is a set of inputs on which `f` takes
  the value `b`, and no two of them can be "crossed" keeping the value `b`, then every
  protocol for `f` has at least `|S|` leaves, so it exchanges at least `log₂ |S|` bits.
* `neq_cost`: deciding whether two `n`-bit strings differ needs `n` bits.
* `neq_cover`: yet the pairs of different strings are covered by `2 n` rectangles, so a
  prover can convince Alice and Bob that `x ≠ y` with about `log₂ (2 n)` bits (the name of a
  rectangle: a position and the bit `x` has there).
-/

namespace PvsNP.Comm

variable {X Y Z : Type}

/-- A deterministic protocol with answers in `Z`: at each node Alice or Bob sends one bit
computed from their own input. -/
inductive Prot (X Y Z : Type)
  /-- stop with an answer -/
  | leaf : Z → Prot X Y Z
  /-- Alice sends a bit -/
  | alice : (X → Bool) → Prot X Y Z → Prot X Y Z → Prot X Y Z
  /-- Bob sends a bit -/
  | bob : (Y → Bool) → Prot X Y Z → Prot X Y Z → Prot X Y Z

namespace Prot

/-- The answer of the protocol. -/
def eval : Prot X Y Z → X → Y → Z
  | leaf b, _, _ => b
  | alice f l r, x, y => if f x then r.eval x y else l.eval x y
  | bob g l r, x, y => if g y then r.eval x y else l.eval x y

/-- The number of bits exchanged in the worst case. -/
def cost : Prot X Y Z → ℕ
  | leaf _ => 0
  | alice _ l r => max l.cost r.cost + 1
  | bob _ l r => max l.cost r.cost + 1

/-- The number of leaves. -/
def leaves : Prot X Y Z → ℕ
  | leaf _ => 1
  | alice _ l r => l.leaves + r.leaves
  | bob _ l r => l.leaves + r.leaves

theorem leaves_pos (p : Prot X Y Z) : 0 < p.leaves := by
  induction p with
  | leaf b => exact Nat.one_pos
  | alice f l r ihl _ => exact Nat.add_pos_left ihl _
  | bob g l r ihl _ => exact Nat.add_pos_left ihl _

theorem leaves_le_two_pow_cost (p : Prot X Y Z) : p.leaves ≤ 2 ^ p.cost := by
  induction p with
  | leaf b => simp [leaves, cost]
  | alice f l r ihl ihr =>
    have hl : 2 ^ l.cost ≤ 2 ^ max l.cost r.cost :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.cost ≤ 2 ^ max l.cost r.cost :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, cost, pow_succ]
    omega
  | bob g l r ihl ihr =>
    have hl : 2 ^ l.cost ≤ 2 ^ max l.cost r.cost :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.cost ≤ 2 ^ max l.cost r.cost :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, cost, pow_succ]
    omega

end Prot

/-- `S` is a fooling set for `f` with value `b`: `f` is `b` on `S`, and for two different
members of `S` at least one of the two crossed pairs has a different value. -/
def Fooling (f : X → Y → Z) (b : Z) (S : Finset (X × Y)) : Prop :=
  (∀ s ∈ S, f s.1 s.2 = b) ∧
    ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ (f s.1 t.2 = b ∧ f t.1 s.2 = b)

/-- **The fooling set bound.** Two members of a fooling set cannot reach the same leaf: the
inputs reaching a leaf form a rectangle, which would contain both crossed pairs. -/
theorem fooling_le_leaves [DecidableEq X] [DecidableEq Y] (p : Prot X Y Z) (b : Z) :
    ∀ S : Finset (X × Y), Fooling p.eval b S → S.card ≤ p.leaves := by
  induction p with
  | leaf c =>
    intro S hS
    refine Finset.card_le_one.mpr fun s hs t ht => ?_
    by_contra hne
    have hb : c = b := hS.1 s hs
    exact hS.2 s hs t ht hne ⟨hb, hb⟩
  | alice f l r ihl ihr =>
    intro S hS
    have hsplit : (S.filter fun s => f s.1 = true).card +
        (S.filter fun s => ¬ f s.1 = true).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have h₁ : (S.filter fun s => f s.1 = true).card ≤ r.leaves := by
      refine ihr _ ⟨fun s hs => ?_, fun s hs t ht hne hcross => ?_⟩
      · obtain ⟨hsS, hfs⟩ := Finset.mem_filter.mp hs
        have := hS.1 s hsS
        simpa [Prot.eval, hfs] using this
      · obtain ⟨hsS, hfs⟩ := Finset.mem_filter.mp hs
        obtain ⟨htS, hft⟩ := Finset.mem_filter.mp ht
        refine hS.2 s hsS t htS hne ?_
        simpa [Prot.eval, hfs, hft] using hcross
    have h₀ : (S.filter fun s => ¬ f s.1 = true).card ≤ l.leaves := by
      refine ihl _ ⟨fun s hs => ?_, fun s hs t ht hne hcross => ?_⟩
      · obtain ⟨hsS, hfs⟩ := Finset.mem_filter.mp hs
        have := hS.1 s hsS
        simpa [Prot.eval, hfs] using this
      · obtain ⟨hsS, hfs⟩ := Finset.mem_filter.mp hs
        obtain ⟨htS, hft⟩ := Finset.mem_filter.mp ht
        refine hS.2 s hsS t htS hne ?_
        simpa [Prot.eval, hfs, hft] using hcross
    simp only [Prot.leaves]
    omega
  | bob g l r ihl ihr =>
    intro S hS
    have hsplit : (S.filter fun s => g s.2 = true).card +
        (S.filter fun s => ¬ g s.2 = true).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have h₁ : (S.filter fun s => g s.2 = true).card ≤ r.leaves := by
      refine ihr _ ⟨fun s hs => ?_, fun s hs t ht hne hcross => ?_⟩
      · obtain ⟨hsS, hgs⟩ := Finset.mem_filter.mp hs
        have := hS.1 s hsS
        simpa [Prot.eval, hgs] using this
      · obtain ⟨hsS, hgs⟩ := Finset.mem_filter.mp hs
        obtain ⟨htS, hgt⟩ := Finset.mem_filter.mp ht
        refine hS.2 s hsS t htS hne ?_
        simpa [Prot.eval, hgs, hgt] using hcross
    have h₀ : (S.filter fun s => ¬ g s.2 = true).card ≤ l.leaves := by
      refine ihl _ ⟨fun s hs => ?_, fun s hs t ht hne hcross => ?_⟩
      · obtain ⟨hsS, hgs⟩ := Finset.mem_filter.mp hs
        have := hS.1 s hsS
        simpa [Prot.eval, hgs] using this
      · obtain ⟨hsS, hgs⟩ := Finset.mem_filter.mp hs
        obtain ⟨htS, hgt⟩ := Finset.mem_filter.mp ht
        refine hS.2 s hsS t htS hne ?_
        simpa [Prot.eval, hgs, hgt] using hcross
    simp only [Prot.leaves]
    omega

/-- A protocol computing `f` exchanges at least `log₂ |S|` bits, for any fooling set `S`. -/
theorem fooling_le_two_pow_cost [DecidableEq X] [DecidableEq Y] (f : X → Y → Z) (b : Z)
    (S : Finset (X × Y)) (hS : Fooling f b S) (p : Prot X Y Z) (hp : p.eval = f) :
    S.card ≤ 2 ^ p.cost :=
  (fooling_le_leaves p b S (hp ▸ hS)).trans p.leaves_le_two_pow_cost

/-! ## Inequality of `n`-bit strings -/

/-- `neq n x y` is `true` iff the two strings differ. -/
def neq (n : ℕ) (x y : Fin n → Bool) : Bool := decide (x ≠ y)

/-- The diagonal: all pairs `(x, x)`. -/
def diag (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.image fun x => (x, x)

theorem card_diag (n : ℕ) : (diag n).card = 2 ^ n := by
  rw [diag, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
  simp

/-- The diagonal is a fooling set for inequality: crossing two different diagonal pairs gives
two different strings. -/
theorem diag_fooling (n : ℕ) : Fooling (neq n) false (diag n) := by
  refine ⟨fun s hs => ?_, fun s hs t ht hne hcross => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
    simp [neq]
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
    have hxy : x ≠ y := fun e => hne (by rw [e])
    simp [neq, hxy] at hcross

/-- **Deterministic lower bound.** Every protocol deciding whether two `n`-bit strings differ
has at least `2 ^ n` leaves, and so exchanges at least `n` bits. -/
theorem neq_cost (n : ℕ) (p : Prot (Fin n → Bool) (Fin n → Bool) Bool) (hp : p.eval = neq n) :
    2 ^ n ≤ p.leaves ∧ n ≤ p.cost := by
  have h := fooling_le_leaves p false (diag n) (hp ▸ diag_fooling n)
  rw [card_diag] at h
  refine ⟨h, ?_⟩
  have h2 := h.trans p.leaves_le_two_pow_cost
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- A family of rectangles `A j × B j` covers the `true` inputs of `f`: each rectangle lies
inside them and together they contain all of them. -/
def Cover (f : X → Y → Bool) {ι : Type} (A : ι → X → Prop) (B : ι → Y → Prop) : Prop :=
  (∀ j x y, A j x → B j y → f x y = true) ∧ ∀ x y, f x y = true → ∃ j, A j x ∧ B j y

/-- **Nondeterministic upper bound.** The pairs of different strings are covered by the `2 n`
rectangles "`x` has bit `c` at position `i`, and `y` has the other bit there". -/
theorem neq_cover (n : ℕ) :
    Cover (neq n) (ι := Fin n × Bool) (fun j x => x j.1 = j.2) (fun j y => y j.1 = !j.2) := by
  refine ⟨fun j x y hx hy => ?_, fun x y hxy => ?_⟩
  · have hne : x ≠ y := by
      intro e
      rw [e, hy] at hx
      cases hj : j.2 <;> simp [hj] at hx
    simp [neq, hne]
  · have hne : x ≠ y := by simpa [neq] using hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨(i, x i), rfl, ?_⟩
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- The number of rectangles in that cover. -/
theorem card_neq_cover (n : ℕ) : Fintype.card (Fin n × Bool) = 2 * n := by
  simp [mul_comm]

/-- **The gap.** Inequality of `n`-bit strings has a cover by `2 n` rectangles, while every
deterministic protocol for it has at least `2 ^ n` leaves. -/
theorem neq_gap (n : ℕ) :
    (∃ (A : Fin n × Bool → (Fin n → Bool) → Prop) (B : Fin n × Bool → (Fin n → Bool) → Prop),
        Cover (neq n) A B) ∧
      ∀ p : Prot (Fin n → Bool) (Fin n → Bool) Bool, p.eval = neq n → 2 ^ n ≤ p.leaves :=
  ⟨⟨_, _, neq_cover n⟩, fun p hp => (neq_cost n p hp).1⟩

end PvsNP.Comm
