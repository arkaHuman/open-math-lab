import Mathlib
import PvsNP.Discrepancy

/-!
# Inner product needs exponential weight as a threshold of low-communication functions

A lower bound for depth-2 circuits with a threshold gate on top, obtained from the discrepancy
method of `PvsNP.Discrepancy` (the argument of Hajnal, Maass, Pudlák, Szegedy and Turán).
Alice holds `x`, Bob holds `y`, both vectors of `n` bits; `ip x y` is their inner product
modulo 2 and `H x y = (-1) ^ ip x y`.

Suppose a threshold gate with integer weights `w i` computes `ip` from the outputs of gates
`g i`, where each `g i` is a function of `(x, y)` computed by a two-party protocol with at most
`ℓ` leaves. Then `2 ^ n ≤ 4 * (∑ |w i|) ^ 2 * ℓ`: the total weight is at least
`2 ^ (n / 2) / (2 √ℓ)`. Gates with few leaves include ANDs of literals (3 leaves), parities
(4 leaves) and threshold gates with small weights on the bits of `x` (`4 m + 3` leaves).

## Main results

* `corr_sq_le` (Part 1): for every protocol `p`,
  `(∑ x, ∑ y, sgn (p.eval x y) * H x y) ^ 2 ≤ p.leaves * 8 ^ n`.
* `weight_lower_bound` (Part 2): if every `g i` is computed with at most `ℓ` leaves
  (`LeavesLE (g i) ℓ`) and `0 < H x y * ∑ i, w i * sgn (g i x y)` for all `x y`, then
  `2 ^ n ≤ (∑ |w i|) ^ 2 * ℓ`. `two_pow_le_mul` is the version with one leaf count per gate.
* `weight_lower_bound_threshold`: with a constant term `θ`,
  `2 ^ n ≤ (|θ| + ∑ |w i|) ^ 2 * ℓ`. `weight_lower_bound_of_pos`: for `n ≥ 1` the constant
  term can be dropped, `2 ^ n ≤ 4 * (∑ |w i|) ^ 2 * ℓ`.
* `threshold_gate_weight`: the same bound when a threshold gate fed with the bits `g i x y`
  computes `ip`, that is `ip x y = 1 ↔ θ ≤ ∑ i, w i * bit01 (g i x y)`.
* `threshold_of_ands`, `threshold_of_rects` (Part 3a): for ANDs of literals, or indicators of
  rectangles, `2 ^ n ≤ 12 * (∑ |w i|) ^ 2`. `majority_of_rects`, `majority_of_rects_card`: a
  majority (any threshold of the count) of `s` rectangles needs `2 ^ n ≤ 12 * s ^ 2`, so
  `s ≥ 2 ^ (n / 2) / 4`.
* `threshold_of_parities`, `sign_rep_of_parities` (Part 3b): for parities of input bits,
  `2 ^ n ≤ 16 * (∑ |w i|) ^ 2`.
* `threshold_of_thresholds` (Part 4): for bottom gates that are threshold gates whose weights
  on the bits of `x` sum to at most `m` in absolute value,
  `2 ^ n ≤ 4 * (∑ |w i|) ^ 2 * (4 m + 3)`.
* The hypotheses can be met (Part 3c), with exponential weight: `ip_iff_one_le_card_rects` (an
  OR of `2 ^ n` rectangles), `sign_rep_by_parities` with `sum_abs_H` (all `4 ^ n` parities with
  weights `±1`, the Fourier expansion of `H`), and `threshold_of_thresholds_attained` (the
  `4 ^ n` point indicators). These examples do not show that the lower bounds are tight.

By its definition inner product is a parity of `n` ANDs, `ip x y = ∑ i, x i * y i` in `ZMod 2`.
So for depth-2 circuits it matters which gate is on top: a parity of `n` ANDs computes `ip`,
while a threshold of ANDs or of parities needs weight at least `2 ^ (n / 2) / 4`.

## Idea of the proof

Sum the hypothesis `1 ≤ H x y * ∑ i, w i * sgn (g i x y)` over all `4 ^ n` inputs. The right
side becomes `∑ i, w i * c i`, where `c i` is the correlation of `g i` with `ip`, and
`c i ^ 2 ≤ ℓ * 8 ^ n` by Part 1. A weighted Cauchy–Schwarz inequality, used to avoid square
roots, gives `16 ^ n ≤ (∑ |w i|) ^ 2 * ℓ * 8 ^ n`. A constant term is one more gate, computed
with one leaf; for `n ≥ 1` it is at most `∑ |w i|` in absolute value because `H` takes both
signs. The `0/1` form reduces to the `±1` form by `sgn b = 1 - 2 * bit01 b`.

## What is not proved

This is a lower bound for depth-2 circuits with a threshold gate on top of gates of low
two-party communication complexity. It bounds only the total weight `∑ |w i|` of the top gate,
so it says nothing when that gate may have arbitrarily large weights, and it does not cover
bottom threshold gates with large weights on the bits of both players. Depth-3 threshold
circuits and general circuits are untouched, and nothing here says anything about P versus NP.
-/

namespace PvsNP.ThresholdIP

open PvsNP.Comm PvsNP.Discrepancy

variable {n : ℕ}

/-! ## Signs and the matrix `H` -/

theorem sgn_zero : sgn 0 = 1 := rfl

theorem sgn_one : sgn 1 = -1 := rfl

theorem abs_sgn (b : ZMod 2) : |sgn b| = 1 := by
  have h : sgn b = 1 ∨ sgn b = -1 := by
    revert b
    decide
  rcases h with h | h <;> rw [h] <;> simp

theorem H_zero_zero : H (0 : V n) 0 = 1 := by
  simp [H, ip]

theorem H_single (j : Fin n) : H (Pi.single j 1 : V n) (Pi.single j 1) = -1 := by
  rw [H_eq_sgn, ip_single, Pi.single_eq_same, sgn_one]

theorem ip_comm (x y : V n) : ip x y = ip y x := by
  simp [ip, mul_comm]

/-! ## Part 1: the correlation of a protocol with inner product -/

/-- **Correlation bound.** For any protocol `p`, the sum over all inputs of `±1` (`+1` where
`p` answers the inner product, `-1` where it does not) is at most `√(leaves * 8 ^ n)` in
absolute value. This is `Discrepancy.agree_bound` without the count `agree`. -/
theorem corr_sq_le (p : Prot (V n) (V n) (ZMod 2)) :
    (∑ x, ∑ y, sgn (p.eval x y) * H x y) ^ 2 ≤ (p.leaves : ℤ) * 8 ^ n := by
  have h := corr_sq_le_of_rect H (2 ^ n) (by positivity) (fun A B => lindsey A B) p
    Finset.univ Finset.univ
  rw [Finset.card_univ, card_V] at h
  push_cast at h
  have h8 : (8 : ℤ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [h8]
  exact h

/-! ## Part 2: sign representations by low-communication functions -/

section Core

variable {ι : Type} [Fintype ι]

/-- Summing a sign representation of `H` over all `4 ^ n` inputs: the weighted correlations of
the protocols with inner product add up to at least `4 ^ n`. -/
theorem four_pow_le_sum_corr (p : ι → Prot (V n) (V n) (ZMod 2)) (w : ι → ℤ)
    (hrep : ∀ x y, 0 < H x y * ∑ i, w i * sgn ((p i).eval x y)) :
    (4 : ℤ) ^ n ≤ ∑ i, w i * ∑ x, ∑ y, sgn ((p i).eval x y) * H x y := by
  have h1 : ∀ x y : V n, (1 : ℤ) ≤ H x y * ∑ i, w i * sgn ((p i).eval x y) := fun x y =>
    hrep x y
  have hcard : (4 : ℤ) ^ n = ∑ _x : V n, ∑ _y : V n, (1 : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, mul_one]
    push_cast
    rw [← mul_pow]
    norm_num
  have hswap : ∑ x : V n, ∑ y : V n, H x y * ∑ i, w i * sgn ((p i).eval x y) =
      ∑ i, w i * ∑ x, ∑ y, sgn ((p i).eval x y) * H x y := by
    calc ∑ x : V n, ∑ y : V n, H x y * ∑ i, w i * sgn ((p i).eval x y)
        = ∑ x : V n, ∑ y : V n, ∑ i, w i * (sgn ((p i).eval x y) * H x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ x : V n, ∑ i, ∑ y : V n, w i * (sgn ((p i).eval x y) * H x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ = ∑ i, ∑ x : V n, ∑ y : V n, w i * (sgn ((p i).eval x y) * H x y) := Finset.sum_comm
      _ = ∑ i, w i * ∑ x, ∑ y, sgn ((p i).eval x y) * H x y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.mul_sum]
  rw [hcard, ← hswap]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y

/-- **Weight against leaves, gate by gate.** If the signs of the answers of the protocols
`p i`, with integer weights `w i`, sign-represent inner product, then
`2 ^ n ≤ (∑ |w i|) * (∑ |w i| * leaves (p i))`. -/
theorem two_pow_le_mul (p : ι → Prot (V n) (V n) (ZMod 2)) (w : ι → ℤ)
    (hrep : ∀ x y, 0 < H x y * ∑ i, w i * sgn ((p i).eval x y)) :
    (2 : ℤ) ^ n ≤ (∑ i, |w i|) * ∑ i, |w i| * ((p i).leaves : ℤ) := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ℤ, c = fun i => ∑ x, ∑ y, sgn ((p i).eval x y) * H x y :=
    ⟨_, rfl⟩
  have hci : ∀ i, c i ^ 2 ≤ ((p i).leaves : ℤ) * 8 ^ n := fun i => by
    rw [hc]
    exact corr_sq_le (p i)
  have h4 : (4 : ℤ) ^ n ≤ ∑ i, w i * c i := by
    rw [hc]
    exact four_pow_le_sum_corr p w hrep
  have hle : ∑ i, w i * c i ≤ ∑ i, |w i| * |c i| :=
    Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_mul _ _).le
  have hcs : (∑ i, |w i| * |c i|) ^ 2 ≤ (∑ i, |w i|) * ∑ i, |w i| * c i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ => by
        have : (|w i| * |c i|) ^ 2 = |w i| * (|w i| * c i ^ 2) := by
          rw [mul_pow, sq_abs (c i)]
          ring
        exact this.le
  have hbound : ∑ i, |w i| * c i ^ 2 ≤ (∑ i, |w i| * ((p i).leaves : ℤ)) * 8 ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hci i) (abs_nonneg _)
  have hpos : (0 : ℤ) ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h16 : ((4 : ℤ) ^ n) ^ 2 = 2 ^ n * 8 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, ← mul_pow]
    norm_num
  have hsq : ((4 : ℤ) ^ n) ^ 2 ≤ (∑ i, |w i| * |c i|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (h4.trans hle) 2
  have hmul : (2 : ℤ) ^ n * 8 ^ n ≤
      ((∑ i, |w i|) * ∑ i, |w i| * ((p i).leaves : ℤ)) * 8 ^ n := by
    calc (2 : ℤ) ^ n * 8 ^ n = ((4 : ℤ) ^ n) ^ 2 := h16.symm
      _ ≤ (∑ i, |w i| * |c i|) ^ 2 := hsq
      _ ≤ (∑ i, |w i|) * ∑ i, |w i| * c i ^ 2 := hcs
      _ ≤ (∑ i, |w i|) * ((∑ i, |w i| * ((p i).leaves : ℤ)) * 8 ^ n) :=
          mul_le_mul_of_nonneg_left hbound hpos
      _ = ((∑ i, |w i|) * ∑ i, |w i| * ((p i).leaves : ℤ)) * 8 ^ n := by ring
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Weight against leaves.** If the signs of the answers of protocols with at most `ℓ`
leaves, with integer weights `w i`, sign-represent inner product, then
`2 ^ n ≤ (∑ |w i|) ^ 2 * ℓ`. -/
theorem weight_lower_bound_prot (p : ι → Prot (V n) (V n) (ZMod 2)) (ℓ : ℕ)
    (hp : ∀ i, (p i).leaves ≤ ℓ) (w : ι → ℤ)
    (hrep : ∀ x y, 0 < H x y * ∑ i, w i * sgn ((p i).eval x y)) :
    (2 : ℤ) ^ n ≤ (∑ i, |w i|) ^ 2 * ℓ := by
  have h := two_pow_le_mul p w hrep
  have hL : ∑ i, |w i| * ((p i).leaves : ℤ) ≤ (∑ i, |w i|) * ℓ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hp i) (abs_nonneg _)
  calc (2 : ℤ) ^ n ≤ (∑ i, |w i|) * ∑ i, |w i| * ((p i).leaves : ℤ) := h
    _ ≤ (∑ i, |w i|) * ((∑ i, |w i|) * ℓ) :=
        mul_le_mul_of_nonneg_left hL (Finset.sum_nonneg fun i _ => abs_nonneg _)
    _ = (∑ i, |w i|) ^ 2 * ℓ := by ring

end Core

/-! ### Functions computed with few leaves -/

/-- The function `f` is computed by some protocol with at most `ℓ` leaves. -/
def LeavesLE {X Y : Type} (f : X → Y → ZMod 2) (ℓ : ℕ) : Prop :=
  ∃ p : Prot X Y (ZMod 2), p.eval = f ∧ p.leaves ≤ ℓ

theorem LeavesLE.mono {X Y : Type} {f : X → Y → ZMod 2} {ℓ ℓ' : ℕ} (h : LeavesLE f ℓ)
    (hle : ℓ ≤ ℓ') : LeavesLE f ℓ' := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p, hp, hl.trans hle⟩

/-- A constant function is computed by a protocol with one leaf. -/
theorem leavesLE_const {X Y : Type} (c : ZMod 2) : LeavesLE (fun (_ : X) (_ : Y) => c) 1 :=
  ⟨Prot.leaf c, rfl, le_rfl⟩

theorem LeavesLE.one_le {X Y : Type} {f : X → Y → ZMod 2} {ℓ : ℕ} (h : LeavesLE f ℓ) :
    1 ≤ ℓ := by
  obtain ⟨p, -, hl⟩ := h
  exact p.leaves_pos.trans_le hl

section Threshold

variable {ι : Type} [Fintype ι]

/-- **Inner product needs large weight (no constant term).** Let the functions `g i` each be
computed by a protocol with at most `ℓ` leaves. If their signs with integer weights `w i`
sign-represent inner product, then `2 ^ n ≤ (∑ |w i|) ^ 2 * ℓ`. -/
theorem weight_lower_bound (g : ι → V n → V n → ZMod 2) (ℓ : ℕ)
    (hg : ∀ i, LeavesLE (g i) ℓ) (w : ι → ℤ)
    (hrep : ∀ x y, 0 < H x y * ∑ i, w i * sgn (g i x y)) :
    (2 : ℤ) ^ n ≤ (∑ i, |w i|) ^ 2 * ℓ := by
  choose p hpe hpl using hg
  refine weight_lower_bound_prot p ℓ hpl w fun x y => ?_
  simpa only [hpe] using hrep x y

/-- **Inner product needs large weight (with a constant term).** The same with a threshold
`θ`, which is the weight of a constant function: `2 ^ n ≤ (|θ| + ∑ |w i|) ^ 2 * ℓ`. The
hypothesis `1 ≤ ℓ` only matters when there are no gates at all. -/
theorem weight_lower_bound_threshold (g : ι → V n → V n → ZMod 2) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hg : ∀ i, LeavesLE (g i) ℓ) (w : ι → ℤ) (θ : ℤ)
    (hrep : ∀ x y, 0 < H x y * (θ + ∑ i, w i * sgn (g i x y))) :
    (2 : ℤ) ^ n ≤ (|θ| + ∑ i, |w i|) ^ 2 * ℓ := by
  have hg' : ∀ o : Option ι,
      LeavesLE (Option.elim o (fun (_ : V n) (_ : V n) => (0 : ZMod 2)) g) ℓ := by
    intro o
    cases o with
    | none => exact (leavesLE_const 0).mono hℓ
    | some i => exact hg i
  have hrep' : ∀ x y, 0 < H x y * ∑ o : Option ι,
      Option.elim o θ w * sgn (Option.elim o (fun (_ : V n) (_ : V n) => (0 : ZMod 2)) g x y) := by
    intro x y
    simpa [Fintype.sum_option, sgn_zero] using hrep x y
  have h := weight_lower_bound
    (fun o : Option ι => Option.elim o (fun (_ : V n) (_ : V n) => (0 : ZMod 2)) g) ℓ hg'
    (fun o : Option ι => Option.elim o θ w) hrep'
  simpa [Fintype.sum_option] using h

/-- A threshold that sign-represents inner product cannot be dominated by its constant term:
`H` takes both signs (at `(0, 0)` and at `(e, e)` for a unit vector `e`). -/
theorem abs_threshold_le (hn : 0 < n) (g : ι → V n → V n → ZMod 2) (w : ι → ℤ) (θ : ℤ)
    (hrep : ∀ x y, 0 < H x y * (θ + ∑ i, w i * sgn (g i x y))) : |θ| ≤ ∑ i, |w i| := by
  have hS : ∀ x y : V n, |∑ i, w i * sgn (g i x y)| ≤ ∑ i, |w i| := fun x y =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_sgn, mul_one]))
  have h0 := hrep 0 0
  have h1 := hrep (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1)
  rw [H_zero_zero, one_mul] at h0
  rw [H_single, neg_one_mul] at h1
  have a0 := abs_le.mp (hS 0 0)
  have a1 := abs_le.mp (hS (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1))
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

/-- **Inner product needs large weight.** Let `n ≥ 1` and let the functions `g i` each be
computed by a protocol with at most `ℓ` leaves. If `θ + ∑ i, w i * (±1)`, the signs being the
values of the `g i`, sign-represents inner product, then `2 ^ n ≤ 4 * (∑ |w i|) ^ 2 * ℓ`,
whatever the threshold `θ`. -/
theorem weight_lower_bound_of_pos (hn : 0 < n) (g : ι → V n → V n → ZMod 2) (ℓ : ℕ)
    (hg : ∀ i, LeavesLE (g i) ℓ) (w : ι → ℤ) (θ : ℤ)
    (hrep : ∀ x y, 0 < H x y * (θ + ∑ i, w i * sgn (g i x y))) :
    (2 : ℤ) ^ n ≤ 4 * (∑ i, |w i|) ^ 2 * ℓ := by
  have hθ := abs_threshold_le hn g w θ hrep
  have hW : (0 : ℤ) ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hℓ : 1 ≤ ℓ := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exfalso
      have hW0 : ∑ i, |w i| = 0 := by simp
      rw [hW0] at hθ
      have hθ0 : θ = 0 := abs_nonpos_iff.mp hθ
      have h0 := hrep 0 0
      simp [hθ0] at h0
    · exact (hg i).one_le
  have h := weight_lower_bound_threshold g ℓ hℓ hg w θ hrep
  have hsq : (|θ| + ∑ i, |w i|) ^ 2 ≤ (2 * ∑ i, |w i|) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hW) (by linarith) 2
  calc (2 : ℤ) ^ n ≤ (|θ| + ∑ i, |w i|) ^ 2 * ℓ := h
    _ ≤ (2 * ∑ i, |w i|) ^ 2 * ℓ := mul_le_mul_of_nonneg_right hsq (Int.natCast_nonneg _)
    _ = 4 * (∑ i, |w i|) ^ 2 * ℓ := by ring

/-! ## Part 3: depth-2 circuits with a threshold gate on top -/

/-- A bit as an integer: `0 ↦ 0` and `1 ↦ 1`. -/
def bit01 (b : ZMod 2) : ℤ := if b = 0 then 0 else 1

theorem sgn_eq_one_sub (b : ZMod 2) : sgn b = 1 - 2 * bit01 b := by
  revert b
  decide

/-- **A threshold gate over low-communication gates.** Let `n ≥ 1` and let the gates `g i`
each be computed by a protocol with at most `ℓ` leaves. If a threshold gate with integer
weights `w i` and threshold `θ`, fed with the bits `g i x y`, computes inner product, then
`2 ^ n ≤ 4 * (∑ |w i|) ^ 2 * ℓ`. -/
theorem threshold_gate_weight (hn : 0 < n) (g : ι → V n → V n → ZMod 2) (ℓ : ℕ)
    (hg : ∀ i, LeavesLE (g i) ℓ) (w : ι → ℤ) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔ θ ≤ ∑ i, w i * bit01 (g i x y)) :
    (2 : ℤ) ^ n ≤ 4 * (∑ i, |w i|) ^ 2 * ℓ := by
  refine weight_lower_bound_of_pos hn g ℓ hg w (2 * θ - 1 - ∑ i, w i) fun x y => ?_
  have hs : ∑ i, w i * sgn (g i x y) = ∑ i, w i - 2 * ∑ i, w i * bit01 (g i x y) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sgn_eq_one_sub]
    ring
  rw [hs]
  by_cases hip : ip x y = 1
  · have hθ := (h x y).mp hip
    have hH : H x y = -1 := by rw [H_eq_sgn, hip, sgn_one]
    rw [hH]
    linarith
  · have hθ : ∑ i, w i * bit01 (g i x y) < θ := not_le.mp fun hle => hip ((h x y).mpr hle)
    have hip0 : ip x y = 0 := by
      generalize ip x y = b at hip
      revert b
      decide
    have hH : H x y = 1 := by rw [H_eq_sgn, hip0, sgn_zero]
    rw [hH]
    linarith

/-! ### (a) Rectangles and ANDs of literals -/

/-- The indicator of the rectangle `A × B`, as a bit. -/
def rect (A B : Finset (V n)) (x y : V n) : ZMod 2 := if x ∈ A ∧ y ∈ B then 1 else 0

theorem bit01_rect (A B : Finset (V n)) (x y : V n) :
    bit01 (rect A B x y) = if x ∈ A ∧ y ∈ B then 1 else 0 := by
  unfold rect bit01
  split_ifs <;> simp_all

/-- The indicator of a rectangle is computed with three leaves: Alice says whether `x ∈ A`,
and if so Bob says whether `y ∈ B`. -/
theorem leavesLE_rect (A B : Finset (V n)) : LeavesLE (rect A B) 3 := by
  refine ⟨Prot.alice (fun x => decide (x ∈ A)) (Prot.leaf 0)
    (Prot.bob (fun y => decide (y ∈ B)) (Prot.leaf 0) (Prot.leaf 1)), ?_, le_rfl⟩
  funext x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [Prot.eval, rect, hx, hy]

/-- An AND of literals: the bits of `x` at the positions in `S` must be those of `a`, and the
bits of `y` at the positions in `T` must be those of `b`. -/
def andLits (S T : Finset (Fin n)) (a b : V n) (x y : V n) : ZMod 2 :=
  if (∀ i ∈ S, x i = a i) ∧ (∀ i ∈ T, y i = b i) then 1 else 0

/-- An AND of literals is the indicator of a rectangle (a product of two subcubes). -/
theorem andLits_eq_rect (S T : Finset (Fin n)) (a b : V n) :
    andLits S T a b = rect (Finset.univ.filter fun x : V n => ∀ i ∈ S, x i = a i)
      (Finset.univ.filter fun y : V n => ∀ i ∈ T, y i = b i) := by
  funext x y
  simp [andLits, rect]

theorem leavesLE_andLits (S T : Finset (Fin n)) (a b : V n) :
    LeavesLE (andLits S T a b) 3 := by
  rw [andLits_eq_rect]
  exact leavesLE_rect _ _

/-- **Threshold of rectangles.** If a threshold gate with integer weights `w i` and threshold
`θ` over the indicators of rectangles `A i × B i` computes inner product on `n ≥ 1` bits, then
`2 ^ n ≤ 12 * (∑ |w i|) ^ 2`. -/
theorem threshold_of_rects (hn : 0 < n) (A B : ι → Finset (V n)) (w : ι → ℤ) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔ θ ≤ ∑ i, w i * (if x ∈ A i ∧ y ∈ B i then 1 else 0)) :
    (2 : ℤ) ^ n ≤ 12 * (∑ i, |w i|) ^ 2 := by
  have h' := threshold_gate_weight hn (fun i => rect (A i) (B i)) 3
    (fun i => leavesLE_rect _ _) w θ (fun x y => by simpa only [bit01_rect] using h x y)
  push_cast at h'
  linarith

/-- **Threshold of ANDs.** If a threshold gate with integer weights `w i` and threshold `θ`
over ANDs of literals computes inner product on `n ≥ 1` bits, then
`2 ^ n ≤ 12 * (∑ |w i|) ^ 2`: the total weight is at least `2 ^ (n / 2) / √12`. -/
theorem threshold_of_ands (hn : 0 < n) (S T : ι → Finset (Fin n)) (a b : ι → V n)
    (w : ι → ℤ) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔
      θ ≤ ∑ i, w i * bit01 (andLits (S i) (T i) (a i) (b i) x y)) :
    (2 : ℤ) ^ n ≤ 12 * (∑ i, |w i|) ^ 2 := by
  have h' := threshold_gate_weight hn (fun i => andLits (S i) (T i) (a i) (b i)) 3
    (fun i => leavesLE_andLits _ _ _ _) w θ h
  push_cast at h'
  linarith

/-- **Majority of rectangles.** If "at least `θ` of the rectangles `A i × B i` contain
`(x, y)`" computes inner product on `n ≥ 1` bits, then the number `s` of rectangles satisfies
`2 ^ n ≤ 12 * s ^ 2`. -/
theorem majority_of_rects (hn : 0 < n) (A B : ι → Finset (V n)) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔
      θ ≤ ((Finset.univ.filter fun i => x ∈ A i ∧ y ∈ B i).card : ℤ)) :
    2 ^ n ≤ 12 * Fintype.card ι ^ 2 := by
  have h' := threshold_of_rects hn A B (fun _ => 1) θ (fun x y => by
    have hsum : ∑ i : ι, (1 : ℤ) * (if x ∈ A i ∧ y ∈ B i then 1 else 0) =
        ((Finset.univ.filter fun i => x ∈ A i ∧ y ∈ B i).card : ℤ) := by
      simp
    rw [hsum]
    exact h x y)
  have hcard : ∑ _i : ι, |(1 : ℤ)| = (Fintype.card ι : ℤ) := by simp
  rw [hcard] at h'
  exact_mod_cast h'

/-- The same as a bound on the number of rectangles: `s ≥ 2 ^ (n / 2) / 4`. -/
theorem majority_of_rects_card (hn : 0 < n) (A B : ι → Finset (V n)) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔
      θ ≤ ((Finset.univ.filter fun i => x ∈ A i ∧ y ∈ B i).card : ℤ)) :
    2 ^ (n / 2) ≤ 4 * Fintype.card ι := by
  have h' := majority_of_rects hn A B θ h
  have hpow : (2 ^ (n / 2)) ^ 2 ≤ 2 ^ n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self n 2)
  by_contra hcon
  have hlt : 4 * Fintype.card ι + 1 ≤ 2 ^ (n / 2) := by omega
  nlinarith [Nat.pow_le_pow_left hlt 2]

/-! ### (b) Parities -/

/-- The parity of the bits of `x` selected by `a` and the bits of `y` selected by `b`. -/
def par (a b x y : V n) : ZMod 2 := ip a x + ip b y

/-- In `±1` form a parity is a product of a character of `x` and a character of `y`. -/
theorem sgn_par (a b x y : V n) : sgn (par a b x y) = sgn (ip a x) * sgn (ip b y) :=
  sgn_add _ _

/-- A parity is computed with four leaves: Alice sends the parity of her part, Bob answers. -/
theorem leavesLE_par (a b : V n) : LeavesLE (par a b) 4 := by
  refine ⟨Prot.alice (fun x => decide (ip a x = 1))
    (Prot.bob (fun y => decide (ip b y = 1)) (Prot.leaf 0) (Prot.leaf 1))
    (Prot.bob (fun y => decide (ip b y = 1)) (Prot.leaf 1) (Prot.leaf 0)), ?_, le_rfl⟩
  funext x y
  have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 (ip a x) with hu | hu <;> rcases h01 (ip b y) with hv | hv <;>
    simp [Prot.eval, par, hu, hv, h11]

/-- **Threshold of parities, `±1` form.** If `θ + ∑ i, w i * χ i`, where the `χ i` are parities
in `±1` form, sign-represents inner product on `n ≥ 1` bits, then
`2 ^ n ≤ 16 * (∑ |w i|) ^ 2`. -/
theorem sign_rep_of_parities (hn : 0 < n) (a b : ι → V n) (w : ι → ℤ) (θ : ℤ)
    (hrep : ∀ x y, 0 < H x y * (θ + ∑ i, w i * sgn (par (a i) (b i) x y))) :
    (2 : ℤ) ^ n ≤ 16 * (∑ i, |w i|) ^ 2 := by
  have h' := weight_lower_bound_of_pos hn (fun i => par (a i) (b i)) 4
    (fun i => leavesLE_par _ _) w θ hrep
  push_cast at h'
  linarith

/-- **Threshold of parities.** If a threshold gate with integer weights `w i` and threshold
`θ` over parities of input bits computes inner product on `n ≥ 1` bits, then
`2 ^ n ≤ 16 * (∑ |w i|) ^ 2`. -/
theorem threshold_of_parities (hn : 0 < n) (a b : ι → V n) (w : ι → ℤ) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔ θ ≤ ∑ i, w i * bit01 (par (a i) (b i) x y)) :
    (2 : ℤ) ^ n ≤ 16 * (∑ i, |w i|) ^ 2 := by
  have h' := threshold_gate_weight hn (fun i => par (a i) (b i)) 4
    (fun i => leavesLE_par _ _) w θ h
  push_cast at h'
  linarith

end Threshold

/-! ### (c) The hypotheses can be met, with exponential weight -/

/-- **An OR of `2 ^ n` rectangles computes inner product.** The rectangles are
`{a} × {y | ip a y = 1}`, one for each `a`; so `majority_of_rects` applies with `θ = 1` and
`s = 2 ^ n`, against the lower bound `s ≥ 2 ^ (n / 2) / 4`. -/
theorem ip_iff_one_le_card_rects (x y : V n) :
    ip x y = 1 ↔ (1 : ℤ) ≤ ((Finset.univ.filter fun a : V n =>
      x ∈ ({a} : Finset (V n)) ∧ y ∈ Finset.univ.filter fun y : V n => ip a y = 1).card : ℤ) := by
  by_cases hip : ip x y = 1
  · have hfil : (Finset.univ.filter fun a : V n =>
        x ∈ ({a} : Finset (V n)) ∧ y ∈ Finset.univ.filter fun y : V n => ip a y = 1) = {x} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, -⟩
        exact hxa.symm
      · rintro rfl
        exact ⟨rfl, hip⟩
    rw [hfil]
    simp [hip]
  · have hfil : (Finset.univ.filter fun a : V n =>
        x ∈ ({a} : Finset (V n)) ∧ y ∈ Finset.univ.filter fun y : V n => ip a y = 1) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hay⟩
      exact hip hay
    rw [hfil]
    simp [hip]

/-- The Fourier expansion of `H`: `2 ^ n * H x y = ∑ H a b * χ_a(x) * χ_b(y)` over all pairs
`(a, b)`. -/
theorem sum_H_mul_sgn_par (x y : V n) :
    ∑ ab : V n × V n, H ab.1 ab.2 * sgn (par ab.1 ab.2 x y) = 2 ^ n * H x y := by
  have h1 : ∀ a : V n, ∑ b : V n, H a b * sgn (par a b x y) =
      sgn (ip a x) * (if a = y then 2 ^ n else 0) := by
    intro a
    rw [← sum_H_mul_H a y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [par, sgn_add, H_eq_sgn, ip_comm a b]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [h1]
  simp [H_eq_sgn, ip_comm x y, mul_comm]

/-- **A sign representation of inner product by all `4 ^ n` parities, with weights `±1`.** So
the hypothesis of `weight_lower_bound` (with `ℓ = 4`) and of `sign_rep_of_parities` (with
`θ = 0`) can be met with total weight `4 ^ n`, against the lower bound `2 ^ (n / 2) / 4`. -/
theorem sign_rep_by_parities (x y : V n) :
    0 < H x y * ∑ ab : V n × V n, H ab.1 ab.2 * sgn (par ab.1 ab.2 x y) := by
  rw [sum_H_mul_sgn_par]
  have hH : H x y * H x y = 1 := by
    rw [H_eq_sgn]
    exact sgn_mul_self _
  have : H x y * (2 ^ n * H x y) = 2 ^ n := by
    calc H x y * (2 ^ n * H x y) = 2 ^ n * (H x y * H x y) := by ring
      _ = 2 ^ n := by rw [hH, mul_one]
  rw [this]
  positivity

/-- The total weight of the representation `sign_rep_by_parities`. -/
theorem sum_abs_H (n : ℕ) : ∑ ab : V n × V n, |H ab.1 ab.2| = 4 ^ n := by
  have h1 : ∀ ab : V n × V n, |H ab.1 ab.2| = 1 := fun ab => by
    rw [H_eq_sgn]
    exact abs_sgn _
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_V, nsmul_eq_mul,
    mul_one]
  push_cast
  rw [← mul_pow]
  norm_num

/-! ## Part 4: a threshold of thresholds with small weights -/

/-- Alice says which element of the list is `u x` (one question for each element), then Bob,
who now knows `u x`, answers `φ (u x) y`. -/
def announce {X Y K : Type} [DecidableEq K] (u : X → K) (φ : K → Y → ZMod 2) :
    List K → Prot X Y (ZMod 2)
  | [] => Prot.leaf 0
  | k :: L => Prot.alice (fun x => decide (u x = k)) (announce u φ L)
      (Prot.bob (fun y => decide (φ k y = 1)) (Prot.leaf 0) (Prot.leaf 1))

theorem announce_leaves {X Y K : Type} [DecidableEq K] (u : X → K) (φ : K → Y → ZMod 2) :
    ∀ L : List K, (announce u φ L).leaves = 2 * L.length + 1
  | [] => rfl
  | k :: L => by
    simp only [announce, Prot.leaves, announce_leaves u φ L, List.length_cons]
    omega

theorem announce_eval {X Y K : Type} [DecidableEq K] (u : X → K) (φ : K → Y → ZMod 2)
    (x : X) (y : Y) : ∀ L : List K, u x ∈ L → (announce u φ L).eval x y = φ (u x) y
  | [], h => by simp at h
  | k :: L, h => by
    by_cases hk : u x = k
    · have h01 : ∀ v : ZMod 2, (if v = 1 then (1 : ZMod 2) else 0) = v := by decide
      simp [announce, Prot.eval, hk, h01]
    · have hL : u x ∈ L := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hk
        · exact h
      simp [announce, Prot.eval, hk, announce_eval u φ x y L hL]

/-- If Alice's input matters only through a quantity `u x` with values in a finite set `S`,
the function is computed with `2 |S| + 1` leaves. -/
theorem leavesLE_of_factor {X Y K : Type} [DecidableEq K] (u : X → K) (φ : K → Y → ZMod 2)
    (S : Finset K) (hS : ∀ x, u x ∈ S) : LeavesLE (fun x y => φ (u x) y) (2 * S.card + 1) := by
  refine ⟨announce u φ S.toList, ?_, ?_⟩
  · funext x y
    exact announce_eval u φ x y S.toList (Finset.mem_toList.mpr (hS x))
  · rw [announce_leaves, Finset.length_toList]

/-- A linear threshold gate on the `2 n` input bits, with integer weights `a` on the bits of
`x`, integer weights `b` on the bits of `y`, and threshold `t`. -/
def ltGate (a b : Fin n → ℤ) (t : ℤ) (x y : V n) : ZMod 2 :=
  if t ≤ ∑ j, a j * bit01 (x j) + ∑ j, b j * bit01 (y j) then 1 else 0

theorem abs_bit01_le (b : ZMod 2) : |bit01 b| ≤ 1 := by
  have h : bit01 b = 0 ∨ bit01 b = 1 := by
    revert b
    decide
  rcases h with h | h <;> rw [h] <;> simp

/-- A threshold gate whose weights on the bits of `x` have absolute values summing to at most
`m` is computed with `4 m + 3` leaves: Alice sends her weighted sum, one of `2 m + 1` values,
and Bob answers. -/
theorem leavesLE_ltGate (a b : Fin n → ℤ) (t : ℤ) (m : ℕ) (hm : ∑ j, |a j| ≤ m) :
    LeavesLE (ltGate a b t) (4 * m + 3) := by
  have hu : ∀ x : V n, ∑ j, a j * bit01 (x j) ∈ Finset.Icc (-(m : ℤ)) m := by
    intro x
    have habs : |∑ j, a j * bit01 (x j)| ≤ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        (le_trans (Finset.sum_le_sum fun j _ => ?_) hm)
      rw [abs_mul]
      calc |a j| * |bit01 (x j)| ≤ |a j| * 1 :=
            mul_le_mul_of_nonneg_left (abs_bit01_le _) (abs_nonneg _)
        _ = |a j| := mul_one _
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  have h := leavesLE_of_factor (fun x : V n => ∑ j, a j * bit01 (x j))
    (fun (k : ℤ) (y : V n) => if t ≤ k + ∑ j, b j * bit01 (y j) then (1 : ZMod 2) else 0)
    (Finset.Icc (-(m : ℤ)) m) hu
  have hcard : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hcard] at h
  exact h.mono (by omega)

/-- **Threshold of thresholds (Hajnal, Maass, Pudlák, Szegedy, Turán).** Consider a depth-2
threshold circuit for inner product on `n ≥ 1` bits: bottom gates `ltGate (a i) (b i) (t i)`,
and a top threshold gate with integer weights `w i` and threshold `θ`. If in every bottom gate
the weights on the bits of `x` have absolute values summing to at most `m`, then
`2 ^ n ≤ 4 * (∑ |w i|) ^ 2 * (4 m + 3)`. So the number of gates and the weights cannot all be
polynomial in `n`. -/
theorem threshold_of_thresholds {ι : Type} [Fintype ι] (hn : 0 < n) (a b : ι → Fin n → ℤ)
    (t : ι → ℤ) (m : ℕ) (hm : ∀ i, ∑ j, |a i j| ≤ m) (w : ι → ℤ) (θ : ℤ)
    (h : ∀ x y, ip x y = 1 ↔ θ ≤ ∑ i, w i * bit01 (ltGate (a i) (b i) (t i) x y)) :
    (2 : ℤ) ^ n ≤ 4 * (∑ i, |w i|) ^ 2 * (4 * m + 3) := by
  have h' := threshold_gate_weight hn (fun i => ltGate (a i) (b i) (t i)) (4 * m + 3)
    (fun i => leavesLE_ltGate _ _ _ m (hm i)) w θ h
  push_cast at h'
  exact h'

/-! ### The hypothesis of `threshold_of_thresholds` can be met -/

theorem neg_sgn_mul_bit01_le (u v : ZMod 2) : -sgn u * bit01 v ≤ bit01 u := by
  revert u v
  decide

theorem neg_sgn_mul_bit01_eq_iff (u v : ZMod 2) : -sgn u * bit01 v = bit01 u ↔ v = u := by
  revert u v
  decide

theorem sum_lit_le (a x : V n) : ∑ j, -sgn (a j) * bit01 (x j) ≤ ∑ j, bit01 (a j) :=
  Finset.sum_le_sum fun _ _ => neg_sgn_mul_bit01_le _ _

theorem sum_lit_eq_iff (a x : V n) :
    ∑ j, -sgn (a j) * bit01 (x j) = ∑ j, bit01 (a j) ↔ x = a := by
  rw [Finset.sum_eq_sum_iff_of_le fun j _ => neg_sgn_mul_bit01_le (a j) (x j)]
  constructor
  · intro h
    funext j
    exact (neg_sgn_mul_bit01_eq_iff _ _).mp (h j (Finset.mem_univ j))
  · rintro rfl j _
    exact (neg_sgn_mul_bit01_eq_iff _ _).mpr rfl

/-- The indicator of the single point `(a, b)` is a threshold gate with weights `±1`. -/
theorem ltGate_point (a b x y : V n) :
    ltGate (fun j => -sgn (a j)) (fun j => -sgn (b j))
      (∑ j, bit01 (a j) + ∑ j, bit01 (b j)) x y = if x = a ∧ y = b then 1 else 0 := by
  have ha := sum_lit_le a x
  have hb := sum_lit_le b y
  have hiff : (∑ j, bit01 (a j) + ∑ j, bit01 (b j) ≤
      ∑ j, -sgn (a j) * bit01 (x j) + ∑ j, -sgn (b j) * bit01 (y j)) ↔ x = a ∧ y = b := by
    rw [← sum_lit_eq_iff a x, ← sum_lit_eq_iff b y]
    constructor
    · intro h
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      linarith
  unfold ltGate
  simp only [hiff]

/-- **A depth-2 threshold circuit for inner product, with exponential top weight.** The bottom
gates are the indicators of the `4 ^ n` points, each a threshold gate whose weights on the
bits of `x` are `±1` (so `m = n`); the top gate adds up the points with inner product `1`. -/
theorem threshold_of_thresholds_attained (n : ℕ) :
    ∃ (a b : V n × V n → Fin n → ℤ) (t : V n × V n → ℤ) (w : V n × V n → ℤ),
      (∀ i, ∑ j, |a i j| ≤ (n : ℤ)) ∧
        ∀ x y, ip x y = 1 ↔ (1 : ℤ) ≤ ∑ i, w i * bit01 (ltGate (a i) (b i) (t i) x y) := by
  refine ⟨fun ab j => -sgn (ab.1 j), fun ab j => -sgn (ab.2 j),
    fun ab => ∑ j, bit01 (ab.1 j) + ∑ j, bit01 (ab.2 j), fun ab => bit01 (ip ab.1 ab.2),
    fun i => ?_, fun x y => ?_⟩
  · simp [abs_sgn]
  · have hsum : ∑ ab : V n × V n, bit01 (ip ab.1 ab.2) *
        bit01 (ltGate (fun j => -sgn (ab.1 j)) (fun j => -sgn (ab.2 j))
          (∑ j, bit01 (ab.1 j) + ∑ j, bit01 (ab.2 j)) x y) = bit01 (ip x y) := by
      rw [Finset.sum_eq_single (x, y)]
      · rw [ltGate_point]
        simp [bit01]
      · intro ab _ hne
        rw [ltGate_point]
        have hnot : ¬ (x = ab.1 ∧ y = ab.2) := fun h => hne (Prod.ext h.1.symm h.2.symm)
        simp [hnot, bit01]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    generalize ip x y = u
    revert u
    decide

end PvsNP.ThresholdIP
