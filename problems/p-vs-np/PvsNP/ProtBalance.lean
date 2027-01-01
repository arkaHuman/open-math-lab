import Mathlib
import PvsNP.Comm
import PvsNP.CommRank
import PvsNP.LogRank

/-!
# Balancing protocol trees: cost is `O(log leaves)`

For deterministic two-party protocols (`PvsNP.Comm.Prot`) the number of leaves is at most
`2 ^ cost`. This file proves the converse up to a constant factor: a protocol with `L` leaves
can be rebuilt into a protocol for the same function with cost `O(log L)`. With it, the leaf
bounds of `PvsNP.LogRank` become cost bounds.

## What is proved

* `exists_split`, surgery at one node: for `1 ≤ m < p.leaves` there is a node whose subtree
  `sub` has more than `m / 2` and at most `m` leaves; the inputs reaching it form a rectangle
  `{x | a x} × {y | b y}`; inside the rectangle `p` answers like `sub`, outside it `p` answers
  like `pruned`, which is `p` with that subtree replaced by one leaf; and
  `sub.leaves + pruned.leaves = p.leaves + 1`.
* `exists_balanced`: for every protocol `p`, with answers in any type, there is a protocol `q`
  with `q.eval = p.eval` and `q.cost ≤ 4 * ⌈log₂ p.leaves⌉ + 2`. The recursive form is
  `exists_balanced_of_pow`: at most `(3 / 2) ^ k + 2` leaves give cost at most `2 * k + 2`.
* `detCost_le_of_leaves` and `detCost_minLeaves_sandwich`: with `minLeaves f` the least number
  of leaves of a protocol for `f`,
  `⌈log₂ minLeaves f⌉ ≤ detCost f ≤ 4 * ⌈log₂ minLeaves f⌉ + 2`.
* `nw_detCost`, the Nisan–Wigderson theorem in cost form, CONDITIONAL on the hypothesis
  `PvsNP.LogRank.LargeMonoRect f c` (every rectangle of `f` contains a monochromatic rectangle
  of relative size at least `2 ^ (-c)`): then
  `detCost f ≤ 4 * (4 + ⌈log₂ r⌉ * (c + ⌈log₂ (2 * r + 1)⌉ + 1)) + 2`, with `r` the rank of the
  0/1 matrix of `f` over any field. `nw_detCost_of_bits` is a sanity check: for functions of
  one bit of each input the hypothesis holds with `c = 2`, the rank is at most `2`
  (`rank_of_bits_le`), and the bound is the constant `42`, whatever the sizes of `X` and `Y`.
* `detCost_eqFn_bits_eq`: equality of two `n`-bit strings costs exactly `n + 1` bits for
  `n ≥ 1`. The lower bound refines the rank bound: the rank is at most the number of leaves
  answering `true` (`rank_le_trueLeaves`), and there is at least one leaf answering `false`,
  so there are at least `2 ^ n + 1` leaves (`eqFn_bits_cost`). For equality the rank is
  `2 ^ n`, so the conditional bound above is quadratic in `n`, consistent with `n + 1`.

## Idea of the proof of balancing

Walk down from the root, always into the child with more leaves, and stop at the first node
`v` with at most `m = ⌊2 L / 3⌋` leaves; it has more than `m / 2` leaves. Alice says whether her
input is consistent with the path to `v`, Bob does the same: two bits. If both say yes, they
continue with the subtree at `v`; otherwise with the pruned tree. Both have at most
`(2 L + 2) / 3` leaves, so `L - 2` is multiplied by at most `2 / 3` at each round, and each
round costs two bits. Finally `(3 / 2) ^ 2 > 2` turns this into `4 * ⌈log₂ L⌉ + 2`.

## What is not proved

* The log-rank conjecture is open and is not claimed. `nw_detCost` is conditional on
  `LargeMonoRect f c`; nothing here shows that this hypothesis holds with a small `c` for
  general functions.
* The constant `4` is not optimal (the classical bound is `2 * log_{3/2} L`, about
  `3.42 * log₂ L`), and no lower bound showing that some constant above `1` is needed is given.
* This is the deterministic two-party model only, with parties of unlimited computing power.
  By itself it says nothing about Turing machines, circuits, or the P versus NP question.
-/

namespace PvsNP.ProtBalance

open PvsNP.Comm PvsNP.CommRank PvsNP.LogRank

variable {X Y Z : Type}

/-! ## Surgery at one node of a protocol tree -/

/-- The value at the leftmost leaf of a protocol (any value occurring in the tree would do). -/
def anyVal : Prot X Y Z → Z
  | Prot.leaf z => z
  | Prot.alice _ l _ => anyVal l
  | Prot.bob _ l _ => anyVal l

/-- The cost of a protocol is less than its number of leaves. -/
theorem cost_lt_leaves (p : Prot X Y Z) : p.cost < p.leaves := by
  induction p with
  | leaf z => simp [Prot.cost, Prot.leaves]
  | alice f l r ihl ihr =>
    simp only [Prot.cost, Prot.leaves]
    omega
  | bob g l r ihl ihr =>
    simp only [Prot.cost, Prot.leaves]
    omega

/-- **Surgery at one node.** Let `1 ≤ m < p.leaves`. Then there is a node `v` of `p` whose
subtree `sub` has more than `m / 2` and at most `m` leaves. The inputs reaching `v` form the
rectangle `{x | a x} × {y | b y}`; on it `p` answers like `sub`; outside it `p` answers like
`pruned`, the protocol `p` with the subtree at `v` replaced by a single leaf. -/
theorem exists_split (m : ℕ) (hm : 1 ≤ m) (p : Prot X Y Z) (hp : m < p.leaves) :
    ∃ (a : X → Bool) (b : Y → Bool) (sub pruned : Prot X Y Z),
      (∀ x y, a x = true → b y = true → p.eval x y = sub.eval x y) ∧
      (∀ x y, ¬ (a x = true ∧ b y = true) → p.eval x y = pruned.eval x y) ∧
      sub.leaves + pruned.leaves = p.leaves + 1 ∧
      sub.leaves ≤ m ∧ m < 2 * sub.leaves := by
  induction p with
  | leaf z =>
    simp only [Prot.leaves] at hp
    omega
  | alice f l r ihl ihr =>
    simp only [Prot.leaves] at hp
    by_cases hlr : r.leaves ≤ l.leaves
    · by_cases hl : l.leaves ≤ m
      · refine ⟨fun x => !f x, fun _ => true, l, Prot.alice f (Prot.leaf (anyVal l)) r,
          fun x y ha _ => ?_, fun x y h => ?_, ?_, hl, by omega⟩
        · have hf : f x = false := by simpa using ha
          simp [Prot.eval, hf]
        · have hf : f x = true := by simpa using h
          simp [Prot.eval, hf]
        · simp only [Prot.leaves]
          omega
      · obtain ⟨a, b, sub, pruned, h1, h2, h3, h4, h5⟩ := ihl (by omega)
        refine ⟨fun x => !f x && a x, b, sub, Prot.alice f pruned r,
          fun x y ha hb => ?_, fun x y h => ?_, ?_, h4, h5⟩
        · have ha' : f x = false ∧ a x = true := by simpa using ha
          simpa [Prot.eval, ha'.1] using h1 x y ha'.2 hb
        · by_cases hf : f x = true
          · simp [Prot.eval, hf]
          · have hf' : f x = false := by simpa using hf
            have h' : ¬ (a x = true ∧ b y = true) := fun hab => h ⟨by simp [hf', hab.1], hab.2⟩
            simpa [Prot.eval, hf'] using h2 x y h'
        · simp only [Prot.leaves]
          omega
    · by_cases hr : r.leaves ≤ m
      · refine ⟨fun x => f x, fun _ => true, r, Prot.alice f l (Prot.leaf (anyVal r)),
          fun x y ha _ => ?_, fun x y h => ?_, ?_, hr, by omega⟩
        · simp [Prot.eval, ha]
        · have hf : f x = false := by simpa using h
          simp [Prot.eval, hf]
        · simp only [Prot.leaves]
          omega
      · obtain ⟨a, b, sub, pruned, h1, h2, h3, h4, h5⟩ := ihr (by omega)
        refine ⟨fun x => f x && a x, b, sub, Prot.alice f l pruned,
          fun x y ha hb => ?_, fun x y h => ?_, ?_, h4, h5⟩
        · have ha' : f x = true ∧ a x = true := by simpa using ha
          simpa [Prot.eval, ha'.1] using h1 x y ha'.2 hb
        · by_cases hf : f x = true
          · have h' : ¬ (a x = true ∧ b y = true) := fun hab => h ⟨by simp [hf, hab.1], hab.2⟩
            simpa [Prot.eval, hf] using h2 x y h'
          · have hf' : f x = false := by simpa using hf
            simp [Prot.eval, hf']
        · simp only [Prot.leaves]
          omega
  | bob g l r ihl ihr =>
    simp only [Prot.leaves] at hp
    by_cases hlr : r.leaves ≤ l.leaves
    · by_cases hl : l.leaves ≤ m
      · refine ⟨fun _ => true, fun y => !g y, l, Prot.bob g (Prot.leaf (anyVal l)) r,
          fun x y _ hb => ?_, fun x y h => ?_, ?_, hl, by omega⟩
        · have hg : g y = false := by simpa using hb
          simp [Prot.eval, hg]
        · have hg : g y = true := by simpa using h
          simp [Prot.eval, hg]
        · simp only [Prot.leaves]
          omega
      · obtain ⟨a, b, sub, pruned, h1, h2, h3, h4, h5⟩ := ihl (by omega)
        refine ⟨a, fun y => !g y && b y, sub, Prot.bob g pruned r,
          fun x y ha hb => ?_, fun x y h => ?_, ?_, h4, h5⟩
        · have hb' : g y = false ∧ b y = true := by simpa using hb
          simpa [Prot.eval, hb'.1] using h1 x y ha hb'.2
        · by_cases hg : g y = true
          · simp [Prot.eval, hg]
          · have hg' : g y = false := by simpa using hg
            have h' : ¬ (a x = true ∧ b y = true) := fun hab => h ⟨hab.1, by simp [hg', hab.2]⟩
            simpa [Prot.eval, hg'] using h2 x y h'
        · simp only [Prot.leaves]
          omega
    · by_cases hr : r.leaves ≤ m
      · refine ⟨fun _ => true, fun y => g y, r, Prot.bob g l (Prot.leaf (anyVal r)),
          fun x y _ hb => ?_, fun x y h => ?_, ?_, hr, by omega⟩
        · simp [Prot.eval, hb]
        · have hg : g y = false := by simpa using h
          simp [Prot.eval, hg]
        · simp only [Prot.leaves]
          omega
      · obtain ⟨a, b, sub, pruned, h1, h2, h3, h4, h5⟩ := ihr (by omega)
        refine ⟨a, fun y => g y && b y, sub, Prot.bob g l pruned,
          fun x y ha hb => ?_, fun x y h => ?_, ?_, h4, h5⟩
        · have hb' : g y = true ∧ b y = true := by simpa using hb
          simpa [Prot.eval, hb'.1] using h1 x y ha hb'.2
        · by_cases hg : g y = true
          · have h' : ¬ (a x = true ∧ b y = true) := fun hab => h ⟨hab.1, by simp [hg, hab.2]⟩
            simpa [Prot.eval, hg] using h2 x y h'
          · have hg' : g y = false := by simpa using hg
            simp [Prot.eval, hg']
        · simp only [Prot.leaves]
          omega

/-! ## Balancing -/

/-- One step of the size recurrence: if `N - 2 ≤ (2 / 3) * (L - 2)` and `L - 2 ≤ (3 / 2) ^ (k + 1)`
then `N - 2 ≤ (3 / 2) ^ k`. -/
theorem pow_step {k N L : ℕ} (h : 3 * (N - 2) ≤ 2 * (L - 2))
    (hL : 2 ^ (k + 1) * (L - 2) ≤ 3 ^ (k + 1)) : 2 ^ k * (N - 2) ≤ 3 ^ k := by
  have h' : 3 * (2 ^ k * (N - 2)) ≤ 3 * 3 ^ k := by
    calc 3 * (2 ^ k * (N - 2)) = 2 ^ k * (3 * (N - 2)) := by ring
      _ ≤ 2 ^ k * (2 * (L - 2)) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (k + 1) * (L - 2) := by ring
      _ ≤ 3 ^ (k + 1) := hL
      _ = 3 * 3 ^ k := by ring
  exact Nat.le_of_mul_le_mul_left h' (by norm_num)

/-- **Balancing, recursive form.** A protocol with at most `(3 / 2) ^ k + 2` leaves can be
replaced by a protocol computing the same function with cost at most `2 * k + 2`. -/
theorem exists_balanced_of_pow :
    ∀ (k : ℕ) (p : Prot X Y Z), 2 ^ k * (p.leaves - 2) ≤ 3 ^ k →
      ∃ q : Prot X Y Z, q.eval = p.eval ∧ q.cost ≤ 2 * k + 2 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have h := cost_lt_leaves p
    simp only [pow_zero, one_mul] at hp
    exact ⟨p, rfl, by omega⟩
  | succ k ih =>
    intro p hp
    by_cases h3 : p.leaves ≤ 3
    · have h := cost_lt_leaves p
      exact ⟨p, rfl, by omega⟩
    · obtain ⟨a, b, sub, pruned, h1, h2, hsum, hle, hlt⟩ :=
        exists_split (2 * p.leaves / 3) (by omega) p (by omega)
      obtain ⟨sub', hs, hcs⟩ := ih sub (pow_step (by omega) hp)
      obtain ⟨pruned', hpr, hcp⟩ := ih pruned (pow_step (by omega) hp)
      refine ⟨Prot.alice a pruned' (Prot.bob b pruned' sub'), ?_, ?_⟩
      · funext x y
        by_cases ha : a x = true
        · by_cases hb : b y = true
          · simp [Prot.eval, ha, hb, hs, h1 x y ha hb]
          · simp [Prot.eval, ha, hb, hpr, h2 x y (fun h => hb h.2)]
        · simp [Prot.eval, ha, hpr, h2 x y (fun h => ha h.1)]
      · simp only [Prot.cost]
        omega

/-- **Balancing protocol trees.** Every protocol can be replaced by a protocol computing the
same function whose cost is at most `4 * ⌈log₂ leaves⌉ + 2`. -/
theorem exists_balanced (p : Prot X Y Z) :
    ∃ q : Prot X Y Z, q.eval = p.eval ∧ q.cost ≤ 4 * Nat.clog 2 p.leaves + 2 := by
  have hpow : 2 ^ (2 * Nat.clog 2 p.leaves) * (p.leaves - 2) ≤ 3 ^ (2 * Nat.clog 2 p.leaves) := by
    calc 2 ^ (2 * Nat.clog 2 p.leaves) * (p.leaves - 2)
        ≤ 2 ^ (2 * Nat.clog 2 p.leaves) * 2 ^ Nat.clog 2 p.leaves :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.le_pow_clog (by norm_num) _))
      _ = 8 ^ Nat.clog 2 p.leaves := by
          rw [pow_mul, ← mul_pow]
          norm_num
      _ ≤ 9 ^ Nat.clog 2 p.leaves := Nat.pow_le_pow_left (by norm_num) _
      _ = 3 ^ (2 * Nat.clog 2 p.leaves) := by
          rw [pow_mul]
          norm_num
  obtain ⟨q, hq, hc⟩ := exists_balanced_of_pow (2 * Nat.clog 2 p.leaves) p hpow
  exact ⟨q, hq, by omega⟩

/-! ## Cost and number of leaves are equivalent -/

/-- A function computed by a protocol with `L` leaves has deterministic communication complexity
at most `4 * ⌈log₂ L⌉ + 2`. -/
theorem detCost_le_of_leaves (f : X → Y → Bool) (p : Prot X Y Bool) (hp : p.eval = f) :
    detCost f ≤ 4 * Nat.clog 2 p.leaves + 2 := by
  obtain ⟨q, hq, hc⟩ := exists_balanced p
  exact (detCost_le f q (hq.trans hp)).trans hc

/-- The least number of leaves of a protocol computing `f`. (If no protocol computes `f` this is
`0`; that cannot happen when `X` is finite, see `exists_prot_leaves_eq_minLeaves`.) -/
noncomputable def minLeaves (f : X → Y → Bool) : ℕ :=
  sInf {n | ∃ p : Prot X Y Bool, p.eval = f ∧ p.leaves = n}

/-- A protocol computing `f` has at least `minLeaves f` leaves. -/
theorem minLeaves_le (f : X → Y → Bool) (p : Prot X Y Bool) (hp : p.eval = f) :
    minLeaves f ≤ p.leaves :=
  Nat.sInf_le ⟨p, hp, rfl⟩

/-- For finite `X` the number `minLeaves f` is attained by a protocol computing `f`. -/
theorem exists_prot_leaves_eq_minLeaves [Finite X] (f : X → Y → Bool) :
    ∃ p : Prot X Y Bool, p.eval = f ∧ p.leaves = minLeaves f := by
  obtain ⟨p, hp, -⟩ := exists_prot_cost_eq_detCost f
  exact Nat.sInf_mem (s := {n | ∃ p : Prot X Y Bool, p.eval = f ∧ p.leaves = n}) ⟨_, p, hp, rfl⟩

/-- **Cost versus leaves.** The deterministic communication complexity and the logarithm of the
least number of leaves agree up to a constant factor:
`⌈log₂ minLeaves⌉ ≤ detCost ≤ 4 * ⌈log₂ minLeaves⌉ + 2`. -/
theorem detCost_minLeaves_sandwich [Finite X] (f : X → Y → Bool) :
    Nat.clog 2 (minLeaves f) ≤ detCost f ∧ detCost f ≤ 4 * Nat.clog 2 (minLeaves f) + 2 := by
  constructor
  · obtain ⟨p, hp, hc⟩ := exists_prot_cost_eq_detCost f
    refine Nat.clog_le_of_le_pow ?_
    rw [← hc]
    exact (minLeaves_le f p hp).trans p.leaves_le_two_pow_cost
  · obtain ⟨p, hp, hl⟩ := exists_prot_leaves_eq_minLeaves f
    rw [← hl]
    exact detCost_le_of_leaves f p hp

/-! ## Nisan–Wigderson in cost form (conditional) -/

/-- **Nisan–Wigderson, cost form.** If every rectangle of `f` contains a monochromatic rectangle
of relative size at least `2 ^ (-c)` (`LargeMonoRect f c`), then the deterministic communication
complexity of `f` is at most `4 * (4 + ⌈log₂ r⌉ * (c + ⌈log₂ (2 * r + 1)⌉ + 1)) + 2`, where `r`
is the rank of the 0/1 matrix of `f` over the field `K`: a bound `O(c * log r + (log r) ^ 2)`.
This is conditional on the hypothesis; it is not the log-rank conjecture. -/
theorem nw_detCost {K : Type*} [Field K] [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (c : ℕ) (hf : LargeMonoRect f c) :
    detCost f ≤ 4 * (4 + Nat.clog 2 (commMatrix K f).rank *
      (c + Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1)) + 2 := by
  obtain ⟨p, hp, hl⟩ := nw_clog_leaves (K := K) f c hf
  exact (detCost_le_of_leaves f p hp).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hl) 2)

/-- The matrix of a function of one bit of each input has rank at most two. -/
theorem rank_of_bits_le {K : Type*} [Field K] [Finite Y] (F : Bool → Bool → Bool) (a : X → Bool)
    (b : Y → Bool) : (commMatrix K fun x y => F (a x) (b y)).rank ≤ 2 := by
  have h : (commMatrix K fun x y => F (a x) (b y)) =
      (Matrix.of fun (x : X) (β : Bool) => if a x = β then (1 : K) else 0) *
        (Matrix.of fun (β : Bool) (y : Y) => if F β (b y) then (1 : K) else 0) := by
    ext x y
    simp only [commMatrix, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_bool]
    by_cases ha : a x = true
    · simp [ha]
    · have ha' : a x = false := by simpa using ha
      simp [ha']
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp

/-- **Sanity check of the conditional theorem.** For a function of one bit of each input the
hypothesis holds with `c = 2` and the rank is at most `2`, so `nw_detCost` gives a bound that
does not depend on the sizes of `X` and `Y`. (The constant is far from optimal: the true cost is
at most `2`.) -/
theorem nw_detCost_of_bits [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (F : Bool → Bool → Bool) (a : X → Bool) (b : Y → Bool) :
    detCost (fun x y => F (a x) (b y)) ≤ 42 := by
  have h := nw_detCost (K := ℚ) _ 2 (largeMonoRect_of_bits F a b)
  have hr := rank_of_bits_le (K := ℚ) F a b
  have he : Nat.clog 2 (commMatrix ℚ fun x y => F (a x) (b y)).rank ≤ 1 :=
    Nat.clog_le_of_le_pow (by omega)
  have hL : Nat.clog 2 (2 * (commMatrix ℚ fun x y => F (a x) (b y)).rank + 1) ≤ 3 :=
    Nat.clog_le_of_le_pow (by omega)
  have hmul : Nat.clog 2 (commMatrix ℚ fun x y => F (a x) (b y)).rank *
      (2 + Nat.clog 2 (2 * (commMatrix ℚ fun x y => F (a x) (b y)).rank + 1) + 1) ≤ 1 * 6 :=
    Nat.mul_le_mul he (by omega)
  omega

/-! ## Equality needs exactly `n + 1` bits -/

/-- The number of leaves of a protocol that answer `true`. -/
def trueLeaves : Prot X Y Bool → ℕ
  | Prot.leaf b => if b then 1 else 0
  | Prot.alice _ l r => trueLeaves l + trueLeaves r
  | Prot.bob _ l r => trueLeaves l + trueLeaves r

/-- The number of leaves of a protocol that answer `false`. -/
def falseLeaves : Prot X Y Bool → ℕ
  | Prot.leaf b => if b then 0 else 1
  | Prot.alice _ l r => falseLeaves l + falseLeaves r
  | Prot.bob _ l r => falseLeaves l + falseLeaves r

/-- Every leaf answers `true` or `false`. -/
theorem trueLeaves_add_falseLeaves (p : Prot X Y Bool) :
    trueLeaves p + falseLeaves p = p.leaves := by
  induction p with
  | leaf b => cases b <;> simp [trueLeaves, falseLeaves, Prot.leaves]
  | alice f l r ihl ihr =>
    simp only [trueLeaves, falseLeaves, Prot.leaves]
    omega
  | bob g l r ihl ihr =>
    simp only [trueLeaves, falseLeaves, Prot.leaves]
    omega

/-- A protocol that answers `false` on some input has a leaf answering `false`. -/
theorem falseLeaves_pos (p : Prot X Y Bool) (x : X) (y : Y) (h : p.eval x y = false) :
    0 < falseLeaves p := by
  induction p with
  | leaf b =>
    have hb : b = false := h
    simp [falseLeaves, hb]
  | alice f l r ihl ihr =>
    simp only [falseLeaves]
    by_cases hf : f x = true
    · have := ihr (by simpa [Prot.eval, hf] using h)
      omega
    · have := ihl (by simpa [Prot.eval, hf] using h)
      omega
  | bob g l r ihl ihr =>
    simp only [falseLeaves]
    by_cases hg : g y = true
    · have := ihr (by simpa [Prot.eval, hg] using h)
      omega
    · have := ihl (by simpa [Prot.eval, hg] using h)
      omega

/-- **Rank counts only the `true` leaves.** The 0/1 matrix of the function computed by a
protocol has rank at most the number of leaves answering `true`. -/
theorem rank_le_trueLeaves {K : Type*} [Field K] [Fintype X] [Fintype Y] (p : Prot X Y Bool) :
    (commMatrix K p.eval).rank ≤ trueLeaves p := by
  classical
  induction p with
  | leaf b =>
    by_cases hb : b = true
    · have h : commMatrix K (Prot.leaf b : Prot X Y Bool).eval =
          Matrix.vecMulVec (fun _ : X => (1 : K)) (fun _ : Y => (1 : K)) := by
        ext x y
        simp [commMatrix, Prot.eval, Matrix.vecMulVec_apply, hb]
      rw [h]
      simpa [trueLeaves, hb] using
        Matrix.rank_vecMulVec_le (fun _ : X => (1 : K)) (fun _ : Y => (1 : K))
    · have h : commMatrix K (Prot.leaf b : Prot X Y Bool).eval = 0 := by
        ext x y
        simp [commMatrix, Prot.eval, hb]
      rw [h]
      simp
  | alice a l r ihl ihr =>
    have h : commMatrix K (Prot.alice a l r).eval =
        Matrix.diagonal (fun x => if a x then (1 : K) else 0) * commMatrix K r.eval +
          Matrix.diagonal (fun x => if a x then (0 : K) else 1) * commMatrix K l.eval := by
      ext x y
      simp only [commMatrix, Prot.eval, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul]
      by_cases ha : a x = true <;> simp [ha]
    rw [h, trueLeaves]
    have h₁ := Matrix.rank_mul_le_right
      (Matrix.diagonal (fun x => if a x then (1 : K) else 0)) (commMatrix K r.eval)
    have h₂ := Matrix.rank_mul_le_right
      (Matrix.diagonal (fun x => if a x then (0 : K) else 1)) (commMatrix K l.eval)
    have h₃ := CommRank.rank_add_le
      (Matrix.diagonal (fun x => if a x then (1 : K) else 0) * commMatrix K r.eval)
      (Matrix.diagonal (fun x => if a x then (0 : K) else 1) * commMatrix K l.eval)
    omega
  | bob b l r ihl ihr =>
    have h : commMatrix K (Prot.bob b l r).eval =
        commMatrix K r.eval * Matrix.diagonal (fun y => if b y then (1 : K) else 0) +
          commMatrix K l.eval * Matrix.diagonal (fun y => if b y then (0 : K) else 1) := by
      ext x y
      simp only [commMatrix, Prot.eval, Matrix.of_apply, Matrix.add_apply, Matrix.mul_diagonal]
      by_cases hb : b y = true <;> simp [hb]
    rw [h, trueLeaves]
    have h₁ := Matrix.rank_mul_le_left (commMatrix K r.eval)
      (Matrix.diagonal (fun y => if b y then (1 : K) else 0))
    have h₂ := Matrix.rank_mul_le_left (commMatrix K l.eval)
      (Matrix.diagonal (fun y => if b y then (0 : K) else 1))
    have h₃ := CommRank.rank_add_le
      (commMatrix K r.eval * Matrix.diagonal (fun y => if b y then (1 : K) else 0))
      (commMatrix K l.eval * Matrix.diagonal (fun y => if b y then (0 : K) else 1))
    omega

/-- A protocol for equality on a finite type with two different elements has at least `|X| + 1`
leaves: `|X|` leaves answering `true` (by rank) and at least one answering `false`. -/
theorem eqFn_leaves_succ [Fintype X] [DecidableEq X] (p : Prot X X Bool) (hp : p.eval = eqFn X)
    (x y : X) (hxy : x ≠ y) : Fintype.card X + 1 ≤ p.leaves := by
  have h₁ := rank_le_trueLeaves (K := ℚ) p
  rw [hp, rank_eqFn] at h₁
  have h₂ := falseLeaves_pos p x y (by rw [hp]; simp [eqFn, hxy])
  have h₃ := trueLeaves_add_falseLeaves p
  omega

/-- Every protocol for equality of two `n`-bit strings, `n ≥ 1`, has at least `2 ^ n + 1`
leaves and cost at least `n + 1`. -/
theorem eqFn_bits_cost (n : ℕ) (hn : 0 < n) (p : Prot (Fin n → Bool) (Fin n → Bool) Bool)
    (hp : p.eval = eqFn (Fin n → Bool)) : 2 ^ n + 1 ≤ p.leaves ∧ n + 1 ≤ p.cost := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
    simpa using congrFun h ⟨0, hn⟩
  have h := eqFn_leaves_succ p hp _ _ hne
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard] at h
  refine ⟨h, ?_⟩
  have hlt : 2 ^ n < 2 ^ p.cost := lt_of_lt_of_le (Nat.lt_of_succ_le h) p.leaves_le_two_pow_cost
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt)

/-- **Equality on `n` bits costs exactly `n + 1` bits**, for `n ≥ 1`. -/
theorem detCost_eqFn_bits_eq (n : ℕ) (hn : 0 < n) : detCost (eqFn (Fin n → Bool)) = n + 1 := by
  apply le_antisymm (detCost_le_bits n _)
  obtain ⟨p, hp, hc⟩ := exists_prot_cost_eq_detCost (eqFn (Fin n → Bool))
  rw [← hc]
  exact (eqFn_bits_cost n hn p hp).2

end PvsNP.ProtBalance
