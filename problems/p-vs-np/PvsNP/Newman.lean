import Mathlib
import PvsNP.Comm
import PvsNP.CommRank
import PvsNP.ProtBalance
import PvsNP.RandComm
import PvsNP.Derand

/-!
# Randomized communication: public versus private coins (Newman's theorem)

Two-party communication protocols (`PvsNP.Comm.Prot`) with random coins, in two flavours.

* A **public-coin** protocol with coin space `R` is a family `P : R → Prot X Y Bool`: both
  parties see the same coin value `r` and run the deterministic protocol `P r`.  Its cost is
  the largest cost of a `P r` (below: a hypothesis `∀ r, (P r).cost ≤ c`), and
  `PublicErr P f a b` says that on every input `(x, y)` at most a fraction `a / b` of the coin
  values give a wrong answer: `b * #{r | (P r).eval x y ≠ f x y} ≤ a * |R|`.
* A **private-coin** protocol is a single tree `Q : Prot (X × A) (Y × B) Bool`: Alice's
  messages depend on her input and her coins in `A`, Bob's on his input and his coins in `B`.
  `PrivateErr Q f a b` says that on every input at most a fraction `a / b` of the pairs of
  coin values give a wrong answer.

Probabilities are ratios of cardinalities of finite sets and every bound is an inequality
between natural numbers.  The error conditions are meant for nonempty coin spaces (for an empty
one they hold trivially): the theorems that start from a randomized protocol assume `Nonempty`,
and the protocols constructed here have nonempty coin spaces as soon as there is an input.

## Main results

* **The models are nested.** `privateErr_det`: a deterministic protocol is a private-coin
  protocol with error `0`.  `toPublic`, `toPublic_cost`, `publicErr_toPublic`: a private-coin
  protocol is a public-coin protocol with the same cost and error.
* **Part 1, a binomial tail by the union bound.** `heavy B t m` is the set of `t`-tuples with
  at least `m` coordinates in `B`.  `card_heavy_le`:
  `#heavy ≤ choose t m * |B| ^ m * |R| ^ (t - m)` (`card_heavy_le_two_pow`: with `2 ^ t`).
  `card_heavy_mul_pow_le`: if `c * |B| ≤ |R|` then `#heavy * c ^ m ≤ 2 ^ t * |R| ^ t`.
  `card_heavy_mul_two_pow_le` and `card_quarter_mul_two_pow_le`: if `64 * |B| ≤ |R|`, the
  tuples with at least a quarter of their coordinates in `B` satisfy
  `# * 2 ^ (t / 2) ≤ |R| ^ t`.
* **Part 2, Newman's theorem.** `exists_good_tuple_quarter`: if `P` has error at most `1 / 64`
  and `|X| * |Y| < 2 ^ (t / 2)`, one `t`-tuple `ρ` of coin values has, for every input, fewer
  than `t / 4` indices `i` with `P (ρ i)` wrong.  `newmanProt P ρ` is the explicit private-coin
  protocol (Alice's coin is `i : Fin t`, she sends it in binary, then both run `P (ρ i)`; Bob
  has no coins), with `newmanProt_eval` and `newmanProt_cost`.  `newman`: a private-coin
  protocol with error at most `1 / 4` and cost at most `c + ⌈log₂ t⌉`; `newman_of_card_le`:
  `t = 2 * N + 2` works when `|X| * |Y| ≤ 2 ^ N`.  `exists_good_tuple` and `newman_general` are
  the parametrized forms: public error `1 / e` and `|X| * |Y| * 2 ^ t < e ^ m` give private
  error below `m / t`.
* **Amplification by majority vote.** `majProt k P` runs `k` independent copies of `P` and
  takes the majority (`majProt_cost`: cost at most `k * c`).  `publicErr_majProt`: error
  `1 / 16` becomes `2 ^ (-k)` (using the count `Derand.card_misled_mul_two_pow_le`).
  `card_misled_mul_le_pow`, `publicErr_majProt_third`, `publicErr_majProt_65`: error `1 / 3`
  becomes `4 ^ k / (2 ^ ((k + 1) / 2) * 3 ^ k)`, which is at most `1 / 64` for `k = 65`.
  `newman_of_sixteenth`, `newman_of_third`: Newman's theorem from public error `1 / 16`
  (cost `6 * c + ⌈log₂ t⌉`) and from public error `1 / 3` (cost `65 * c + ⌈log₂ t⌉`).
* **Part 3, equality.** `eqPub n k` is the public-coin protocol with `k` random masks (Alice
  sends the `k` parities `RandComm.mask (r j) x`, Bob says whether his agree): cost `k + 1`
  (`eqPub_cost`), error at most `2 ^ (-k)` (`publicErr_eqPub`, from `RandComm.card_mask_ne`),
  and no error on equal strings (`eqPub_self`).  `eq_private`: a private-coin protocol with
  error at most `1 / 4` and cost at most `7 + ⌈log₂ (4 * n + 2)⌉`.  `eq_gap`: the deterministic
  cost of equality on `n` bits is exactly `n + 1` (`ProtBalance.detCost_eqFn_bits_eq`), while
  private coins need at most `⌊log₂ n⌋ + 10` bits.
* **Part 4, private coins cannot beat the logarithm.** `exists_leaf_decomposition`: the number
  of coin pairs on which `Q` accepts `(x, y)` is a sum over the leaves of products
  `u x i * w y i`.  `exists_row_classifier`: if `Q` has `L` leaves and error at most `1 / 4`,
  the row `f x` is determined by `L` numbers below `2 * L + 2`.  `detCost_le_of_private`: then
  `detCost f ≤ (c + 2) * 2 ^ c + 1`, where `c` is the cost of `Q`.  For equality:
  `eq_private_lower` (`n ≤ (c + 2) * 2 ^ c`) and `log_le_of_eq_private`
  (`⌊log₂ n⌋ ≤ 2 * c + 1`).  `eq_private_theta` collects the three facts about equality.

## Proof ideas

Part 1: a tuple with at least `m` coordinates in `B` has a set `J` of exactly `m` positions with
all coordinates in `B`; there are `choose t m` sets `J` and `|B| ^ m * |R| ^ (t - m)` tuples for
each (`Derand.card_forall_mem`).  Part 2: for a fixed input the tuples with a quarter of bad
coordinates are at most a `2 ^ (-t / 2)` fraction, so the union bound over the `|X| * |Y|`
inputs (`Derand.exists_forall_not_of_card_mul_lt`) leaves a tuple good for all inputs; then
the error of `newmanProt` on `(x, y)` is the fraction of bad indices.  Amplification from
`1 / 3`: the sum over all tuples of `2 ^ (number of bad coordinates)` is `(|R| + |B|) ^ k`, and
every tuple with a bad majority contributes at least `2 ^ ((k + 1) / 2)`.  Part 4: the inputs
and coins reaching a leaf form a rectangle, so its probability is a product of a number
depending on `x` and a number depending on `y`; rounding Alice's `L` numbers to precision
`1 / (2 * L + 1)` changes the acceptance probability by less than `1 / 2`, so two inputs of
Alice with the same rounded vector have the same row.  Alice sends the rounded vector and Bob
answers (`LogRank.exists_prot_of_classes`).

## What is not here

* Newman's theorem in its sharp form (error `ε + δ` for `O(log n + log (1 / δ))` additional
  bits) is not proved: that needs a Chernoff bound with additive deviation.  Here the error
  goes from `1 / 64` (or, after amplification, from `1 / 16` or `1 / 3`) to `1 / 4`, or, in
  `newman_general`, from `1 / e` to `m / t`.  The constants (`65` repetitions, `+ 10`) are not
  optimized.
* The lower bound of Part 4 is proved for error `1 / 4` only, and matches the upper bound for
  equality only up to a constant factor: `(⌊log₂ n⌋ - 1) / 2 ≤ c ≤ ⌊log₂ n⌋ + 10`.
* No lower bound for public-coin protocols and no distributional complexity are treated.

This file is about the two-party communication model only.  It says nothing about Turing
machines, about P versus BPP, or about P versus NP.
-/

open Finset

namespace PvsNP.Newman

open PvsNP.Comm PvsNP.CommRank PvsNP.LogRank

/-! ## The two randomized models -/

section Models

variable {X Y R A B : Type}

/-- The public-coin protocol `P` (one deterministic protocol for every value `r` of the shared
coins) computes `f` with error probability at most `a / b` on every input. -/
def PublicErr [Fintype R] (P : R → Prot X Y Bool) (f : X → Y → Bool) (a b : ℕ) : Prop :=
  ∀ x y, b * #{r | (P r).eval x y ≠ f x y} ≤ a * Fintype.card R

/-- The private-coin protocol `Q` (Alice sees `x` and her coins in `A`, Bob sees `y` and his
coins in `B`) computes `f` with error probability at most `a / b` on every input. -/
def PrivateErr [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool) (f : X → Y → Bool)
    (a b : ℕ) : Prop :=
  ∀ x y, b * #{ab : A × B | Q.eval (x, ab.1) (y, ab.2) ≠ f x y} ≤
    a * (Fintype.card A * Fintype.card B)

/-- A public-coin protocol with error at most `a / b` has error at most `a' / b'` whenever
`a / b ≤ a' / b'`. -/
theorem PublicErr.mono [Fintype R] {P : R → Prot X Y Bool} {f : X → Y → Bool} {a b a' b' : ℕ}
    (h : PublicErr P f a b) (hb : 0 < b) (hab : a * b' ≤ a' * b) : PublicErr P f a' b' := by
  intro x y
  refine Nat.le_of_mul_le_mul_right (c := b) ?_ hb
  calc b' * #{r | (P r).eval x y ≠ f x y} * b
      = b' * (b * #{r | (P r).eval x y ≠ f x y}) := by ring
    _ ≤ b' * (a * Fintype.card R) := Nat.mul_le_mul_left _ (h x y)
    _ = a * b' * Fintype.card R := by ring
    _ ≤ a' * b * Fintype.card R := Nat.mul_le_mul_right _ hab
    _ = a' * Fintype.card R * b := by ring

/-- Relabelling the inputs does not change the cost. -/
theorem comapProt_cost {X' Y' Z : Type} (u : X → X') (v : Y → Y') (p : Prot X' Y' Z) :
    (comapProt u v p).cost = p.cost := by
  induction p with
  | leaf z => rfl
  | alice a l r ihl ihr => simp [comapProt, Prot.cost, ihl, ihr]
  | bob b l r ihl ihr => simp [comapProt, Prot.cost, ihl, ihr]

/-- A deterministic protocol is a private-coin protocol that ignores its coins and never
errs. -/
theorem privateErr_det [Fintype A] [Fintype B] (p : Prot X Y Bool) :
    PrivateErr (comapProt Prod.fst Prod.fst p : Prot (X × A) (Y × B) Bool) p.eval 0 1 := by
  intro x y
  simp [comapProt_eval]

/-- A private-coin protocol read as a public-coin protocol: the shared coins are a pair of a
coin of Alice and a coin of Bob. -/
def toPublic (Q : Prot (X × A) (Y × B) Bool) (r : A × B) : Prot X Y Bool :=
  comapProt (fun x => (x, r.1)) (fun y => (y, r.2)) Q

/-- Reading a private-coin protocol as a public-coin protocol does not change the cost. -/
theorem toPublic_cost (Q : Prot (X × A) (Y × B) Bool) (r : A × B) :
    (toPublic Q r).cost = Q.cost :=
  comapProt_cost _ _ Q

/-- Reading a private-coin protocol as a public-coin protocol does not change the error. -/
theorem publicErr_toPublic [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool)
    (f : X → Y → Bool) (a b : ℕ) (h : PrivateErr Q f a b) : PublicErr (toPublic Q) f a b := by
  intro x y
  simpa [toPublic, comapProt_eval, Fintype.card_prod] using h x y

end Models

/-! ## Part 1: the binomial tail, by the union bound -/

section Tail

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The `t`-tuples with at least `m` coordinates in `B`. -/
def heavy (B : Finset R) (t m : ℕ) : Finset (Fin t → R) :=
  {ρ | m ≤ #{i | ρ i ∈ B}}

/-- Membership in `heavy B t m`, unfolded. -/
theorem mem_heavy {B : Finset R} {t m : ℕ} {ρ : Fin t → R} :
    ρ ∈ heavy B t m ↔ m ≤ #{i | ρ i ∈ B} := by
  simp [heavy]

/-- A heavy tuple has a set of exactly `m` positions whose coordinates all lie in `B`. -/
theorem heavy_subset_biUnion (B : Finset R) (t m : ℕ) :
    heavy B t m ⊆ (powersetCard m (univ : Finset (Fin t))).biUnion
      fun J => ({ρ : Fin t → R | ∀ i ∈ J, ρ i ∈ B} : Finset (Fin t → R)) := by
  intro ρ hρ
  rw [mem_heavy] at hρ
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hρ
  simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
  exact ⟨J, ⟨subset_univ _, hJc⟩, fun i hi => by simpa using hJ hi⟩

/-- **Binomial tail by the union bound.** The `t`-tuples with at least `m` coordinates in `B`
number at most `choose t m * |B| ^ m * |R| ^ (t - m)`. -/
theorem card_heavy_le (B : Finset R) (t m : ℕ) :
    #(heavy B t m) ≤ t.choose m * (#B ^ m * Fintype.card R ^ (t - m)) := by
  calc #(heavy B t m)
      ≤ #((powersetCard m (univ : Finset (Fin t))).biUnion
          fun J => ({ρ : Fin t → R | ∀ i ∈ J, ρ i ∈ B} : Finset (Fin t → R))) :=
        card_le_card (heavy_subset_biUnion B t m)
    _ ≤ ∑ J ∈ powersetCard m (univ : Finset (Fin t)),
          #{ρ : Fin t → R | ∀ i ∈ J, ρ i ∈ B} := card_biUnion_le
    _ = ∑ _J ∈ powersetCard m (univ : Finset (Fin t)),
          #B ^ m * Fintype.card R ^ (t - m) := by
        refine sum_congr rfl fun J hJ => ?_
        rw [Derand.card_forall_mem, (mem_powersetCard.1 hJ).2]
    _ = t.choose m * (#B ^ m * Fintype.card R ^ (t - m)) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The binomial tail with `choose t m` replaced by `2 ^ t`. -/
theorem card_heavy_le_two_pow (B : Finset R) (t m : ℕ) :
    #(heavy B t m) ≤ 2 ^ t * (#B ^ m * Fintype.card R ^ (t - m)) :=
  (card_heavy_le B t m).trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

/-- The binomial tail for a set of density at most `1 / c`: the heavy tuples are at most a
`2 ^ t / c ^ m` fraction of all tuples. -/
theorem card_heavy_mul_pow_le (B : Finset R) (t m c : ℕ) (hc : c * #B ≤ Fintype.card R) :
    #(heavy B t m) * c ^ m ≤ 2 ^ t * Fintype.card R ^ t := by
  rcases le_or_gt m t with hmt | hmt
  · calc #(heavy B t m) * c ^ m
        ≤ t.choose m * (#B ^ m * Fintype.card R ^ (t - m)) * c ^ m :=
          Nat.mul_le_mul_right _ (card_heavy_le B t m)
      _ = t.choose m * ((c * #B) ^ m * Fintype.card R ^ (t - m)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ t * (Fintype.card R ^ m * Fintype.card R ^ (t - m)) := by
          gcongr
          exact Nat.choose_le_two_pow _ _
      _ = 2 ^ t * Fintype.card R ^ t := by rw [← pow_add, Nat.add_sub_cancel' hmt]
  · have h := card_heavy_le B t m
    rw [Nat.choose_eq_zero_of_lt hmt, zero_mul] at h
    rw [Nat.le_zero.1 h, zero_mul]
    exact Nat.zero_le _

/-- `2 ^ (t / 2) * 2 ^ t ≤ 64 ^ m` as soon as `t ≤ 4 * m`. -/
theorem two_pow_mul_le_pow_64 {t m : ℕ} (hm : t ≤ 4 * m) : 2 ^ (t / 2) * 2 ^ t ≤ 64 ^ m := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- If `B` has density at most `1 / 64` and `m` is at least a quarter of `t`, the `t`-tuples
with at least `m` coordinates in `B` are at most a `2 ^ (-t / 2)` fraction of all tuples. -/
theorem card_heavy_mul_two_pow_le (B : Finset R) (t m : ℕ) (hB : 64 * #B ≤ Fintype.card R)
    (hm : t ≤ 4 * m) : #(heavy B t m) * 2 ^ (t / 2) ≤ Fintype.card R ^ t := by
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ t) ?_ (by positivity)
  calc #(heavy B t m) * 2 ^ (t / 2) * 2 ^ t = #(heavy B t m) * (2 ^ (t / 2) * 2 ^ t) := by ring
    _ ≤ #(heavy B t m) * 64 ^ m := Nat.mul_le_mul_left _ (two_pow_mul_le_pow_64 hm)
    _ ≤ 2 ^ t * Fintype.card R ^ t := card_heavy_mul_pow_le B t m 64 hB
    _ = Fintype.card R ^ t * 2 ^ t := mul_comm _ _

/-- If `B` has density at most `1 / 64`, the `t`-tuples with at least a quarter of their
coordinates in `B` are at most a `2 ^ (-t / 2)` fraction of all tuples. -/
theorem card_quarter_mul_two_pow_le (B : Finset R) (t : ℕ) (hB : 64 * #B ≤ Fintype.card R) :
    #{ρ : Fin t → R | t ≤ 4 * #{i | ρ i ∈ B}} * 2 ^ (t / 2) ≤ Fintype.card R ^ t := by
  have hsub : ({ρ : Fin t → R | t ≤ 4 * #{i | ρ i ∈ B}} : Finset (Fin t → R)) ⊆
      heavy B t ((t + 3) / 4) := by
    intro ρ hρ
    rw [mem_filter] at hρ
    rw [mem_heavy]
    omega
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
    (card_heavy_mul_two_pow_le B t _ hB (by omega))

end Tail

/-! ## Part 2: Newman's theorem -/

section Newman

variable {X Y Z R : Type}

/-- **Sampling the coins.** If the public-coin protocol `P` errs with probability at most
`1 / e` on every input and `|X| * |Y| * 2 ^ t < e ^ m`, then one fixed `t`-tuple `ρ` of coin
values has, for every input, fewer than `m` coordinates on which `P` errs. -/
theorem exists_good_tuple [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (e t m : ℕ) (hP : PublicErr P f 1 e)
    (hsize : Fintype.card X * Fintype.card Y * 2 ^ t < e ^ m) :
    ∃ ρ : Fin t → R, ∀ x y, #{i | (P (ρ i)).eval x y ≠ f x y} < m := by
  classical
  have hlt : ∀ xy : X × Y,
      #{ρ : Fin t → R | m ≤ #{i | (P (ρ i)).eval xy.1 xy.2 ≠ f xy.1 xy.2}} *
        Fintype.card (X × Y) < Fintype.card (Fin t → R) := by
    rintro ⟨x, y⟩
    have hh : ({ρ : Fin t → R | m ≤ #{i | (P (ρ i)).eval x y ≠ f x y}} : Finset _) =
        heavy ({r | (P r).eval x y ≠ f x y} : Finset R) t m := by
      ext ρ
      simp [mem_heavy]
    have hle := card_heavy_mul_pow_le ({r | (P r).eval x y ≠ f x y} : Finset R) t m e
      (by simpa using hP x y)
    rw [hh, Fintype.card_pi_const, Fintype.card_prod]
    rcases Nat.eq_zero_or_pos #(heavy ({r | (P r).eval x y ≠ f x y} : Finset R) t m) with
      h0 | hpos
    · rw [h0, zero_mul]
      exact pow_pos Fintype.card_pos t
    · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ t) ?_
      calc #(heavy ({r | (P r).eval x y ≠ f x y} : Finset R) t m) *
            (Fintype.card X * Fintype.card Y) * 2 ^ t
          = #(heavy ({r | (P r).eval x y ≠ f x y} : Finset R) t m) *
            (Fintype.card X * Fintype.card Y * 2 ^ t) := by ring
        _ < #(heavy ({r | (P r).eval x y ≠ f x y} : Finset R) t m) * e ^ m :=
          Nat.mul_lt_mul_of_pos_left hsize hpos
        _ ≤ 2 ^ t * Fintype.card R ^ t := hle
        _ = Fintype.card R ^ t * 2 ^ t := mul_comm _ _
  obtain ⟨ρ, hρ⟩ := Derand.exists_forall_not_of_card_mul_lt
    (fun (xy : X × Y) (ρ : Fin t → R) =>
      m ≤ #{i | (P (ρ i)).eval xy.1 xy.2 ≠ f xy.1 xy.2}) hlt
  exact ⟨ρ, fun x y => not_le.1 (hρ (x, y))⟩

/-- **Sampling the coins, error `1 / 64`.** If `P` errs with probability at most `1 / 64` on
every input and `|X| * |Y| < 2 ^ (t / 2)`, then one fixed `t`-tuple `ρ` of coin values has, for
every input, fewer than a quarter of its coordinates on which `P` errs. -/
theorem exists_good_tuple_quarter [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (t : ℕ) (hP : PublicErr P f 1 64)
    (ht : Fintype.card X * Fintype.card Y < 2 ^ (t / 2)) :
    ∃ ρ : Fin t → R, ∀ x y, 4 * #{i | (P (ρ i)).eval x y ≠ f x y} < t := by
  have hsize : Fintype.card X * Fintype.card Y * 2 ^ t < 64 ^ ((t + 3) / 4) :=
    (Nat.mul_lt_mul_of_pos_right ht (by positivity)).trans_le
      (two_pow_mul_le_pow_64 (by omega))
  obtain ⟨ρ, hρ⟩ := exists_good_tuple P f 64 t _ hP hsize
  exact ⟨ρ, fun x y => by have := hρ x y; omega⟩

/-- Alice announces the `k` low-order binary digits of the number `g x` (lowest first), after
which the parties run the protocol `S j`, where `j` is the number announced. -/
def select : ℕ → (X → ℕ) → (ℕ → Prot X Y Z) → Prot X Y Z
  | 0, _, S => S 0
  | k + 1, g, S => Prot.alice (fun x => decide (g x % 2 = 1))
      (select k (fun x => g x / 2) fun j => S (2 * j))
      (select k (fun x => g x / 2) fun j => S (2 * j + 1))

/-- If `g x` has at most `k` binary digits, `select k g S` runs `S (g x)` on `x`. -/
theorem select_eval (k : ℕ) (g : X → ℕ) (S : ℕ → Prot X Y Z) (x : X) (y : Y)
    (hg : g x < 2 ^ k) : (select k g S).eval x y = (S (g x)).eval x y := by
  induction k generalizing g S with
  | zero =>
    have h0 : g x = 0 := by simpa using hg
    simp [select, h0]
  | succ k ih =>
    have hg' : g x / 2 < 2 ^ k := by
      rw [pow_succ] at hg
      omega
    simp only [select, Prot.eval]
    by_cases h : g x % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
      rw [ih _ _ hg']
      congr 2
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ _ hg']
      congr 2
      omega

/-- Announcing `k` binary digits costs `k` bits on top of the protocols that follow. -/
theorem select_cost (k : ℕ) (g : X → ℕ) (S : ℕ → Prot X Y Z) (c : ℕ)
    (hS : ∀ j, (S j).cost ≤ c) : (select k g S).cost ≤ c + k := by
  induction k generalizing g S with
  | zero => simpa [select] using hS 0
  | succ k ih =>
    have h1 := ih (fun x => g x / 2) (fun j => S (2 * j)) fun j => hS _
    have h2 := ih (fun x => g x / 2) (fun j => S (2 * j + 1)) fun j => hS _
    simp only [select, Prot.cost]
    omega

/-- **Newman's private-coin protocol.** Alice's private coin is an index `i : Fin t`; she sends
`i` in binary (`⌈log₂ t⌉` bits) and then both parties run `P (ρ i)`.  Bob uses no coins. -/
def newmanProt {t : ℕ} (P : R → Prot X Y Bool) (ρ : Fin t → R) :
    Prot (X × Fin t) (Y × Unit) Bool :=
  select (Nat.clog 2 t) (fun xa : X × Fin t => (xa.2 : ℕ)) fun j =>
    if h : j < t then comapProt Prod.fst Prod.fst (P (ρ ⟨j, h⟩)) else Prot.leaf false

/-- With coin `i`, Newman's protocol answers what `P (ρ i)` answers. -/
theorem newmanProt_eval {t : ℕ} (P : R → Prot X Y Bool) (ρ : Fin t → R) (x : X) (i : Fin t)
    (y : Y) (u : Unit) : (newmanProt P ρ).eval (x, i) (y, u) = (P (ρ i)).eval x y := by
  have hi : (i : ℕ) < 2 ^ Nat.clog 2 t := i.isLt.trans_le (Nat.le_pow_clog (by norm_num) t)
  rw [newmanProt, select_eval _ (fun xa : X × Fin t => (xa.2 : ℕ)) _ (x, i) (y, u) hi]
  simp [comapProt_eval]

/-- Newman's protocol costs `⌈log₂ t⌉` bits more than the public-coin protocol. -/
theorem newmanProt_cost {t : ℕ} (P : R → Prot X Y Bool) (ρ : Fin t → R) (c : ℕ)
    (hc : ∀ r, (P r).cost ≤ c) : (newmanProt P ρ).cost ≤ c + Nat.clog 2 t := by
  refine select_cost _ _ _ c fun j => ?_
  by_cases h : j < t
  · simp only [h, ↓reduceDIte, comapProt_cost]
    exact hc _
  · simp [h, Prot.cost]

/-- The coins on which Newman's protocol errs correspond to the indices `i` for which `P (ρ i)`
errs. -/
theorem card_newmanProt_err {t : ℕ} (P : R → Prot X Y Bool) (ρ : Fin t → R)
    (f : X → Y → Bool) (x : X) (y : Y) :
    #{ab : Fin t × Unit | (newmanProt P ρ).eval (x, ab.1) (y, ab.2) ≠ f x y} =
      #{i | (P (ρ i)).eval x y ≠ f x y} := by
  refine card_bij (fun ab _ => ab.1) ?_ ?_ ?_
  · rintro ⟨i, u⟩ h
    simpa [newmanProt_eval] using h
  · rintro ⟨i, u⟩ _ ⟨i', u'⟩ _ h
    exact Prod.ext h rfl
  · intro i hi
    exact ⟨(i, ()), by simpa [newmanProt_eval] using hi, rfl⟩

/-- The error of Newman's protocol is the fraction of indices `i` for which `P (ρ i)` errs. -/
theorem privateErr_newmanProt {t : ℕ} (P : R → Prot X Y Bool) (ρ : Fin t → R)
    (f : X → Y → Bool) (a b : ℕ) (h : ∀ x y, b * #{i | (P (ρ i)).eval x y ≠ f x y} ≤ a * t) :
    PrivateErr (newmanProt P ρ) f a b := by
  intro x y
  rw [card_newmanProt_err]
  simpa using h x y

/-- **Newman's theorem, general form.** A public-coin protocol of cost `c` with error at most
`1 / e` gives, whenever `|X| * |Y| * 2 ^ t < e ^ m`, a private-coin protocol with error at most
`m / t` and cost at most `c + ⌈log₂ t⌉`, in which Alice has `t` coin values and Bob none.  (The
statement has content only for `t > 0`: Alice needs at least one coin value.) -/
theorem newman_general [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (c e t m : ℕ) (hP : PublicErr P f 1 e)
    (hc : ∀ r, (P r).cost ≤ c) (hsize : Fintype.card X * Fintype.card Y * 2 ^ t < e ^ m) :
    ∃ Q : Prot (X × Fin t) (Y × Unit) Bool,
      PrivateErr Q f m t ∧ Q.cost ≤ c + Nat.clog 2 t := by
  obtain ⟨ρ, hρ⟩ := exists_good_tuple P f e t m hP hsize
  refine ⟨newmanProt P ρ, privateErr_newmanProt P ρ f m t fun x y => ?_, newmanProt_cost P ρ c hc⟩
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (hρ x y).le

/-- **Newman's theorem.** A public-coin protocol of cost `c` with error at most `1 / 64` gives,
whenever `|X| * |Y| < 2 ^ (t / 2)`, a private-coin protocol with error at most `1 / 4` and cost
at most `c + ⌈log₂ t⌉`, in which Alice has `t` coin values and Bob none. -/
theorem newman [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (c t : ℕ) (hP : PublicErr P f 1 64)
    (hc : ∀ r, (P r).cost ≤ c) (ht : Fintype.card X * Fintype.card Y < 2 ^ (t / 2)) :
    ∃ Q : Prot (X × Fin t) (Y × Unit) Bool,
      PrivateErr Q f 1 4 ∧ Q.cost ≤ c + Nat.clog 2 t := by
  obtain ⟨ρ, hρ⟩ := exists_good_tuple_quarter P f t hP ht
  refine ⟨newmanProt P ρ, privateErr_newmanProt P ρ f 1 4 fun x y => ?_, newmanProt_cost P ρ c hc⟩
  have := hρ x y
  omega

/-- **Newman's theorem for inputs of `N` bits in total.** If `|X| * |Y| ≤ 2 ^ N`, then
`t = 2 * N + 2` coin values suffice: the private-coin protocol costs at most
`c + ⌈log₂ (2 * N + 2)⌉`. -/
theorem newman_of_card_le [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (c N : ℕ) (hP : PublicErr P f 1 64)
    (hc : ∀ r, (P r).cost ≤ c) (hN : Fintype.card X * Fintype.card Y ≤ 2 ^ N) :
    ∃ Q : Prot (X × Fin (2 * N + 2)) (Y × Unit) Bool,
      PrivateErr Q f 1 4 ∧ Q.cost ≤ c + Nat.clog 2 (2 * N + 2) := by
  refine newman P f c (2 * N + 2) hP hc (hN.trans_lt ?_)
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

end Newman

/-! ## Amplification by majority vote -/

section Amplify

variable {X Y Z W R : Type}

/-- Sequential composition: run `p`, then continue with `k z`, where `z` is the answer of
`p`. -/
def seqProt : Prot X Y Z → (Z → Prot X Y W) → Prot X Y W
  | Prot.leaf z, k => k z
  | Prot.alice a l r, k => Prot.alice a (seqProt l k) (seqProt r k)
  | Prot.bob b l r, k => Prot.bob b (seqProt l k) (seqProt r k)

/-- The composition answers what the continuation chosen by `p` answers. -/
theorem seqProt_eval (p : Prot X Y Z) (k : Z → Prot X Y W) (x : X) (y : Y) :
    (seqProt p k).eval x y = (k (p.eval x y)).eval x y := by
  induction p with
  | leaf z => rfl
  | alice a l r ihl ihr =>
    by_cases h : a x = true <;> simp [seqProt, Prot.eval, h, ihl, ihr]
  | bob b l r ihl ihr =>
    by_cases h : b y = true <;> simp [seqProt, Prot.eval, h, ihl, ihr]

/-- The composition costs at most the sum of the costs. -/
theorem seqProt_cost (p : Prot X Y Z) (k : Z → Prot X Y W) (c : ℕ) (hk : ∀ z, (k z).cost ≤ c) :
    (seqProt p k).cost ≤ p.cost + c := by
  induction p with
  | leaf z => simpa [seqProt, Prot.cost] using hk z
  | alice a l r ihl ihr =>
    simp only [seqProt, Prot.cost]
    omega
  | bob b l r ihl ihr =>
    simp only [seqProt, Prot.cost]
    omega

/-- Run the `k` protocols `ps 0, …, ps (k - 1)` one after another and answer `g j`, where `j`
is the number of them that accept. -/
def countProt : (k : ℕ) → (Fin k → Prot X Y Bool) → (ℕ → Bool) → Prot X Y Bool
  | 0, _, g => Prot.leaf (g 0)
  | k + 1, ps, g =>
    seqProt (ps 0) fun b => countProt k (fun i => ps i.succ) fun j => g (j + b.toNat)

/-- `countProt k ps g` answers `g` of the number of accepting protocols. -/
theorem countProt_eval (k : ℕ) (ps : Fin k → Prot X Y Bool) (g : ℕ → Bool) (x : X) (y : Y) :
    (countProt k ps g).eval x y = g #{i | (ps i).eval x y = true} := by
  induction k generalizing g with
  | zero => simp [countProt, Prot.eval]
  | succ k ih =>
    simp only [countProt, seqProt_eval, ih]
    rw [Fin.card_filter_univ_succ]
    by_cases h : (ps 0).eval x y = true <;> simp [h]

/-- `countProt k ps g` costs at most `k` times the cost of the protocols it runs. -/
theorem countProt_cost (k : ℕ) (ps : Fin k → Prot X Y Bool) (g : ℕ → Bool) (c : ℕ)
    (hc : ∀ i, (ps i).cost ≤ c) : (countProt k ps g).cost ≤ k * c := by
  induction k generalizing g with
  | zero => simp [countProt, Prot.cost]
  | succ k ih =>
    have h := seqProt_cost (ps 0)
      (fun b => countProt k (fun i => ps i.succ) fun j => g (j + b.toNat)) (k * c)
      fun b => ih _ _ fun i => hc _
    have h0 := hc 0
    simp only [countProt]
    rw [Nat.succ_mul]
    omega

/-- The majority protocol: the shared coins are a `k`-tuple `ρ` of coin values of `P`; the
parties run `P (ρ 0), …, P (ρ (k - 1))` and accept when more than half of the runs accept. -/
def majProt (k : ℕ) (P : R → Prot X Y Bool) (ρ : Fin k → R) : Prot X Y Bool :=
  countProt k (fun i => P (ρ i)) fun j => decide (k < 2 * j)

/-- The majority protocol costs at most `k` times the cost of `P`. -/
theorem majProt_cost (k : ℕ) (P : R → Prot X Y Bool) (ρ : Fin k → R) (c : ℕ)
    (hc : ∀ r, (P r).cost ≤ c) : (majProt k P ρ).cost ≤ k * c :=
  countProt_cost k _ _ c fun _ => hc _

/-- If the majority vote errs on `(x, y)`, at least half of the `k` runs err on `(x, y)`. -/
theorem majProt_err_subset [Fintype R] [DecidableEq R] (k : ℕ) (P : R → Prot X Y Bool)
    (f : X → Y → Bool) (x : X) (y : Y) :
    ({ρ | (majProt k P ρ).eval x y ≠ f x y} : Finset (Fin k → R)) ⊆
      Derand.misled ({r | (P r).eval x y ≠ f x y} : Finset R) k := by
  intro ρ hρ
  rw [mem_filter, majProt, countProt_eval] at hρ
  have hρ' := hρ.2
  rw [Derand.mem_misled]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => (P (ρ i)).eval x y = true)
  rw [card_univ, Fintype.card_fin] at hsum
  by_cases hf : f x y = true
  · have hlt : ¬ k < 2 * #{i | (P (ρ i)).eval x y = true} := by
      simpa [hf] using hρ'
    simp only [hf, mem_filter, mem_univ, true_and, ne_eq]
    omega
  · rw [Bool.not_eq_true] at hf
    have hlt : k < 2 * #{i | (P (ρ i)).eval x y = true} := by
      simpa [hf] using hρ'
    simp only [hf, mem_filter, mem_univ, true_and, ne_eq, Bool.not_eq_false]
    omega

/-- **Amplification from `1 / 16`.** If the public-coin protocol `P` errs with probability at
most `1 / 16`, the majority vote over `k` independent runs errs with probability at most
`2 ^ (-k)`. -/
theorem publicErr_majProt [Fintype R] (k : ℕ) (P : R → Prot X Y Bool) (f : X → Y → Bool)
    (hP : PublicErr P f 1 16) : PublicErr (majProt k P) f 1 (2 ^ k) := by
  classical
  intro x y
  have h := Derand.card_misled_mul_two_pow_le ({r | (P r).eval x y ≠ f x y} : Finset R) k
    (by simpa using hP x y)
  rw [Fintype.card_pi_const, one_mul, mul_comm]
  exact (Nat.mul_le_mul_right _ (card_le_card (majProt_err_subset k P f x y))).trans h

/-- **Newman's theorem from error `1 / 16`.** A public-coin protocol of cost `c` with error at
most `1 / 16` gives, whenever `|X| * |Y| < 2 ^ (t / 2)`, a private-coin protocol with error at
most `1 / 4` and cost at most `6 * c + ⌈log₂ t⌉`. -/
theorem newman_of_sixteenth [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (c t : ℕ) (hP : PublicErr P f 1 16)
    (hc : ∀ r, (P r).cost ≤ c) (ht : Fintype.card X * Fintype.card Y < 2 ^ (t / 2)) :
    ∃ Q : Prot (X × Fin t) (Y × Unit) Bool,
      PrivateErr Q f 1 4 ∧ Q.cost ≤ 6 * c + Nat.clog 2 t :=
  newman (majProt 6 P) f (6 * c) t (publicErr_majProt 6 P f hP)
    (fun ρ => majProt_cost 6 P ρ c hc) ht

/-- A weighted count of all `k`-tuples: weight `2` for every coordinate in `B`. -/
theorem sum_two_pow_card [Fintype R] [DecidableEq R] (B : Finset R) (k : ℕ) :
    ∑ ρ : Fin k → R, 2 ^ #{i | ρ i ∈ B} = (Fintype.card R + #B) ^ k := by
  have h1 : ∀ ρ : Fin k → R, (2 : ℕ) ^ #{i | ρ i ∈ B} = ∏ i, (if ρ i ∈ B then 2 else 1) := by
    intro ρ
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have h2 : ∑ r : R, (if r ∈ B then 2 else 1) = Fintype.card R + #B := by
    have h3 : ∀ r : R, (if r ∈ B then 2 else 1) = 1 + (if r ∈ B then 1 else 0) := by
      intro r
      split_ifs <;> rfl
    simp only [h3, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, sum_boole]
    simp
  calc ∑ ρ : Fin k → R, 2 ^ #{i | ρ i ∈ B}
      = ∑ ρ : Fin k → R, ∏ i, (if ρ i ∈ B then 2 else 1) := sum_congr rfl fun ρ _ => h1 ρ
    _ = ∏ _i : Fin k, ∑ r : R, (if r ∈ B then 2 else 1) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = (Fintype.card R + #B) ^ k := by rw [prod_const, h2, card_univ, Fintype.card_fin]

/-- **A Chernoff-type count.** The `k`-tuples with at least half of their coordinates in `B`
number at most `(|R| + |B|) ^ k / 2 ^ ((k + 1) / 2)`. -/
theorem card_misled_mul_le_pow [Fintype R] [DecidableEq R] (B : Finset R) (k : ℕ) :
    #(Derand.misled B k) * 2 ^ ((k + 1) / 2) ≤ (Fintype.card R + #B) ^ k := by
  rw [← sum_two_pow_card B k]
  calc #(Derand.misled B k) * 2 ^ ((k + 1) / 2)
      = ∑ _ρ ∈ Derand.misled B k, 2 ^ ((k + 1) / 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ ρ ∈ Derand.misled B k, 2 ^ #{i | ρ i ∈ B} :=
        sum_le_sum fun ρ hρ => Nat.pow_le_pow_right (by norm_num) (by
          have := Derand.mem_misled.1 hρ
          omega)
    _ ≤ ∑ ρ : Fin k → R, 2 ^ #{i | ρ i ∈ B} := sum_le_sum_of_subset (subset_univ _)

/-- If `B` has density at most `1 / 3`, the `k`-tuples with at least half of their coordinates
in `B` are at most a `4 ^ k / (2 ^ ((k + 1) / 2) * 3 ^ k)` fraction of all tuples; this is at
most `(8 / 9) ^ (k / 2)`. -/
theorem card_misled_third [Fintype R] [DecidableEq R] (B : Finset R) (k : ℕ)
    (hB : 3 * #B ≤ Fintype.card R) :
    #(Derand.misled B k) * (2 ^ ((k + 1) / 2) * 3 ^ k) ≤ 4 ^ k * Fintype.card R ^ k := by
  calc #(Derand.misled B k) * (2 ^ ((k + 1) / 2) * 3 ^ k)
      = #(Derand.misled B k) * 2 ^ ((k + 1) / 2) * 3 ^ k := by ring
    _ ≤ (Fintype.card R + #B) ^ k * 3 ^ k := Nat.mul_le_mul_right _ (card_misled_mul_le_pow B k)
    _ = (3 * (Fintype.card R + #B)) ^ k := by
        rw [mul_pow]
        ring
    _ ≤ (4 * Fintype.card R) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 4 ^ k * Fintype.card R ^ k := mul_pow _ _ _

/-- **Amplification from `1 / 3`.** If the public-coin protocol `P` errs with probability at
most `1 / 3`, the majority vote over `k` independent runs errs with probability at most
`4 ^ k / (2 ^ ((k + 1) / 2) * 3 ^ k)`. -/
theorem publicErr_majProt_third [Fintype R] (k : ℕ) (P : R → Prot X Y Bool) (f : X → Y → Bool)
    (hP : PublicErr P f 1 3) :
    PublicErr (majProt k P) f (4 ^ k) (2 ^ ((k + 1) / 2) * 3 ^ k) := by
  classical
  intro x y
  have h := card_misled_third ({r | (P r).eval x y ≠ f x y} : Finset R) k
    (by simpa using hP x y)
  rw [Fintype.card_pi_const, mul_comm]
  exact (Nat.mul_le_mul_right _ (card_le_card (majProt_err_subset k P f x y))).trans h

/-- **Amplification from `1 / 3` to `1 / 64`.** The majority vote over `65` independent runs of
a public-coin protocol with error at most `1 / 3` has error at most `1 / 64`. -/
theorem publicErr_majProt_65 [Fintype R] (P : R → Prot X Y Bool) (f : X → Y → Bool)
    (hP : PublicErr P f 1 3) : PublicErr (majProt 65 P) f 1 64 :=
  (publicErr_majProt_third 65 P f hP).mono (by positivity) (by norm_num)

/-- **Newman's theorem from error `1 / 3`.** A public-coin protocol of cost `c` with error at
most `1 / 3` gives, whenever `|X| * |Y| < 2 ^ (t / 2)`, a private-coin protocol with error at
most `1 / 4` and cost at most `65 * c + ⌈log₂ t⌉`. -/
theorem newman_of_third [Fintype X] [Fintype Y] [Fintype R] [Nonempty R]
    (P : R → Prot X Y Bool) (f : X → Y → Bool) (c t : ℕ) (hP : PublicErr P f 1 3)
    (hc : ∀ r, (P r).cost ≤ c) (ht : Fintype.card X * Fintype.card Y < 2 ^ (t / 2)) :
    ∃ Q : Prot (X × Fin t) (Y × Unit) Bool,
      PrivateErr Q f 1 4 ∧ Q.cost ≤ 65 * c + Nat.clog 2 t :=
  newman (majProt 65 P) f (65 * c) t (publicErr_majProt_65 P f hP)
    (fun ρ => majProt_cost 65 P ρ c hc) ht

end Amplify

/-! ## Part 3: equality -/

section Equality

open PvsNP.RandComm

/-- The fingerprint protocol for equality with `k` masks `r 0, …, r (k - 1)`: Alice sends the
`k` parities `mask (r j) x`, then Bob says whether they all agree with his parities
`mask (r j) y`.  The predicate `ok` records what Bob has checked so far. -/
def eqTree {n : ℕ} : (k : ℕ) → (Fin k → Fin n → Bool) → ((Fin n → Bool) → Bool) →
    Prot (Fin n → Bool) (Fin n → Bool) Bool
  | 0, _, ok => Prot.bob ok (Prot.leaf false) (Prot.leaf true)
  | k + 1, r, ok => Prot.alice (fun x => mask (r 0) x)
      (eqTree k (fun j => r j.succ) fun y => ok y && !mask (r 0) y)
      (eqTree k (fun j => r j.succ) fun y => ok y && mask (r 0) y)

/-- `eqTree k r ok` accepts exactly when `ok y` holds and all `k` parities agree. -/
theorem eqTree_eval {n : ℕ} (k : ℕ) (r : Fin k → Fin n → Bool) (ok : (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) :
    (eqTree k r ok).eval x y = true ↔ ok y = true ∧ ∀ j, mask (r j) x = mask (r j) y := by
  induction k generalizing ok with
  | zero => simp [eqTree, Prot.eval]
  | succ k ih =>
    simp only [eqTree, Prot.eval]
    rw [Fin.forall_fin_succ]
    by_cases h : mask (r 0) x = true
    · simp only [h, ↓reduceIte]
      rw [ih]
      simp [and_assoc]
    · rw [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [and_assoc]

/-- `eqTree k r ok` exchanges `k + 1` bits. -/
theorem eqTree_cost {n : ℕ} (k : ℕ) (r : Fin k → Fin n → Bool) (ok : (Fin n → Bool) → Bool) :
    (eqTree k r ok).cost = k + 1 := by
  induction k generalizing ok with
  | zero => simp [eqTree, Prot.cost]
  | succ k ih => simp [eqTree, Prot.cost, ih]

/-- The public-coin protocol for equality of `n`-bit strings: the shared coins are `k` masks. -/
def eqPub (n k : ℕ) (r : Fin k → Fin n → Bool) : Prot (Fin n → Bool) (Fin n → Bool) Bool :=
  eqTree k r fun _ => true

/-- `eqPub n k r` accepts exactly when all `k` parities agree. -/
theorem eqPub_eval (n k : ℕ) (r : Fin k → Fin n → Bool) (x y : Fin n → Bool) :
    (eqPub n k r).eval x y = true ↔ ∀ j, mask (r j) x = mask (r j) y := by
  simp [eqPub, eqTree_eval]

/-- `eqPub n k r` exchanges `k + 1` bits. -/
theorem eqPub_cost (n k : ℕ) (r : Fin k → Fin n → Bool) : (eqPub n k r).cost = k + 1 :=
  eqTree_cost k r _

/-- One-sided error: on equal strings `eqPub` accepts for every value of the coins. -/
theorem eqPub_self (n k : ℕ) (r : Fin k → Fin n → Bool) (x : Fin n → Bool) :
    (eqPub n k r).eval x x = true :=
  (eqPub_eval n k r x x).2 fun _ => rfl

/-- **Public-coin equality.** With `k` shared masks the protocol `eqPub n k`, of cost `k + 1`,
errs with probability at most `2 ^ (-k)` on every input. -/
theorem publicErr_eqPub (n k : ℕ) : PublicErr (eqPub n k) (eqFn (Fin n → Bool)) 1 (2 ^ k) := by
  classical
  intro x y
  by_cases hxy : x = y
  · subst hxy
    have hempty : ({r | (eqPub n k r).eval x x ≠ eqFn (Fin n → Bool) x x} :
        Finset (Fin k → Fin n → Bool)) = ∅ := by
      ext r
      simp [eqPub_self, eqFn]
    rw [hempty]
    simp
  · have hG := card_mask_ne x y hxy
    have hset : ({r | (eqPub n k r).eval x y ≠ eqFn (Fin n → Bool) x y} :
        Finset (Fin k → Fin n → Bool)) =
        Fintype.piFinset fun _ : Fin k =>
          ({s | mask s x = mask s y} : Finset (Fin n → Bool)) := by
      ext r
      simp [eqFn, hxy, eqPub_eval, Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset]
    simp only [prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow, hG, one_mul]
    simp [Fintype.card_pi]

/-- **Private-coin equality.** Equality of `n`-bit strings has a private-coin protocol with
error at most `1 / 4` and cost at most `7 + ⌈log₂ (4 * n + 2)⌉`: Alice has `4 * n + 2` coin
values and Bob none. -/
theorem eq_private (n : ℕ) :
    ∃ Q : Prot ((Fin n → Bool) × Fin (4 * n + 2)) ((Fin n → Bool) × Unit) Bool,
      PrivateErr Q (eqFn (Fin n → Bool)) 1 4 ∧ Q.cost ≤ 7 + Nat.clog 2 (4 * n + 2) := by
  refine newman (eqPub n 6) (eqFn (Fin n → Bool)) 7 (4 * n + 2) (publicErr_eqPub n 6)
    (fun r => (eqPub_cost n 6 r).le) ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The general form `newman_general` applies to equality as well: with `4 * n + 2` coin values
the error is below `(n + 1) / (4 * n + 2)`. -/
example (n : ℕ) :
    ∃ Q : Prot ((Fin n → Bool) × Fin (4 * n + 2)) ((Fin n → Bool) × Unit) Bool,
      PrivateErr Q (eqFn (Fin n → Bool)) (n + 1) (4 * n + 2) ∧
        Q.cost ≤ 7 + Nat.clog 2 (4 * n + 2) := by
  refine newman_general (eqPub n 6) (eqFn (Fin n → Bool)) 7 64 (4 * n + 2) (n + 1)
    (publicErr_eqPub n 6) (fun r => (eqPub_cost n 6 r).le) ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The hypothesis of `newman_of_third` is satisfiable: two masks give error `1 / 4 ≤ 1 / 3`. -/
example (n : ℕ) : PublicErr (eqPub n 2) (eqFn (Fin n → Bool)) 1 3 :=
  (publicErr_eqPub n 2).mono (by positivity) (by norm_num)

/-- `⌈log₂ (4 * n + 2)⌉ ≤ ⌊log₂ n⌋ + 3`. -/
theorem clog_le_log_add_three (n : ℕ) : Nat.clog 2 (4 * n + 2) ≤ Nat.log 2 n + 3 := by
  apply Nat.clog_le_of_le_pow
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have h1 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by ring
  have h3 : 2 ^ (Nat.log 2 n + 3) = 8 * 2 ^ Nat.log 2 n := by ring
  rw [Nat.succ_eq_add_one, h1] at h
  rw [h3]
  omega

/-- **Deterministic versus private-coin randomized communication for equality.** For `n`-bit
strings the deterministic cost is exactly `n + 1`, while a private-coin protocol with error at
most `1 / 4` exchanges at most `⌊log₂ n⌋ + 10` bits: an exponential gap. -/
theorem eq_gap (n : ℕ) (hn : 0 < n) :
    detCost (eqFn (Fin n → Bool)) = n + 1 ∧
      ∃ Q : Prot ((Fin n → Bool) × Fin (4 * n + 2)) ((Fin n → Bool) × Unit) Bool,
        PrivateErr Q (eqFn (Fin n → Bool)) 1 4 ∧ Q.cost ≤ Nat.log 2 n + 10 := by
  obtain ⟨Q, hQ, hcost⟩ := eq_private n
  have h := clog_le_log_add_three n
  exact ⟨ProtBalance.detCost_eqFn_bits_eq n hn, Q, hQ, by omega⟩

end Equality

/-! ## Part 4: private coins cannot beat the logarithm -/

section Lower

variable {X Y Z A B : Type}

/-- Counting the points that satisfy a predicate defined by cases: split along the condition. -/
theorem card_filter_cond {α : Type*} (s : Finset α) (c : α → Bool) (p p₀ p₁ : α → Prop)
    [DecidablePred p] [DecidablePred p₀] [DecidablePred p₁]
    (h : ∀ a, p a ↔ if c a = true then p₁ a else p₀ a) :
    #{a ∈ s | p a} = #{a ∈ s | c a = false ∧ p₀ a} + #{a ∈ s | c a = true ∧ p₁ a} := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_filter, mem_union, h a]
    by_cases hc : c a = true <;> simp [hc]
  · rw [disjoint_filter]
    intro a _ h1 h2
    rw [h2.1] at h1
    exact Bool.noConfusion h1.1

/-- **Leaves are products.** For coin sets `SA x` of Alice and `SB y` of Bob, the number of coin
pairs in `SA x ×ˢ SB y` on which `Q` accepts `(x, y)` is a sum over the leaves of `Q` of
products `u x i * w y i` of a number of coins of Alice and a number of coins of Bob. -/
theorem exists_leaf_decomposition [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool) :
    ∀ (SA : X → Finset A) (SB : Y → Finset B),
      ∃ (ι : Type) (_ : Fintype ι) (u : X → ι → ℕ) (w : Y → ι → ℕ),
        Fintype.card ι = Q.leaves ∧ (∀ x i, u x i ≤ #(SA x)) ∧ (∀ y i, w y i ≤ #(SB y)) ∧
          ∀ x y, #{ab ∈ SA x ×ˢ SB y | Q.eval (x, ab.1) (y, ab.2) = true} =
            ∑ i, u x i * w y i := by
  induction Q with
  | leaf z =>
    intro SA SB
    refine ⟨Unit, inferInstance, fun x _ => #(SA x), fun y _ => if z then #(SB y) else 0,
      by simp [Prot.leaves], fun x _ => le_rfl, fun y _ => by split_ifs <;> simp,
      fun x y => ?_⟩
    cases z <;> simp [Prot.eval, card_product]
  | alice g l r ihl ihr =>
    intro SA SB
    obtain ⟨ι₀, _, u₀, w₀, hc₀, hu₀, hw₀, h₀⟩ :=
      ihl (fun x => {a ∈ SA x | g (x, a) = false}) SB
    obtain ⟨ι₁, _, u₁, w₁, hc₁, hu₁, hw₁, h₁⟩ :=
      ihr (fun x => {a ∈ SA x | g (x, a) = true}) SB
    refine ⟨ι₀ ⊕ ι₁, inferInstance, fun x => Sum.elim (u₀ x) (u₁ x),
      fun y => Sum.elim (w₀ y) (w₁ y), by simp [Prot.leaves, hc₀, hc₁], ?_, ?_, fun x y => ?_⟩
    · rintro x (i | i)
      · exact (hu₀ x i).trans (card_filter_le _ _)
      · exact (hu₁ x i).trans (card_filter_le _ _)
    · rintro y (i | i)
      · exact hw₀ y i
      · exact hw₁ y i
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← h₀ x y, ← h₁ x y, card_filter_cond (SA x ×ˢ SB y) (fun ab => g (x, ab.1))
        (fun ab => (Prot.alice g l r).eval (x, ab.1) (y, ab.2) = true)
        (fun ab => l.eval (x, ab.1) (y, ab.2) = true)
        (fun ab => r.eval (x, ab.1) (y, ab.2) = true)
        (fun ab => by by_cases hg : g (x, ab.1) = true <;> simp [Prot.eval, hg])]
      congr 2
      · ext ⟨a, b⟩
        simp only [mem_filter, mem_product]
        tauto
      · ext ⟨a, b⟩
        simp only [mem_filter, mem_product]
        tauto
  | bob g l r ihl ihr =>
    intro SA SB
    obtain ⟨ι₀, _, u₀, w₀, hc₀, hu₀, hw₀, h₀⟩ :=
      ihl SA (fun y => {b ∈ SB y | g (y, b) = false})
    obtain ⟨ι₁, _, u₁, w₁, hc₁, hu₁, hw₁, h₁⟩ :=
      ihr SA (fun y => {b ∈ SB y | g (y, b) = true})
    refine ⟨ι₀ ⊕ ι₁, inferInstance, fun x => Sum.elim (u₀ x) (u₁ x),
      fun y => Sum.elim (w₀ y) (w₁ y), by simp [Prot.leaves, hc₀, hc₁], ?_, ?_, fun x y => ?_⟩
    · rintro x (i | i)
      · exact hu₀ x i
      · exact hu₁ x i
    · rintro y (i | i)
      · exact (hw₀ y i).trans (card_filter_le _ _)
      · exact (hw₁ y i).trans (card_filter_le _ _)
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← h₀ x y, ← h₁ x y, card_filter_cond (SA x ×ˢ SB y) (fun ab => g (y, ab.2))
        (fun ab => (Prot.bob g l r).eval (x, ab.1) (y, ab.2) = true)
        (fun ab => l.eval (x, ab.1) (y, ab.2) = true)
        (fun ab => r.eval (x, ab.1) (y, ab.2) = true)
        (fun ab => by by_cases hg : g (y, ab.2) = true <;> simp [Prot.eval, hg])]
      congr 2
      · ext ⟨a, b⟩
        simp only [mem_filter, mem_product]
        tauto
      · ext ⟨a, b⟩
        simp only [mem_filter, mem_product]
        tauto

/-- The number of coin pairs on which the private-coin protocol `Q` accepts `(x, y)`. -/
def acc [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool) (x : X) (y : Y) : ℕ :=
  #{ab : A × B | Q.eval (x, ab.1) (y, ab.2) = true}

/-- The acceptance count is a sum over the leaves of products `u x i * w y i`, with
`u x i ≤ |A|` and `w y i ≤ |B|`. -/
theorem exists_acc_decomposition [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool) :
    ∃ (ι : Type) (_ : Fintype ι) (u : X → ι → ℕ) (w : Y → ι → ℕ),
      Fintype.card ι = Q.leaves ∧ (∀ x i, u x i ≤ Fintype.card A) ∧
        (∀ y i, w y i ≤ Fintype.card B) ∧ ∀ x y, acc Q x y = ∑ i, u x i * w y i := by
  obtain ⟨ι, inst, u, w, hc, hu, hw, h⟩ :=
    exists_leaf_decomposition Q (fun _ => univ) (fun _ => univ)
  refine ⟨ι, inst, u, w, hc, by simpa using hu, by simpa using hw, fun x y => ?_⟩
  rw [← h x y, acc, univ_product_univ]

/-- Where `f` is true, a protocol with error at most `1 / 4` accepts on at least three
quarters of the coin pairs. -/
theorem acc_of_true [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool) (f : X → Y → Bool)
    (hQ : PrivateErr Q f 1 4) (x : X) (y : Y) (h : f x y = true) :
    3 * (Fintype.card A * Fintype.card B) ≤ 4 * acc Q x y := by
  have h1 := hQ x y
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (A × B)))
    (fun ab => Q.eval (x, ab.1) (y, ab.2) = true)
  rw [card_univ, Fintype.card_prod] at h2
  rw [h] at h1
  simp only [ne_eq] at h1
  unfold acc
  omega

/-- Where `f` is false, a protocol with error at most `1 / 4` accepts on at most a quarter of
the coin pairs. -/
theorem acc_of_false [Fintype A] [Fintype B] (Q : Prot (X × A) (Y × B) Bool)
    (f : X → Y → Bool) (hQ : PrivateErr Q f 1 4) (x : X) (y : Y) (h : f x y = false) :
    4 * acc Q x y ≤ Fintype.card A * Fintype.card B := by
  have h1 := hQ x y
  rw [h] at h1
  simpa [acc] using h1

/-- If the vectors `u` and `u'` agree after rounding to multiples of `M / K`, the sums
`∑ i, u i * w i` and `∑ i, u' i * w i` differ by at most `|ι| * M * Bc / K`. -/
theorem mul_sum_le_of_div_eq {ι : Type} [Fintype ι] (K M Bc : ℕ) (hM : 0 < M)
    (u u' w : ι → ℕ) (hw : ∀ i, w i ≤ Bc) (h : ∀ i, u i * K / M = u' i * K / M) :
    K * ∑ i, u i * w i ≤ K * ∑ i, u' i * w i + Fintype.card ι * (M * Bc) := by
  have hi : ∀ i, K * (u i * w i) ≤ K * (u' i * w i) + M * Bc := by
    intro i
    have h1 : u i * K ≤ u' i * K + M := by
      have a1 := Nat.div_mul_le_self (u' i * K) M
      have a2 := Nat.lt_div_mul_add (a := u i * K) hM
      rw [h i] at a2
      omega
    calc K * (u i * w i) = (u i * K) * w i := by ring
      _ ≤ (u' i * K + M) * w i := Nat.mul_le_mul_right _ h1
      _ = K * (u' i * w i) + M * w i := by ring
      _ ≤ K * (u' i * w i) + M * Bc := by
        gcongr
        exact hw i
  calc K * ∑ i, u i * w i = ∑ i, K * (u i * w i) := mul_sum _ _ _
    _ ≤ ∑ i, (K * (u' i * w i) + M * Bc) := sum_le_sum fun i _ => hi i
    _ = K * ∑ i, u' i * w i + Fintype.card ι * (M * Bc) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]

/-- **Few rows.** If the private-coin protocol `Q`, with `L` leaves, computes `f` with error at
most `1 / 4`, then the row `f x` is determined by a vector of `L` numbers below `2 * L + 2`:
Alice's `L` leaf probabilities, rounded. -/
theorem exists_row_classifier [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Prot (X × A) (Y × B) Bool) (f : X → Y → Bool) (hQ : PrivateErr Q f 1 4) :
    ∃ (ι : Type) (_ : Fintype ι) (β : X → ι → Fin (2 * Q.leaves + 2)),
      Fintype.card ι = Q.leaves ∧ ∀ x x', β x = β x' → f x = f x' := by
  obtain ⟨ι, inst, u, w, hc, hu, hw, h⟩ := exists_acc_decomposition Q
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hB : 0 < Fintype.card B := Fintype.card_pos
  obtain ⟨L, hL⟩ : ∃ L, L = Q.leaves := ⟨_, rfl⟩
  rw [← hL] at hc ⊢
  have hβ : ∀ x i, u x i * (2 * L + 1) / Fintype.card A < 2 * L + 2 := by
    intro x i
    have h1 : u x i * (2 * L + 1) / Fintype.card A ≤ 2 * L + 1 :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (hu x i))
    omega
  have key : ∀ x x', (∀ i, u x i * (2 * L + 1) / Fintype.card A =
      u x' i * (2 * L + 1) / Fintype.card A) → ∀ y, f x y = true → f x' y = true := by
    intro x x' hxx y hy
    by_contra hy'
    rw [Bool.not_eq_true] at hy'
    have h1 := acc_of_true Q f hQ x y hy
    have h2 := acc_of_false Q f hQ x' y hy'
    have h3 := mul_sum_le_of_div_eq (2 * L + 1) (Fintype.card A) (Fintype.card B) hA (u x)
      (u x') (w y) (hw y) hxx
    rw [← h x y, ← h x' y, hc] at h3
    have hT : 0 < Fintype.card A * Fintype.card B := Nat.mul_pos hA hB
    nlinarith [Nat.mul_le_mul_left (2 * L + 1) h1, Nat.mul_le_mul_left (2 * L + 1) h2]
  refine ⟨ι, inst, fun x i => ⟨_, hβ x i⟩, hc, fun x x' hxx => ?_⟩
  have hxx' : ∀ i, u x i * (2 * L + 1) / Fintype.card A =
      u x' i * (2 * L + 1) / Fintype.card A := fun i => by
    simpa using congrArg Fin.val (congrFun hxx i)
  funext y
  by_cases hy : f x y = true
  · rw [hy, key x x' hxx' y hy]
  · by_cases hy' : f x' y = true
    · exact absurd (key x' x (fun i => (hxx' i).symm) y hy') hy
    · rw [Bool.not_eq_true] at hy hy'
      rw [hy, hy']

/-- **Deterministic simulation, in leaves.** If a private-coin protocol with `L` leaves computes
`f` with error at most `1 / 4`, then `f` has deterministic cost at most
`⌈log₂ ((2 * L + 2) ^ L)⌉ + 1`: Alice sends the rounded leaf probabilities, Bob answers. -/
theorem detCost_le_of_private_leaves [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Prot (X × A) (Y × B) Bool) (f : X → Y → Bool) (hQ : PrivateErr Q f 1 4) :
    detCost f ≤ Nat.clog 2 ((2 * Q.leaves + 2) ^ Q.leaves) + 1 := by
  classical
  obtain ⟨ι, inst, β, hc, hβ⟩ := exists_row_classifier Q f hQ
  obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.clog 2 ((2 * Q.leaves + 2) ^ Q.leaves) := ⟨_, rfl⟩
  rw [← hcdef]
  have hcard : Fintype.card (ι → Fin (2 * Q.leaves + 2)) ≤ Fintype.card (Fin c → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hc]
    rw [hcdef]
    exact Nat.le_pow_clog (by norm_num) _
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨p, hp, hcost, -⟩ := exists_prot_of_classes f c (fun _ => True) (fun x => emb (β x))
    (fun x x' _ _ h => hβ x x' (emb.injective h))
  exact (detCost_le f p (funext fun x => funext fun y => hp x trivial y)).trans hcost

/-- A protocol of cost `c` has `(2 * L + 2) ^ L ≤ 2 ^ ((c + 2) * 2 ^ c)` for its number `L` of
leaves. -/
theorem pow_leaves_le (p : Prot X Y Z) :
    (2 * p.leaves + 2) ^ p.leaves ≤ 2 ^ ((p.cost + 2) * 2 ^ p.cost) := by
  have hL := p.leaves_le_two_pow_cost
  have h1 : 2 * p.leaves + 2 ≤ 2 ^ (p.cost + 2) := by
    have hpos : 0 < 2 ^ p.cost := by positivity
    have h4 : 2 ^ (p.cost + 2) = 4 * 2 ^ p.cost := by ring
    omega
  calc (2 * p.leaves + 2) ^ p.leaves ≤ (2 ^ (p.cost + 2)) ^ p.leaves :=
        Nat.pow_le_pow_left h1 _
    _ ≤ (2 ^ (p.cost + 2)) ^ 2 ^ p.cost := Nat.pow_le_pow_right (by positivity) hL
    _ = 2 ^ ((p.cost + 2) * 2 ^ p.cost) := by rw [← pow_mul]

/-- **Deterministic simulation of private coins.** If a private-coin protocol of cost `c`
computes `f` with error at most `1 / 4`, then `f` has deterministic cost at most
`(c + 2) * 2 ^ c + 1`. -/
theorem detCost_le_of_private [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Prot (X × A) (Y × B) Bool) (f : X → Y → Bool) (hQ : PrivateErr Q f 1 4) :
    detCost f ≤ (Q.cost + 2) * 2 ^ Q.cost + 1 := by
  have h := detCost_le_of_private_leaves Q f hQ
  have h2 : Nat.clog 2 ((2 * Q.leaves + 2) ^ Q.leaves) ≤ (Q.cost + 2) * 2 ^ Q.cost :=
    Nat.clog_le_of_le_pow (pow_leaves_le Q)
  omega

/-- **Private-coin lower bound for equality.** A private-coin protocol of cost `c` for equality
of `n`-bit strings with error at most `1 / 4` satisfies `n ≤ (c + 2) * 2 ^ c`. -/
theorem eq_private_lower (n : ℕ) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Prot ((Fin n → Bool) × A) ((Fin n → Bool) × B) Bool)
    (hQ : PrivateErr Q (eqFn (Fin n → Bool)) 1 4) : n ≤ (Q.cost + 2) * 2 ^ Q.cost := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have h := detCost_le_of_private Q _ hQ
    rw [ProtBalance.detCost_eqFn_bits_eq n hn] at h
    omega

/-- **Private-coin lower bound for equality, logarithmic form.** A private-coin protocol of
cost `c` for equality of `n`-bit strings with error at most `1 / 4` has
`⌊log₂ n⌋ ≤ 2 * c + 1`. -/
theorem log_le_of_eq_private (n : ℕ) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Prot ((Fin n → Bool) × A) ((Fin n → Bool) × B) Bool)
    (hQ : PrivateErr Q (eqFn (Fin n → Bool)) 1 4) : Nat.log 2 n ≤ 2 * Q.cost + 1 := by
  have h := eq_private_lower n Q hQ
  have h1 : Q.cost + 2 ≤ 2 ^ (Q.cost + 1) := by
    have := Nat.lt_two_pow_self (n := Q.cost + 1)
    omega
  have h2 : (Q.cost + 2) * 2 ^ Q.cost ≤ 2 ^ (2 * Q.cost + 1) := by
    calc (Q.cost + 2) * 2 ^ Q.cost ≤ 2 ^ (Q.cost + 1) * 2 ^ Q.cost :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * Q.cost + 1) := by
          rw [← pow_add]
          congr 1
          omega
  calc Nat.log 2 n ≤ Nat.log 2 (2 ^ (2 * Q.cost + 1)) := Nat.log_mono_right (h.trans h2)
    _ = 2 * Q.cost + 1 := Nat.log_pow (by norm_num) _

/-- **Equality: deterministic `n + 1`, private coins `Θ(log n)`.** For `n`-bit strings the
deterministic cost is exactly `n + 1`; some private-coin protocol with error at most `1 / 4`
costs at most `⌊log₂ n⌋ + 10`; and every private-coin protocol with error at most `1 / 4`
(nonempty coin spaces) costs at least `(⌊log₂ n⌋ - 1) / 2`. -/
theorem eq_private_theta (n : ℕ) (hn : 0 < n) :
    detCost (eqFn (Fin n → Bool)) = n + 1 ∧
      (∃ Q : Prot ((Fin n → Bool) × Fin (4 * n + 2)) ((Fin n → Bool) × Unit) Bool,
        PrivateErr Q (eqFn (Fin n → Bool)) 1 4 ∧ Q.cost ≤ Nat.log 2 n + 10) ∧
      ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
        (Q : Prot ((Fin n → Bool) × A) ((Fin n → Bool) × B) Bool),
        PrivateErr Q (eqFn (Fin n → Bool)) 1 4 → Nat.log 2 n ≤ 2 * Q.cost + 1 :=
  ⟨(eq_gap n hn).1, (eq_gap n hn).2, fun _ _ _ _ _ _ Q hQ => log_le_of_eq_private n Q hQ⟩

end Lower

end PvsNP.Newman
