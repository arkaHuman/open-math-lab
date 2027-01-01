import Mathlib
import PvsNP.Comm
import PvsNP.CommRank

/-!
# Fooling sets versus rank (Dietzfelbinger–Hromkovič–Schnitger)

`PvsNP.Comm` and `PvsNP.CommRank` give two lower bounds on the number of leaves of a
deterministic two-party protocol for `f : X → Y → Bool`: the size of a fooling set
(`PvsNP.Comm.fooling_le_leaves`) and the rank of the 0/1 matrix of `f`
(`PvsNP.CommRank.rank_le_leaves`). This file compares the two methods.

## What is proved

* `rank_hadamard_le`: over a field, the entrywise (Hadamard) product of two matrices has rank
  at most the product of their ranks. It rests on `exists_rank_factorization`: a matrix of rank
  `r` is a product of a matrix with `r` columns and a matrix with `r` rows.
* `fooling_true_card_le_rank_sq`: a fooling set for the value `true` has at most `rank ^ 2`
  elements, the rank being that of the 0/1 matrix of `f` over any field.
* `fooling_false_card_le_rank_sq`: a fooling set for the value `false` has at most
  `(rank + 1) ^ 2` elements (complementing `f` changes the rank by at most one,
  `rank_commMatrix_not_le`). `fooling_card_le_rank_succ_sq` states the bound `(rank + 1) ^ 2`
  for either value.
* Consequences: `sqrt_fooling_true_le_rank` and `sqrt_fooling_le_rank_succ` (the rank, plus
  one, is at least the square root of the size of any fooling set), `clog_fooling_le` (in
  bits: `⌈log₂ |S|⌉ ≤ 2 * ⌈log₂ (rank + 1)⌉`), `fooling_and_rank_le_leaves` (both lower bounds
  for one protocol, side by side) and `fooling_and_rank_le_partition` (the same for a partition
  of the ones into rectangles). So the fooling set method never proves more than the square of
  what the rank method proves, up to the `+ 1`.
* An example where the fooling set method is exponentially weaker, `ip_gap`: for inner product
  modulo 2 on `n` bits every fooling set has at most `(n + 1) ^ 2` elements
  (`ip_fooling_card_le`), while the 0/1 matrix has rank at least `2 ^ n - 1` over `ℚ`
  (`two_pow_le_rank_ip`) and every protocol has at least `2 ^ n` leaves and cost at least `n`
  (`ip_cost`).

## Idea of the proofs

For the Hadamard product, write `A = U * V` and `B = U' * V'` with `rank A` and `rank B`
inner indices; then `A ⊙ B` factors through the pairs of inner indices. For a fooling set `S`
for `true`, let `N` be the `S × S` matrix with entries `N s t = [f s.1 t.2]`, obtained from
the matrix of `f` by selecting rows and columns (the proof does not need that they are
distinct). The fooling property says exactly `N ⊙ Nᵀ = 1`, so
`|S| = rank 1 ≤ rank N * rank Nᵀ = (rank N) ^ 2 ≤ rank ^ 2`. For inner
product the two methods are fed with different fields: over `ZMod 2` the matrix is
`∑ i, x i * y i` and has rank at most `n`, which bounds the fooling sets; over `ℚ` the sign
matrix is a tensor power of the invertible matrix `[[1, 1], [1, -1]]` and has rank `2 ^ n`,
which bounds the protocols.

## What is not proved

This concerns the deterministic two-party communication model only, in which the parties have
unlimited computing power; by itself it says nothing about Turing machines, circuits, or the
P versus NP question. The bound `|S| ≤ (rank + 1) ^ 2` is not shown to be tight here. Nothing
is said about how far the rank bound itself is from the true cost (the log-rank conjecture is
open and not addressed).
-/

namespace PvsNP.FoolingRank

open PvsNP.Comm PvsNP.CommRank Matrix

variable {X Y : Type} {K : Type*} [Field K]

/-! ## Rank of a Hadamard product -/

/-- **Rank factorization.** A matrix of rank `r` is the product of a matrix with `r` columns
and a matrix with `r` rows. -/
theorem exists_rank_factorization {m n : Type*} [Finite m] (A : Matrix m n K) :
    ∃ (U : Matrix m (Fin A.rank) K) (V : Matrix (Fin A.rank) n K), A = U * V := by
  let W : Submodule K (m → K) := Submodule.span K (Set.range A.col)
  let b := Module.finBasisOfFinrankEq K W A.finrank_span_range_col
  have hmem : ∀ j, A.col j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨Matrix.of fun i k => (b k : m → K) i,
    Matrix.of fun k j => b.repr ⟨A.col j, hmem j⟩ k, ?_⟩
  ext i j
  have h := congrArg (fun w : W => (w : m → K) i) (b.sum_repr ⟨A.col j, hmem j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [show A i j = A.col j i from rfl, ← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Rank of a Hadamard product.** The entrywise product of two matrices has rank at most the
product of the ranks. -/
theorem rank_hadamard_le {m n : Type*} [Finite m] [Finite n] (A B : Matrix m n K) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  obtain ⟨U, V, hA⟩ := exists_rank_factorization A
  obtain ⟨U', V', hB⟩ := exists_rank_factorization B
  have hA' : ∀ i j, A i j = ∑ k, U i k * V k j := fun i j => by
    rw [← Matrix.mul_apply, ← hA]
  have hB' : ∀ i j, B i j = ∑ l, U' i l * V' l j := fun i j => by
    rw [← Matrix.mul_apply, ← hB]
  have h : A ⊙ B =
      (Matrix.of fun i (kl : Fin A.rank × Fin B.rank) => U i kl.1 * U' i kl.2) *
        (Matrix.of fun (kl : Fin A.rank × Fin B.rank) j => V kl.1 j * V' kl.2 j) := by
    ext i j
    rw [Matrix.hadamard_apply, Matrix.mul_apply, Fintype.sum_prod_type, hA' i j, hB' i j,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.of_apply]
    ring
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp

/-! ## Fooling sets for the value `true` -/

/-- **Fooling sets versus rank (Dietzfelbinger–Hromkovič–Schnitger).** A fooling set for the
value `true` has at most `rank ^ 2` elements, where `rank` is the rank of the 0/1 matrix of
the function over any field. -/
theorem fooling_true_card_le_rank_sq [Finite Y] (f : X → Y → Bool) (S : Finset (X × Y))
    (hS : Fooling f true S) : S.card ≤ (commMatrix K f).rank ^ 2 := by
  classical
  let N : Matrix S S K := (commMatrix K f).submatrix (fun s => s.1.1) (fun t => t.1.2)
  have hN : N ⊙ Nᵀ = 1 := by
    ext s t
    simp only [Matrix.hadamard_apply, Matrix.transpose_apply, N, Matrix.submatrix_apply,
      commMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hst : s = t
    · subst hst
      simp [hS.1 s.1 s.2]
    · have hne : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      have hcross := hS.2 s.1 s.2 t.1 t.2 hne
      simp only [hst, ↓reduceIte]
      by_cases h1 : f s.1.1 t.1.2 = true
      · have h2 : ¬ f t.1.1 s.1.2 = true := fun h2 => hcross ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  have h1 : (1 : Matrix S S K).rank = S.card := by
    rw [Matrix.rank_one]
    simp
  have h2 : (N ⊙ Nᵀ).rank ≤ N.rank * Nᵀ.rank := rank_hadamard_le _ _
  rw [hN, h1, Matrix.rank_transpose] at h2
  have h3 : N.rank ≤ (commMatrix K f).rank := Matrix.rank_submatrix_le _ _ _
  calc S.card ≤ N.rank * N.rank := h2
    _ ≤ (commMatrix K f).rank * (commMatrix K f).rank := Nat.mul_le_mul h3 h3
    _ = (commMatrix K f).rank ^ 2 := (sq _).symm

/-! ## Fooling sets for the value `false` -/

/-- Negating a matrix does not increase its rank. -/
theorem rank_neg_le [Finite Y] (A : Matrix X Y K) : (-A).rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite Y
  have h : -A = A * (-1 : Matrix Y Y K) := by rw [Matrix.mul_neg, Matrix.mul_one]
  rw [h]
  exact Matrix.rank_mul_le_left _ _

/-- Complementing a Boolean function changes the rank of its 0/1 matrix by at most one. -/
theorem rank_commMatrix_not_le [Finite X] [Finite Y] (f : X → Y → Bool) :
    (commMatrix K fun x y => !f x y).rank ≤ (commMatrix K f).rank + 1 := by
  have := Fintype.ofFinite Y
  have h : (commMatrix K fun x y => !f x y) =
      Matrix.vecMulVec (fun _ : X => (1 : K)) (fun _ : Y => (1 : K)) + -commMatrix K f := by
    ext x y
    simp only [commMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.vecMulVec_apply]
    by_cases hf : f x y = true <;> simp [hf]
  rw [h]
  have h₁ := CommRank.rank_add_le
    (Matrix.vecMulVec (fun _ : X => (1 : K)) (fun _ : Y => (1 : K))) (-commMatrix K f)
  have h₂ := Matrix.rank_vecMulVec_le (fun _ : X => (1 : K)) (fun _ : Y => (1 : K))
  have h₃ := rank_neg_le (commMatrix K f)
  omega

/-- A fooling set of `f` for the value `false` is a fooling set of the complement of `f` for the
value `true`. -/
theorem fooling_not (f : X → Y → Bool) (S : Finset (X × Y)) (hS : Fooling f false S) :
    Fooling (fun x y => !f x y) true S := by
  refine ⟨fun s hs => ?_, fun s hs t ht hne hcross => ?_⟩
  · simp [hS.1 s hs]
  · refine hS.2 s hs t ht hne ⟨?_, ?_⟩
    · simpa using hcross.1
    · simpa using hcross.2

/-- **Fooling sets versus rank, value `false`.** A fooling set for the value `false` has at
most `(rank + 1) ^ 2` elements. -/
theorem fooling_false_card_le_rank_sq [Finite X] [Finite Y] (f : X → Y → Bool)
    (S : Finset (X × Y)) (hS : Fooling f false S) :
    S.card ≤ ((commMatrix K f).rank + 1) ^ 2 :=
  (fooling_true_card_le_rank_sq (K := K) _ S (fooling_not f S hS)).trans
    (Nat.pow_le_pow_left (rank_commMatrix_not_le f) 2)

/-! ## Consequences: the fooling set method against the rank method -/

/-- **Fooling sets versus rank, either value.** Every fooling set of `f` has at most
`(rank + 1) ^ 2` elements. -/
theorem fooling_card_le_rank_succ_sq [Finite X] [Finite Y] (f : X → Y → Bool) (b : Bool)
    (S : Finset (X × Y)) (hS : Fooling f b S) : S.card ≤ ((commMatrix K f).rank + 1) ^ 2 := by
  cases b
  · exact fooling_false_card_le_rank_sq f S hS
  · exact (fooling_true_card_le_rank_sq (K := K) f S hS).trans
      (Nat.pow_le_pow_left (Nat.le_succ _) 2)

/-- The rank is at least the square root of the size of any fooling set for `true`. -/
theorem sqrt_fooling_true_le_rank [Finite Y] (f : X → Y → Bool) (S : Finset (X × Y))
    (hS : Fooling f true S) : Nat.sqrt S.card ≤ (commMatrix K f).rank := by
  have h := Nat.sqrt_le_sqrt (fooling_true_card_le_rank_sq (K := K) f S hS)
  rwa [Nat.sqrt_eq'] at h

/-- The rank plus one is at least the square root of the size of any fooling set. -/
theorem sqrt_fooling_le_rank_succ [Finite X] [Finite Y] (f : X → Y → Bool) (b : Bool)
    (S : Finset (X × Y)) (hS : Fooling f b S) :
    Nat.sqrt S.card ≤ (commMatrix K f).rank + 1 := by
  have h := Nat.sqrt_le_sqrt (fooling_card_le_rank_succ_sq (K := K) f b S hS)
  rwa [Nat.sqrt_eq'] at h

/-- **In bits.** The number of bits proved by a fooling set, `⌈log₂ |S|⌉`, is at most twice
`⌈log₂ (rank + 1)⌉`. -/
theorem clog_fooling_le [Finite X] [Finite Y] (f : X → Y → Bool) (b : Bool)
    (S : Finset (X × Y)) (hS : Fooling f b S) :
    Nat.clog 2 S.card ≤ 2 * Nat.clog 2 ((commMatrix K f).rank + 1) := by
  refine Nat.clog_le_of_le_pow ?_
  calc S.card ≤ ((commMatrix K f).rank + 1) ^ 2 := fooling_card_le_rank_succ_sq f b S hS
    _ ≤ (2 ^ Nat.clog 2 ((commMatrix K f).rank + 1)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) 2
    _ = 2 ^ (2 * Nat.clog 2 ((commMatrix K f).rank + 1)) := by rw [← pow_mul, mul_comm]

/-- **The two lower bounds for a protocol, compared.** For a protocol `p` and a fooling set `S`
of the function it computes, the fooling set method gives `|S| ≤ leaves`, the rank method gives
`rank ≤ leaves`, and the first bound is never more than `(rank + 1) ^ 2`. -/
theorem fooling_and_rank_le_leaves [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : Prot X Y Bool) (b : Bool) (S : Finset (X × Y)) (hS : Fooling p.eval b S) :
    S.card ≤ p.leaves ∧ (commMatrix K p.eval).rank ≤ p.leaves ∧
      S.card ≤ ((commMatrix K p.eval).rank + 1) ^ 2 :=
  ⟨fooling_le_leaves p b S hS, rank_le_leaves p, fooling_card_le_rank_succ_sq _ b S hS⟩

/-- The same comparison for partitions: if the ones of `f` are split into rectangles indexed by
`ι`, then `rank ≤ |ι|`, and a fooling set for `true` has at most `rank ^ 2` elements. -/
theorem fooling_and_rank_le_partition [Fintype X] [Fintype Y] {ι : Type} [Fintype ι]
    (f : X → Y → Bool) (A : ι → X → Prop) (B : ι → Y → Prop) (h : RectPartition f A B)
    (S : Finset (X × Y)) (hS : Fooling f true S) :
    (commMatrix K f).rank ≤ Fintype.card ι ∧ S.card ≤ (commMatrix K f).rank ^ 2 :=
  ⟨rank_le_card_of_partition f A B h, fooling_true_card_le_rank_sq f S hS⟩

/-! ## An example where fooling sets are exponentially weaker than rank: inner product -/

/-- Inner product modulo 2 of two bit strings: `true` iff the number of positions where both
strings carry `true` is odd. -/
def ip (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i => (x i && y i) = true).card)

/-- `ip n x y` is `true` iff an odd number of positions carry `true` in both strings. -/
theorem ip_eq_true_iff (n : ℕ) (x y : Fin n → Bool) :
    ip n x y = true ↔ Odd (Finset.univ.filter fun i => (x i && y i) = true).card := by
  rw [ip, decide_eq_true_iff]

/-- Over the field with two elements, the matrix of inner product factors through `Fin n`: its
entry is `∑ i, x i * y i`. -/
theorem commMatrix_ip_zmod2 (n : ℕ) :
    commMatrix (ZMod 2) (ip n) =
      (Matrix.of fun (x : Fin n → Bool) (i : Fin n) => if x i then (1 : ZMod 2) else 0) *
        (Matrix.of fun (i : Fin n) (y : Fin n → Bool) => if y i then (1 : ZMod 2) else 0) := by
  ext x y
  simp only [commMatrix, Matrix.of_apply, Matrix.mul_apply]
  have h : ∀ i, (if x i = true then (1 : ZMod 2) else 0) * (if y i = true then 1 else 0) =
      if (x i && y i) = true then 1 else 0 := by
    intro i
    by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy]
  simp only [h, Finset.sum_boole]
  by_cases hip : ip n x y = true
  · simp only [hip, ↓reduceIte]
    exact (ZMod.natCast_eq_one_iff_odd.mpr ((ip_eq_true_iff n x y).mp hip)).symm
  · simp only [hip]
    exact (ZMod.natCast_eq_zero_iff_even.mpr
      (Nat.not_odd_iff_even.mp fun h => hip ((ip_eq_true_iff n x y).mpr h))).symm

/-- Over the field with two elements the matrix of inner product has rank at most `n`. -/
theorem rank_ip_zmod2_le (n : ℕ) : (commMatrix (ZMod 2) (ip n)).rank ≤ n := by
  rw [commMatrix_ip_zmod2]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp

/-- **Fooling sets of inner product are small.** Every fooling set of inner product on `n` bits
has at most `(n + 1) ^ 2` elements. -/
theorem ip_fooling_card_le (n : ℕ) (b : Bool) (S : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (hS : Fooling (ip n) b S) : S.card ≤ (n + 1) ^ 2 :=
  (fooling_card_le_rank_succ_sq (K := ZMod 2) (ip n) b S hS).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ (rank_ip_zmod2_le n)) 2)

/-- The `2 × 2` sign matrix of inner product on one position (a Hadamard matrix). -/
def ipBlock : Matrix Bool Bool ℚ := Matrix.of fun a b => if a && b then -1 else 1

/-- Half of `ipBlock` is a right inverse of `ipBlock`. -/
theorem ipBlock_mul_inv : ipBlock * ((1 / 2 : ℚ) • ipBlock) = 1 := by
  ext a b
  cases a <;> cases b <;> norm_num [ipBlock, Matrix.mul_apply]

/-- The sign matrix of inner product is the `n`-th tensor power of the `2 × 2` block. -/
theorem valMatrix_ip (n : ℕ) :
    valMatrix (fun b : Bool => if b then (-1 : ℚ) else 1) (ip n) = tensorPow n ipBlock := by
  ext x y
  simp only [valMatrix, tensorPow, ipBlock, Matrix.of_apply]
  rw [← Finset.prod_filter (fun i => (x i && y i) = true) (fun _ => (-1 : ℚ)),
    Finset.prod_const]
  by_cases hip : ip n x y = true
  · simp only [hip, ↓reduceIte]
    exact ((ip_eq_true_iff n x y).mp hip).neg_one_pow.symm
  · simp only [hip]
    exact (Nat.not_odd_iff_even.mp fun h => hip ((ip_eq_true_iff n x y).mpr h)).neg_one_pow.symm

/-- The sign matrix of inner product has full rank `2 ^ n` over `ℚ`. -/
theorem rank_valMatrix_ip (n : ℕ) :
    (valMatrix (fun b : Bool => if b then (-1 : ℚ) else 1) (ip n)).rank = 2 ^ n := by
  rw [valMatrix_ip, rank_tensorPow n ipBlock_mul_inv]
  simp

/-- **Inner product, by rank.** Every protocol for inner product on `n` bits has at least
`2 ^ n` leaves, so it exchanges at least `n` bits. -/
theorem ip_cost (n : ℕ) (p : Prot (Fin n → Bool) (Fin n → Bool) Bool) (hp : p.eval = ip n) :
    2 ^ n ≤ p.leaves ∧ n ≤ p.cost := by
  have h := rank_valMatrix_le_leaves p (fun b : Bool => if b then (-1 : ℚ) else 1)
  rw [hp, rank_valMatrix_ip] at h
  exact ⟨h, (Nat.pow_le_pow_iff_right (by norm_num)).mp (h.trans p.leaves_le_two_pow_cost)⟩

/-- Multiplying a matrix by a scalar does not increase its rank. -/
theorem rank_smul_le [Finite Y] (c : K) (A : Matrix X Y K) : (c • A).rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite Y
  have h : c • A = A * Matrix.diagonal (fun _ : Y => c) := by
    ext x y
    simp [Matrix.mul_diagonal, mul_comm]
  rw [h]
  exact Matrix.rank_mul_le_left _ _

/-- Over `ℚ` the 0/1 matrix of inner product has rank at least `2 ^ n - 1`. -/
theorem two_pow_le_rank_ip (n : ℕ) : 2 ^ n ≤ (commMatrix ℚ (ip n)).rank + 1 := by
  have h : valMatrix (fun b : Bool => if b then (-1 : ℚ) else 1) (ip n) =
      Matrix.vecMulVec (fun _ : Fin n → Bool => (1 : ℚ)) (fun _ : Fin n → Bool => (1 : ℚ)) +
        (-2 : ℚ) • commMatrix ℚ (ip n) := by
    ext x y
    simp only [valMatrix, commMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply]
    by_cases hf : ip n x y = true <;> norm_num [hf]
  have h₀ := rank_valMatrix_ip n
  rw [h] at h₀
  have h₁ := CommRank.rank_add_le
    (Matrix.vecMulVec (fun _ : Fin n → Bool => (1 : ℚ)) (fun _ : Fin n → Bool => (1 : ℚ)))
    ((-2 : ℚ) • commMatrix ℚ (ip n))
  have h₂ := Matrix.rank_vecMulVec_le (fun _ : Fin n → Bool => (1 : ℚ))
    (fun _ : Fin n → Bool => (1 : ℚ))
  have h₃ := rank_smul_le (-2 : ℚ) (commMatrix ℚ (ip n))
  omega

/-- **Fooling sets can be exponentially weaker than rank.** For inner product on `n` bits,
every fooling set has at most `(n + 1) ^ 2` elements (so the fooling set method proves at most
that many leaves), while the 0/1 matrix has rank at least `2 ^ n - 1` over `ℚ` and every
protocol has at least `2 ^ n` leaves. -/
theorem ip_gap (n : ℕ) :
    (∀ (b : Bool) (S : Finset ((Fin n → Bool) × (Fin n → Bool))),
        Fooling (ip n) b S → S.card ≤ (n + 1) ^ 2) ∧
      2 ^ n ≤ (commMatrix ℚ (ip n)).rank + 1 ∧
      ∀ p : Prot (Fin n → Bool) (Fin n → Bool) Bool, p.eval = ip n → 2 ^ n ≤ p.leaves :=
  ⟨ip_fooling_card_le n, two_pow_le_rank_ip n, fun p hp => (ip_cost n p hp).1⟩

end PvsNP.FoolingRank
