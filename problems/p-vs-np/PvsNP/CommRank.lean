import Mathlib
import PvsNP.Comm

/-!
# The rank lower bound in communication complexity (Mehlhorn–Schmidt)

This file works in the deterministic two-party model of `PvsNP.Comm`: Alice holds `x`, Bob
holds `y`, they follow a protocol tree `Prot X Y Z` and want `f x y`. To a Boolean function
`f : X → Y → Bool` we attach its 0/1 matrix `commMatrix K f` over a field `K`.

## What is proved

* `rank_le_leaves`: the 0/1 matrix of the function computed by a protocol `p` has rank at most
  `p.leaves`, over every field. `rank_valMatrix_le_leaves` is the same statement for answers in
  any type `Z` and any relabelling `g : Z → K` of the answers. Consequences:
  `rank_le_two_pow_cost` (rank `≤ 2 ^ cost`) and `clog_rank_le_cost` (cost `≥ ⌈log₂ rank⌉`).
* Applications, each of the form "every protocol for `f` has at least `r` leaves":
  * `eqFn_leaves`: equality on a finite type `X` needs `|X|` leaves (identity matrix). This
    is a sanity check: it is the analogue, by another method, of the fooling set bound
    `PvsNP.Comm.neq_cost` for inequality of bit strings.
  * `geFn_leaves`, `gtFn_leaves`: `y ≤ x` and `y < x` on `Fin N` need `N` leaves (triangular
    matrix with ones on the diagonal); `geFn_cost`, `gtFn_cost`: for `N = 2 ^ n` the cost is at
    least `n`.
  * `rank_disj`: the `2 ^ n × 2 ^ n` matrix of set disjointness has full rank over every
    field; `disj_cost`, `disjFinset_cost`: disjointness of two subsets of an `n`-element set
    needs `2 ^ n` leaves and `n` bits (for indicator strings and for `Finset (Fin n)`).
* `rank_le_card_of_partition` and its matrix form `rank_le_card_of_rectangles`: if the ones
  of a 0/1 matrix are a disjoint union of `r` combinatorial rectangles, its rank is at most
  `r`. No protocol is mentioned. `exists_partition_of_prot` shows that a protocol with `ℓ`
  leaves yields such a partition with at most `ℓ` rectangles, so this is a stronger form of
  `rank_le_leaves`. `eqFn_partition_card`, `geFn_partition_card`, `disj_partition_card` are
  the resulting lower bounds on the number of rectangles.
* `exists_prot`: every Boolean function on a finite `X` has some protocol, so the hypothesis
  `p.eval = f` of the lower bounds above is never empty.

## Idea of the proofs

Rank is subadditive (`rank_add_le`) and does not grow under multiplication. A leaf computes a
constant matrix, of rank at most one. At a node where Alice sends the bit `a x`, the matrix is
`D * M₁ + D' * M₀` with `D`, `D'` the diagonal 0/1 matrices selecting the rows with `a x`
true, respectively false, so its rank is at most `rank M₁ + rank M₀`; Bob's nodes are the same
with columns. For disjointness, the matrix is the `n`-th tensor power (`tensorPow`) of the
`2 × 2` matrix `[[1, 1], [1, 0]]`, which is invertible; tensor powers are multiplicative
(`tensorPow_mul`), so the power is invertible too.

## What is not proved

This is about the deterministic two-party communication model only. Alice and Bob have
unlimited computing power and only the exchanged bits are counted, so by itself none of this
says anything about Turing machines, circuits, or the P versus NP question. Nothing is said
about randomized or nondeterministic protocols. Finally, only the LOWER bound
`log₂ rank ≤ cost` is proved. Whether the cost is also bounded from ABOVE by a polynomial in
`log₂ rank` (the log-rank conjecture of Lovász and Saks) is an open problem and is not
addressed here.
-/

namespace PvsNP.CommRank

open PvsNP.Comm

variable {X Y Z : Type} {K : Type*} [Field K]

/-! ## Rank is subadditive -/

/-- The rank of a sum of two matrices is at most the sum of the ranks. -/
theorem rank_add_le [Finite X] [Fintype Y] (A B : Matrix X Y K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨v, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank of a finite sum of matrices is at most the sum of the ranks. -/
theorem rank_sum_le [Finite X] [Fintype Y] {ι : Type*} (s : Finset ι) (M : ι → Matrix X Y K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ## The matrix of a two-party function -/

/-- The matrix of a two-party function `f`, after applying `g` to its values. -/
def valMatrix (g : Z → K) (f : X → Y → Z) : Matrix X Y K :=
  Matrix.of fun x y => g (f x y)

/-- The 0/1 communication matrix of a Boolean two-party function. -/
def commMatrix (K : Type*) [Field K] (f : X → Y → Bool) : Matrix X Y K :=
  Matrix.of fun x y => if f x y then 1 else 0

/-- The 0/1 matrix is the value matrix for the relabelling `true ↦ 1`, `false ↦ 0`. -/
theorem commMatrix_eq_valMatrix (f : X → Y → Bool) :
    commMatrix K f = valMatrix (fun b : Bool => if b then (1 : K) else 0) f := rfl

/-- **The rank bound (Mehlhorn–Schmidt), general form.** For a protocol `p` with values in `Z`
and any `g : Z → K`, the matrix `g (p.eval x y)` has rank at most the number of leaves. -/
theorem rank_valMatrix_le_leaves [Fintype X] [Fintype Y] (p : Prot X Y Z) (g : Z → K) :
    (valMatrix g p.eval).rank ≤ p.leaves := by
  classical
  induction p with
  | leaf b =>
    have h : valMatrix g (Prot.leaf b : Prot X Y Z).eval =
        Matrix.vecMulVec (fun _ : X => g b) (fun _ : Y => (1 : K)) := by
      ext x y
      simp [valMatrix, Prot.eval, Matrix.vecMulVec_apply]
    rw [h]
    exact Matrix.rank_vecMulVec_le _ _
  | alice a l r ihl ihr =>
    have h : valMatrix g (Prot.alice a l r).eval =
        Matrix.diagonal (fun x => if a x then (1 : K) else 0) * valMatrix g r.eval +
          Matrix.diagonal (fun x => if a x then (0 : K) else 1) * valMatrix g l.eval := by
      ext x y
      simp only [valMatrix, Prot.eval, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul]
      cases a x <;> simp
    rw [h, Prot.leaves]
    have h₁ := Matrix.rank_mul_le_right
      (Matrix.diagonal (fun x => if a x then (1 : K) else 0)) (valMatrix g r.eval)
    have h₂ := Matrix.rank_mul_le_right
      (Matrix.diagonal (fun x => if a x then (0 : K) else 1)) (valMatrix g l.eval)
    have h₃ := rank_add_le
      (Matrix.diagonal (fun x => if a x then (1 : K) else 0) * valMatrix g r.eval)
      (Matrix.diagonal (fun x => if a x then (0 : K) else 1) * valMatrix g l.eval)
    omega
  | bob b l r ihl ihr =>
    have h : valMatrix g (Prot.bob b l r).eval =
        valMatrix g r.eval * Matrix.diagonal (fun y => if b y then (1 : K) else 0) +
          valMatrix g l.eval * Matrix.diagonal (fun y => if b y then (0 : K) else 1) := by
      ext x y
      simp only [valMatrix, Prot.eval, Matrix.of_apply, Matrix.add_apply, Matrix.mul_diagonal]
      cases b y <;> simp
    rw [h, Prot.leaves]
    have h₁ := Matrix.rank_mul_le_left (valMatrix g r.eval)
      (Matrix.diagonal (fun y => if b y then (1 : K) else 0))
    have h₂ := Matrix.rank_mul_le_left (valMatrix g l.eval)
      (Matrix.diagonal (fun y => if b y then (0 : K) else 1))
    have h₃ := rank_add_le
      (valMatrix g r.eval * Matrix.diagonal (fun y => if b y then (1 : K) else 0))
      (valMatrix g l.eval * Matrix.diagonal (fun y => if b y then (0 : K) else 1))
    omega

/-- **The rank bound.** The 0/1 matrix of the function computed by a protocol has rank at most
the number of leaves of the protocol. -/
theorem rank_le_leaves [Fintype X] [Fintype Y] (p : Prot X Y Bool) :
    (commMatrix K p.eval).rank ≤ p.leaves := by
  rw [commMatrix_eq_valMatrix]
  exact rank_valMatrix_le_leaves p _

/-- The rank of the 0/1 matrix is at most `2 ^ cost`. -/
theorem rank_le_two_pow_cost [Fintype X] [Fintype Y] (p : Prot X Y Bool) :
    (commMatrix K p.eval).rank ≤ 2 ^ p.cost :=
  (rank_le_leaves p).trans p.leaves_le_two_pow_cost

/-- **Log-rank lower bound.** A protocol exchanges at least `⌈log₂ rank⌉` bits. -/
theorem clog_rank_le_cost [Fintype X] [Fintype Y] (p : Prot X Y Bool) :
    Nat.clog 2 (commMatrix K p.eval).rank ≤ p.cost :=
  Nat.clog_le_of_le_pow (rank_le_two_pow_cost p)

/-! ## Every function has a protocol -/

/-- The trivial protocol along a list `L` of inputs of Alice: she says whether her input is
the head of the list; if so Bob sends the answer, otherwise they continue with the tail. -/
def listProt [DecidableEq X] (f : X → Y → Bool) : List X → Prot X Y Bool
  | [] => Prot.leaf false
  | a :: L => Prot.alice (fun x => decide (x = a)) (listProt f L)
      (Prot.bob (fun y => f a y) (Prot.leaf false) (Prot.leaf true))

/-- `listProt f L` computes `f` on the inputs of Alice that occur in `L`. -/
theorem listProt_eval [DecidableEq X] (f : X → Y → Bool) (L : List X) (x : X) (y : Y)
    (hx : x ∈ L) : (listProt f L).eval x y = f x y := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [listProt, Prot.eval]
    · have hxL : x ∈ L := by simpa [hxa] using hx
      simp [listProt, Prot.eval, hxa, ih hxL]

/-- Every Boolean function on a finite set of inputs of Alice is computed by some protocol, so
the hypothesis `p.eval = f` in the lower bounds of this file can always be met. -/
theorem exists_prot [Fintype X] [DecidableEq X] (f : X → Y → Bool) :
    ∃ p : Prot X Y Bool, p.eval = f :=
  ⟨listProt f Finset.univ.toList, by
    funext x y
    exact listProt_eval f _ x y (by simp)⟩

/-! ## Full-rank matrices -/

/-- A square matrix with a right inverse has full rank. -/
theorem rank_eq_card_of_mul_eq_one [Fintype X] [DecidableEq X] {A B : Matrix X X K}
    (h : A * B = 1) : A.rank = Fintype.card X := by
  apply le_antisymm (Matrix.rank_le_card_width A)
  have h' := Matrix.rank_mul_le_left A B
  rwa [h, Matrix.rank_one] at h'

/-! ## Application: equality -/

/-- Equality on `X`: `eqFn X x y` is `true` iff `x = y`. -/
def eqFn (X : Type) [DecidableEq X] (x y : X) : Bool := decide (x = y)

/-- The matrix of equality is the identity matrix. -/
theorem commMatrix_eqFn [DecidableEq X] : commMatrix K (eqFn X) = 1 := by
  ext x y
  simp [commMatrix, eqFn, Matrix.one_apply]

/-- The matrix of equality on `X` has rank `|X|`. -/
theorem rank_eqFn [Fintype X] [DecidableEq X] :
    (commMatrix K (eqFn X)).rank = Fintype.card X := by
  rw [commMatrix_eqFn, Matrix.rank_one]

/-- **Equality, by rank.** Every protocol for equality on `X` has at least `|X|` leaves. -/
theorem eqFn_leaves [Fintype X] [DecidableEq X] (p : Prot X X Bool) (hp : p.eval = eqFn X) :
    Fintype.card X ≤ p.leaves := by
  have h := rank_le_leaves (K := ℚ) p
  rwa [hp, rank_eqFn] at h

/-! ## Application: greater-than -/

/-- "Greater or equal" on `Fin N`: `geFn N x y` is `true` iff `y ≤ x`. -/
def geFn (N : ℕ) (x y : Fin N) : Bool := decide (y ≤ x)

/-- Strict "greater than" on `Fin N`: `gtFn N x y` is `true` iff `y < x`. -/
def gtFn (N : ℕ) (x y : Fin N) : Bool := decide (y < x)

/-- The matrix of `geFn` is lower triangular with ones on the diagonal, so it has rank `N`. -/
theorem rank_geFn (N : ℕ) : (commMatrix K (geFn N)).rank = N := by
  have hdet : (commMatrix K (geFn N)).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [commMatrix, geFn]
    · intro i j hij
      have hij' : i < j := hij
      simp [commMatrix, geFn, not_le.mpr hij']
  have h := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one))
  simpa using h

/-- The matrix of the zeros of `gtFn` is upper triangular with ones on the diagonal, so it has
rank `N`. -/
theorem rank_gtFn (N : ℕ) :
    (valMatrix (fun b : Bool => if b then (0 : K) else 1) (gtFn N)).rank = N := by
  have hdet : (valMatrix (fun b : Bool => if b then (0 : K) else 1) (gtFn N)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [valMatrix, gtFn]
    · intro i j hij
      have hij' : j < i := hij
      simp [valMatrix, gtFn, hij']
  have h := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one))
  simpa using h

/-- **Greater-or-equal, by rank.** Every protocol for `y ≤ x` on `Fin N` has at least `N`
leaves. -/
theorem geFn_leaves (N : ℕ) (p : Prot (Fin N) (Fin N) Bool) (hp : p.eval = geFn N) :
    N ≤ p.leaves := by
  have h := rank_le_leaves (K := ℚ) p
  rwa [hp, rank_geFn] at h

/-- **Greater-than, by rank.** Every protocol for `y < x` on `Fin N` has at least `N` leaves.
Here the rank bound is applied to the matrix of zeros of the function. -/
theorem gtFn_leaves (N : ℕ) (p : Prot (Fin N) (Fin N) Bool) (hp : p.eval = gtFn N) :
    N ≤ p.leaves := by
  have h := rank_valMatrix_le_leaves p (fun b : Bool => if b then (0 : ℚ) else 1)
  rwa [hp, rank_gtFn] at h

/-- Comparing two `n`-bit numbers (numbers below `2 ^ n`) needs `n` bits. -/
theorem geFn_cost (n : ℕ) (p : Prot (Fin (2 ^ n)) (Fin (2 ^ n)) Bool)
    (hp : p.eval = geFn (2 ^ n)) : n ≤ p.cost :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((geFn_leaves _ p hp).trans p.leaves_le_two_pow_cost)

/-- Strict comparison of two `n`-bit numbers needs `n` bits as well. -/
theorem gtFn_cost (n : ℕ) (p : Prot (Fin (2 ^ n)) (Fin (2 ^ n)) Bool)
    (hp : p.eval = gtFn (2 ^ n)) : n ≤ p.cost :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((gtFn_leaves _ p hp).trans p.leaves_le_two_pow_cost)

/-! ## Tensor powers -/

section Tensor

variable {B : Type}

/-- The `n`-th tensor (Kronecker) power of a square matrix, indexed by `n`-tuples. -/
def tensorPow (n : ℕ) (d : Matrix B B K) : Matrix (Fin n → B) (Fin n → B) K :=
  Matrix.of fun x y => ∏ i, d (x i) (y i)

/-- Tensor powers are multiplicative. -/
theorem tensorPow_mul [Fintype B] (n : ℕ) (d e : Matrix B B K) :
    tensorPow n d * tensorPow n e = tensorPow n (d * e) := by
  ext x z
  simp only [tensorPow, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp [Finset.prod_mul_distrib]

/-- The tensor power of the identity is the identity. -/
theorem tensorPow_one [DecidableEq B] (n : ℕ) : tensorPow n (1 : Matrix B B K) = 1 := by
  ext x y
  simp only [tensorPow, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp [funext_iff]

/-- The tensor power of a matrix with a right inverse has full rank `|B| ^ n`. -/
theorem rank_tensorPow [Fintype B] [DecidableEq B] (n : ℕ) {d e : Matrix B B K}
    (h : d * e = 1) :
    (tensorPow n d).rank = Fintype.card B ^ n := by
  have h' : tensorPow n d * tensorPow n e = 1 := by
    rw [tensorPow_mul, h, tensorPow_one]
  rw [rank_eq_card_of_mul_eq_one h']
  simp

end Tensor

/-! ## Application: set disjointness -/

/-- Disjointness of two subsets of `Fin n` given by their indicator strings: `true` iff no
position carries a `true` in both strings. -/
def disj (n : ℕ) (x y : Fin n → Bool) : Bool := decide (∀ i, ¬ (x i = true ∧ y i = true))

/-- The `2 × 2` matrix of disjointness on one position. -/
def disjBlock (K : Type*) [Field K] : Matrix Bool Bool K :=
  Matrix.of fun a b => if a && b then 0 else 1

/-- The inverse of `disjBlock`. -/
def disjBlockInv (K : Type*) [Field K] : Matrix Bool Bool K :=
  Matrix.of fun a b => if a && b then -1 else if a || b then 1 else 0

/-- `disjBlockInv` is a right inverse of `disjBlock`. -/
theorem disjBlock_mul_inv : disjBlock K * disjBlockInv K = 1 := by
  ext a b
  cases a <;> cases b <;> simp [disjBlock, disjBlockInv, Matrix.mul_apply]

/-- The matrix of disjointness is the `n`-th tensor power of the `2 × 2` block. -/
theorem commMatrix_disj (n : ℕ) : commMatrix K (disj n) = tensorPow n (disjBlock K) := by
  ext x y
  simp only [commMatrix, disj, tensorPow, disjBlock, Matrix.of_apply]
  have h : ∀ i, (if (x i && y i) = true then (0 : K) else 1) =
      if ¬ (x i = true ∧ y i = true) then 1 else 0 := by
    intro i
    cases x i <;> cases y i <;> simp
  simp only [h, Fintype.prod_boole]
  simp

/-- **The disjointness matrix has full rank** `2 ^ n`, over any field. -/
theorem rank_disj (n : ℕ) : (commMatrix K (disj n)).rank = 2 ^ n := by
  rw [commMatrix_disj, rank_tensorPow n disjBlock_mul_inv]
  simp

/-- **Disjointness, by rank.** Every protocol for disjointness of two subsets of an `n`-element
set has at least `2 ^ n` leaves, so it exchanges at least `n` bits. -/
theorem disj_cost (n : ℕ) (p : Prot (Fin n → Bool) (Fin n → Bool) Bool) (hp : p.eval = disj n) :
    2 ^ n ≤ p.leaves ∧ n ≤ p.cost := by
  have h := rank_le_leaves (K := ℚ) p
  rw [hp, rank_disj] at h
  exact ⟨h, (Nat.pow_le_pow_iff_right (by norm_num)).mp (h.trans p.leaves_le_two_pow_cost)⟩

/-- Disjointness of two finite sets, as a function on `Finset (Fin n)`. -/
def disjFinset (n : ℕ) (S T : Finset (Fin n)) : Bool := decide (Disjoint S T)

/-- A subset of `Fin n` and its indicator string. -/
def finsetEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := Finset.univ.filter fun i => x i = true
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

/-- The matrix of `disjFinset` is the matrix of `disj` with rows and columns renamed. -/
theorem commMatrix_disjFinset (n : ℕ) :
    commMatrix K (disjFinset n) =
      (commMatrix K (disj n)).submatrix (finsetEquiv n) (finsetEquiv n) := by
  ext S T
  simp [commMatrix, disjFinset, disj, finsetEquiv, Finset.disjoint_left]

/-- The matrix of disjointness on `Finset (Fin n)` has full rank `2 ^ n`. -/
theorem rank_disjFinset (n : ℕ) : (commMatrix K (disjFinset n)).rank = 2 ^ n := by
  rw [commMatrix_disjFinset, Matrix.rank_submatrix, rank_disj]

/-- **Disjointness of finite sets, by rank.** Every protocol deciding whether two subsets of
`Fin n` are disjoint has at least `2 ^ n` leaves, so it exchanges at least `n` bits. -/
theorem disjFinset_cost (n : ℕ) (p : Prot (Finset (Fin n)) (Finset (Fin n)) Bool)
    (hp : p.eval = disjFinset n) : 2 ^ n ≤ p.leaves ∧ n ≤ p.cost := by
  have h := rank_le_leaves (K := ℚ) p
  rw [hp, rank_disjFinset] at h
  exact ⟨h, (Nat.pow_le_pow_iff_right (by norm_num)).mp (h.trans p.leaves_le_two_pow_cost)⟩

/-! ## The partition number -/

/-- A family of rectangles `A j × B j` partitions the `true` inputs of `f`: it covers them (in
the sense of `PvsNP.Comm.Cover`) and no input lies in two different rectangles. -/
def RectPartition (f : X → Y → Bool) {ι : Type} (A : ι → X → Prop) (B : ι → Y → Prop) : Prop :=
  Cover f A B ∧ ∀ i j x y, A i x → B i y → A j x → B j y → i = j

/-- **Rank is at most the partition number.** If the ones of a 0/1 matrix are a disjoint union
of `r` combinatorial rectangles, then its rank is at most `r`. -/
theorem rank_le_card_of_partition [Fintype X] [Fintype Y] {ι : Type} [Fintype ι]
    (f : X → Y → Bool) (A : ι → X → Prop) (B : ι → Y → Prop) (h : RectPartition f A B) :
    (commMatrix K f).rank ≤ Fintype.card ι := by
  classical
  have hM : commMatrix K f = ∑ i, Matrix.vecMulVec (fun x => if A i x then (1 : K) else 0)
      (fun y => if B i y then (1 : K) else 0) := by
    ext x y
    simp only [commMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    by_cases hf : f x y = true
    · obtain ⟨i, hAi, hBi⟩ := h.1.2 x y hf
      rw [Finset.sum_eq_single i]
      · simp [hf, hAi, hBi]
      · intro j _ hji
        by_cases hAj : A j x
        · by_cases hBj : B j y
          · exact absurd (h.2 j i x y hAj hBj hAi hBi) hji
          · simp [hBj]
        · simp [hAj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have hz : ∀ i, (if A i x then (1 : K) else 0) * (if B i y then (1 : K) else 0) = 0 := by
        intro i
        by_cases hAi : A i x
        · by_cases hBi : B i y
          · exact absurd (h.1.1 i x y hAi hBi) hf
          · simp [hBi]
        · simp [hAi]
      simp [hf, hz]
  rw [hM]
  calc (∑ i, Matrix.vecMulVec (fun x => if A i x then (1 : K) else 0)
        (fun y => if B i y then (1 : K) else 0)).rank
      ≤ ∑ i : ι, (Matrix.vecMulVec (fun x => if A i x then (1 : K) else 0)
        (fun y => if B i y then (1 : K) else 0)).rank := rank_sum_le _ _
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => Matrix.rank_vecMulVec_le _ _
    _ = Fintype.card ι := by simp

/-- **Rank is at most the partition number, matrix form.** If `M` has a one at every position of
the pairwise disjoint rectangles `A i × B i` and zeros elsewhere, then `M.rank` is at most the
number of rectangles. -/
theorem rank_le_card_of_rectangles [Fintype X] [Fintype Y] {ι : Type} [Fintype ι]
    (M : Matrix X Y K) (A : ι → X → Prop) (B : ι → Y → Prop)
    (hone : ∀ i x y, A i x → B i y → M x y = 1)
    (hzero : ∀ x y, (∀ i, ¬ (A i x ∧ B i y)) → M x y = 0)
    (hdisj : ∀ i j x y, A i x → B i y → A j x → B j y → i = j) :
    M.rank ≤ Fintype.card ι := by
  classical
  have hM : M = commMatrix K (fun x y => decide (∃ i, A i x ∧ B i y)) := by
    ext x y
    simp only [commMatrix, Matrix.of_apply, decide_eq_true_eq]
    split_ifs with hx
    · obtain ⟨i, hAi, hBi⟩ := hx
      exact hone i x y hAi hBi
    · exact hzero x y fun i hi => hx ⟨i, hi⟩
  rw [hM]
  refine rank_le_card_of_partition _ A B ⟨⟨fun i x y hAi hBi => ?_, fun x y hxy => ?_⟩, hdisj⟩
  · exact decide_eq_true ⟨i, hAi, hBi⟩
  · exact of_decide_eq_true hxy

/-- **Protocols give partitions.** The leaves of a protocol that answer `true` partition the
`true` inputs into rectangles, so there is a partition with at most `p.leaves` rectangles.
Together with `rank_le_card_of_partition` this gives `rank_le_leaves` again. -/
theorem exists_partition_of_prot (p : Prot X Y Bool) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → X → Prop) (B : ι → Y → Prop),
      RectPartition p.eval A B ∧ Fintype.card ι ≤ p.leaves := by
  induction p with
  | leaf b =>
    cases b
    · refine ⟨Empty, inferInstance, fun i _ => i.elim, fun i _ => i.elim,
        ⟨⟨fun i => i.elim, fun x y h => ?_⟩, fun i => i.elim⟩, by simp⟩
      simp [Prot.eval] at h
    · exact ⟨Unit, inferInstance, fun _ _ => True, fun _ _ => True,
        ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨(), trivial, trivial⟩⟩,
          fun _ _ _ _ _ _ _ _ => rfl⟩, by simp [Prot.leaves]⟩
  | alice a l r ihl ihr =>
    obtain ⟨ι₁, _, A₁, B₁, ⟨⟨hin₁, hcov₁⟩, hd₁⟩, hc₁⟩ := ihl
    obtain ⟨ι₂, _, A₂, B₂, ⟨⟨hin₂, hcov₂⟩, hd₂⟩, hc₂⟩ := ihr
    refine ⟨ι₁ ⊕ ι₂, inferInstance,
      Sum.elim (fun i x => a x = false ∧ A₁ i x) (fun i x => a x = true ∧ A₂ i x),
      Sum.elim B₁ B₂, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rintro (i | i) x y ⟨ha, hA⟩ hB
      · simpa [Prot.eval, ha] using hin₁ i x y hA hB
      · simpa [Prot.eval, ha] using hin₂ i x y hA hB
    · intro x y h
      cases ha : a x
      · have h' : l.eval x y = true := by simpa [Prot.eval, ha] using h
        obtain ⟨i, hA, hB⟩ := hcov₁ x y h'
        exact ⟨Sum.inl i, ⟨ha, hA⟩, hB⟩
      · have h' : r.eval x y = true := by simpa [Prot.eval, ha] using h
        obtain ⟨i, hA, hB⟩ := hcov₂ x y h'
        exact ⟨Sum.inr i, ⟨ha, hA⟩, hB⟩
    · rintro (i | i) (j | j) x y ⟨ha, hA⟩ hB ⟨ha', hA'⟩ hB'
      · exact congrArg Sum.inl (hd₁ i j x y hA hB hA' hB')
      · rw [ha] at ha'
        cases ha'
      · rw [ha] at ha'
        cases ha'
      · exact congrArg Sum.inr (hd₂ i j x y hA hB hA' hB')
    · rw [Fintype.card_sum, Prot.leaves]
      omega
  | bob b l r ihl ihr =>
    obtain ⟨ι₁, _, A₁, B₁, ⟨⟨hin₁, hcov₁⟩, hd₁⟩, hc₁⟩ := ihl
    obtain ⟨ι₂, _, A₂, B₂, ⟨⟨hin₂, hcov₂⟩, hd₂⟩, hc₂⟩ := ihr
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim A₁ A₂,
      Sum.elim (fun i y => b y = false ∧ B₁ i y) (fun i y => b y = true ∧ B₂ i y),
      ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rintro (i | i) x y hA ⟨hb, hB⟩
      · simpa [Prot.eval, hb] using hin₁ i x y hA hB
      · simpa [Prot.eval, hb] using hin₂ i x y hA hB
    · intro x y h
      cases hb : b y
      · have h' : l.eval x y = true := by simpa [Prot.eval, hb] using h
        obtain ⟨i, hA, hB⟩ := hcov₁ x y h'
        exact ⟨Sum.inl i, hA, ⟨hb, hB⟩⟩
      · have h' : r.eval x y = true := by simpa [Prot.eval, hb] using h
        obtain ⟨i, hA, hB⟩ := hcov₂ x y h'
        exact ⟨Sum.inr i, hA, ⟨hb, hB⟩⟩
    · rintro (i | i) (j | j) x y hA ⟨hb, hB⟩ hA' ⟨hb', hB'⟩
      · exact congrArg Sum.inl (hd₁ i j x y hA hB hA' hB')
      · rw [hb] at hb'
        cases hb'
      · rw [hb] at hb'
        cases hb'
      · exact congrArg Sum.inr (hd₂ i j x y hA hB hA' hB')
    · rw [Fintype.card_sum, Prot.leaves]
      omega

/-- The hypothesis of `rank_le_card_of_partition` can be met: the ones of equality are
partitioned by the `|X|` one-point rectangles `{i} × {i}` (and by `rank_eqFn` no partition of
them is smaller). -/
theorem eqFn_partition [DecidableEq X] :
    RectPartition (eqFn X) (ι := X) (fun i x => x = i) (fun i y => y = i) := by
  refine ⟨⟨fun i x y hx hy => ?_, fun x y hxy => ?_⟩, fun i j x y hx _ hx' _ => ?_⟩
  · simp [eqFn, hx, hy]
  · have hxy' : x = y := by simpa [eqFn] using hxy
    exact ⟨x, rfl, hxy'.symm⟩
  · rw [← hx, ← hx']

/-- Every partition of the ones of equality into rectangles has at least `|X|` rectangles. -/
theorem eqFn_partition_card [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι]
    (A : ι → X → Prop) (B : ι → X → Prop) (h : RectPartition (eqFn X) A B) :
    Fintype.card X ≤ Fintype.card ι := by
  have h' := rank_le_card_of_partition (K := ℚ) _ A B h
  rwa [rank_eqFn] at h'

/-- Every partition of the ones of `geFn N` into rectangles has at least `N` rectangles. -/
theorem geFn_partition_card (N : ℕ) {ι : Type} [Fintype ι]
    (A : ι → Fin N → Prop) (B : ι → Fin N → Prop) (h : RectPartition (geFn N) A B) :
    N ≤ Fintype.card ι := by
  have h' := rank_le_card_of_partition (K := ℚ) _ A B h
  rwa [rank_geFn] at h'

/-- Every partition of the disjoint pairs of subsets of an `n`-element set into rectangles has
at least `2 ^ n` rectangles. -/
theorem disj_partition_card (n : ℕ) {ι : Type} [Fintype ι]
    (A : ι → (Fin n → Bool) → Prop) (B : ι → (Fin n → Bool) → Prop)
    (h : RectPartition (disj n) A B) : 2 ^ n ≤ Fintype.card ι := by
  have h' := rank_le_card_of_partition (K := ℚ) _ A B h
  rwa [rank_disj] at h'

end PvsNP.CommRank
