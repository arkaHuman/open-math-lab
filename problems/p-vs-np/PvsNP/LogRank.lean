import Mathlib
import PvsNP.Comm
import PvsNP.CommRank
import PvsNP.FoolingRank

/-!
# Upper bounds on deterministic communication in terms of rank

`PvsNP.CommRank` proves the lower bound `log₂ rank ≤ cost` for deterministic two-party
protocols. This file looks at the other direction: how much communication is enough, in terms
of the rank of the 0/1 matrix `commMatrix K f` of `f : X → Y → Bool`? The log-rank conjecture
(Lovász–Saks) says that `(log rank) ^ O(1)` bits are enough. It is an OPEN problem. It is NOT
proved here and nothing in this file claims it.

## What is proved

* Few distinct rows. `exists_determining_columns`: a matrix of rank `r` has `r` columns on
  which every row is determined. Hence `ncard_rows_le`, `ncard_cols_le`: a matrix of rank `r`
  with entries in a finite set `S` has at most `|S| ^ r` distinct rows and columns; and
  `ncard_rows_le_two_pow`, `ncard_cols_le_two_pow`: a Boolean function whose matrix has rank
  `r` has at most `2 ^ r` distinct rows and columns.
* The protocol of cost `rank + 1`. `exists_prot_of_classes`: if the row of Alice's input is
  determined by `c` bits, there is a protocol of cost at most `c + 1` with at most `2 ^ (c + 1)`
  leaves. `exists_prot_of_rank`: every `f` has a protocol of cost at most `rank + 1`.
  With `detCost f`, the least cost of a protocol for `f`, this gives `detCost_sandwich`:
  `⌈log₂ rank⌉ ≤ detCost f ≤ rank + 1`, over any field.
* Block rank inequalities. `rank_mul_add_rank_mul_le`: if `A * N * B = 0` then
  `rank (A * N) + rank (N * B) ≤ rank N`. `rank_offDiag_le`: for a block matrix
  `[[R, S], [P, Q]]`, `rank S + rank P ≤ rank M + rank R`. `rectRank_offDiag_le` is the same
  statement for a rectangle of a Boolean function inside a larger rectangle.
* The Nisan–Wigderson reduction (1995), for the number of leaves. `LargeMonoRect f c` says that
  every rectangle of `f` contains a monochromatic rectangle of relative size at least
  `2 ^ (-c)`. `nw_step` is one step of the decomposition, `nw_induction` the recursion, and the
  conclusions are `nw_leaves_of_card` and `nw_leaves`: under `LargeMonoRect f c` some protocol
  for `f` has at most `16 * (2 ^ c * (2 * r + 1) + 1) ^ ⌈log₂ r⌉` leaves, `r` being the rank;
  in bits (`nw_clog_leaves`), `log₂ leaves ≤ 4 + ⌈log₂ r⌉ * (c + ⌈log₂ (2 * r + 1)⌉ + 1)`.
  The hypothesis can be met: `largeMonoRect_trivial` (always, with a large `c`) and
  `largeMonoRect_of_bits` (with `c = 2` for functions of one bit of each input).
* Examples. `detCost_eqFn_bits`: equality on `n` bits has rank `2 ^ n`, so `rank + 1` is useless
  there, and `n ≤ detCost ≤ n + 1`. `detCost_andFn_le`, `detCost_xorFn_le`: functions of rank at
  most `1` and `2` with protocols of cost at most `2` and `3`, whatever the sizes of `X`, `Y`.

## Idea of the proofs

Choose `r` columns spanning the column space; a row is determined by its entries in these
columns, and for a 0/1 matrix these are `r` bits. Alice sends them and Bob answers. For the
block inequality, factor `N = U * V` through `Fin (rank N)` and apply Sylvester's inequality to
`(A * U) * (V * B) = 0`. For Nisan–Wigderson, take a large monochromatic rectangle `A × B` in
the current rectangle `A' × B'`. By the block inequality one of the blocks `A × (B' \ B)`,
`(A' \ A) × B` has rank at most about half the rank. In the first case Alice says whether her
input is in `A`: if yes the rank is about halved, if no the area has shrunk by the factor
`1 - 2 ^ (-c)`. In the second case Bob does the same. The rank can be halved `⌈log₂ r⌉` times
and the area can shrink about `2 ^ c * log₂ (area)` times, which gives the leaf count. Removing
repeated rows and columns first makes the area at most `4 ^ r`.

## What is not proved

* The log-rank conjecture. The Nisan–Wigderson theorem is conditional on `LargeMonoRect f c`.
  Whether every Boolean matrix of rank `r` has a monochromatic rectangle of relative size
  `2 ^ (-(log r) ^ O(1))` is open; by Nisan and Wigderson it is equivalent to the conjecture.
  Only the direction "large monochromatic rectangles give few leaves" is formalized.
* A bound on the cost. `nw_leaves` bounds the number of LEAVES of a protocol, not its cost; the
  protocol built there can be deep. Turning few leaves into small cost needs the balancing of
  protocol trees, which is not formalized here.
* The hypothesis is stated for one function with one constant `c` for all its rectangles, not
  for a class of matrices with `c` depending on the rank.
* This is the deterministic two-party model only, with parties of unlimited computing power.
  By itself it says nothing about Turing machines, circuits, or the P versus NP question.
-/

namespace PvsNP.LogRank

open PvsNP.Comm PvsNP.CommRank PvsNP.FoolingRank Matrix

variable {X Y : Type} {K : Type*} [Field K]

/-! ## Few distinct rows -/

/-- **Determining columns.** A matrix of rank `r` has `r` columns such that two rows which agree
on these columns agree everywhere. -/
theorem exists_determining_columns {m n : Type*} [Finite m] (M : Matrix m n K) :
    ∃ c : Fin M.rank → n, ∀ x x', (∀ j, M x (c j) = M x' (c j)) → ∀ y, M x y = M x' y := by
  obtain ⟨v, hv, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  choose c hc using hv
  refine ⟨c, fun x x' hxx' y => ?_⟩
  let φ : (m → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : m => K) x -
      LinearMap.proj (R := K) (φ := fun _ : m => K) x'
  have hle : Submodule.span K (Set.range v) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h := hxx' j
    have hcj : M.col (c j) = v j := hc j
    have h' : v j x = v j x' := by rw [← hcj]; exact h
    simp [φ, h']
  have hy : M.col y ∈ Submodule.span K (Set.range v) := by
    rw [hspan]
    exact Submodule.subset_span ⟨y, rfl⟩
  have h0 : M.col y x - M.col y x' = 0 := by simpa [φ] using hle hy
  exact sub_eq_zero.mp h0

/-- **Determining rows.** A matrix of rank `r` has `r` rows such that two columns which agree on
these rows agree everywhere. -/
theorem exists_determining_rows {m n : Type*} [Finite m] [Finite n] (M : Matrix m n K) :
    ∃ d : Fin M.rank → m, ∀ y y', (∀ j, M (d j) y = M (d j) y') → ∀ x, M x y = M x y' := by
  obtain ⟨d, hd⟩ := exists_determining_columns Mᵀ
  refine ⟨fun j => d (Fin.cast (Matrix.rank_transpose M).symm j), fun y y' h x => ?_⟩
  refine hd y y' (fun j => ?_) x
  simpa using h (Fin.cast (Matrix.rank_transpose M) j)

/-- **Few distinct rows.** A matrix of rank `r` whose entries lie in a finite set `S` has at most
`|S| ^ r` distinct rows. -/
theorem ncard_rows_le {m n : Type*} [Finite m] (M : Matrix m n K) (S : Finset K)
    (hS : ∀ x y, M x y ∈ S) : (Set.range M.row).ncard ≤ S.card ^ M.rank := by
  obtain ⟨c, hc⟩ := exists_determining_columns M
  have hmem : ∀ (w : Set.range M.row) (j : Fin M.rank), (w : n → K) (c j) ∈ S := by
    rintro ⟨_, x, rfl⟩ j
    exact hS x (c j)
  let φ : Set.range M.row → (Fin M.rank → S) := fun w j => ⟨(w : n → K) (c j), hmem w j⟩
  have hφ : Function.Injective φ := by
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ h
    refine Subtype.ext (funext fun y => hc x x' (fun j => ?_) y)
    exact congrArg Subtype.val (congrFun h j)
  have h := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_coe_set_eq, Nat.card_fun] at h
  simpa using h

/-- **Few distinct columns.** A matrix of rank `r` whose entries lie in a finite set `S` has at
most `|S| ^ r` distinct columns. -/
theorem ncard_cols_le {m n : Type*} [Finite m] [Finite n] (M : Matrix m n K) (S : Finset K)
    (hS : ∀ x y, M x y ∈ S) : (Set.range M.col).ncard ≤ S.card ^ M.rank := by
  have h := ncard_rows_le Mᵀ S fun y x => hS x y
  rwa [Matrix.rank_transpose] at h

/-! ## Boolean functions: a row is determined by `rank` bits -/

/-- Two entries of the 0/1 matrix are equal iff the two values of the function are equal. -/
theorem commMatrix_apply_eq_iff (f : X → Y → Bool) (x x' : X) (y y' : Y) :
    commMatrix K f x y = commMatrix K f x' y' ↔ f x y = f x' y' := by
  by_cases h : f x y = true <;> by_cases h' : f x' y' = true <;>
    simp [commMatrix, h, h']

/-- The matrix of the function with the roles of Alice and Bob exchanged is the transpose. -/
theorem commMatrix_flip (f : X → Y → Bool) :
    commMatrix K (fun y x => f x y) = (commMatrix K f)ᵀ := rfl

/-- For a Boolean function whose matrix has rank `r`, there are `r` inputs of Bob such that the
row `f x` of Alice's input `x` is determined by the `r` bits `f x (c j)`. -/
theorem exists_determining_columns_bool [Finite X] (f : X → Y → Bool) :
    ∃ c : Fin (commMatrix K f).rank → Y, ∀ x x', (∀ j, f x (c j) = f x' (c j)) → f x = f x' := by
  obtain ⟨c, hc⟩ := exists_determining_columns (commMatrix K f)
  refine ⟨c, fun x x' h => funext fun y => ?_⟩
  exact (commMatrix_apply_eq_iff f x x' y y).mp
    (hc x x' (fun j => (commMatrix_apply_eq_iff f x x' (c j) (c j)).mpr (h j)) y)

/-- For a Boolean function whose matrix has rank `r`, there are `r` inputs of Alice such that
the column of Bob's input `y` is determined by the `r` bits `f (d j) y`. -/
theorem exists_determining_rows_bool [Finite X] [Finite Y] (f : X → Y → Bool) :
    ∃ d : Fin (commMatrix K f).rank → X,
      ∀ y y', (∀ j, f (d j) y = f (d j) y') → ∀ x, f x y = f x y' := by
  obtain ⟨d, hd⟩ := exists_determining_rows (commMatrix K f)
  refine ⟨d, fun y y' h x => ?_⟩
  exact (commMatrix_apply_eq_iff f x x y y').mp
    (hd y y' (fun j => (commMatrix_apply_eq_iff f (d j) (d j) y y').mpr (h j)) x)

/-- **Few distinct rows, Boolean case.** A Boolean function whose matrix has rank `r` has at
most `2 ^ r` distinct rows. -/
theorem ncard_rows_le_two_pow [Finite X] (f : X → Y → Bool) :
    (Set.range f).ncard ≤ 2 ^ (commMatrix K f).rank := by
  obtain ⟨c, hc⟩ := exists_determining_columns_bool (K := K) f
  let φ : Set.range f → (Fin (commMatrix K f).rank → Bool) := fun w j => (w : Y → Bool) (c j)
  have hφ : Function.Injective φ := by
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ h
    exact Subtype.ext (hc x x' fun j => congrFun h j)
  have h := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_coe_set_eq, Nat.card_fun] at h
  simpa using h

/-- **Few distinct columns, Boolean case.** A Boolean function whose matrix has rank `r` has at
most `2 ^ r` distinct columns. -/
theorem ncard_cols_le_two_pow [Finite X] [Finite Y] (f : X → Y → Bool) :
    (Set.range fun y x => f x y).ncard ≤ 2 ^ (commMatrix K f).rank := by
  have h := ncard_rows_le_two_pow (K := K) fun y x => f x y
  rwa [commMatrix_flip, Matrix.rank_transpose] at h

/-! ## The protocol of cost `rank + 1` -/

/-- **Protocol from a classification of rows.** If, on a set `P` of inputs of Alice, the row
`f x` is determined by `c` bits `g x`, then some protocol of cost at most `c + 1`, with at most
`2 ^ (c + 1)` leaves, computes `f` on all inputs with `x` in `P`: Alice sends the `c` bits and
Bob sends the answer. -/
theorem exists_prot_of_classes (f : X → Y → Bool) :
    ∀ (c : ℕ) (P : X → Prop) (g : X → Fin c → Bool),
      (∀ x x', P x → P x' → g x = g x' → f x = f x') →
      ∃ p : Prot X Y Bool, (∀ x, P x → ∀ y, p.eval x y = f x y) ∧ p.cost ≤ c + 1 ∧
        p.leaves ≤ 2 ^ (c + 1) := by
  intro c
  induction c with
  | zero =>
    intro P g hg
    by_cases hP : ∃ x₀, P x₀
    · obtain ⟨x₀, hx₀⟩ := hP
      refine ⟨Prot.bob (fun y => f x₀ y) (Prot.leaf false) (Prot.leaf true), fun x hx y => ?_,
        by simp [Prot.cost], by simp [Prot.leaves]⟩
      have hrow : f x = f x₀ := hg x x₀ hx hx₀ (Subsingleton.elim _ _)
      rw [hrow]
      by_cases h : f x₀ y = true <;> simp [Prot.eval, h]
    · exact ⟨Prot.leaf false, fun x hx => absurd ⟨x, hx⟩ hP, by simp [Prot.cost],
        by simp [Prot.leaves]⟩
  | succ c ih =>
    intro P g hg
    have hsub : ∀ β : Bool, ∀ x x', (P x ∧ g x 0 = β) → (P x' ∧ g x' 0 = β) →
        (fun i : Fin c => g x i.succ) = (fun i : Fin c => g x' i.succ) → f x = f x' := by
      intro β x x' hx hx' h
      refine hg x x' hx.1 hx'.1 (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hx.2, hx'.2]
      · exact congrFun h j
    obtain ⟨p₀, hp₀, hc₀, hl₀⟩ := ih (fun x => P x ∧ g x 0 = false)
      (fun x i => g x i.succ) (hsub false)
    obtain ⟨p₁, hp₁, hc₁, hl₁⟩ := ih (fun x => P x ∧ g x 0 = true)
      (fun x i => g x i.succ) (hsub true)
    refine ⟨Prot.alice (fun x => g x 0) p₀ p₁, fun x hx y => ?_, ?_, ?_⟩
    · by_cases h : g x 0 = true
      · simpa [Prot.eval, h] using hp₁ x ⟨hx, h⟩ y
      · have h' : g x 0 = false := by simpa using h
        simpa [Prot.eval, h'] using hp₀ x ⟨hx, h'⟩ y
    · simp only [Prot.cost]
      omega
    · simp only [Prot.leaves, pow_succ] at hl₀ hl₁ ⊢
      omega

/-- **The protocol of cost `rank + 1`.** Every Boolean function on a finite set of inputs of
Alice has a protocol of cost at most `rank + 1` with at most `2 ^ (rank + 1)` leaves, where
`rank` is the rank of its 0/1 matrix over any field. -/
theorem exists_prot_of_rank [Finite X] (f : X → Y → Bool) :
    ∃ p : Prot X Y Bool, p.eval = f ∧ p.cost ≤ (commMatrix K f).rank + 1 ∧
      p.leaves ≤ 2 ^ ((commMatrix K f).rank + 1) := by
  obtain ⟨c, hc⟩ := exists_determining_columns_bool (K := K) f
  obtain ⟨p, hp, hcost, hleaves⟩ := exists_prot_of_classes f (commMatrix K f).rank
    (fun _ => True) (fun x j => f x (c j)) (fun x x' _ _ h => hc x x' fun j => congrFun h j)
  exact ⟨p, funext fun x => funext fun y => hp x trivial y, hcost, hleaves⟩

/-! ## Deterministic communication complexity, sandwiched by rank -/

/-- The deterministic communication complexity of `f`: the least cost of a protocol computing
`f`. (If no protocol computes `f` this is `0`; that cannot happen when `X` is finite, see
`exists_prot_cost_eq_detCost`.) -/
noncomputable def detCost (f : X → Y → Bool) : ℕ :=
  sInf {n | ∃ p : Prot X Y Bool, p.eval = f ∧ p.cost = n}

/-- A protocol computing `f` costs at least `detCost f`. -/
theorem detCost_le (f : X → Y → Bool) (p : Prot X Y Bool) (hp : p.eval = f) :
    detCost f ≤ p.cost :=
  Nat.sInf_le ⟨p, hp, rfl⟩

/-- For finite `X` the complexity `detCost f` is attained by a protocol computing `f`. -/
theorem exists_prot_cost_eq_detCost [Finite X] (f : X → Y → Bool) :
    ∃ p : Prot X Y Bool, p.eval = f ∧ p.cost = detCost f := by
  obtain ⟨p, hp, -, -⟩ := exists_prot_of_rank (K := ℚ) f
  exact Nat.sInf_mem (s := {n | ∃ p : Prot X Y Bool, p.eval = f ∧ p.cost = n}) ⟨_, p, hp, rfl⟩

/-- **Upper bound.** `detCost f ≤ rank + 1`. -/
theorem detCost_le_rank_succ [Finite X] (f : X → Y → Bool) :
    detCost f ≤ (commMatrix K f).rank + 1 := by
  obtain ⟨p, hp, hcost, -⟩ := exists_prot_of_rank (K := K) f
  exact (detCost_le f p hp).trans hcost

/-- **Lower bound.** `⌈log₂ rank⌉ ≤ detCost f`. -/
theorem clog_rank_le_detCost [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    Nat.clog 2 (commMatrix K f).rank ≤ detCost f := by
  obtain ⟨p, hp, hcost⟩ := exists_prot_cost_eq_detCost f
  rw [← hcost, ← hp]
  exact clog_rank_le_cost p

/-- **The sandwich.** Over any field, `⌈log₂ rank⌉ ≤ detCost f ≤ rank + 1`. -/
theorem detCost_sandwich [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    Nat.clog 2 (commMatrix K f).rank ≤ detCost f ∧ detCost f ≤ (commMatrix K f).rank + 1 :=
  ⟨clog_rank_le_detCost f, detCost_le_rank_succ f⟩

/-! ## A Frobenius-type inequality and the block rank inequality -/

/-- **A Frobenius-type rank inequality.** If `A * N * B = 0` then
`rank (A * N) + rank (N * B) ≤ rank N`. -/
theorem rank_mul_add_rank_mul_le {l m n o : Type*} [Fintype m] [Fintype n] [Finite o]
    (A : Matrix l m K) (N : Matrix m n K) (B : Matrix n o K) (h : A * N * B = 0) :
    (A * N).rank + (N * B).rank ≤ N.rank := by
  obtain ⟨U, V, hN⟩ := exists_rank_factorization N
  have hAN : A * N = A * U * V := by rw [Matrix.mul_assoc, ← hN]
  have hNB : N * B = U * (V * B) := by rw [← Matrix.mul_assoc, ← hN]
  have h0 : A * U * (V * B) = 0 := by rw [← Matrix.mul_assoc, ← hAN, h]
  have hs := Matrix.rank_mul_ge (A * U) (V * B)
  rw [h0, Matrix.rank_zero, Fintype.card_fin, zero_add] at hs
  have h1 : (A * N).rank ≤ (A * U).rank := by
    rw [hAN]
    exact Matrix.rank_mul_le_left _ _
  have h2 : (N * B).rank ≤ (V * B).rank := by
    rw [hNB]
    exact Matrix.rank_mul_le_right _ _
  omega

/-- A matrix padded with zero blocks has rank at most the rank of the matrix. -/
theorem rank_fromBlocks_zero_le {m₁ m₂ n₁ n₂ : Type*} [Finite m₁] [Finite m₂] [Finite n₁]
    [Finite n₂] (R : Matrix m₁ n₁ K) :
    (Matrix.fromBlocks R (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) 0).rank ≤ R.rank := by
  obtain ⟨U, V, hR⟩ := exists_rank_factorization R
  have h : Matrix.fromBlocks R (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) 0 =
      Matrix.fromRows U (0 : Matrix m₂ (Fin R.rank) K) *
        Matrix.fromCols V (0 : Matrix (Fin R.rank) n₂ K) := by
    rw [Matrix.fromRows_mul_fromCols, ← hR]
    simp
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp

/-- **Block rank inequality.** For a block matrix `[[R, S], [P, Q]]`, the ranks of the two
off-diagonal blocks add up to at most `rank M + rank R`. In particular, if `R` has rank at most
one, one of `S`, `P` has rank at most `(rank M + 1) / 2`. -/
theorem rank_offDiag_le {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁]
    [Fintype n₂] (R : Matrix m₁ n₁ K) (S : Matrix m₁ n₂ K) (P : Matrix m₂ n₁ K)
    (Q : Matrix m₂ n₂ K) : S.rank + P.rank ≤ (Matrix.fromBlocks R S P Q).rank + R.rank := by
  classical
  let N : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K := Matrix.fromBlocks 0 S P Q
  let E : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) K := Matrix.fromBlocks 1 0 0 0
  let F : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) K := Matrix.fromBlocks 1 0 0 0
  have hEN : E * N = Matrix.fromBlocks 0 S 0 0 := by
    simp [E, N, Matrix.fromBlocks_multiply]
  have hNF : N * F = Matrix.fromBlocks 0 0 P 0 := by
    simp [N, F, Matrix.fromBlocks_multiply]
  have hENF : E * N * F = 0 := by
    rw [hEN]
    simp [F, Matrix.fromBlocks_multiply]
  have h := rank_mul_add_rank_mul_le E N F hENF
  have hS : S.rank ≤ (E * N).rank := by
    rw [hEN]
    exact Matrix.rank_submatrix_le
      (Matrix.fromBlocks (0 : Matrix m₁ n₁ K) S (0 : Matrix m₂ n₁ K) 0) Sum.inl Sum.inr
  have hP : P.rank ≤ (N * F).rank := by
    rw [hNF]
    exact Matrix.rank_submatrix_le
      (Matrix.fromBlocks (0 : Matrix m₁ n₁ K) (0 : Matrix m₁ n₂ K) P 0) Sum.inr Sum.inl
  have hN : N.rank ≤ (Matrix.fromBlocks R S P Q).rank + R.rank := by
    have hsum : N = Matrix.fromBlocks R S P Q +
        Matrix.fromBlocks (-R) (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) 0 := by
      simp [N, Matrix.fromBlocks_add]
    have h₁ := CommRank.rank_add_le (Matrix.fromBlocks R S P Q)
      (Matrix.fromBlocks (-R) (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) 0)
    have h₂ := rank_fromBlocks_zero_le (m₂ := m₂) (n₂ := n₂) (-R)
    have h₃ := FoolingRank.rank_neg_le R
    rw [hsum]
    omega
  omega

/-! ## Sub-rectangles of a Boolean function -/

section Rectangles

variable [DecidableEq X] [DecidableEq Y]

/-- The restriction of `f` to the rectangle `A × B`: equal to `f` inside, `false` outside. -/
def restr (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (x : X) (y : Y) : Bool :=
  decide (x ∈ A) && decide (y ∈ B) && f x y

/-- Inside the rectangle the restriction agrees with `f`. -/
theorem restr_of_mem (f : X → Y → Bool) {A : Finset X} {B : Finset Y} {x : X} {y : Y}
    (hx : x ∈ A) (hy : y ∈ B) : restr f A B x y = f x y := by
  simp [restr, hx, hy]

/-- The matrix of a restriction: the matrix of `f` with zeros outside the rectangle. -/
theorem commMatrix_restr_apply (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (x : X) (y : Y) :
    commMatrix K (restr f A B) x y = if x ∈ A ∧ y ∈ B then commMatrix K f x y else 0 := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [commMatrix, restr, hx, hy]

/-- The rank of `f` on the rectangle `A × B`: the rank of the 0/1 matrix of `restr f A B`, that
is, of the matrix of `f` with all entries outside the rectangle replaced by zero. -/
noncomputable def rectRank (K : Type*) [Field K] (f : X → Y → Bool) (A : Finset X)
    (B : Finset Y) : ℕ :=
  (commMatrix K (restr f A B)).rank

/-- The matrix of a restriction is the matrix of `f` multiplied by two diagonal projections. -/
theorem commMatrix_restr [Fintype X] [Fintype Y] (f : X → Y → Bool) (A : Finset X)
    (B : Finset Y) :
    commMatrix K (restr f A B) =
      Matrix.diagonal (fun x => if x ∈ A then (1 : K) else 0) * commMatrix K f *
        Matrix.diagonal (fun y => if y ∈ B then (1 : K) else 0) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, commMatrix_restr_apply]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]

/-- The rank on a rectangle is at most the rank of the whole matrix. -/
theorem rectRank_le_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) (A : Finset X)
    (B : Finset Y) : rectRank K f A B ≤ (commMatrix K f).rank := by
  rw [rectRank, commMatrix_restr]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Restricting twice is restricting to the smaller rectangle. -/
theorem restr_restr (f : X → Y → Bool) {A A' : Finset X} {B B' : Finset Y} (hA : A ⊆ A')
    (hB : B ⊆ B') : restr (restr f A' B') A B = restr f A B := by
  funext x y
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · simp [restr, hx, hy, hA hx, hB hy]
    · simp [restr, hy]
  · simp [restr, hx]

/-- The rank on a rectangle is monotone in the rectangle. -/
theorem rectRank_mono [Fintype X] [Fintype Y] (f : X → Y → Bool) {A A' : Finset X}
    {B B' : Finset Y} (hA : A ⊆ A') (hB : B ⊆ B') :
    rectRank K f A B ≤ rectRank K f A' B' := by
  have h := rectRank_le_rank (K := K) (restr f A' B') A B
  simpa only [rectRank, restr_restr f hA hB] using h

/-- A monochromatic rectangle has rank at most one. -/
theorem rectRank_le_one [Finite Y] (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (b : Bool)
    (hmono : ∀ x ∈ A, ∀ y ∈ B, f x y = b) : rectRank K f A B ≤ 1 := by
  have h : commMatrix K (restr f A B) =
      Matrix.vecMulVec (fun x => if x ∈ A ∧ b = true then (1 : K) else 0)
        (fun y => if y ∈ B then (1 : K) else 0) := by
    ext x y
    rw [commMatrix_restr_apply, Matrix.vecMulVec_apply]
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · have hxy := hmono x hx y hy
        by_cases hb : b = true <;> simp [commMatrix, hx, hy, hxy, hb]
      · simp [hy]
    · simp [hx]
  rw [rectRank, h]
  exact Matrix.rank_vecMulVec_le _ _

/-- Splitting the columns of a rectangle splits its matrix into a sum. -/
theorem commMatrix_restr_sdiff_right (f : X → Y → Bool) (A : Finset X) {B B' : Finset Y}
    (hB : B ⊆ B') :
    commMatrix K (restr f A B') =
      commMatrix K (restr f A (B' \ B)) + commMatrix K (restr f A B) := by
  ext x y
  simp only [Matrix.add_apply, commMatrix_restr_apply, Finset.mem_sdiff]
  by_cases hy : y ∈ B
  · simp [hy, hB hy]
  · simp [hy]

/-- Splitting the rows of a rectangle splits its matrix into a sum. -/
theorem commMatrix_restr_sdiff_left (f : X → Y → Bool) {A A' : Finset X} (B : Finset Y)
    (hA : A ⊆ A') :
    commMatrix K (restr f A' B) =
      commMatrix K (restr f (A' \ A) B) + commMatrix K (restr f A B) := by
  ext x y
  simp only [Matrix.add_apply, commMatrix_restr_apply, Finset.mem_sdiff]
  by_cases hx : x ∈ A
  · simp [hx, hA hx]
  · simp [hx]

/-- Adding columns `B` to a rectangle raises the rank by at most the rank on `A × B`. -/
theorem rectRank_le_sdiff_right [Finite X] [Fintype Y] (f : X → Y → Bool) (A : Finset X)
    {B B' : Finset Y} (hB : B ⊆ B') :
    rectRank K f A B' ≤ rectRank K f A (B' \ B) + rectRank K f A B := by
  rw [rectRank, commMatrix_restr_sdiff_right f A hB]
  exact CommRank.rank_add_le _ _

/-- Adding rows `A` to a rectangle raises the rank by at most the rank on `A × B`. -/
theorem rectRank_le_sdiff_left [Finite X] [Fintype Y] (f : X → Y → Bool) {A A' : Finset X}
    (B : Finset Y) (hA : A ⊆ A') :
    rectRank K f A' B ≤ rectRank K f (A' \ A) B + rectRank K f A B := by
  rw [rectRank, commMatrix_restr_sdiff_left f B hA]
  exact CommRank.rank_add_le _ _

/-- **Block rank inequality for rectangles.** For a rectangle `A × B` inside `A' × B'`, the
ranks on the two off-diagonal blocks `A × (B' \ B)` and `(A' \ A) × B` add up to at most the rank
on `A' × B'` plus the rank on `A × B`. -/
theorem rectRank_offDiag_le [Fintype X] [Fintype Y] (f : X → Y → Bool) {A A' : Finset X}
    {B B' : Finset Y} (hA : A ⊆ A') (hB : B ⊆ B') :
    rectRank K f A (B' \ B) + rectRank K f (A' \ A) B ≤
      rectRank K f A' B' + rectRank K f A B := by
  let N : Matrix X Y K := commMatrix K (restr f A' B') + -commMatrix K (restr f A B)
  let DA : Matrix X X K := Matrix.diagonal fun x => if x ∈ A then (1 : K) else 0
  let DB : Matrix Y Y K := Matrix.diagonal fun y => if y ∈ B then (1 : K) else 0
  have h1 : DA * N = commMatrix K (restr f A (B' \ B)) := by
    ext x y
    simp only [DA, N, Matrix.diagonal_mul, Matrix.add_apply, Matrix.neg_apply,
      commMatrix_restr_apply, Finset.mem_sdiff]
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · simp [hx, hy, hA hx, hB hy]
      · simp [hx, hy, hA hx]
    · simp [hx]
  have h2 : N * DB = commMatrix K (restr f (A' \ A) B) := by
    ext x y
    simp only [DB, N, Matrix.mul_diagonal, Matrix.add_apply, Matrix.neg_apply,
      commMatrix_restr_apply, Finset.mem_sdiff]
    by_cases hy : y ∈ B
    · by_cases hx : x ∈ A
      · simp [hx, hy, hA hx, hB hy]
      · simp [hx, hy, hB hy]
    · simp [hy]
  have h3 : DA * N * DB = 0 := by
    rw [h1]
    ext x y
    simp only [DB, Matrix.mul_diagonal, commMatrix_restr_apply, Finset.mem_sdiff,
      Matrix.zero_apply]
    by_cases hy : y ∈ B <;> simp [hy]
  have h := rank_mul_add_rank_mul_le DA N DB h3
  rw [h1, h2] at h
  have h₁ : N.rank ≤
      (commMatrix K (restr f A' B')).rank + (-commMatrix K (restr f A B)).rank :=
    CommRank.rank_add_le _ _
  have h₂ := FoolingRank.rank_neg_le (commMatrix K (restr f A B))
  unfold rectRank
  omega

end Rectangles

/-! ## Relabelling the inputs of a protocol -/

/-- Relabel the inputs of a protocol: run `p` on `u x` and `v y`. -/
def comapProt {X' Y' Z : Type} (u : X → X') (v : Y → Y') : Prot X' Y' Z → Prot X Y Z
  | Prot.leaf z => Prot.leaf z
  | Prot.alice a l r => Prot.alice (fun x => a (u x)) (comapProt u v l) (comapProt u v r)
  | Prot.bob b l r => Prot.bob (fun y => b (v y)) (comapProt u v l) (comapProt u v r)

/-- The relabelled protocol answers what `p` answers on the relabelled inputs. -/
theorem comapProt_eval {X' Y' Z : Type} (u : X → X') (v : Y → Y') (p : Prot X' Y' Z) (x : X)
    (y : Y) : (comapProt u v p).eval x y = p.eval (u x) (v y) := by
  induction p with
  | leaf z => rfl
  | alice a l r ihl ihr => simp [comapProt, Prot.eval, ihl, ihr]
  | bob b l r ihl ihr => simp [comapProt, Prot.eval, ihl, ihr]

/-- Relabelling does not change the number of leaves. -/
theorem comapProt_leaves {X' Y' Z : Type} (u : X → X') (v : Y → Y') (p : Prot X' Y' Z) :
    (comapProt u v p).leaves = p.leaves := by
  induction p with
  | leaf z => rfl
  | alice a l r ihl ihr => simp [comapProt, Prot.leaves, ihl, ihr]
  | bob b l r ihl ihr => simp [comapProt, Prot.leaves, ihl, ihr]

/-! ## Arithmetic for the Nisan–Wigderson recursion -/

/-- If the area shrinks by the factor `(q - 1) / q`, one unit of the budget `t` is saved. -/
theorem shrink_step {q area s t : ℕ} (hs : q * s ≤ (q - 1) * area)
    (H : area * (q - 1) ^ (t + 1) < q ^ (t + 1)) : s * (q - 1) ^ t < q ^ t := by
  have h1 : q * (s * (q - 1) ^ t) ≤ area * (q - 1) ^ (t + 1) := by
    calc q * (s * (q - 1) ^ t) = (q * s) * (q - 1) ^ t := by ring
      _ ≤ ((q - 1) * area) * (q - 1) ^ t := Nat.mul_le_mul_right _ hs
      _ = area * (q - 1) ^ (t + 1) := by ring
  have h2 : q * (s * (q - 1) ^ t) < q * q ^ t := by
    rw [← pow_succ']
    exact lt_of_le_of_lt h1 H
  exact lt_of_mul_lt_mul_left h2 (Nat.zero_le q)

/-- Removing the rows of a rectangle `a × b` of relative size at least `1 / q` from a rectangle
`a' × b'` shrinks its area by the factor `(q - 1) / q`. -/
theorem area_shrink {q a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (hbig : a' * b' ≤ q * (a * b)) : q * ((a' - a) * b') ≤ (q - 1) * (a' * b') := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have h1 : (a' - a) * b' + a * b' = a' * b' := by rw [← add_mul, Nat.sub_add_cancel ha]
    have h2 : a * b ≤ a * b' := Nat.mul_le_mul_left a hb
    simp only [Nat.add_sub_cancel]
    generalize (a' - a) * b' = u at h1 ⊢
    generalize a * b' = v at h1 h2
    generalize a' * b' = w at h1 hbig ⊢
    generalize a * b = z at h2 hbig
    have h3 : (k + 1) * u + (k + 1) * v = (k + 1) * w := by rw [← mul_add, h1]
    have h4 : (k + 1) * z ≤ (k + 1) * v := Nat.mul_le_mul_left _ h2
    nlinarith

/-- The inequality behind the leaf count. -/
theorem leaves_step (t e : ℕ) :
    (t + 1) ^ (e + 1) + (t + 1 + 1) ^ e ≤ (t + 1 + 1) ^ (e + 1) := by
  have h : (t + 1) ^ e ≤ (t + 1 + 1) ^ e := Nat.pow_le_pow_left (by omega) e
  calc (t + 1) ^ (e + 1) + (t + 1 + 1) ^ e = (t + 1) ^ e * (t + 1) + (t + 1 + 1) ^ e := by
        rw [pow_succ]
    _ ≤ (t + 1 + 1) ^ e * (t + 1) + (t + 1 + 1) ^ e :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
    _ = (t + 1 + 1) ^ (e + 1) := by ring

/-- A form of Bernoulli's inequality in `ℕ`. -/
theorem pow_add_mul_pow_le (m n : ℕ) : m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (m ^ (n + 1) + (n + 1) * m ^ n) * (m + 1) =
        m ^ (n + 1 + 1) + (n + 1 + 1) * m ^ (n + 1) + (n + 1) * m ^ n := by ring
    calc m ^ (n + 1 + 1) + (n + 1 + 1) * m ^ (n + 1)
        ≤ (m ^ (n + 1) + (n + 1) * m ^ n) * (m + 1) := by rw [h]; exact Nat.le_add_right _ _
      _ ≤ (m + 1) ^ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ ih
      _ = (m + 1) ^ (n + 1 + 1) := by ring

/-- `(1 - 1 / q) ^ q ≤ 1 / 2`, without division. -/
theorem two_mul_pred_pow_le {q : ℕ} (hq : 0 < q) : 2 * (q - 1) ^ q ≤ q ^ q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := pow_add_mul_pow_le m m
  have h' : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ m)
  linarith

/-- **The budget.** An area below `2 ^ k` is exhausted after `q * k` shrinking steps. -/
theorem budget {q area k : ℕ} (hq : 0 < q) (hk : area < 2 ^ k) :
    area * (q - 1) ^ (q * k) < q ^ (q * k) := by
  have h1 : 2 ^ k * (q - 1) ^ (q * k) ≤ q ^ (q * k) := by
    calc 2 ^ k * (q - 1) ^ (q * k) = (2 * (q - 1) ^ q) ^ k := by rw [mul_pow, ← pow_mul]
      _ ≤ (q ^ q) ^ k := Nat.pow_le_pow_left (two_mul_pred_pow_le hq) k
      _ = q ^ (q * k) := by rw [← pow_mul]
  rcases Nat.eq_zero_or_pos ((q - 1) ^ (q * k)) with h0 | h0
  · rw [h0, mul_zero]
    exact pow_pos hq _
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hk h0) h1

/-! ## The Nisan–Wigderson reduction to large monochromatic rectangles -/

/-- `LargeMonoRect f c`: every rectangle `A' × B'` contains a monochromatic rectangle `A × B`
of relative size at least `2 ^ (-c)`, that is, with `|A'| * |B'| ≤ 2 ^ c * (|A| * |B|)`. -/
def LargeMonoRect (f : X → Y → Bool) (c : ℕ) : Prop :=
  ∀ (A' : Finset X) (B' : Finset Y), ∃ (A : Finset X) (B : Finset Y) (b : Bool),
    A ⊆ A' ∧ B ⊆ B' ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      A'.card * B'.card ≤ 2 ^ c * (A.card * B.card)

/-- The hypothesis `LargeMonoRect f c` can always be met for `c` large: a single entry is a
monochromatic rectangle. (The content of the hypothesis is a small `c`.) -/
theorem largeMonoRect_trivial [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    LargeMonoRect f (Nat.clog 2 (Fintype.card X * Fintype.card Y)) := by
  intro A' B'
  by_cases hne : A'.Nonempty ∧ B'.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
    refine ⟨{x₀}, {y₀}, f x₀ y₀, by simpa using hx₀, by simpa using hy₀, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    · simp only [Finset.card_singleton, mul_one]
      calc A'.card * B'.card ≤ Fintype.card X * Fintype.card Y :=
            Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
        _ ≤ 2 ^ Nat.clog 2 (Fintype.card X * Fintype.card Y) :=
            Nat.le_pow_clog (by norm_num) _
  · refine ⟨∅, ∅, false, Finset.empty_subset _, Finset.empty_subset _, by simp, ?_⟩
    have h0 : A'.card * B'.card = 0 := by
      rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      rcases hne with h | h <;> simp [h]
    simp [h0]

/-- Among the elements of a finite set, one of the two values of a bit is taken at least half of
the time. -/
theorem exists_majority (A' : Finset X) (a : X → Bool) :
    ∃ α : Bool, A'.card ≤ 2 * (A'.filter fun x => a x = α).card := by
  have h := Finset.card_filter_add_card_filter_not (s := A') (fun x => a x = true)
  have hfalse : (A'.filter fun x => ¬ a x = true) = A'.filter fun x => a x = false := by
    ext x
    simp
  rw [hfalse] at h
  by_cases hle : (A'.filter fun x => a x = false).card ≤ (A'.filter fun x => a x = true).card
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

/-- The hypothesis `LargeMonoRect f c` holds with the constant `c = 2`, whatever the sizes of `X`
and `Y`, for every function that depends on one bit of each input: one of the four blocks
"`a x = α`, `b y = β`" covers a quarter of any rectangle. -/
theorem largeMonoRect_of_bits (F : Bool → Bool → Bool) (a : X → Bool) (b : Y → Bool) :
    LargeMonoRect (fun x y => F (a x) (b y)) 2 := by
  intro A' B'
  obtain ⟨α, hα⟩ := exists_majority A' a
  obtain ⟨β, hβ⟩ := exists_majority B' b
  refine ⟨A'.filter fun x => a x = α, B'.filter fun y => b y = β, F α β,
    Finset.filter_subset _ _, Finset.filter_subset _ _, fun x hx y hy => ?_, ?_⟩
  · show F (a x) (b y) = F α β
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  · calc A'.card * B'.card
        ≤ (2 * (A'.filter fun x => a x = α).card) * (2 * (B'.filter fun y => b y = β).card) :=
          Nat.mul_le_mul hα hβ
      _ = 2 ^ 2 * ((A'.filter fun x => a x = α).card * (B'.filter fun y => b y = β).card) := by
          ring

section NisanWigderson

variable [DecidableEq X] [DecidableEq Y]

/-- **One step of the Nisan–Wigderson decomposition.** Let `A × B` be a monochromatic rectangle
inside `A' × B'` and let `r` be the rank on `A' × B'`. Then the rank on `A × B'` is at most
`(r + 1) / 2 + 1` (so Alice can split her inputs into `A` and `A' \ A`), or the rank on `A' × B`
is at most `(r + 1) / 2 + 1` (so Bob can split his inputs into `B` and `B' \ B`). -/
theorem nw_step [Fintype X] [Fintype Y] (f : X → Y → Bool) {A A' : Finset X} {B B' : Finset Y}
    (b : Bool) (hA : A ⊆ A') (hB : B ⊆ B') (hmono : ∀ x ∈ A, ∀ y ∈ B, f x y = b) :
    rectRank K f A B' ≤ (rectRank K f A' B' + 1) / 2 + 1 ∨
      rectRank K f A' B ≤ (rectRank K f A' B' + 1) / 2 + 1 := by
  have h1 := rectRank_offDiag_le (K := K) f hA hB
  have h2 := rectRank_le_one (K := K) f A B b hmono
  have h3 := rectRank_le_sdiff_right (K := K) f A hB
  have h4 := rectRank_le_sdiff_left (K := K) f B hA
  omega

/-- **The Nisan–Wigderson recursion.** Under `LargeMonoRect f c`, a rectangle `A' × B'` on which
the rank is at most `2 ^ e + 2` and whose area is exhausted after `t` shrinking steps has a
protocol, correct on the rectangle, with at most `16 * (t + 1) ^ e` leaves. -/
theorem nw_induction [Fintype X] [Fintype Y] (f : X → Y → Bool) (c : ℕ)
    (hf : LargeMonoRect f c) :
    ∀ (e t : ℕ) (A' : Finset X) (B' : Finset Y),
      rectRank K f A' B' ≤ 2 ^ e + 2 →
      A'.card * B'.card * (2 ^ c - 1) ^ t < (2 ^ c) ^ t →
      ∃ p : Prot X Y Bool, (∀ x ∈ A', ∀ y ∈ B', p.eval x y = f x y) ∧
        p.leaves ≤ 16 * (t + 1) ^ e := by
  intro e
  induction e with
  | zero =>
    intro t A' B' hr _
    obtain ⟨p, hp, -, hl⟩ := exists_prot_of_rank (K := K) (restr f A' B')
    refine ⟨p, fun x hx y hy => ?_, ?_⟩
    · rw [hp, restr_of_mem f hx hy]
    · have h3 : (commMatrix K (restr f A' B')).rank ≤ 3 := by simpa [rectRank] using hr
      calc p.leaves ≤ 2 ^ ((commMatrix K (restr f A' B')).rank + 1) := hl
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 16 * (t + 1) ^ 0 := by norm_num
  | succ e ihe =>
    intro t
    induction t with
    | zero =>
      intro A' B' _ harea
      have h0 : A'.card * B'.card = 0 := by simpa using harea
      refine ⟨Prot.leaf false, fun x hx y hy => ?_, by simp [Prot.leaves]⟩
      exfalso
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · rw [Finset.card_eq_zero] at h
        rw [h] at hx
        simp at hx
      · rw [Finset.card_eq_zero] at h
        rw [h] at hy
        simp at hy
    | succ t iht =>
      intro A' B' hr harea
      obtain ⟨A, B, b, hA, hB, hmono, hbig⟩ := hf A' B'
      have hoff := rectRank_offDiag_le (K := K) f hA hB
      have hone := rectRank_le_one (K := K) f A B b hmono
      have hcA : A.card ≤ A'.card := Finset.card_le_card hA
      have hcB : B.card ≤ B'.card := Finset.card_le_card hB
      have hr' : rectRank K f A' B' ≤ 2 * 2 ^ e + 2 := by
        rw [← pow_succ']
        exact hr
      have hstep := leaves_step t e
      by_cases hS : rectRank K f A (B' \ B) ≤ 2 ^ e + 1
      · -- Alice says whether her input is in `A`.
        have hr₁ : rectRank K f A B' ≤ 2 ^ e + 2 := by
          have h := rectRank_le_sdiff_right (K := K) f A hB
          omega
        have harea₁ : A.card * B'.card * (2 ^ c - 1) ^ (t + 1) < (2 ^ c) ^ (t + 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcA)) harea
        obtain ⟨p₁, hp₁, hl₁⟩ := ihe (t + 1) A B' hr₁ harea₁
        have hr₀ : rectRank K f (A' \ A) B' ≤ 2 ^ (e + 1) + 2 :=
          (rectRank_mono f Finset.sdiff_subset (Finset.Subset.refl _)).trans hr
        have harea₀ : (A' \ A).card * B'.card * (2 ^ c - 1) ^ t < (2 ^ c) ^ t := by
          refine shrink_step ?_ harea
          rw [Finset.card_sdiff_of_subset hA]
          exact area_shrink hcA hcB hbig
        obtain ⟨p₀, hp₀, hl₀⟩ := iht (A' \ A) B' hr₀ harea₀
        refine ⟨Prot.alice (fun x => decide (x ∈ A)) p₀ p₁, fun x hx y hy => ?_, ?_⟩
        · by_cases hxA : x ∈ A
          · simpa [Prot.eval, hxA] using hp₁ x hxA y hy
          · simpa [Prot.eval, hxA] using hp₀ x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩) y hy
        · simp only [Prot.leaves]
          omega
      · -- Bob says whether his input is in `B`.
        have hr₁ : rectRank K f A' B ≤ 2 ^ e + 2 := by
          have h := rectRank_le_sdiff_left (K := K) f B hA
          omega
        have harea₁ : A'.card * B.card * (2 ^ c - 1) ^ (t + 1) < (2 ^ c) ^ (t + 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcB)) harea
        obtain ⟨p₁, hp₁, hl₁⟩ := ihe (t + 1) A' B hr₁ harea₁
        have hr₀ : rectRank K f A' (B' \ B) ≤ 2 ^ (e + 1) + 2 :=
          (rectRank_mono f (Finset.Subset.refl _) Finset.sdiff_subset).trans hr
        have harea₀ : A'.card * (B' \ B).card * (2 ^ c - 1) ^ t < (2 ^ c) ^ t := by
          refine shrink_step ?_ harea
          rw [Finset.card_sdiff_of_subset hB]
          have h := area_shrink (q := 2 ^ c) hcB hcA
            (by rw [mul_comm B'.card, mul_comm B.card]; exact hbig)
          rwa [mul_comm (B'.card - B.card), mul_comm B'.card] at h
        obtain ⟨p₀, hp₀, hl₀⟩ := iht A' (B' \ B) hr₀ harea₀
        refine ⟨Prot.bob (fun y => decide (y ∈ B)) p₀ p₁, fun x hx y hy => ?_, ?_⟩
        · by_cases hyB : y ∈ B
          · simpa [Prot.eval, hyB] using hp₁ x hx y hyB
          · simpa [Prot.eval, hyB] using hp₀ x hx y (Finset.mem_sdiff.mpr ⟨hy, hyB⟩)
        · simp only [Prot.leaves]
          omega

/-- Representatives of the classes of a map `g` into a finite type: a map `rep` constant on the
classes, with at most `|α|` values. -/
theorem exists_representatives [Fintype X] [Nonempty X] {α : Type} [Fintype α] [DecidableEq α]
    (g : X → α) :
    ∃ rep : X → X, (∀ x, g (rep x) = g x) ∧ (Finset.univ.image rep).card ≤ Fintype.card α := by
  refine ⟨fun x => Function.invFun g (g x), fun x => Function.invFun_eq ⟨x, rfl⟩, ?_⟩
  have h : Finset.univ.image (fun x => Function.invFun g (g x)) =
      (Finset.univ.image g).image (Function.invFun g) := by
    rw [Finset.image_image]
    rfl
  rw [h]
  exact Finset.card_image_le.trans (Finset.card_le_univ _)

/-- **Nisan–Wigderson, leaf bound in terms of the size of the matrix.** If every rectangle of
`f` contains a monochromatic rectangle of relative size at least `2 ^ (-c)`, then `f` has a
protocol with at most `16 * (2 ^ c * (⌊log₂ (|X| * |Y|)⌋ + 1) + 1) ^ ⌈log₂ rank⌉` leaves. -/
theorem nw_leaves_of_card [Fintype X] [Fintype Y] (f : X → Y → Bool) (c : ℕ)
    (hf : LargeMonoRect f c) :
    ∃ p : Prot X Y Bool, p.eval = f ∧
      p.leaves ≤ 16 * (2 ^ c * (Nat.log 2 (Fintype.card X * Fintype.card Y) + 1) + 1) ^
        Nat.clog 2 (commMatrix K f).rank := by
  have hr : rectRank K f Finset.univ Finset.univ ≤ 2 ^ Nat.clog 2 (commMatrix K f).rank + 2 :=
    ((rectRank_le_rank f _ _).trans (Nat.le_pow_clog (by norm_num) _)).trans
      (Nat.le_add_right _ _)
  have harea : (Finset.univ : Finset X).card * (Finset.univ : Finset Y).card *
      (2 ^ c - 1) ^ (2 ^ c * (Nat.log 2 (Fintype.card X * Fintype.card Y) + 1)) <
      (2 ^ c) ^ (2 ^ c * (Nat.log 2 (Fintype.card X * Fintype.card Y) + 1)) := by
    rw [Finset.card_univ, Finset.card_univ]
    exact budget (pow_pos two_pos c) (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨p, hp, hl⟩ := nw_induction (K := K) f c hf _ _ Finset.univ Finset.univ hr harea
  exact ⟨p, funext fun x => funext fun y => hp x (Finset.mem_univ x) y (Finset.mem_univ y), hl⟩

/-- **Nisan–Wigderson, leaf bound in terms of the rank only.** If every rectangle of `f`
contains a monochromatic rectangle of relative size at least `2 ^ (-c)`, then `f` has a protocol
with at most `16 * (2 ^ c * (2 * r + 1) + 1) ^ ⌈log₂ r⌉` leaves, where `r` is the rank of the
0/1 matrix of `f`. So `log₂ leaves = O(c * log r + (log r) ^ 2)`. -/
theorem nw_leaves [Fintype X] [Fintype Y] (f : X → Y → Bool) (c : ℕ) (hf : LargeMonoRect f c) :
    ∃ p : Prot X Y Bool, p.eval = f ∧
      p.leaves ≤ 16 * (2 ^ c * (2 * (commMatrix K f).rank + 1) + 1) ^
        Nat.clog 2 (commMatrix K f).rank := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Prot.leaf false, funext fun x => isEmptyElim x, Nat.succ_le_of_lt (by positivity)⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨Prot.leaf false, funext fun x => funext fun y => isEmptyElim y,
      Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨cc, hcc⟩ := exists_determining_columns_bool (K := K) f
  obtain ⟨dd, hdd⟩ := exists_determining_rows_bool (K := K) f
  obtain ⟨repX, hrepX, hcardX⟩ := exists_representatives (fun x j => f x (cc j))
  obtain ⟨repY, hrepY, hcardY⟩ := exists_representatives (fun y j => f (dd j) y)
  have hrowX : ∀ x, f (repX x) = f x := fun x => hcc _ _ fun j => congrFun (hrepX x) j
  have hcolY : ∀ y x, f x (repY y) = f x y := fun y x =>
    hdd _ _ (fun j => congrFun (hrepY y) j) x
  have hcardX' : (Finset.univ.image repX).card ≤ 2 ^ (commMatrix K f).rank := by
    simpa using hcardX
  have hcardY' : (Finset.univ.image repY).card ≤ 2 ^ (commMatrix K f).rank := by
    simpa using hcardY
  have hr : rectRank K f (Finset.univ.image repX) (Finset.univ.image repY) ≤
      2 ^ Nat.clog 2 (commMatrix K f).rank + 2 :=
    ((rectRank_le_rank f _ _).trans (Nat.le_pow_clog (by norm_num) _)).trans
      (Nat.le_add_right _ _)
  have hlt : (Finset.univ.image repX).card * (Finset.univ.image repY).card <
      2 ^ (2 * (commMatrix K f).rank + 1) := by
    calc (Finset.univ.image repX).card * (Finset.univ.image repY).card
        ≤ 2 ^ (commMatrix K f).rank * 2 ^ (commMatrix K f).rank :=
          Nat.mul_le_mul hcardX' hcardY'
      _ = 2 ^ (2 * (commMatrix K f).rank) := by rw [← pow_add, two_mul]
      _ < 2 ^ (2 * (commMatrix K f).rank + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨p, hp, hl⟩ := nw_induction (K := K) f c hf _ _ _ _ hr
    (budget (pow_pos two_pos c) hlt)
  refine ⟨comapProt repX repY p, funext fun x => funext fun y => ?_, ?_⟩
  · rw [comapProt_eval, hp _ (Finset.mem_image_of_mem repX (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem repY (Finset.mem_univ y)), hrowX x, hcolY y x]
  · rw [comapProt_leaves]
    exact hl

/-- **Nisan–Wigderson, in bits.** Under `LargeMonoRect f c`, some protocol for `f` has a number
of leaves whose logarithm is at most `4 + ⌈log₂ r⌉ * (c + ⌈log₂ (2 * r + 1)⌉ + 1)`, where `r` is
the rank: a bound of the form `O(c * log r + (log r) ^ 2)`. -/
theorem nw_clog_leaves [Fintype X] [Fintype Y] (f : X → Y → Bool) (c : ℕ)
    (hf : LargeMonoRect f c) :
    ∃ p : Prot X Y Bool, p.eval = f ∧
      Nat.clog 2 p.leaves ≤ 4 + Nat.clog 2 (commMatrix K f).rank *
        (c + Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1) := by
  obtain ⟨p, hp, hl⟩ := nw_leaves (K := K) f c hf
  refine ⟨p, hp, Nat.clog_le_of_le_pow ?_⟩
  have hL : 2 * (commMatrix K f).rank + 1 ≤ 2 ^ Nat.clog 2 (2 * (commMatrix K f).rank + 1) :=
    Nat.le_pow_clog (by norm_num) _
  have hpos : 1 ≤ 2 ^ c * 2 ^ Nat.clog 2 (2 * (commMatrix K f).rank + 1) :=
    Nat.succ_le_of_lt (by positivity)
  have hbase : 2 ^ c * (2 * (commMatrix K f).rank + 1) + 1 ≤
      2 ^ (c + Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1) := by
    calc 2 ^ c * (2 * (commMatrix K f).rank + 1) + 1
        ≤ 2 ^ c * 2 ^ Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hL) _
      _ ≤ 2 ^ c * 2 ^ Nat.clog 2 (2 * (commMatrix K f).rank + 1) +
          2 ^ c * 2 ^ Nat.clog 2 (2 * (commMatrix K f).rank + 1) :=
          Nat.add_le_add_left hpos _
      _ = 2 ^ (c + Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1) := by ring
  calc p.leaves ≤ 16 * (2 ^ c * (2 * (commMatrix K f).rank + 1) + 1) ^
        Nat.clog 2 (commMatrix K f).rank := hl
    _ ≤ 16 * (2 ^ (c + Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1)) ^
        Nat.clog 2 (commMatrix K f).rank :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = 2 ^ (4 + Nat.clog 2 (commMatrix K f).rank *
        (c + Nat.clog 2 (2 * (commMatrix K f).rank + 1) + 1)) := by
        rw [← pow_mul, pow_add, mul_comm (Nat.clog 2 (commMatrix K f).rank)]
        norm_num

end NisanWigderson

/-! ## Examples -/

/-- Any function of an `n`-bit input of Alice costs at most `n + 1`: she sends her input and
Bob sends the answer. -/
theorem detCost_le_bits (n : ℕ) (f : (Fin n → Bool) → Y → Bool) : detCost f ≤ n + 1 := by
  obtain ⟨p, hp, hc, -⟩ := exists_prot_of_classes f n (fun _ => True) id
    (fun x x' _ _ h => by rw [show x = x' from h])
  exact (detCost_le f p (funext fun x => funext fun y => hp x trivial y)).trans hc

/-- **Equality on `n` bits.** Its matrix has rank `2 ^ n`, so the upper bound `rank + 1` is
useless here, while the lower bound `⌈log₂ rank⌉ = n` is within one of the trivial protocol. -/
theorem detCost_eqFn_bits (n : ℕ) :
    (commMatrix ℚ (eqFn (Fin n → Bool))).rank = 2 ^ n ∧
      n ≤ detCost (eqFn (Fin n → Bool)) ∧ detCost (eqFn (Fin n → Bool)) ≤ n + 1 := by
  have hr : (commMatrix ℚ (eqFn (Fin n → Bool))).rank = 2 ^ n := by
    rw [rank_eqFn]
    simp
  refine ⟨hr, ?_, detCost_le_bits n _⟩
  have h := clog_rank_le_detCost (K := ℚ) (eqFn (Fin n → Bool))
  rwa [hr, Nat.clog_pow 2 n (by norm_num)] at h

/-- A rank-one example: the conjunction of a bit of Alice and a bit of Bob. -/
def andFn (a : X → Bool) (b : Y → Bool) (x : X) (y : Y) : Bool := a x && b y

/-- The matrix of `andFn a b` has rank at most one. -/
theorem rank_andFn_le [Finite Y] (a : X → Bool) (b : Y → Bool) :
    (commMatrix K (andFn a b)).rank ≤ 1 := by
  have h : commMatrix K (andFn a b) =
      Matrix.vecMulVec (fun x => if a x then (1 : K) else 0)
        (fun y => if b y then (1 : K) else 0) := by
    ext x y
    by_cases ha : a x = true <;> by_cases hb : b y = true <;>
      simp [commMatrix, andFn, Matrix.vecMulVec_apply, ha, hb]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

/-- Whatever the sizes of `X` and `Y`, `andFn a b` has a protocol of cost at most `2`. -/
theorem detCost_andFn_le [Finite X] [Finite Y] (a : X → Bool) (b : Y → Bool) :
    detCost (andFn a b) ≤ 2 := by
  have h₁ := detCost_le_rank_succ (K := ℚ) (andFn a b)
  have h₂ := rank_andFn_le (K := ℚ) a b
  omega

/-- A rank-two example: the exclusive or of a bit of Alice and a bit of Bob. -/
def xorFn (a : X → Bool) (b : Y → Bool) (x : X) (y : Y) : Bool := xor (a x) (b y)

/-- The matrix of `xorFn a b` has rank at most two. -/
theorem rank_xorFn_le [Finite X] [Finite Y] (a : X → Bool) (b : Y → Bool) :
    (commMatrix K (xorFn a b)).rank ≤ 2 := by
  have := Fintype.ofFinite Y
  have h : commMatrix K (xorFn a b) =
      Matrix.vecMulVec (fun x => if a x then (1 : K) else 0)
          (fun y => if b y then (0 : K) else 1) +
        Matrix.vecMulVec (fun x => if a x then (0 : K) else 1)
          (fun y => if b y then (1 : K) else 0) := by
    ext x y
    by_cases ha : a x = true <;> by_cases hb : b y = true <;>
      simp [commMatrix, xorFn, Matrix.vecMulVec_apply, ha, hb]
  rw [h]
  have h₁ := CommRank.rank_add_le
    (Matrix.vecMulVec (fun x => if a x then (1 : K) else 0)
      (fun y => if b y then (0 : K) else 1))
    (Matrix.vecMulVec (fun x => if a x then (0 : K) else 1)
      (fun y => if b y then (1 : K) else 0))
  have h₂ := Matrix.rank_vecMulVec_le (fun x : X => if a x then (1 : K) else 0)
    (fun y : Y => if b y then (0 : K) else 1)
  have h₃ := Matrix.rank_vecMulVec_le (fun x : X => if a x then (0 : K) else 1)
    (fun y : Y => if b y then (1 : K) else 0)
  omega

/-- Whatever the sizes of `X` and `Y`, `xorFn a b` has a protocol of cost at most `3`. -/
theorem detCost_xorFn_le [Finite X] [Finite Y] (a : X → Bool) (b : Y → Bool) :
    detCost (xorFn a b) ≤ 3 := by
  have h₁ := detCost_le_rank_succ (K := ℚ) (xorFn a b)
  have h₂ := rank_xorFn_le (K := ℚ) a b
  omega

end PvsNP.LogRank
