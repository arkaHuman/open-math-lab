import Mathlib

/-!
# The Valiant–Vazirani isolation lemma, in counting form

"Random hashing turns a satisfiable instance into one with exactly one solution, with
probability at least `1/8`." This file proves the combinatorial core of the Valiant–Vazirani
theorem (`NP ⊆ RP^{UniqueSAT}`). All probabilities are stated as counting inequalities over
finite types; no measure theory is used.

## What is proved

* **Part 1, abstract.** Let `hash : H → U → R` be a family of hash functions indexed by a
  finite type `H`, with finite range `R` and a target value `z : R`. Assume, in counting form,
  that every point is sent to `z` by exactly a `1 / |R|` fraction of the family (uniformity)
  and that every two distinct points are both sent to `z` by at most a `1 / |R| ^ 2` fraction
  (pairwise independence, only `≤` is needed). Then for every finite `S ⊆ U` with
  `|R| ≤ 4 * |S|` and `2 * |S| ≤ |R|`:
  * `isolation_card`, `isolation_three_sixteenths`: at least `3/16` of the `h : H` have
    exactly one `x ∈ S` with `hash h x = z` (stated as `#{x ∈ S | hash h x = z} = 1`, and
    as `∃! x, x ∈ S ∧ hash h x = z`);
  * `isolation`: hence at least `1/8` of them do, `|H| ≤ 8 * #{h | ∃! x, x ∈ S ∧ hash h x = z}`.
* **Part 2, a concrete family.** `AffineHash k n` is the type of pairs `(A, b)` of a `k × n`
  matrix and a vector of length `k` over `ZMod 2`, read as the affine map `x ↦ A x + b`.
  `affine_uniform` and `affine_pairwise` prove the two hypotheses of Part 1 for it, both with
  equality, and `affine_isolation` is the isolation lemma for affine hashes: if
  `2 ^ k ≤ 4 * |S|` and `2 * |S| ≤ 2 ^ k` then at least one eighth of all `(A, b)` have exactly
  one `x ∈ S` with `A x + b = 0`.
* **Part 3, choosing `k`.** `exists_window`: for `1 ≤ m ≤ 2 ^ n` some `k` with `1 ≤ k ≤ n + 1`
  satisfies `2 ^ k ≤ 4 * m` and `2 * m ≤ 2 ^ k`; `exists_window_two_le`: for `0 < n` one can
  take `2 ≤ k ≤ n + 1`. (For `n = 0` the range `2 ≤ k ≤ n + 1` is empty, and `k = 1` is the
  right choice, so the lower bound `2` needs `0 < n`.) Consequently
  (`exists_affine_isolation`, `exists_affine_isolation_two_le`,
  `exists_affine_isolation_existsUnique`) for every nonempty `S ⊆ (Fin n → ZMod 2)` there is
  some `k ≤ n + 1` for which at least one eighth of the affine hashes `(A, b)` isolate a unique
  element of `S`. In the other direction `not_existsUnique_empty` records the trivial fact
  that for empty `S` no hash function isolates anything.

## Idea of the proof

Fix `h` and let `j` be the number of elements of `S` that `h` sends to `z`. Then
`j ≤ [j = 1] + j * (j - 1)` (`card_le_indicator_add_offDiag`). Summing over `h` and counting
twice (`sum_card_hits`, `sum_card_offDiag_hits`) gives
`∑_{x ∈ S} N_x ≤ #isolating + ∑_{x ≠ y ∈ S} N_{x y}` with `N_x = |H| / |R|` and
`N_{x y} ≤ |H| / |R| ^ 2`. With `p = |S| / |R| ∈ [1/4, 1/2]` this is `#isolating ≥
|H| * (p - p ^ 2) ≥ 3/16 * |H|` (`isolation_arith`, done in `ℤ` after multiplying by `|R| ^ 2`).

For the affine family, `(A, b) ↦ A x + b` is a surjective homomorphism of additive groups,
and for `x ≠ y` so is `(A, b) ↦ (A x + b, A y + b)` (`evalHom_prod_surjective`; the matrix
with the prescribed difference in one column where `x` and `y` differ is a preimage). All
fibres of a surjective homomorphism of finite groups have the same size
(`card_fiber_mul_card`), which gives the two fractions exactly.

## What is not proved

Only the counting statement is formalized. The randomized reduction as an algorithm (encoding
`A x + b = 0` as extra clauses of a formula, its running time on a machine, the classes `RP`
and `UniqueSAT`) is not formalized here. The result says nothing about P versus NP by itself.
-/

namespace PvsNP.Isolation

open Finset Matrix

/-! ## Part 1: isolation from pairwise independence -/

section Abstract

variable {H U R : Type*} [DecidableEq R]

/-- Unique existence inside a finite set is the same as the filtered set having one element. -/
theorem existsUnique_iff_card_eq_one (hash : H → U → R) (z : R) (S : Finset U) (h : H) :
    (∃! x, x ∈ S ∧ hash h x = z) ↔ #{x ∈ S | hash h x = z} = 1 := by
  rw [Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, ExistsUnique]

omit [DecidableEq R] in
/-- Nothing is isolated in the empty set: the isolation lemma is one-sided. -/
theorem not_existsUnique_empty (hash : H → U → R) (z : R) (h : H) :
    ¬ ∃! x, x ∈ (∅ : Finset U) ∧ hash h x = z := by
  rintro ⟨x, ⟨hx, -⟩, -⟩
  exact Finset.notMem_empty x hx

omit [DecidableEq R] in
/-- Pointwise Bonferroni inequality: a finite set `T` has at most `[#T = 1]` plus the number
of ordered pairs of distinct elements of `T` many elements. -/
theorem card_le_indicator_add_offDiag (T : Finset U) :
    #T ≤ (if #T = 1 then 1 else 0) + #T.offDiag := by
  rw [Finset.offDiag_card]
  obtain ⟨j, hj⟩ : ∃ j, j = #T := ⟨_, rfl⟩
  rw [← hj]
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j <;> simp
  · have : 2 * j ≤ j * j := Nat.mul_le_mul_right j h
    split_ifs <;> omega

variable [Fintype H]

/-- Double counting of the pairs (hash function, element of `S` sent to `z`). -/
theorem sum_card_hits (hash : H → U → R) (z : R) (S : Finset U) :
    ∑ h : H, #{x ∈ S | hash h x = z} = ∑ x ∈ S, #{h : H | hash h x = z} := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Double counting of the triples (hash function, ordered pair of distinct elements of `S`
both sent to `z`). -/
theorem sum_card_offDiag_hits (hash : H → U → R) (z : R) (S : Finset U) :
    ∑ h : H, #({x ∈ S | hash h x = z}).offDiag =
      ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z} := by
  have key : ∀ h : H, ({x ∈ S | hash h x = z}).offDiag =
      {p ∈ S.offDiag | hash h p.1 = z ∧ hash h p.2 = z} := by
    intro h
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_filter]
    tauto
  simp only [key, Finset.card_filter]
  exact Finset.sum_comm

/-- The arithmetic at the end of the isolation argument: with `p = s / r` between `1/4` and
`1/2` one has `p - p ^ 2 ≥ 3 / 16`. Here `N = |H|`, `u` is the number of isolating hash
functions, `s = |S|` and `r = |R|`. -/
theorem isolation_arith (N u s r : ℕ) (hr : 0 < r) (h1 : r ≤ 4 * s) (h2 : 2 * s ≤ r)
    (hmain : s * N * r ≤ u * r ^ 2 + s * s * N) : 3 * N ≤ 16 * u := by
  have hr2 : 0 < r ^ 2 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hr2
  zify at *
  have h3 : (0 : ℤ) ≤ (N : ℤ) * (4 * s - r) * (3 * r - 4 * s) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  nlinarith [h3]

variable [Fintype R]

/-- **Isolation lemma, sharp counting form.** If every point is hashed to `z` by exactly a
`1 / |R|` fraction of the hash functions, and every pair of distinct points by at most a
`1 / |R| ^ 2` fraction, then for `|R| / 4 ≤ |S| ≤ |R| / 2` at least `3 / 16` of the hash
functions send exactly one element of `S` to `z`. -/
theorem isolation_card (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    (S : Finset U) (h1 : Fintype.card R ≤ 4 * #S) (h2 : 2 * #S ≤ Fintype.card R) :
    3 * Fintype.card H ≤ 16 * #{h : H | #{x ∈ S | hash h x = z} = 1} := by
  have hr : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨z⟩
  refine isolation_arith _ _ #S _ hr h1 h2 ?_
  -- Bonferroni, summed over all hash functions
  have hsum : ∑ h : H, #{x ∈ S | hash h x = z} ≤
      #{h : H | #{x ∈ S | hash h x = z} = 1} +
        ∑ h : H, #({x ∈ S | hash h x = z}).offDiag := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun h _ => card_le_indicator_add_offDiag _
  rw [sum_card_hits, sum_card_offDiag_hits] at hsum
  -- first moment
  have hfirst : (∑ x ∈ S, #{h : H | hash h x = z}) * Fintype.card R =
      #S * Fintype.card H := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun x _ => huni x, Finset.sum_const, smul_eq_mul]
  -- second moment
  have hsecond : (∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z}) *
      Fintype.card R ^ 2 ≤ #S * #S * Fintype.card H := by
    rw [Finset.sum_mul]
    calc ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z} * Fintype.card R ^ 2
        ≤ ∑ _p ∈ S.offDiag, Fintype.card H :=
          Finset.sum_le_sum fun p hp => hpair p.1 p.2 (Finset.mem_offDiag.1 hp).2.2
      _ = #S.offDiag * Fintype.card H := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #S * #S * Fintype.card H :=
          Nat.mul_le_mul_right _ (by rw [Finset.offDiag_card]; exact Nat.sub_le _ _)
  calc #S * Fintype.card H * Fintype.card R
      = (∑ x ∈ S, #{h : H | hash h x = z}) * Fintype.card R * Fintype.card R := by
        rw [hfirst]
    _ = (∑ x ∈ S, #{h : H | hash h x = z}) * Fintype.card R ^ 2 := by ring
    _ ≤ (#{h : H | #{x ∈ S | hash h x = z} = 1} +
          ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z}) *
            Fintype.card R ^ 2 := Nat.mul_le_mul_right _ hsum
    _ = #{h : H | #{x ∈ S | hash h x = z} = 1} * Fintype.card R ^ 2 +
          (∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z}) *
            Fintype.card R ^ 2 := add_mul ..
    _ ≤ _ := Nat.add_le_add_left hsecond _

/-- The sharp form with the isolating hash functions described by `∃!`: at least `3 / 16` of
the hash functions have exactly one `x ∈ S` with `hash h x = z`. -/
theorem isolation_three_sixteenths (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    (S : Finset U) (h1 : Fintype.card R ≤ 4 * #S) (h2 : 2 * #S ≤ Fintype.card R)
    [DecidablePred fun h : H => ∃! x, x ∈ S ∧ hash h x = z] :
    3 * Fintype.card H ≤ 16 * #{h : H | ∃! x, x ∈ S ∧ hash h x = z} := by
  have h := isolation_card hash z huni hpair S h1 h2
  rwa [← Finset.filter_congr fun h _ => existsUnique_iff_card_eq_one hash z S h] at h

/-- **Valiant–Vazirani isolation lemma, abstract counting form.** For a pairwise independent
hash family and a set `S` with `|R| / 4 ≤ |S| ≤ |R| / 2`, at least one eighth of the hash
functions have exactly one `x ∈ S` with `hash h x = z`. -/
theorem isolation (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    (S : Finset U) (h1 : Fintype.card R ≤ 4 * #S) (h2 : 2 * #S ≤ Fintype.card R)
    [DecidablePred fun h : H => ∃! x, x ∈ S ∧ hash h x = z] :
    Fintype.card H ≤ 8 * #{h : H | ∃! x, x ∈ S ∧ hash h x = z} := by
  have h := isolation_three_sixteenths hash z huni hpair S h1 h2
  omega

end Abstract

/-! ## Part 2: affine maps over the two-element field -/

section Affine

/-- For a surjective homomorphism of finite additive groups every fibre has the same size
`|G| / |K|`. -/
theorem card_fiber_mul_card {G K : Type*} [AddGroup G] [Fintype G] [AddGroup K] [Fintype K]
    [DecidableEq K] (f : G →+ K) (hf : Function.Surjective f) (c : K) :
    #{g : G | f g = c} * Fintype.card K = Fintype.card G := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl fun b _ =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf c), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm]

/-- The affine hash functions from `n` bits to `k` bits: pairs `(A, b)` of a `k × n` matrix
and a vector of length `k` over the two-element field, standing for `x ↦ A x + b`. -/
abbrev AffineHash (k n : ℕ) : Type := Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2)

variable {k n : ℕ}

/-- There are `2 ^ (k * n + k)` affine hash functions. -/
theorem card_affineHash : Fintype.card (AffineHash k n) = 2 ^ (k * n + k) := by
  have h : Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (k * n) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
    simp [mul_comm]
  rw [Fintype.card_prod, h, pow_add]
  simp

/-- There are `2 ^ k` vectors of `k` bits. -/
theorem card_bits : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  simp

/-- Evaluation of an affine hash function at a fixed point, as a homomorphism of additive
groups in the hash function. -/
def evalHom (x : Fin n → ZMod 2) : AffineHash k n →+ (Fin k → ZMod 2) where
  toFun h := h.1 *ᵥ x + h.2
  map_zero' := by simp
  map_add' h h' := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec]
    abel

@[simp] theorem evalHom_apply (x : Fin n → ZMod 2) (h : AffineHash k n) :
    evalHom x h = h.1 *ᵥ x + h.2 := rfl

/-- Evaluation at a point is onto: take the zero matrix and any shift. -/
theorem evalHom_surjective (x : Fin n → ZMod 2) :
    Function.Surjective (evalHom (k := k) x) := fun w => ⟨(0, w), by simp⟩

/-- Evaluation at two distinct points is jointly onto: the two hash values can be prescribed
independently. This is where the two-element field is used: a nonzero entry equals `1`. -/
theorem evalHom_prod_surjective {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    Function.Surjective ((evalHom (k := k) x).prod (evalHom y)) := by
  rintro ⟨w₁, w₂⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
  have two : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
  have hd : x j - y j = 1 := two _ _ hj
  let A : Matrix (Fin k) (Fin n) (ZMod 2) :=
    Matrix.of fun i j' => if j' = j then w₁ i - w₂ i else 0
  have hA : ∀ (v : Fin n → ZMod 2) (i : Fin k), (A *ᵥ v) i = (w₁ i - w₂ i) * v j := by
    intro v i
    simp [A, Matrix.mulVec, dotProduct]
  refine ⟨(A, w₁ - A *ᵥ x), ?_⟩
  rw [AddMonoidHom.prod_apply, evalHom_apply, evalHom_apply]
  refine Prod.ext ?_ ?_
  · simp
  · funext i
    simp only [Pi.add_apply, Pi.sub_apply, hA]
    linear_combination (-(w₁ i - w₂ i)) * hd

/-- **Uniformity** of the affine family: each point is sent to `0` by exactly a `2 ^ (-k)`
fraction of the affine hash functions. -/
theorem affine_uniform (x : Fin n → ZMod 2) :
    #{h : AffineHash k n | h.1 *ᵥ x + h.2 = 0} * Fintype.card (Fin k → ZMod 2) =
      Fintype.card (AffineHash k n) :=
  card_fiber_mul_card (evalHom (k := k) x) (evalHom_surjective x) 0

/-- **Pairwise independence** of the affine family: two distinct points are both sent to `0`
by exactly a `2 ^ (-2 * k)` fraction of the affine hash functions. -/
theorem affine_pairwise {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    #{h : AffineHash k n | h.1 *ᵥ x + h.2 = 0 ∧ h.1 *ᵥ y + h.2 = 0} *
      Fintype.card (Fin k → ZMod 2) ^ 2 = Fintype.card (AffineHash k n) := by
  have h := card_fiber_mul_card ((evalHom (k := k) x).prod (evalHom y))
    (evalHom_prod_surjective hxy) 0
  simpa only [AddMonoidHom.prod_apply, Prod.mk_eq_zero, evalHom_apply, Fintype.card_prod,
    ← sq] using h

/-- Uniformity with the cardinalities written out: exactly `2 ^ (k * n)` of the
`2 ^ (k * n + k)` affine hashes send a given point to `0`. -/
theorem card_affine_zero (x : Fin n → ZMod 2) :
    #{h : AffineHash k n | h.1 *ᵥ x + h.2 = 0} = 2 ^ (k * n) := by
  have h := affine_uniform (k := k) x
  rw [card_bits, card_affineHash, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- Pairwise independence with the cardinalities written out: the number of affine hashes
that send two given distinct points to `0`, times `2 ^ k`, is `2 ^ (k * n)`. -/
theorem card_affine_zero_pair {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    #{h : AffineHash k n | h.1 *ᵥ x + h.2 = 0 ∧ h.1 *ᵥ y + h.2 = 0} * 2 ^ k = 2 ^ (k * n) := by
  have h := affine_pairwise (k := k) hxy
  rw [card_bits, card_affineHash, pow_add, sq, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- Isolation for affine hashes, sharp form: if `2 ^ k / 4 ≤ |S| ≤ 2 ^ k / 2` then at least
`3 / 16` of all `(A, b)` have exactly one `x ∈ S` with `A x + b = 0`. -/
theorem affine_isolation_card (S : Finset (Fin n → ZMod 2)) (h1 : 2 ^ k ≤ 4 * #S)
    (h2 : 2 * #S ≤ 2 ^ k) :
    3 * Fintype.card (AffineHash k n) ≤
      16 * #{h : AffineHash k n | #{x ∈ S | h.1 *ᵥ x + h.2 = 0} = 1} :=
  isolation_card (fun (h : AffineHash k n) x => h.1 *ᵥ x + h.2) 0 affine_uniform
    (fun _ _ hxy => (affine_pairwise hxy).le) S (by rwa [card_bits]) (by rwa [card_bits])

/-- **Valiant–Vazirani isolation lemma for affine hashes.** If `S` is a set of `n`-bit
vectors with `2 ^ k ≤ 4 * |S|` and `2 * |S| ≤ 2 ^ k`, then at least one eighth of all pairs
`(A, b)` have exactly one `x ∈ S` with `A x + b = 0`. -/
theorem affine_isolation (S : Finset (Fin n → ZMod 2)) (h1 : 2 ^ k ≤ 4 * #S)
    (h2 : 2 * #S ≤ 2 ^ k)
    [DecidablePred fun h : AffineHash k n => ∃! x, x ∈ S ∧ h.1 *ᵥ x + h.2 = 0] :
    Fintype.card (AffineHash k n) ≤
      8 * #{h : AffineHash k n | ∃! x, x ∈ S ∧ h.1 *ᵥ x + h.2 = 0} :=
  isolation (fun (h : AffineHash k n) x => h.1 *ᵥ x + h.2) 0 affine_uniform
    (fun _ _ hxy => (affine_pairwise hxy).le) S (by rwa [card_bits]) (by rwa [card_bits])

end Affine

/-! ## Part 3: choosing the number of output bits -/

section Window

/-- For `0 < n` and `1 ≤ m ≤ 2 ^ n` there is `k` with `2 ≤ k ≤ n + 1` and
`2 ^ k / 4 ≤ m ≤ 2 ^ k / 2`. -/
theorem exists_window_two_le {m n : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ 2 ^ n) :
    ∃ k, 2 ≤ k ∧ k ≤ n + 1 ∧ 2 ^ k ≤ 4 * m ∧ 2 * m ≤ 2 ^ k := by
  rcases hmn.lt_or_eq with hlt | rfl
  · have hlog := Nat.log_lt_of_lt_pow hm.ne' hlt
    have hlo := Nat.pow_log_le_self 2 hm.ne'
    have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    refine ⟨Nat.log 2 m + 2, by omega, by omega, ?_, ?_⟩
    · rw [pow_add]
      linarith
    · rw [Nat.succ_eq_add_one, pow_succ] at hhi
      rw [pow_add]
      linarith
  · exact ⟨n + 1, by omega, le_rfl, by rw [pow_succ]; linarith, by rw [pow_succ]; linarith⟩

/-- For `1 ≤ m ≤ 2 ^ n` there is `k` with `1 ≤ k ≤ n + 1` and `2 ^ k / 4 ≤ m ≤ 2 ^ k / 2`.
(For `n = 0` one must take `k = 1`; for `0 < n` see `exists_window_two_le`.) -/
theorem exists_window {m n : ℕ} (hm : 0 < m) (hmn : m ≤ 2 ^ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ 2 ^ k ≤ 4 * m ∧ 2 * m ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : m = 1 := by
      rw [pow_zero] at hmn
      omega
    subst this
    exact ⟨1, le_rfl, le_rfl, by norm_num, by norm_num⟩
  · obtain ⟨k, hk, h⟩ := exists_window_two_le hn hm hmn
    exact ⟨k, by omega, h⟩

variable {n : ℕ}

/-- A nonempty set of `n`-bit vectors has between `1` and `2 ^ n` elements. -/
theorem card_pos_and_le (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    0 < #S ∧ #S ≤ 2 ^ n :=
  ⟨hS.card_pos, by simpa using S.card_le_univ⟩

/-- **Isolation with a suitable number of output bits.** For every nonempty set `S` of
`n`-bit vectors there is `k` with `1 ≤ k ≤ n + 1` such that at least one eighth of the affine
hashes `(A, b)` into `k` bits have exactly one `x ∈ S` with `A x + b = 0`. -/
theorem exists_affine_isolation (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ Fintype.card (AffineHash k n) ≤
      8 * #{h : AffineHash k n | #{x ∈ S | h.1 *ᵥ x + h.2 = 0} = 1} := by
  obtain ⟨hpos, hle⟩ := card_pos_and_le S hS
  obtain ⟨k, hk1, hk2, h1, h2⟩ := exists_window hpos hle
  have h := affine_isolation_card (n := n) S h1 h2
  exact ⟨k, hk1, hk2, by omega⟩

/-- The same for `0 < n` with the usual range `2 ≤ k ≤ n + 1`. -/
theorem exists_affine_isolation_two_le (hn : 0 < n) (S : Finset (Fin n → ZMod 2))
    (hS : S.Nonempty) :
    ∃ k, 2 ≤ k ∧ k ≤ n + 1 ∧ Fintype.card (AffineHash k n) ≤
      8 * #{h : AffineHash k n | #{x ∈ S | h.1 *ᵥ x + h.2 = 0} = 1} := by
  obtain ⟨hpos, hle⟩ := card_pos_and_le S hS
  obtain ⟨k, hk1, hk2, h1, h2⟩ := exists_window_two_le hn hpos hle
  have h := affine_isolation_card (n := n) S h1 h2
  exact ⟨k, hk1, hk2, by omega⟩

open Classical in
/-- `exists_affine_isolation` with the isolating hashes described by `∃!` (the filter uses
classical decidability): for some `k ≤ n + 1`, at least one eighth of the affine hashes
`(A, b)` have exactly one `x ∈ S` with `A x + b = 0`. -/
theorem exists_affine_isolation_existsUnique (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ Fintype.card (AffineHash k n) ≤
      8 * #{h : AffineHash k n | ∃! x, x ∈ S ∧ h.1 *ᵥ x + h.2 = 0} := by
  obtain ⟨hpos, hle⟩ := card_pos_and_le S hS
  obtain ⟨k, hk1, hk2, h1, h2⟩ := exists_window hpos hle
  exact ⟨k, hk1, hk2, affine_isolation S h1 h2⟩

end Window

end PvsNP.Isolation
