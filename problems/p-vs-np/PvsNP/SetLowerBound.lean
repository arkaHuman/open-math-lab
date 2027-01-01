import Mathlib
import PvsNP.Isolation

/-!
# The Goldwasser–Sipser set lower bound protocol, in counting form

Arthur wants to be convinced that a finite set `S` is large (`|S| ≥ K`) rather than small
(`|S| ≤ K / 2`). He picks a random hash function `h` from a pairwise independent family and a
target value `z`; Merlin must answer with some `x ∈ S` with `h x = z`. Arthur's acceptance
probability is therefore the fraction of hash functions `h` for which such an `x` exists.
This file proves the counting core of that protocol, and of its use for graph
non-isomorphism. All probabilities are stated as counting inequalities over finite types.

## What is proved

* **Part 1, abstract.** Let `hash : H → U → R` with `H`, `R` finite and `z : R`, with the
  same hypotheses as in `PvsNP.Isolation`: every point is sent to `z` by exactly a `1 / |R|`
  fraction of the family (uniformity), and two distinct points are both sent to `z` by at most
  a `1 / |R| ^ 2` fraction (pairwise independence). Write `acc S = #{h | ∃ x ∈ S, hash h x = z}`.
  * `card_accept_mul_le` (soundness, union bound): `acc S * |R| ≤ |S| * |H|`.
  * `two_mul_card_mul_le`, `card_mul_sub_le` (completeness, Bonferroni):
    `2 * |S| * |R| * |H| ≤ 2 * |R| ^ 2 * acc S + |S| ^ 2 * |H|`, that is, probability at least
    `p - p ^ 2 / 2` with `p = |S| / |R|`.
  * `accept_ge_of_large`: if `K ≤ |S|` and `2 * K ≤ |R|` then `3 * K * |H| ≤ 4 * |R| * acc S`.
  * `accept_le_of_small`: if `2 * |S| ≤ K` then `2 * |R| * acc S ≤ K * |H|`.
  * `accept_gap`, `accept_lt`: so a set with at least `K` elements is accepted by at least
    `3 / 2` times as many hash functions as a set with at most `K / 2` elements, and strictly
    more often when `K > 0` and `H` is nonempty. `accept_ge_of_large_const`: if moreover
    `|R| ≤ 4 * K`, the large case has probability at least `3 / 16`.
  * Part 1(d): the same for the affine hashes `(A, b)` over `ZMod 2` of `PvsNP.Isolation`,
    applied to any type through an injective encoding into bit vectors
    (`affine_card_accept_mul_le`, `affine_two_mul_card_mul_le`, `affine_accept_ge_of_large`,
    `affine_accept_le_of_small`, `affine_accept_gap`), and `exists_pow_window`: a number `k` of
    output bits with `2 * K ≤ 2 ^ k ≤ 4 * K` exists.
* **Part 2, graph non-isomorphism as a counting gap.** For a simple graph `G` on a finite
  vertex type `V` with `n` elements, `isoAutPairs G` is the set `T G` of pairs `(H, π)` with
  `H` isomorphic to `G` and `π` an automorphism of `H`.
  * `card_isoAutPairs`: `|T G| = n !` (orbit–stabilizer; abstractly `card_certSet` for any
    action of a finite group).
  * `isoAutPairs_eq_of_iso`, `card_union_of_iso`: isomorphic graphs have the same `T`, and
    `|T G₁ ∪ T G₂| = n !`.
  * `disjoint_isoAutPairs`, `card_union_of_not_iso`: non-isomorphic graphs have disjoint
    `T`, and `|T G₁ ∪ T G₂| = 2 * n !`.
  * `gniSet G₁ G₂ = T G₁ ∪ T G₂`, with `card_gniSet_eq_two_mul_iff`: its size is `2 * n !`
    exactly when the graphs are not isomorphic.
* **Part 3, assembly.** For a pairwise independent family on the pairs `(H, π)` with
  `4 * n ! ≤ |R|`: `gni_accept_le` (isomorphic: probability at most `n ! / |R|`),
  `gni_accept_ge` (non-isomorphic: at least `(3 / 2) * n ! / |R|`), `gni_gap`, and
  `gni_accept_ge_const` (at least `3 / 16` if also `|R| ≤ 8 * n !`). The same for affine hashes
  through an injective encoding (`affine_gni_accept_le`, `affine_gni_accept_ge`,
  `affine_gni_accept_ge_const`, `affine_gni_gap`). Finally `gni_protocol` puts everything
  together for graphs on `Fin n` with the explicit encoding `encode` of `(H, π)` by the
  adjacency matrix and the permutation matrix (`2 * n ^ 2` bits) and a number `k ≤ n * n + 3`
  of output bits.

## Idea of the proofs

For a fixed `h` let `j` be the number of `x ∈ S` with `hash h x = z`. Then
`[j > 0] ≤ j` and `2 * j ≤ 2 * [j > 0] + j * (j - 1)`. Summing over `h` and counting twice
(lemmas `sum_card_hits` and `sum_card_offDiag_hits` of `PvsNP.Isolation`) turns these into the
union bound and the Bonferroni bound. The gap applies Bonferroni to a subset of size exactly
`K`. For graphs, `T G` is the set of pairs (point `H` of the orbit of `G`, element of the
stabilizer of `H`) for the action of the permutations of `V` by relabelling; stabilizers along
an orbit are conjugate, so `|T G| = |orbit| * |stabilizer| = |Perm V| = n !`.

## What is not proved

Only the counting statements are formalized. The interactive proof itself (the classes `AM`
and `IP`, Merlin's certificate that his answer belongs to `T G₁ ∪ T G₂`, the amplification of
the gap by repetition, and all running times on a machine) is not formalized here. Nothing
in this file says anything about P versus NP by itself.
-/

namespace PvsNP.SetLB

open Finset Matrix Nat
open PvsNP.Isolation (AffineHash)

/-! ## Part 1: the set lower bound protocol, abstractly -/

section Abstract

variable {H U R : Type*} [DecidableEq R]

/-- Merlin has an answer for the hash function `h` exactly when the set of elements of `S`
sent to `z` is nonempty. -/
theorem exists_iff_card_pos (hash : H → U → R) (z : R) (S : Finset U) (h : H) :
    (∃ x ∈ S, hash h x = z) ↔ 0 < #{x ∈ S | hash h x = z} := by
  rw [Finset.card_pos, Finset.filter_nonempty_iff]

omit [DecidableEq R] in
/-- Pointwise union bound: `[T ≠ ∅] ≤ #T`. -/
theorem indicator_le_card (T : Finset U) : (if 0 < #T then 1 else 0) ≤ #T := by
  split_ifs <;> omega

omit [DecidableEq R] in
/-- Pointwise Bonferroni inequality: `#T ≤ [T ≠ ∅] + (#T choose 2)`, written without
division with the ordered pairs of distinct elements of `T`. -/
theorem two_mul_card_le (T : Finset U) :
    2 * #T ≤ 2 * (if 0 < #T then 1 else 0) + #T.offDiag := by
  rw [Finset.offDiag_card]
  obtain ⟨j, hj⟩ : ∃ j, j = #T := ⟨_, rfl⟩
  rw [← hj]
  rcases Nat.lt_or_ge j 3 with h | h
  · interval_cases j <;> simp
  · have : 3 * j ≤ j * j := Nat.mul_le_mul_right j h
    split_ifs <;> omega

variable [Fintype H]

/-- The number of accepting hash functions as a sum of indicators. -/
theorem card_accept_eq_sum (hash : H → U → R) (z : R) (S : Finset U) :
    #{h : H | ∃ x ∈ S, hash h x = z} =
      ∑ h : H, if 0 < #{x ∈ S | hash h x = z} then 1 else 0 := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun h _ => if_congr (exists_iff_card_pos hash z S h) rfl rfl

/-- Union bound, summed over all hash functions. -/
theorem card_accept_le_sum (hash : H → U → R) (z : R) (S : Finset U) :
    #{h : H | ∃ x ∈ S, hash h x = z} ≤ ∑ x ∈ S, #{h : H | hash h x = z} := by
  rw [card_accept_eq_sum, ← Isolation.sum_card_hits]
  exact Finset.sum_le_sum fun h _ => indicator_le_card _

/-- Bonferroni, summed over all hash functions. -/
theorem two_mul_sum_le (hash : H → U → R) (z : R) (S : Finset U) :
    2 * ∑ x ∈ S, #{h : H | hash h x = z} ≤
      2 * #{h : H | ∃ x ∈ S, hash h x = z} +
        ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z} := by
  rw [card_accept_eq_sum, ← Isolation.sum_card_hits, ← Isolation.sum_card_offDiag_hits,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun h _ => two_mul_card_le _

/-- A larger set is accepted by more hash functions. -/
theorem card_accept_mono (hash : H → U → R) (z : R) {S T : Finset U} (hST : S ⊆ T) :
    #{h : H | ∃ x ∈ S, hash h x = z} ≤ #{h : H | ∃ x ∈ T, hash h x = z} :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ⟨x, hx, hz⟩ => ⟨x, hST hx, hz⟩)

variable [Fintype R]

/-- First moment: uniformity summed over `S`. -/
theorem sum_mul_card_eq (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H) (S : Finset U) :
    (∑ x ∈ S, #{h : H | hash h x = z}) * Fintype.card R = #S * Fintype.card H := by
  rw [Finset.sum_mul, Finset.sum_congr rfl fun x _ => huni x, Finset.sum_const, smul_eq_mul]

/-- Second moment: pairwise independence summed over the ordered pairs of distinct elements
of `S`. -/
theorem sum_offDiag_mul_le (hash : H → U → R) (z : R)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    (S : Finset U) :
    (∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z}) * Fintype.card R ^ 2 ≤
      #S ^ 2 * Fintype.card H := by
  rw [Finset.sum_mul]
  calc ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z} * Fintype.card R ^ 2
      ≤ ∑ _p ∈ S.offDiag, Fintype.card H :=
        Finset.sum_le_sum fun p hp => hpair p.1 p.2 (Finset.mem_offDiag.1 hp).2.2
    _ = #S.offDiag * Fintype.card H := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ #S ^ 2 * Fintype.card H :=
        Nat.mul_le_mul_right _ (by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _)

/-- **Soundness (union bound).** If every point is hashed to `z` by a `1 / |R|` fraction of
the hash functions, then at most a `|S| / |R|` fraction of them send some element of `S` to
`z`. -/
theorem card_accept_mul_le (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H) (S : Finset U) :
    #{h : H | ∃ x ∈ S, hash h x = z} * Fintype.card R ≤ #S * Fintype.card H := by
  rw [← sum_mul_card_eq hash z huni S]
  exact Nat.mul_le_mul_right _ (card_accept_le_sum hash z S)

/-- **Completeness (Bonferroni), additive form.** For a pairwise independent family, with
`p = |S| / |R|`, at least a `p - p ^ 2 / 2` fraction of the hash functions send some element
of `S` to `z`. -/
theorem two_mul_card_mul_le (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    (S : Finset U) :
    2 * #S * Fintype.card R * Fintype.card H ≤
      2 * Fintype.card R ^ 2 * #{h : H | ∃ x ∈ S, hash h x = z} + #S ^ 2 * Fintype.card H := by
  have h1 := two_mul_sum_le hash z S
  have h2 := sum_mul_card_eq hash z huni S
  have h3 := sum_offDiag_mul_le hash z hpair S
  calc 2 * #S * Fintype.card R * Fintype.card H
      = 2 * ((∑ x ∈ S, #{h : H | hash h x = z}) * Fintype.card R) * Fintype.card R := by
        rw [h2]; ring
    _ = 2 * (∑ x ∈ S, #{h : H | hash h x = z}) * Fintype.card R ^ 2 := by ring
    _ ≤ (2 * #{h : H | ∃ x ∈ S, hash h x = z} +
          ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z}) *
            Fintype.card R ^ 2 := Nat.mul_le_mul_right _ h1
    _ = 2 * Fintype.card R ^ 2 * #{h : H | ∃ x ∈ S, hash h x = z} +
          (∑ p ∈ S.offDiag, #{h : H | hash h p.1 = z ∧ hash h p.2 = z}) *
            Fintype.card R ^ 2 := by ring
    _ ≤ _ := Nat.add_le_add_left h3 _

/-- **Completeness (Bonferroni), subtraction form.** The subtraction is the truncated one of
`ℕ`, so the statement is trivial when `2 * |R| ≤ |S|`; `two_mul_card_mul_le` has no
subtraction. -/
theorem card_mul_sub_le (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    (S : Finset U) :
    Fintype.card H * (2 * #S * Fintype.card R - #S ^ 2) ≤
      2 * Fintype.card R ^ 2 * #{h : H | ∃ x ∈ S, hash h x = z} := by
  have h := two_mul_card_mul_le hash z huni hpair S
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  calc Fintype.card H * (2 * #S * Fintype.card R)
      = 2 * #S * Fintype.card R * Fintype.card H := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- The arithmetic of the completeness case of the gap. Here `N = |H|`, `a` is the number
of accepting hash functions, `r = |R|`. -/
theorem large_arith (N a K r : ℕ) (hr : 0 < r) (h2 : 2 * K ≤ r)
    (hb : 2 * K * r * N ≤ 2 * r ^ 2 * a + K ^ 2 * N) : 3 * K * N ≤ 4 * r * a := by
  refine Nat.le_of_mul_le_mul_right ?_ hr
  zify at *
  have h3 : (0 : ℤ) ≤ (K : ℤ) * N * (r - 2 * K) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [h3]

/-- **The gap, large case.** If `|S| ≥ K` and `2 * K ≤ |R|`, then at least a
`(3 / 4) * (K / |R|)` fraction of the hash functions send some element of `S` to `z`. -/
theorem accept_ge_of_large (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {K : ℕ} (S : Finset U) (hK : K ≤ #S) (hR : 2 * K ≤ Fintype.card R) :
    3 * K * Fintype.card H ≤ 4 * Fintype.card R * #{h : H | ∃ x ∈ S, hash h x = z} := by
  obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq hK
  have hr : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨z⟩
  have hb := two_mul_card_mul_le hash z huni hpair S'
  rw [hcard] at hb
  exact (large_arith _ _ K _ hr hR hb).trans
    (Nat.mul_le_mul_left _ (card_accept_mono hash z hS'))

/-- **The gap, small case.** If `|S| ≤ K / 2`, then at most a `(1 / 2) * (K / |R|)` fraction
of the hash functions send some element of `S` to `z`. -/
theorem accept_le_of_small (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    {K : ℕ} (S : Finset U) (hS : 2 * #S ≤ K) :
    2 * Fintype.card R * #{h : H | ∃ x ∈ S, hash h x = z} ≤ K * Fintype.card H := by
  have h := card_accept_mul_le hash z huni S
  calc 2 * Fintype.card R * #{h : H | ∃ x ∈ S, hash h x = z}
      = 2 * (#{h : H | ∃ x ∈ S, hash h x = z} * Fintype.card R) := by ring
    _ ≤ 2 * (#S * Fintype.card H) := Nat.mul_le_mul_left _ h
    _ = 2 * #S * Fintype.card H := by ring
    _ ≤ K * Fintype.card H := Nat.mul_le_mul_right _ hS

/-- **The gap, large case with a constant.** If moreover `|R| ≤ 4 * K`, the acceptance
probability of a set with at least `K` elements is at least `3 / 16`. -/
theorem accept_ge_of_large_const (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {K : ℕ} (S : Finset U) (hK : K ≤ #S) (hR : 2 * K ≤ Fintype.card R)
    (hR' : Fintype.card R ≤ 4 * K) :
    3 * Fintype.card H ≤ 16 * #{h : H | ∃ x ∈ S, hash h x = z} := by
  have h := accept_ge_of_large hash z huni hpair S hK hR
  have hr : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨z⟩
  have hK0 : 0 < K := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hK0
  calc K * (3 * Fintype.card H) = 3 * K * Fintype.card H := by ring
    _ ≤ 4 * Fintype.card R * #{h : H | ∃ x ∈ S, hash h x = z} := h
    _ ≤ 4 * (4 * K) * #{h : H | ∃ x ∈ S, hash h x = z} :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR')
    _ = K * (16 * #{h : H | ∃ x ∈ S, hash h x = z}) := by ring

/-- **The gap.** A set with at least `K` elements is accepted by at least `3 / 2` times as
many hash functions as a set with at most `K / 2` elements, provided `2 * K ≤ |R|`. -/
theorem accept_gap (hash : H → U → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {K : ℕ} (S₁ S₂ : Finset U) (h₁ : K ≤ #S₁) (h₂ : 2 * #S₂ ≤ K)
    (hR : 2 * K ≤ Fintype.card R) :
    3 * #{h : H | ∃ x ∈ S₂, hash h x = z} ≤ 2 * #{h : H | ∃ x ∈ S₁, hash h x = z} := by
  have hl := accept_ge_of_large hash z huni hpair S₁ h₁ hR
  have hs := accept_le_of_small hash z huni S₂ h₂
  have hr : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨z⟩
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * Fintype.card R)
  calc 2 * Fintype.card R * (3 * #{h : H | ∃ x ∈ S₂, hash h x = z})
      = 3 * (2 * Fintype.card R * #{h : H | ∃ x ∈ S₂, hash h x = z}) := by ring
    _ ≤ 3 * (K * Fintype.card H) := Nat.mul_le_mul_left _ hs
    _ = 3 * K * Fintype.card H := by ring
    _ ≤ 4 * Fintype.card R * #{h : H | ∃ x ∈ S₁, hash h x = z} := hl
    _ = 2 * Fintype.card R * (2 * #{h : H | ∃ x ∈ S₁, hash h x = z}) := by ring

/-- The gap is a strict separation as soon as `K` is positive and there is at least one hash
function: the large set is accepted strictly more often than the small one. -/
theorem accept_lt (hash : H → U → R) (z : R) [Nonempty H]
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {K : ℕ} (hK : 0 < K) (S₁ S₂ : Finset U) (h₁ : K ≤ #S₁) (h₂ : 2 * #S₂ ≤ K)
    (hR : 2 * K ≤ Fintype.card R) :
    #{h : H | ∃ x ∈ S₂, hash h x = z} < #{h : H | ∃ x ∈ S₁, hash h x = z} := by
  have hg := accept_gap hash z huni hpair S₁ S₂ h₁ h₂ hR
  have hl := accept_ge_of_large hash z huni hpair S₁ h₁ hR
  have hN : 0 < Fintype.card H := Fintype.card_pos
  have hpos : 0 < #{h : H | ∃ x ∈ S₁, hash h x = z} := by
    rcases Nat.eq_zero_or_pos #{h : H | ∃ x ∈ S₁, hash h x = z} with h0 | h0
    · rw [h0, mul_zero] at hl
      have : 0 < 3 * K * Fintype.card H := by positivity
      omega
    · exact h0
  omega

end Abstract

/-! ### Part 1(d): the affine family

The affine hashes `(A, b)` of `PvsNP.Isolation` are applied to an arbitrary type `U` through
an encoding `enc : U → Fin m → ZMod 2` of its elements as `m`-bit vectors. The plain family
on bit vectors is the case `enc = id`. -/

section Affine

variable {U : Type*} {k m : ℕ}

/-- Uniformity of the affine family composed with an encoding. -/
theorem affine_enc_uniform (enc : U → Fin m → ZMod 2) (x : U) :
    #{h : AffineHash k m | h.1 *ᵥ enc x + h.2 = 0} * Fintype.card (Fin k → ZMod 2) =
      Fintype.card (AffineHash k m) :=
  Isolation.affine_uniform (enc x)

/-- Pairwise independence of the affine family composed with an injective encoding. -/
theorem affine_enc_pairwise (enc : U → Fin m → ZMod 2) (henc : Function.Injective enc)
    (x y : U) (hxy : x ≠ y) :
    #{h : AffineHash k m | h.1 *ᵥ enc x + h.2 = 0 ∧ h.1 *ᵥ enc y + h.2 = 0} *
      Fintype.card (Fin k → ZMod 2) ^ 2 ≤ Fintype.card (AffineHash k m) :=
  (Isolation.affine_pairwise (henc.ne hxy)).le

/-- Soundness for affine hashes: at most a `|S| / 2 ^ k` fraction of the pairs `(A, b)` have
some `x ∈ S` with `A (enc x) + b = 0`. -/
theorem affine_card_accept_mul_le (enc : U → Fin m → ZMod 2) (S : Finset U) :
    #{h : AffineHash k m | ∃ x ∈ S, h.1 *ᵥ enc x + h.2 = 0} * 2 ^ k ≤
      #S * Fintype.card (AffineHash k m) := by
  have h := card_accept_mul_le (fun (h : AffineHash k m) (x : U) => h.1 *ᵥ enc x + h.2) 0
    (affine_enc_uniform enc) S
  rwa [Isolation.card_bits] at h

/-- Completeness for affine hashes: at least a `p - p ^ 2 / 2` fraction, `p = |S| / 2 ^ k`,
of the pairs `(A, b)` have some `x ∈ S` with `A (enc x) + b = 0`. -/
theorem affine_two_mul_card_mul_le (enc : U → Fin m → ZMod 2) (henc : Function.Injective enc)
    (S : Finset U) :
    2 * #S * 2 ^ k * Fintype.card (AffineHash k m) ≤
      2 * (2 ^ k) ^ 2 * #{h : AffineHash k m | ∃ x ∈ S, h.1 *ᵥ enc x + h.2 = 0} +
        #S ^ 2 * Fintype.card (AffineHash k m) := by
  have h := two_mul_card_mul_le (fun (h : AffineHash k m) (x : U) => h.1 *ᵥ enc x + h.2) 0
    (affine_enc_uniform enc) (affine_enc_pairwise enc henc) S
  rwa [Isolation.card_bits] at h

/-- The gap for affine hashes, large case: if `|S| ≥ K` and `2 * K ≤ 2 ^ k`, at least a
`(3 / 4) * K / 2 ^ k` fraction of the pairs `(A, b)` accept. -/
theorem affine_accept_ge_of_large (enc : U → Fin m → ZMod 2) (henc : Function.Injective enc)
    {K : ℕ} (S : Finset U) (hK : K ≤ #S) (hk : 2 * K ≤ 2 ^ k) :
    3 * K * Fintype.card (AffineHash k m) ≤
      4 * 2 ^ k * #{h : AffineHash k m | ∃ x ∈ S, h.1 *ᵥ enc x + h.2 = 0} := by
  have h := accept_ge_of_large (fun (h : AffineHash k m) (x : U) => h.1 *ᵥ enc x + h.2) 0
    (affine_enc_uniform enc) (affine_enc_pairwise enc henc) S hK
    (by rwa [Isolation.card_bits])
  rwa [Isolation.card_bits] at h

/-- The gap for affine hashes, small case: if `|S| ≤ K / 2`, at most a `(1 / 2) * K / 2 ^ k`
fraction of the pairs `(A, b)` accept. -/
theorem affine_accept_le_of_small (enc : U → Fin m → ZMod 2) {K : ℕ} (S : Finset U)
    (hS : 2 * #S ≤ K) :
    2 * 2 ^ k * #{h : AffineHash k m | ∃ x ∈ S, h.1 *ᵥ enc x + h.2 = 0} ≤
      K * Fintype.card (AffineHash k m) := by
  have h := accept_le_of_small (fun (h : AffineHash k m) (x : U) => h.1 *ᵥ enc x + h.2) 0
    (affine_enc_uniform enc) S hS
  rwa [Isolation.card_bits] at h

/-- The gap for affine hashes on bit vectors: with `2 * K ≤ 2 ^ k`, a set of at least `K`
vectors is accepted by at least `3 / 2` times as many pairs `(A, b)` as a set of at most
`K / 2` vectors. -/
theorem affine_accept_gap {K : ℕ} (S₁ S₂ : Finset (Fin m → ZMod 2)) (h₁ : K ≤ #S₁)
    (h₂ : 2 * #S₂ ≤ K) (hk : 2 * K ≤ 2 ^ k) :
    3 * #{h : AffineHash k m | ∃ x ∈ S₂, h.1 *ᵥ x + h.2 = 0} ≤
      2 * #{h : AffineHash k m | ∃ x ∈ S₁, h.1 *ᵥ x + h.2 = 0} :=
  accept_gap (fun (h : AffineHash k m) (x : Fin m → ZMod 2) => h.1 *ᵥ x + h.2) 0
    (affine_enc_uniform id) (affine_enc_pairwise id Function.injective_id) S₁ S₂ h₁ h₂
    (by rwa [Isolation.card_bits])

/-- For every positive `K` some number `k` of output bits has `2 * K ≤ 2 ^ k ≤ 4 * K`. -/
theorem exists_pow_window {K : ℕ} (hK : 0 < K) : ∃ k, 2 * K ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * K := by
  obtain ⟨k, -, -, h1, h2⟩ := Isolation.exists_window hK Nat.lt_two_pow_self.le
  exact ⟨k, h2, h1⟩

end Affine

/-! ## Part 2: counting for graph non-isomorphism -/

section Action

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- For a group `G` acting on `X`, the set of pairs `(y, g)` such that `y` lies in the orbit
of `x` and `g` fixes `y`. -/
def certSet (x : X) : Set (X × G) :=
  {p | p.1 ∈ MulAction.orbit G x ∧ p.2 • p.1 = p.1}

/-- The pairs `(y, g)` with `y` in the orbit of `x` and `g` in the stabilizer of `y`, as a
dependent sum over the orbit. -/
def certSetEquivSigma (x : X) :
    certSet G x ≃ Σ y : MulAction.orbit G x, MulAction.stabilizer G (y : X) where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
  invFun s := ⟨(s.1.1, s.2.1), s.1.2, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Orbit–stabilizer count.** The number of pairs `(y, g)` with `y` in the orbit of `x`
and `g` fixing `y` is the order of the group: the orbit has `|G| / |Stab x|` elements, and
each of them has a stabilizer conjugate to `Stab x`. -/
theorem card_certSet [Finite G] (x : X) : Nat.card (certSet G x) = Nat.card G := by
  classical
  have hfin : Finite (MulAction.orbit G x) :=
    (Set.finite_range fun g : G => g • x).to_subtype
  have : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  have hstab : ∀ y : MulAction.orbit G x,
      Nat.card (MulAction.stabilizer G (y : X)) = Nat.card (MulAction.stabilizer G x) :=
    fun y => Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel y.2).toEquiv
  rw [Nat.card_congr (certSetEquivSigma G x), Nat.card_sigma]
  simp only [hstab, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)]

variable {G}

/-- Points of the same orbit have the same set of pairs. -/
theorem certSet_eq_of_mem_orbit {x₁ x₂ : X} (h : x₂ ∈ MulAction.orbit G x₁) :
    certSet G x₁ = certSet G x₂ := by
  unfold certSet
  rw [MulAction.orbit_eq_iff.2 h]

/-- Points of different orbits have disjoint sets of pairs. -/
theorem disjoint_certSet {x₁ x₂ : X} (h : x₂ ∉ MulAction.orbit G x₁) :
    Disjoint (certSet G x₁) (certSet G x₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, -⟩ ⟨h2, -⟩
  exact h (MulAction.orbit_eq_iff.1
    ((MulAction.orbit_eq_iff.2 h2).symm.trans (MulAction.orbit_eq_iff.2 h1)))

end Action

section Graph

variable {V : Type*}

/-- Permutations of the vertices act on simple graphs by relabelling: `σ • G` has an edge
between `σ a` and `σ b` exactly when `G` has an edge between `a` and `b`. -/
scoped instance relabelAction : MulAction (Equiv.Perm V) (SimpleGraph V) where
  smul σ G := G.comap σ.symm
  one_smul G := by ext a b; rfl
  mul_smul σ τ G := by ext a b; rfl

/-- Adjacency in the relabelled graph. -/
theorem smul_adj (σ : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (σ • G).Adj a b ↔ G.Adj (σ.symm a) (σ.symm b) := Iff.rfl

/-- The orbit of `G` under relabelling consists of the graphs isomorphic to `G`. -/
theorem mem_orbit_iff_nonempty_iso {G H : SimpleGraph V} :
    H ∈ MulAction.orbit (Equiv.Perm V) G ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨σ, by intro a b; simp [smul_adj]⟩⟩
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, ?_⟩
    ext a b
    exact e.symm.map_adj_iff

/-- A permutation fixes `H` under relabelling exactly when it is an automorphism of `H`. -/
theorem smul_eq_self_iff {H : SimpleGraph V} {π : Equiv.Perm V} :
    π • H = H ↔ ∀ a b, H.Adj (π a) (π b) ↔ H.Adj a b := by
  constructor
  · intro h a b
    conv_lhs => rw [← h]
    simp [smul_adj]
  · intro h
    ext a b
    rw [smul_adj, ← h]
    simp

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The set `T G` of the Goldwasser–Sipser protocol for graph non-isomorphism: the pairs
`(H, π)` of a graph `H` isomorphic to `G` and an automorphism `π` of `H`. -/
noncomputable def isoAutPairs (G : SimpleGraph V) : Finset (SimpleGraph V × Equiv.Perm V) :=
  {p | Nonempty (G ≃g p.1) ∧ ∀ a b, p.1.Adj (p.2 a) (p.2 b) ↔ p.1.Adj a b}

/-- Membership in `T G`. -/
theorem mem_isoAutPairs {G : SimpleGraph V} {p : SimpleGraph V × Equiv.Perm V} :
    p ∈ isoAutPairs G ↔
      Nonempty (G ≃g p.1) ∧ ∀ a b, p.1.Adj (p.2 a) (p.2 b) ↔ p.1.Adj a b := by
  simp [isoAutPairs]

/-- `T G` is the set of pairs (point of the orbit, element of its stabilizer) for the
relabelling action. -/
theorem coe_isoAutPairs (G : SimpleGraph V) :
    (isoAutPairs G : Set (SimpleGraph V × Equiv.Perm V)) = certSet (Equiv.Perm V) G := by
  ext p
  rw [Finset.mem_coe, mem_isoAutPairs]
  exact and_congr mem_orbit_iff_nonempty_iso.symm smul_eq_self_iff.symm

/-- **`|T G| = n !`**: there are exactly `n !` pairs `(H, π)` with `H` isomorphic to `G` and
`π` an automorphism of `H`, where `n` is the number of vertices. -/
theorem card_isoAutPairs (G : SimpleGraph V) : #(isoAutPairs G) = (Fintype.card V)! := by
  rw [← Set.ncard_coe_finset, coe_isoAutPairs, ← Nat.card_coe_set_eq, card_certSet,
    Nat.card_eq_fintype_card, Fintype.card_perm]

/-- Isomorphic graphs have the same set `T`. -/
theorem isoAutPairs_eq_of_iso {G₁ G₂ : SimpleGraph V} (h : Nonempty (G₁ ≃g G₂)) :
    isoAutPairs G₁ = isoAutPairs G₂ := by
  obtain ⟨e⟩ := h
  ext p
  rw [mem_isoAutPairs, mem_isoAutPairs]
  exact and_congr_left fun _ => ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Non-isomorphic graphs have disjoint sets `T`. -/
theorem disjoint_isoAutPairs {G₁ G₂ : SimpleGraph V} (h : ¬ Nonempty (G₁ ≃g G₂)) :
    Disjoint (isoAutPairs G₁) (isoAutPairs G₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  obtain ⟨⟨e₁⟩, -⟩ := mem_isoAutPairs.1 h1
  obtain ⟨⟨e₂⟩, -⟩ := mem_isoAutPairs.1 h2
  exact h ⟨e₁.trans e₂.symm⟩

/-- **Isomorphic case:** `|T G₁ ∪ T G₂| = n !`. -/
theorem card_union_of_iso [DecidableEq (SimpleGraph V × Equiv.Perm V)] {G₁ G₂ : SimpleGraph V}
    (h : Nonempty (G₁ ≃g G₂)) :
    #(isoAutPairs G₁ ∪ isoAutPairs G₂) = (Fintype.card V)! := by
  rw [isoAutPairs_eq_of_iso h, Finset.union_self, card_isoAutPairs]

/-- **Non-isomorphic case:** `|T G₁ ∪ T G₂| = 2 * n !`. -/
theorem card_union_of_not_iso [DecidableEq (SimpleGraph V × Equiv.Perm V)]
    {G₁ G₂ : SimpleGraph V} (h : ¬ Nonempty (G₁ ≃g G₂)) :
    #(isoAutPairs G₁ ∪ isoAutPairs G₂) = 2 * (Fintype.card V)! := by
  rw [Finset.card_union_of_disjoint (disjoint_isoAutPairs h), card_isoAutPairs,
    card_isoAutPairs, two_mul]

open Classical in
/-- The set `T G₁ ∪ T G₂` whose size Arthur estimates: the pairs `(H, π)` of a graph `H`
isomorphic to `G₁` or to `G₂` and an automorphism `π` of `H`. -/
noncomputable def gniSet (G₁ G₂ : SimpleGraph V) : Finset (SimpleGraph V × Equiv.Perm V) :=
  isoAutPairs G₁ ∪ isoAutPairs G₂

open Classical in
/-- Membership in `T G₁ ∪ T G₂`. -/
theorem mem_gniSet {G₁ G₂ : SimpleGraph V} {p : SimpleGraph V × Equiv.Perm V} :
    p ∈ gniSet G₁ G₂ ↔ (Nonempty (G₁ ≃g p.1) ∨ Nonempty (G₂ ≃g p.1)) ∧
      ∀ a b, p.1.Adj (p.2 a) (p.2 b) ↔ p.1.Adj a b := by
  rw [gniSet, Finset.mem_union, mem_isoAutPairs, mem_isoAutPairs, or_and_right]

open Classical in
/-- If `G₁` and `G₂` are isomorphic, the set has `n !` elements. -/
theorem card_gniSet_of_iso {G₁ G₂ : SimpleGraph V} (h : Nonempty (G₁ ≃g G₂)) :
    #(gniSet G₁ G₂) = (Fintype.card V)! :=
  card_union_of_iso h

open Classical in
/-- If `G₁` and `G₂` are not isomorphic, the set has `2 * n !` elements. -/
theorem card_gniSet_of_not_iso {G₁ G₂ : SimpleGraph V} (h : ¬ Nonempty (G₁ ≃g G₂)) :
    #(gniSet G₁ G₂) = 2 * (Fintype.card V)! :=
  card_union_of_not_iso h

/-- Graph non-isomorphism is exactly a factor `2` in the size of the set. -/
theorem card_gniSet_eq_two_mul_iff {G₁ G₂ : SimpleGraph V} :
    #(gniSet G₁ G₂) = 2 * (Fintype.card V)! ↔ ¬ Nonempty (G₁ ≃g G₂) := by
  refine ⟨fun h hiso => ?_, card_gniSet_of_not_iso⟩
  rw [card_gniSet_of_iso hiso] at h
  have := Nat.factorial_pos (Fintype.card V)
  omega

end Graph

/-! ## Part 3: the protocol for graph non-isomorphism -/

section Protocol

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H R : Type*} [Fintype H] [Fintype R] [DecidableEq R]

/-- **Isomorphic graphs are rarely accepted.** For a uniform hash family on the pairs
`(H, π)`, at most an `n ! / |R|` fraction of the hash functions send some element of
`T G₁ ∪ T G₂` to `z` when `G₁` and `G₂` are isomorphic. -/
theorem gni_accept_le (hash : H → SimpleGraph V × Equiv.Perm V → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    {G₁ G₂ : SimpleGraph V} (hiso : Nonempty (G₁ ≃g G₂)) :
    Fintype.card R * #{h : H | ∃ p ∈ gniSet G₁ G₂, hash h p = z} ≤
      (Fintype.card V)! * Fintype.card H := by
  have h := card_accept_mul_le hash z huni (gniSet G₁ G₂)
  rwa [card_gniSet_of_iso hiso, mul_comm] at h

/-- **Non-isomorphic graphs are often accepted.** For a pairwise independent hash family on
the pairs `(H, π)` with `4 * n ! ≤ |R|`, at least a `(3 / 2) * n ! / |R|` fraction of the hash
functions send some element of `T G₁ ∪ T G₂` to `z` when `G₁` and `G₂` are not isomorphic. -/
theorem gni_accept_ge (hash : H → SimpleGraph V × Equiv.Perm V → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {G₁ G₂ : SimpleGraph V} (hni : ¬ Nonempty (G₁ ≃g G₂))
    (hR : 4 * (Fintype.card V)! ≤ Fintype.card R) :
    3 * (Fintype.card V)! * Fintype.card H ≤
      2 * Fintype.card R * #{h : H | ∃ p ∈ gniSet G₁ G₂, hash h p = z} := by
  have h := accept_ge_of_large hash z huni hpair (K := 2 * (Fintype.card V)!)
    (gniSet G₁ G₂) (card_gniSet_of_not_iso hni).ge (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 2)
  calc 2 * (3 * (Fintype.card V)! * Fintype.card H)
      = 3 * (2 * (Fintype.card V)!) * Fintype.card H := by ring
    _ ≤ 4 * Fintype.card R * #{h : H | ∃ p ∈ gniSet G₁ G₂, hash h p = z} := h
    _ = 2 * (2 * Fintype.card R * #{h : H | ∃ p ∈ gniSet G₁ G₂, hash h p = z}) := by ring

/-- With `4 * n ! ≤ |R| ≤ 8 * n !`, non-isomorphic graphs are accepted with probability at
least `3 / 16`. -/
theorem gni_accept_ge_const (hash : H → SimpleGraph V × Equiv.Perm V → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {G₁ G₂ : SimpleGraph V} (hni : ¬ Nonempty (G₁ ≃g G₂))
    (hR : 4 * (Fintype.card V)! ≤ Fintype.card R)
    (hR' : Fintype.card R ≤ 8 * (Fintype.card V)!) :
    3 * Fintype.card H ≤ 16 * #{h : H | ∃ p ∈ gniSet G₁ G₂, hash h p = z} :=
  accept_ge_of_large_const hash z huni hpair (K := 2 * (Fintype.card V)!)
    (gniSet G₁ G₂) (card_gniSet_of_not_iso hni).ge (by omega) (by omega)

/-- **The gap for graph non-isomorphism.** With `4 * n ! ≤ |R|`, every non-isomorphic pair
`(G₁, G₂)` is accepted by at least `3 / 2` times as many hash functions as any isomorphic
pair `(G₁', G₂')`. -/
theorem gni_gap (hash : H → SimpleGraph V × Equiv.Perm V → R) (z : R)
    (huni : ∀ x, #{h : H | hash h x = z} * Fintype.card R = Fintype.card H)
    (hpair : ∀ x y, x ≠ y →
      #{h : H | hash h x = z ∧ hash h y = z} * Fintype.card R ^ 2 ≤ Fintype.card H)
    {G₁ G₂ G₁' G₂' : SimpleGraph V} (hni : ¬ Nonempty (G₁ ≃g G₂))
    (hiso : Nonempty (G₁' ≃g G₂')) (hR : 4 * (Fintype.card V)! ≤ Fintype.card R) :
    3 * #{h : H | ∃ p ∈ gniSet G₁' G₂', hash h p = z} ≤
      2 * #{h : H | ∃ p ∈ gniSet G₁ G₂, hash h p = z} :=
  accept_gap hash z huni hpair (K := 2 * (Fintype.card V)!) (gniSet G₁ G₂) (gniSet G₁' G₂')
    (card_gniSet_of_not_iso hni).ge (by rw [card_gniSet_of_iso hiso]) (by omega)

end Protocol

/-! ### The protocol with affine hashes -/

section AffineProtocol

variable {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}

/-- Isomorphic graphs with affine hashes: at most an `n ! / 2 ^ k` fraction of the pairs
`(A, b)` accept. -/
theorem affine_gni_accept_le (enc : SimpleGraph V × Equiv.Perm V → Fin m → ZMod 2)
    {G₁ G₂ : SimpleGraph V} (hiso : Nonempty (G₁ ≃g G₂)) :
    2 ^ k * #{h : AffineHash k m | ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ enc p + h.2 = 0} ≤
      (Fintype.card V)! * Fintype.card (AffineHash k m) := by
  have h := gni_accept_le (fun (h : AffineHash k m) p => h.1 *ᵥ enc p + h.2) 0
    (affine_enc_uniform enc) hiso
  rwa [Isolation.card_bits] at h

/-- Non-isomorphic graphs with affine hashes: if `4 * n ! ≤ 2 ^ k`, at least a
`(3 / 2) * n ! / 2 ^ k` fraction of the pairs `(A, b)` accept. -/
theorem affine_gni_accept_ge (enc : SimpleGraph V × Equiv.Perm V → Fin m → ZMod 2)
    (henc : Function.Injective enc) {G₁ G₂ : SimpleGraph V} (hni : ¬ Nonempty (G₁ ≃g G₂))
    (hk : 4 * (Fintype.card V)! ≤ 2 ^ k) :
    3 * (Fintype.card V)! * Fintype.card (AffineHash k m) ≤
      2 * 2 ^ k * #{h : AffineHash k m | ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ enc p + h.2 = 0} := by
  have h := gni_accept_ge (fun (h : AffineHash k m) p => h.1 *ᵥ enc p + h.2) 0
    (affine_enc_uniform enc) (affine_enc_pairwise enc henc) hni
    (by rwa [Isolation.card_bits])
  rwa [Isolation.card_bits] at h

/-- Non-isomorphic graphs with affine hashes and `4 * n ! ≤ 2 ^ k ≤ 8 * n !`: at least
`3 / 16` of the pairs `(A, b)` accept. -/
theorem affine_gni_accept_ge_const (enc : SimpleGraph V × Equiv.Perm V → Fin m → ZMod 2)
    (henc : Function.Injective enc) {G₁ G₂ : SimpleGraph V} (hni : ¬ Nonempty (G₁ ≃g G₂))
    (hk : 4 * (Fintype.card V)! ≤ 2 ^ k) (hk' : 2 ^ k ≤ 8 * (Fintype.card V)!) :
    3 * Fintype.card (AffineHash k m) ≤
      16 * #{h : AffineHash k m | ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ enc p + h.2 = 0} :=
  gni_accept_ge_const (fun (h : AffineHash k m) p => h.1 *ᵥ enc p + h.2) 0
    (affine_enc_uniform enc) (affine_enc_pairwise enc henc) hni
    (by rwa [Isolation.card_bits]) (by rwa [Isolation.card_bits])

/-- The gap with affine hashes: if `4 * n ! ≤ 2 ^ k`, every non-isomorphic pair is accepted
by at least `3 / 2` times as many pairs `(A, b)` as any isomorphic pair. -/
theorem affine_gni_gap (enc : SimpleGraph V × Equiv.Perm V → Fin m → ZMod 2)
    (henc : Function.Injective enc) {G₁ G₂ G₁' G₂' : SimpleGraph V}
    (hni : ¬ Nonempty (G₁ ≃g G₂)) (hiso : Nonempty (G₁' ≃g G₂'))
    (hk : 4 * (Fintype.card V)! ≤ 2 ^ k) :
    3 * #{h : AffineHash k m | ∃ p ∈ gniSet G₁' G₂', h.1 *ᵥ enc p + h.2 = 0} ≤
      2 * #{h : AffineHash k m | ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ enc p + h.2 = 0} :=
  gni_gap (fun (h : AffineHash k m) p => h.1 *ᵥ enc p + h.2) 0
    (affine_enc_uniform enc) (affine_enc_pairwise enc henc) hni hiso
    (by rwa [Isolation.card_bits])

/-- A suitable number of output bits exists, and it is at most `n * n + 3`. -/
theorem exists_gni_window (n : ℕ) :
    ∃ k, k ≤ n * n + 3 ∧ 4 * n ! ≤ 2 ^ k ∧ 2 ^ k ≤ 8 * n ! := by
  obtain ⟨k, h1, h2⟩ := exists_pow_window (K := 2 * n !) (by positivity)
  refine ⟨k, ?_, by omega, by omega⟩
  have h3 : n ! ≤ 2 ^ (n * n) :=
    calc n ! ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have h4 : 2 ^ k ≤ 2 ^ (n * n + 3) := by
    rw [pow_add]
    omega
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h4

end AffineProtocol

/-! ### An explicit encoding of the pairs `(H, π)` as `2 * n ^ 2` bits -/

section Encoding

variable {n : ℕ}

open Classical in
/-- The adjacency matrix of a graph on `Fin n`, as a table of bits. -/
noncomputable def adjBits (G : SimpleGraph (Fin n)) : Fin n × Fin n → ZMod 2 :=
  fun p => if G.Adj p.1 p.2 then 1 else 0

/-- A graph is determined by its adjacency matrix. -/
theorem adjBits_injective : Function.Injective (adjBits (n := n)) := by
  intro G G' h
  ext a b
  have h' := congrFun h (a, b)
  simp only [adjBits] at h'
  by_cases h1 : G.Adj a b <;> by_cases h2 : G'.Adj a b <;> simp_all

/-- The permutation matrix of a permutation of `Fin n`, as a table of bits. -/
def permBits (π : Equiv.Perm (Fin n)) : Fin n × Fin n → ZMod 2 :=
  fun p => if π p.1 = p.2 then 1 else 0

/-- A permutation is determined by its permutation matrix. -/
theorem permBits_injective : Function.Injective (permBits (n := n)) := by
  intro π π' h
  refine Equiv.ext fun a => ?_
  have h' := congrFun h (a, π a)
  by_contra h1
  have h2 : ¬ π' a = π a := fun e => h1 e.symm
  simp [permBits, h2] at h'

/-- The pair `(H, π)` as a vector of `n * n + n * n` bits: the adjacency matrix of `H`
followed by the permutation matrix of `π`. -/
noncomputable def encode (p : SimpleGraph (Fin n) × Equiv.Perm (Fin n)) :
    Fin (n * n + n * n) → ZMod 2 :=
  Fin.append (adjBits p.1 ∘ finProdFinEquiv.symm) (permBits p.2 ∘ finProdFinEquiv.symm)

/-- The encoding of the pairs `(H, π)` as bit vectors is injective. -/
theorem encode_injective : Function.Injective (encode (n := n)) := by
  rintro ⟨G, π⟩ ⟨G', π'⟩ h
  have hG : adjBits G = adjBits G' := by
    funext q
    have h' := congrFun h (Fin.castAdd (n * n) (finProdFinEquiv q))
    simpa only [encode, Fin.append_left, Function.comp_apply, Equiv.symm_apply_apply] using h'
  have hπ : permBits π = permBits π' := by
    funext q
    have h' := congrFun h (Fin.natAdd (n * n) (finProdFinEquiv q))
    simpa only [encode, Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply] using h'
  rw [adjBits_injective hG, permBits_injective hπ]

/-- **The set lower bound protocol decides graph non-isomorphism, counting form.** For
graphs on `n` vertices there is a number `k ≤ n * n + 3` of output bits such that, among the
affine hashes `(A, b)` from `2 * n ^ 2` bits to `k` bits, with `θ = n ! / 2 ^ k ≥ 1 / 8`:
* if `G₁` and `G₂` are isomorphic, at most a `θ` fraction have some `(H, π) ∈ T G₁ ∪ T G₂`
  with `A (encode (H, π)) + b = 0`;
* if they are not isomorphic, at least a `(3 / 2) * θ` fraction do, and at least `3 / 16`. -/
theorem gni_protocol (n : ℕ) :
    ∃ k, k ≤ n * n + 3 ∧ 4 * n ! ≤ 2 ^ k ∧ 2 ^ k ≤ 8 * n ! ∧
      ∀ G₁ G₂ : SimpleGraph (Fin n),
        (Nonempty (G₁ ≃g G₂) →
          2 ^ k * #{h : AffineHash k (n * n + n * n) |
              ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ encode p + h.2 = 0} ≤
            n ! * Fintype.card (AffineHash k (n * n + n * n))) ∧
        (¬ Nonempty (G₁ ≃g G₂) →
          3 * n ! * Fintype.card (AffineHash k (n * n + n * n)) ≤
            2 * 2 ^ k * #{h : AffineHash k (n * n + n * n) |
              ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ encode p + h.2 = 0} ∧
          3 * Fintype.card (AffineHash k (n * n + n * n)) ≤
            16 * #{h : AffineHash k (n * n + n * n) |
              ∃ p ∈ gniSet G₁ G₂, h.1 *ᵥ encode p + h.2 = 0}) := by
  obtain ⟨k, hk, h1, h2⟩ := exists_gni_window n
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  refine ⟨k, hk, h1, h2, fun G₁ G₂ => ⟨fun hiso => ?_, fun hni => ⟨?_, ?_⟩⟩⟩
  · have h := affine_gni_accept_le (k := k) encode hiso
    rwa [hc] at h
  · have h := affine_gni_accept_ge (k := k) encode encode_injective hni (by rwa [hc])
    rwa [hc] at h
  · exact affine_gni_accept_ge_const encode encode_injective hni (by rwa [hc]) (by rwa [hc])

end Encoding

end PvsNP.SetLB
