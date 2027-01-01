import Mathlib
import PvsNP.Isolation

/-!
# Toda's theorem: the arithmetic and counting ingredients

Toda's theorem says that the polynomial hierarchy is contained in `P^{#P}`. Its proof has two
halves: `PH ⊆ BP·⊕P` (an induction over the quantifier alternations, using the Valiant–Vazirani
isolation lemma and the closure properties of `⊕P`), and `BP·⊕P ⊆ P^{#P}` (using Toda's
polynomial `τ(x) = 4 x ^ 3 + 3 x ^ 4`). This file proves the statements about numbers of
witnesses on which the two halves rest. Everything is an exact statement about finite sets
and integers; no machine model appears.

## What is proved

* **Modulus amplification** (`tau`, `tauNat`). For every integer modulus `N`:
  `x ≡ 0 (mod N)` gives `τ x ≡ 0 (mod N ^ 2)` (`tau_modEq_zero`) and `x ≡ -1 (mod N)` gives
  `τ x ≡ -1 (mod N ^ 2)` (`tau_modEq_neg_one`). Iterating, `τ^[j]` sends `0` and `-1` modulo
  `N` to `0` and `-1` modulo `N ^ (2 ^ j)` (`tau_iterate_modEq_zero`,
  `tau_iterate_modEq_neg_one`); for `N = 2`: even numbers go to `0` and odd numbers to `-1`
  modulo `2 ^ (2 ^ j)` (`tau_iterate_of_even`, `tau_iterate_of_odd`). The iterate `τ^[j]` is a
  polynomial with natural-number coefficients (`tauPolyIter`, `tauPolyIter_aeval`) of degree
  `4 ^ j` (`tauPolyIter_natDegree`), and `2 * τ^[j] x ≤ (2 x) ^ (4 ^ j)`
  (`two_mul_tauNat_iterate_le`). On witness sets: `TauType W` and its iterate `TauIter W j`
  are explicit types with `τ |W|` and `τ^[j] |W|` elements (`card_tauType`, `card_tauIter`).
* **Parity of witness counts** (`par P`, "`P` has an odd number of witnesses"): complement
  (`par_optP`, one extra witness), conjunction (`par_prodP`, pairs of witnesses), finite
  conjunction (`par_piP`, tuples of witnesses), parity of parities (`par_par`, a sum is odd
  iff an odd number of summands are odd), and finite disjunction (`par_orP`, the predicate
  `orP` with `1 + ∏ i, (1 + count i)` witnesses, `card_orP`).
* **One count determines the number of odd counts.** For counts `c : R → ℕ`,
  `∑ r, τ^[j] (c r) ≡ -#{r | c r odd} (mod 2 ^ (2 ^ j))` (`sum_tau_modEq`); if
  `|R| < 2 ^ (2 ^ j)` the number of `r` with `c r` odd is recovered exactly from the residue
  of the sum (`card_odd_eq`), which gives the decision rule for a statement that agrees with
  the parity of `c r` for more than half of the `r` (`decision_rule`,
  `exists_decision_rule`). The sum is the number of elements of an explicit finite type
  (`card_sigma_tauIter`, `card_sigma_tauIter_subtype`).
* **From `∃` to a randomized parity.** A random choice `r : Choice n` is a number of
  constraints in `{1, …, n + 1}` and an affine map over `ZMod 2`. If a predicate `P` on
  `n`-bit vectors has a witness, at least a `3 / (16 * (n + 1))` fraction of the choices leave
  exactly one surviving witness (`card_choice_le`, `card_par_survives_of_exists`); if it has
  none, no choice leaves an odd number (`not_par_survives_of_not_exists`). With `t` choices
  and the disjunction `orP`, the failure fraction is at most `(1 - 3 / (16 * (n + 1))) ^ t`
  (`card_not_par_amplified_le`), still with no false positive (`not_par_amplified`).
* **One existential quantifier decided by one count.** `P` has a witness iff `2 ^ (2 ^ j)`
  does not divide the number of elements of an explicit finite type
  (`exists_iff_not_dvd`, `exists_iff_one_count`); the two-sided version through the majority
  decision rule is `exists_iff_majority`, `exists_majority_rule`.

## Proof ideas

`τ (N y) = N ^ 2 * (4 N y ^ 3 + 3 N ^ 2 y ^ 4)` and
`τ (N y - 1) + 1 = N ^ 2 * y ^ 2 * (3 (N y) ^ 2 - 8 N y + 6)`. Parity statements are
identities between cardinalities (`card_optP`, `card_prodP`, `card_piP`, `card_pairs`). The
randomized step applies `PvsNP.Isolation.isolation_card` to the affine family into `n + 1`
bits followed by truncation to the first `k` bits, which is again uniform and pairwise
independent (`trunc_uniform`, `trunc_pairwise`), with `k` taken from
`PvsNP.Isolation.exists_window`.

## What is not proved

These are the arithmetic cores only. The polynomial hierarchy, the classes `⊕P`, `BP·⊕P` and
`#P`, oracle machines, polynomial running times, and the induction over quantifier
alternations (which needs each step to be uniform and to relativize) are **not** formalized.
In particular the statements here concern a single predicate on a finite set, not a language,
and Toda's theorem itself is not claimed. Nothing in this file says anything about `P`
versus `NP`.
-/

universe u

namespace PvsNP.Toda

open Finset Matrix
open PvsNP.Isolation (AffineHash)

/-! ## Toda's polynomial and modulus amplification -/

section Polynomial

/-- Toda's polynomial `τ(x) = 4 x ^ 3 + 3 x ^ 4`. -/
def tau (x : ℤ) : ℤ := 4 * x ^ 3 + 3 * x ^ 4

/-- If `N` divides `x` then `N ^ 2` divides `τ x`. -/
theorem sq_dvd_tau {N x : ℤ} (h : N ∣ x) : N ^ 2 ∣ tau x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨4 * N * y ^ 3 + 3 * N ^ 2 * y ^ 4, by unfold tau; ring⟩

/-- If `N` divides `x + 1` then `N ^ 2` divides `τ x + 1`. -/
theorem sq_dvd_tau_add_one {N x : ℤ} (h : N ∣ x + 1) : N ^ 2 ∣ tau x + 1 := by
  obtain ⟨y, hy⟩ := h
  have hx : x = N * y - 1 := by linarith
  subst hx
  exact ⟨y ^ 2 * (3 * (N * y) ^ 2 - 8 * (N * y) + 6), by unfold tau; ring⟩

/-- **Modulus amplification, residue `0`.** If `x ≡ 0 (mod N)` then `τ x ≡ 0 (mod N ^ 2)`. -/
theorem tau_modEq_zero {N x : ℤ} (h : x ≡ 0 [ZMOD N]) : tau x ≡ 0 [ZMOD N ^ 2] :=
  Int.modEq_zero_iff_dvd.2 (sq_dvd_tau (Int.modEq_zero_iff_dvd.1 h))

/-- `x ≡ -1 (mod N)` means that `N` divides `x + 1`. -/
theorem modEq_neg_one_iff {N x : ℤ} : x ≡ -1 [ZMOD N] ↔ N ∣ x + 1 := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]

/-- **Modulus amplification, residue `-1`.** If `x ≡ -1 (mod N)` then
`τ x ≡ -1 (mod N ^ 2)`. -/
theorem tau_modEq_neg_one {N x : ℤ} (h : x ≡ -1 [ZMOD N]) : tau x ≡ -1 [ZMOD N ^ 2] :=
  modEq_neg_one_iff.2 (sq_dvd_tau_add_one (modEq_neg_one_iff.1 h))

/-- Iterating `j` times squares the modulus `j` times: divisibility form, residue `0`. -/
theorem pow_dvd_tau_iterate {N x : ℤ} (h : N ∣ x) (j : ℕ) : N ^ 2 ^ j ∣ tau^[j] x := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact sq_dvd_tau ih

/-- Iterating `j` times squares the modulus `j` times: divisibility form, residue `-1`. -/
theorem pow_dvd_tau_iterate_add_one {N x : ℤ} (h : N ∣ x + 1) (j : ℕ) :
    N ^ 2 ^ j ∣ tau^[j] x + 1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact sq_dvd_tau_add_one ih

/-- **Iterated modulus amplification, residue `0`.** If `x ≡ 0 (mod N)` then
`τ^[j] x ≡ 0 (mod N ^ (2 ^ j))`. -/
theorem tau_iterate_modEq_zero {N x : ℤ} (h : x ≡ 0 [ZMOD N]) (j : ℕ) :
    tau^[j] x ≡ 0 [ZMOD N ^ 2 ^ j] :=
  Int.modEq_zero_iff_dvd.2 (pow_dvd_tau_iterate (Int.modEq_zero_iff_dvd.1 h) j)

/-- **Iterated modulus amplification, residue `-1`.** If `x ≡ -1 (mod N)` then
`τ^[j] x ≡ -1 (mod N ^ (2 ^ j))`. -/
theorem tau_iterate_modEq_neg_one {N x : ℤ} (h : x ≡ -1 [ZMOD N]) (j : ℕ) :
    tau^[j] x ≡ -1 [ZMOD N ^ 2 ^ j] :=
  modEq_neg_one_iff.2 (pow_dvd_tau_iterate_add_one (modEq_neg_one_iff.1 h) j)

/-- An even number is sent by `τ^[j]` to `0` modulo `2 ^ (2 ^ j)`. -/
theorem tau_iterate_of_even {x : ℤ} (h : Even x) (j : ℕ) : tau^[j] x ≡ 0 [ZMOD 2 ^ 2 ^ j] :=
  Int.modEq_zero_iff_dvd.2 (pow_dvd_tau_iterate (even_iff_two_dvd.1 h) j)

/-- An odd number is sent by `τ^[j]` to `-1` modulo `2 ^ (2 ^ j)`. -/
theorem tau_iterate_of_odd {x : ℤ} (h : Odd x) (j : ℕ) : tau^[j] x ≡ -1 [ZMOD 2 ^ 2 ^ j] :=
  modEq_neg_one_iff.2 (pow_dvd_tau_iterate_add_one (even_iff_two_dvd.1 h.add_one) j)

/-- Toda's polynomial on natural numbers: its coefficients are non-negative, so it maps
counts to counts. -/
def tauNat (x : ℕ) : ℕ := 4 * x ^ 3 + 3 * x ^ 4

/-- `tauNat` is `tau` on natural numbers. -/
theorem tauNat_cast (x : ℕ) : (tauNat x : ℤ) = tau x := by
  simp [tauNat, tau]

/-- The iterates of `tauNat` are the iterates of `tau` on natural numbers. -/
theorem tauNat_iterate_cast (j x : ℕ) : ((tauNat^[j] x : ℕ) : ℤ) = tau^[j] (x : ℤ) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tauNat_cast, ih]

/-- `τ x ≤ 7 x ^ 4` on natural numbers. -/
theorem tauNat_le (x : ℕ) : tauNat x ≤ 7 * x ^ 4 := by
  have h : x ^ 3 ≤ x ^ 4 := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · exact Nat.pow_le_pow_right hx (by norm_num)
  unfold tauNat
  omega

/-- **Size of the iterates.** `2 * τ^[j] x ≤ (2 x) ^ (4 ^ j)`: the `j`-th iterate of a
number with `b` bits has at most `4 ^ j * (b + 1)` bits. -/
theorem two_mul_tauNat_iterate_le (j x : ℕ) : 2 * tauNat^[j] x ≤ (2 * x) ^ 4 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have h := tauNat_le (tauNat^[j] x)
    calc 2 * tauNat (tauNat^[j] x) ≤ 2 * (7 * tauNat^[j] x ^ 4) := Nat.mul_le_mul_left _ h
      _ ≤ (2 * tauNat^[j] x) ^ 4 := by rw [mul_pow]; omega
      _ ≤ ((2 * x) ^ 4 ^ j) ^ 4 := Nat.pow_le_pow_left ih 4

open Polynomial in
/-- Toda's polynomial as a polynomial with natural-number coefficients. -/
noncomputable def tauPoly : ℕ[X] := C 4 * X ^ 3 + C 3 * X ^ 4

open Polynomial in
/-- `tauPoly` evaluates to `tauNat` on natural numbers. -/
theorem tauPoly_eval (x : ℕ) : tauPoly.eval x = tauNat x := by
  simp [tauPoly, tauNat]

open Polynomial in
/-- `tauPoly` evaluates to `tau` on integers. -/
theorem tauPoly_aeval (x : ℤ) : aeval x tauPoly = tau x := by
  unfold tauPoly tau
  rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_C, aeval_C]
  rfl

open Polynomial in
/-- Toda's polynomial has degree `4`. -/
theorem tauPoly_natDegree : tauPoly.natDegree = 4 := by
  unfold tauPoly
  compute_degree!

open Polynomial in
/-- The `j`-fold composition of Toda's polynomial with itself, again a polynomial with
natural-number coefficients. -/
noncomputable def tauPolyIter : ℕ → ℕ[X]
  | 0 => X
  | j + 1 => tauPoly.comp (tauPolyIter j)

/-- `tauPolyIter j` evaluates to `tauNat^[j]` on natural numbers. -/
theorem tauPolyIter_eval (j x : ℕ) : (tauPolyIter j).eval x = tauNat^[j] x := by
  induction j with
  | zero => simp [tauPolyIter]
  | succ j ih =>
    rw [tauPolyIter, Polynomial.eval_comp, ih, tauPoly_eval, Function.iterate_succ_apply']

/-- `tauPolyIter j` evaluates to `tau^[j]` on integers: the iterate `τ^[j]` is a polynomial
with non-negative integer coefficients. -/
theorem tauPolyIter_aeval (j : ℕ) (x : ℤ) : Polynomial.aeval x (tauPolyIter j) = tau^[j] x := by
  induction j with
  | zero => simp [tauPolyIter]
  | succ j ih =>
    rw [tauPolyIter, Polynomial.aeval_comp, ih, tauPoly_aeval, Function.iterate_succ_apply']

/-- **Degree of the iterates.** `τ^[j]` is a polynomial of degree `4 ^ j`. -/
theorem tauPolyIter_natDegree (j : ℕ) : (tauPolyIter j).natDegree = 4 ^ j := by
  induction j with
  | zero => simp [tauPolyIter]
  | succ j ih => rw [tauPolyIter, Polynomial.natDegree_comp, ih, tauPoly_natDegree, pow_succ,
      mul_comm]

/-- **Toda's polynomial on witness sets.** `4 * |W| ^ 3 + 3 * |W| ^ 4` is the number of
elements of an explicit type built from `W` with sums and products. -/
abbrev TauType (W : Type u) : Type u := (Fin 4 × W × W × W) ⊕ (Fin 3 × W × W × W × W)

/-- `|τ W| = τ |W|`. -/
theorem card_tauType (W : Type u) [Fintype W] :
    Fintype.card (TauType W) = tauNat (Fintype.card W) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, tauNat]
  ring

/-- The `j`-fold iterate of `W ↦ τ W`. -/
def TauIter (W : Type u) : ℕ → Type u
  | 0 => W
  | j + 1 => TauType (TauIter W j)

/-- The iterated type is finite. -/
instance TauIter.instFintype (W : Type u) [Fintype W] : ∀ j, Fintype (TauIter W j)
  | 0 => inferInstanceAs (Fintype W)
  | j + 1 => by
    have := TauIter.instFintype W j
    exact inferInstanceAs (Fintype (TauType (TauIter W j)))

/-- `|τ^[j] W| = τ^[j] |W|`: the iterated polynomial of a count is again a count. -/
theorem card_tauIter (W : Type u) [Fintype W] (j : ℕ) :
    Fintype.card (TauIter W j) = tauNat^[j] (Fintype.card W) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact card_tauType (TauIter W j)

end Polynomial

/-! ## Parity of witness counts and its closure properties -/

section Parity

variable {W W' : Type*} [Fintype W] [Fintype W']

/-- The parity quantifier `⊕ w, P w`: the predicate `P` has an odd number of witnesses. -/
def par (P : W → Prop) [DecidablePred P] : Prop := Odd #{w | P w}

instance (P : W → Prop) [DecidablePred P] : Decidable (par P) := by
  unfold par
  infer_instance

/-- The predicate on `Option W` that has the witnesses of `P` and one more (`none`). -/
def optP (P : W → Prop) : Option W → Prop := fun o => ∀ w ∈ o, P w

instance (P : W → Prop) [DecidablePred P] : DecidablePred (optP P) := fun o => by
  unfold optP
  infer_instance

/-- `optP P` has one more witness than `P`. -/
theorem card_optP (P : W → Prop) [DecidablePred P] : #{o | optP P o} = #{w | P w} + 1 := by
  rw [Finset.card_filter, Fintype.sum_option, Finset.card_filter]
  simp [optP, add_comm]

/-- **Complement.** `¬ ⊕ w, P w` is the parity statement for the predicate with one extra
witness. -/
theorem par_optP (P : W → Prop) [DecidablePred P] : par (optP P) ↔ ¬ par P := by
  rw [par, card_optP, Nat.odd_add_one, par]

/-- The predicate on pairs whose witnesses are the pairs of witnesses. -/
def prodP (P : W → Prop) (Q : W' → Prop) : W × W' → Prop := fun p => P p.1 ∧ Q p.2

instance (P : W → Prop) (Q : W' → Prop) [DecidablePred P] [DecidablePred Q] :
    DecidablePred (prodP P Q) := fun p => by
  unfold prodP
  infer_instance

/-- The number of witnesses of `prodP P Q` is the product of the numbers of witnesses. -/
theorem card_prodP (P : W → Prop) (Q : W' → Prop) [DecidablePred P] [DecidablePred Q] :
    #{p | prodP P Q p} = #{w | P w} * #{w | Q w} := by
  unfold prodP
  rw [← Finset.univ_product_univ, Finset.filter_product, Finset.card_product]

/-- **Conjunction.** `(⊕ w, P w) ∧ (⊕ w', Q w')` is the parity statement for pairs. -/
theorem par_prodP (P : W → Prop) (Q : W' → Prop) [DecidablePred P] [DecidablePred Q] :
    par (prodP P Q) ↔ par P ∧ par Q := by
  rw [par, card_prodP, Nat.odd_mul, par, par]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]

/-- The predicate on tuples whose witnesses are the tuples of witnesses. -/
def piP (P : ∀ i, V i → Prop) : (∀ i, V i) → Prop := fun f => ∀ i, P i (f i)

instance (P : ∀ i, V i → Prop) [∀ i, DecidablePred (P i)] : DecidablePred (piP P) :=
  fun f => by
    unfold piP
    infer_instance

/-- The number of witnesses of `piP P` is the product of the numbers of witnesses. -/
theorem card_piP (P : ∀ i, V i → Prop) [∀ i, DecidablePred (P i)] :
    #{f | piP P f} = ∏ i, #{w | P i w} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 h).2 i⟩
  · intro h
    exact Finset.mem_filter.2 ⟨mem_univ _, fun i => (Finset.mem_filter.1 (h i)).2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A product of natural numbers is odd exactly when all factors are odd. -/
theorem odd_prod_iff (s : Finset ι) (c : ι → ℕ) : Odd (∏ i ∈ s, c i) ↔ ∀ i ∈ s, Odd (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

/-- **Finite conjunction.** `∀ i, ⊕ w, P i w` is the parity statement for tuples of
witnesses. -/
theorem par_piP (P : ∀ i, V i → Prop) [∀ i, DecidablePred (P i)] :
    par (piP P) ↔ ∀ i, par (P i) := by
  rw [par, card_piP, odd_prod_iff]
  simp [par]

/-- The number of pairs `(u, w)` with `A u w` is the sum over `u` of the numbers of `w`. -/
theorem card_pairs (A : W → W' → Prop) [∀ u, DecidablePred (A u)] :
    #{p : W × W' | A p.1 p.2} = ∑ u, #{w | A u w} := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- **Parity of parities.** `⊕ u, ⊕ w, A u w` is the parity statement for pairs: a sum of
numbers is odd exactly when an odd number of them are odd. -/
theorem par_par (A : W → W' → Prop) [∀ u, DecidablePred (A u)] :
    par (fun u => par (A u)) ↔ par (fun p : W × W' => A p.1 p.2) := by
  unfold par
  rw [card_pairs, Finset.odd_sum_iff_odd_card_odd]

/-- **Disjunction.** `(⊕ w, P w) ∨ (⊕ w', Q w')` is the parity statement for the predicate
with `1 + (1 + |P|) * (1 + |Q|)` witnesses. -/
theorem par_or (P : W → Prop) (Q : W' → Prop) [DecidablePred P] [DecidablePred Q] :
    par (optP (prodP (optP P) (optP Q))) ↔ par P ∨ par Q := by
  rw [par_optP, par_prodP, par_optP, par_optP]
  tauto

/-- The predicate with `1 + ∏ i, (1 + |P i|)` witnesses. -/
def orP (P : ∀ i, V i → Prop) : Option (∀ i, Option (V i)) → Prop :=
  optP (piP fun i => optP (P i))

instance (P : ∀ i, V i → Prop) [∀ i, DecidablePred (P i)] : DecidablePred (orP P) := by
  unfold orP
  infer_instance

/-- The number of witnesses of `orP P`. -/
theorem card_orP (P : ∀ i, V i → Prop) [∀ i, DecidablePred (P i)] :
    #{o | orP P o} = (∏ i, (#{w | P i w} + 1)) + 1 := by
  unfold orP
  rw [card_optP, card_piP]
  simp only [card_optP]

/-- **Finite disjunction.** `∃ i, ⊕ w, P i w` is the parity statement for one explicit
predicate, with `1 + ∏ i, (1 + |P i|)` witnesses. -/
theorem par_orP (P : ∀ i, V i → Prop) [∀ i, DecidablePred (P i)] :
    par (orP P) ↔ ∃ i, par (P i) := by
  unfold orP
  rw [par_optP, par_piP]
  simp only [par_optP, not_forall, not_not]

end Parity

/-! ## One count determines how many counts are odd -/

section Counting

variable {R : Type*} [Fintype R]

/-- **The sum of amplified counts.** Modulo `2 ^ (2 ^ j)`, each `τ^[j] (c r)` is `0` if
`c r` is even and `-1` if it is odd, so the sum is minus the number of odd counts. -/
theorem sum_tau_modEq (c : R → ℕ) (j : ℕ) :
    ((∑ r, tauNat^[j] (c r) : ℕ) : ℤ) ≡ -(#{r | Odd (c r)} : ℤ) [ZMOD 2 ^ 2 ^ j] := by
  have hterm : ∀ r ∈ (univ : Finset R),
      ((tauNat^[j] (c r) : ℕ) : ℤ) ≡ (if Odd (c r) then -1 else 0) [ZMOD 2 ^ 2 ^ j] := by
    intro r _
    rw [tauNat_iterate_cast]
    split_ifs with h
    · exact tau_iterate_of_odd (by exact_mod_cast h) j
    · exact tau_iterate_of_even (by exact_mod_cast Nat.not_odd_iff_even.1 h) j
  have hsum : (∑ r : R, (if Odd (c r) then (-1 : ℤ) else 0)) = -(#{r | Odd (c r)} : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [← hsum]
  push_cast
  exact Int.ModEq.sum hterm

/-- Decoding a residue: if `K < M` and `M` divides `S + K` then `K` is recovered from the
residue of `S` modulo `M`. -/
theorem decode_arith {M S K : ℕ} (hK : K < M) (h : M ∣ S + K) : (M - S % M) % M = K := by
  have hM : 0 < M := by omega
  have hs : S % M < M := Nat.mod_lt _ hM
  have h2 : M ∣ S % M + K := by
    have h3 : S + K = M * (S / M) + (S % M + K) := by rw [← add_assoc, Nat.div_add_mod]
    rw [h3] at h
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 h
  obtain ⟨s, hs'⟩ : ∃ s, s = S % M := ⟨_, rfl⟩
  rw [← hs'] at hs h2 ⊢
  obtain ⟨q, hq⟩ := h2
  have hq1 : q ≤ 1 := by
    by_contra hcon
    have h4 : M * 2 ≤ M * q := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases q
  · have hs0 : s = 0 := by omega
    have hK0 : K = 0 := by omega
    rw [hs0, hK0, Nat.sub_zero, Nat.mod_self]
  · have h5 : M - s = K := by omega
    rw [h5, Nat.mod_eq_of_lt hK]

/-- The congruence of `sum_tau_modEq` as a divisibility of natural numbers. -/
theorem dvd_sum_add_card_odd (c : R → ℕ) (j : ℕ) :
    2 ^ 2 ^ j ∣ (∑ r, tauNat^[j] (c r)) + #{r | Odd (c r)} := by
  have hmod := sum_tau_modEq c j
  rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add] at hmod
  exact_mod_cast hmod

/-- **One count determines the number of odd counts.** If there are fewer than `2 ^ (2 ^ j)`
random strings, the number of `r` with `c r` odd is read off the residue of the single number
`∑ r, τ^[j] (c r)` modulo `2 ^ (2 ^ j)`. -/
theorem card_odd_eq (c : R → ℕ) (j : ℕ) (hR : Fintype.card R < 2 ^ 2 ^ j) :
    (2 ^ 2 ^ j - (∑ r, tauNat^[j] (c r)) % 2 ^ 2 ^ j) % 2 ^ 2 ^ j = #{r | Odd (c r)} :=
  decode_arith (lt_of_le_of_lt (Finset.card_le_univ _) hR) (dvd_sum_add_card_odd c j)

/-- No count is odd exactly when `2 ^ (2 ^ j)` divides the single number `∑ r, τ^[j] (c r)`. -/
theorem card_odd_eq_zero_iff (c : R → ℕ) (j : ℕ) (hR : Fintype.card R < 2 ^ 2 ^ j) :
    #{r | Odd (c r)} = 0 ↔ 2 ^ 2 ^ j ∣ ∑ r, tauNat^[j] (c r) := by
  have hK : #{r | Odd (c r)} < 2 ^ 2 ^ j := lt_of_le_of_lt (Finset.card_le_univ _) hR
  have hdvd := dvd_sum_add_card_odd c j
  constructor
  · intro h0
    rwa [h0, add_zero] at hdvd
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right h).1 hdvd) hK

/-- **The decision rule.** Let `L` be a statement such that for more than half of the random
strings `r` the count `c r` is odd exactly when `L` holds. Then `L` holds exactly when the
number decoded from the single count `∑ r, τ^[j] (c r)` is more than half of `|R|`. -/
theorem decision_rule (c : R → ℕ) (j : ℕ) (hR : Fintype.card R < 2 ^ 2 ^ j) (L : Prop)
    [Decidable L] (hgood : Fintype.card R < 2 * #{r | Odd (c r) ↔ L}) :
    L ↔ Fintype.card R <
      2 * ((2 ^ 2 ^ j - (∑ r, tauNat^[j] (c r)) % 2 ^ 2 ^ j) % 2 ^ 2 ^ j) := by
  rw [card_odd_eq c j hR]
  by_cases hL : L
  · have h1 : (univ.filter fun r : R => (Odd (c r) ↔ L)) = univ.filter fun r => Odd (c r) :=
      Finset.filter_congr fun r _ => by simp [hL]
    rw [h1] at hgood
    exact ⟨fun _ => hgood, fun _ => hL⟩
  · have h1 : (univ.filter fun r : R => (Odd (c r) ↔ L)) = univ.filter fun r => ¬ Odd (c r) :=
      Finset.filter_congr fun r _ => by simp [hL]
    rw [h1] at hgood
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset R))
      (fun r => Odd (c r))
    rw [Finset.card_univ] at h2
    exact ⟨fun h => absurd h hL, fun h => by omega⟩

/-- **Enough iterations.** For `m` random bits there is a number `j` of iterations with
`2 ^ j ≤ 4 * (m + 1)` (so `j ≤ log₂ (m + 1) + 2`) and `2 ^ m < 2 ^ (2 ^ j)`. -/
theorem exists_iterations (m : ℕ) : ∃ j, 2 ^ j ≤ 4 * (m + 1) ∧ 2 ^ m < 2 ^ 2 ^ j := by
  obtain ⟨j, -, -, h1, h2⟩ := Isolation.exists_window (m := m + 1) (n := m + 1)
    (Nat.succ_pos m) Nat.lt_two_pow_self.le
  exact ⟨j, h1, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

/-- **The deterministic step with explicit parameters.** With `2 ^ m` random strings there is
a number `j` of iterations, `2 ^ j ≤ 4 * (m + 1)`, such that for all counts `c` and every
statement `L` that agrees with the parity of `c r` for more than half of the `r`: `L` holds
exactly when the number decoded from `∑ r, τ^[j] (c r)` exceeds `2 ^ m / 2`. -/
theorem exists_decision_rule (m : ℕ) (hR : Fintype.card R = 2 ^ m) :
    ∃ j, 2 ^ j ≤ 4 * (m + 1) ∧ ∀ (c : R → ℕ) (L : Prop) [Decidable L],
      2 ^ m < 2 * #{r | Odd (c r) ↔ L} →
      (L ↔ 2 ^ m <
        2 * ((2 ^ 2 ^ j - (∑ r, tauNat^[j] (c r)) % 2 ^ 2 ^ j) % 2 ^ 2 ^ j)) := by
  obtain ⟨j, h1, h2⟩ := exists_iterations m
  refine ⟨j, h1, fun c L _ hgood => ?_⟩
  rw [← hR] at hgood h2 ⊢
  exact decision_rule c j h2 L hgood

/-- **The sum is a count.** If `c r` is the number of elements of a finite type `W r`, then
`∑ r, τ^[j] (c r)` is the number of elements of an explicit finite type. -/
theorem card_sigma_tauIter {W : R → Type u} [∀ r, Fintype (W r)] (j : ℕ) :
    Fintype.card (Σ r, TauIter (W r) j) = ∑ r, tauNat^[j] (Fintype.card (W r)) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun r _ => card_tauIter (W r) j

/-- The same for witness counts of predicates: `∑ r, τ^[j] #{w | A r w}` is the number of
elements of an explicit finite type built from the witness sets. -/
theorem card_sigma_tauIter_subtype {W : Type u} [Fintype W] (A : R → W → Prop)
    [∀ r, DecidablePred (A r)] (j : ℕ) :
    Fintype.card (Σ r, TauIter {w // A r w} j) = ∑ r, tauNat^[j] #{w | A r w} := by
  rw [card_sigma_tauIter]
  exact Finset.sum_congr rfl fun r _ => by rw [Fintype.card_subtype]

end Counting

/-! ## From `∃` to a randomized parity (Valiant–Vazirani) -/

section Randomized

variable {n : ℕ}

/-- The first `k` coordinates of a vector of `N` bits, as a homomorphism of additive
groups. -/
def truncHom {k N : ℕ} (hk : k ≤ N) : (Fin N → ZMod 2) →+ (Fin k → ZMod 2) where
  toFun v j := v (Fin.castLE hk j)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Truncation is surjective. -/
theorem truncHom_surjective {k N : ℕ} (hk : k ≤ N) : Function.Surjective (truncHom hk) := by
  intro w
  refine ⟨fun i => if h : (i : ℕ) < k then w ⟨i, h⟩ else 0, ?_⟩
  funext j
  simp [truncHom]

/-- The first `k` coordinates vanish. -/
theorem truncHom_eq_zero_iff {k N : ℕ} (hk : k ≤ N) (v : Fin N → ZMod 2) :
    truncHom hk v = 0 ↔ ∀ j : Fin N, (j : ℕ) < k → v j = 0 := by
  constructor
  · intro h j hj
    have h' := congrFun h ⟨j, hj⟩
    exact h'
  · intro h
    funext j
    exact h (Fin.castLE hk j) (by simp)

/-- Uniformity of the affine family followed by truncation to `k` output bits. -/
theorem trunc_uniform {k N : ℕ} (hk : k ≤ N) (x : Fin n → ZMod 2) :
    #{h : AffineHash N n | truncHom hk (h.1 *ᵥ x + h.2) = 0} *
      Fintype.card (Fin k → ZMod 2) = Fintype.card (AffineHash N n) := by
  have hsurj : Function.Surjective ((truncHom hk).comp (Isolation.evalHom (k := N) x)) :=
    (truncHom_surjective hk).comp (Isolation.evalHom_surjective x)
  exact Isolation.card_fiber_mul_card _ hsurj 0

/-- Pairwise independence of the affine family followed by truncation to `k` output bits. -/
theorem trunc_pairwise {k N : ℕ} (hk : k ≤ N) {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    #{h : AffineHash N n | truncHom hk (h.1 *ᵥ x + h.2) = 0 ∧
        truncHom hk (h.1 *ᵥ y + h.2) = 0} *
      Fintype.card (Fin k → ZMod 2) ^ 2 = Fintype.card (AffineHash N n) := by
  have hsurj : Function.Surjective
      (((truncHom hk).comp (Isolation.evalHom (k := N) x)).prod
        ((truncHom hk).comp (Isolation.evalHom (k := N) y))) := by
    rintro ⟨w₁, w₂⟩
    obtain ⟨v₁, rfl⟩ := truncHom_surjective hk w₁
    obtain ⟨v₂, rfl⟩ := truncHom_surjective hk w₂
    obtain ⟨h, hh⟩ := Isolation.evalHom_prod_surjective (k := N) hxy (v₁, v₂)
    rw [AddMonoidHom.prod_apply, Prod.mk.injEq] at hh
    exact ⟨h, by rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      hh.1, hh.2]⟩
  have h := Isolation.card_fiber_mul_card _ hsurj 0
  simpa only [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, Prod.mk_eq_zero,
    Isolation.evalHom_apply, Fintype.card_prod, ← sq] using h

/-- Isolation for the truncated affine family: in the window `2 ^ k / 4 ≤ |S| ≤ 2 ^ k / 2`,
at least `3 / 16` of the affine maps into `N ≥ k` bits have exactly one `x ∈ S` whose image
vanishes on the first `k` coordinates. -/
theorem trunc_isolation {k N : ℕ} (hk : k ≤ N) (S : Finset (Fin n → ZMod 2))
    (h1 : 2 ^ k ≤ 4 * #S) (h2 : 2 * #S ≤ 2 ^ k) :
    3 * Fintype.card (AffineHash N n) ≤
      16 * #{h : AffineHash N n | #{x ∈ S | truncHom hk (h.1 *ᵥ x + h.2) = 0} = 1} :=
  Isolation.isolation_card (fun (h : AffineHash N n) x => truncHom hk (h.1 *ᵥ x + h.2)) 0
    (trunc_uniform hk) (fun _ _ hxy => (trunc_pairwise hk hxy).le) S
    (by rwa [Isolation.card_bits]) (by rwa [Isolation.card_bits])

/-- The random choices of the Valiant–Vazirani reduction for `n`-bit witnesses: a number
`k ∈ {1, …, n + 1}` of constraints, stored as `k - 1 : Fin (n + 1)`, and an affine map
`(A, b)` into `n + 1` bits of which the first `k` output bits are used. -/
abbrev Choice (n : ℕ) : Type := Fin (n + 1) × AffineHash (n + 1) n

/-- The witness `w` survives the choice `r = (k - 1, (A, b))`: the first `k` coordinates of
`A w + b` vanish. -/
def Survives (r : Choice n) (w : Fin n → ZMod 2) : Prop :=
  ∀ j : Fin (n + 1), (j : ℕ) ≤ (r.1 : ℕ) → (r.2.1 *ᵥ w + r.2.2) j = 0

instance (r : Choice n) : DecidablePred (Survives r) := fun w => by
  unfold Survives
  infer_instance

/-- There are `(n + 1) * 2 ^ ((n + 1) * n + (n + 1))` random choices. -/
theorem card_choice (n : ℕ) :
    Fintype.card (Choice n) = (n + 1) * Fintype.card (AffineHash (n + 1) n) := by
  rw [Fintype.card_prod, Fintype.card_fin]

/-- **Valiant–Vazirani over the random choices.** If `S` is a nonempty set of `n`-bit
vectors, at least a `3 / (16 * (n + 1))` fraction of the random choices leave exactly one
surviving element of `S`. -/
theorem card_choice_le (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    3 * Fintype.card (Choice n) ≤
      16 * (n + 1) * #{r : Choice n | #{x ∈ S | Survives r x} = 1} := by
  obtain ⟨hpos, hle⟩ := Isolation.card_pos_and_le S hS
  obtain ⟨k, hk1, hk2, h1, h2⟩ := Isolation.exists_window hpos hle
  have hiso := trunc_isolation (N := n + 1) hk2 S h1 h2
  have hk' : k - 1 < n + 1 := by omega
  have hsurv : ∀ (h : AffineHash (n + 1) n) (x : Fin n → ZMod 2),
      Survives ((⟨k - 1, hk'⟩ : Fin (n + 1)), h) x ↔
        truncHom hk2 (h.1 *ᵥ x + h.2) = 0 := by
    intro h x
    rw [truncHom_eq_zero_iff]
    constructor
    · intro hs j hj
      exact hs j (show (j : ℕ) ≤ k - 1 by omega)
    · intro hs j hj
      have hj' : (j : ℕ) ≤ k - 1 := hj
      exact hs j (by omega)
  have hinj : #{h : AffineHash (n + 1) n |
      #{x ∈ S | truncHom hk2 (h.1 *ᵥ x + h.2) = 0} = 1} ≤
      #{r : Choice n | #{x ∈ S | Survives r x} = 1} := by
    refine Finset.card_le_card_of_injOn
      (fun h => ((⟨k - 1, hk'⟩ : Fin (n + 1)), h)) ?_ ?_
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
      refine ⟨mem_univ _, Eq.trans ?_ hh.2⟩
      exact congrArg Finset.card (Finset.filter_congr fun x _ => hsurv h x)
    · intro a _ b _ hab
      exact (Prod.mk.injEq _ _ _ _ ▸ hab).2
  rw [card_choice]
  calc 3 * ((n + 1) * Fintype.card (AffineHash (n + 1) n))
      = (n + 1) * (3 * Fintype.card (AffineHash (n + 1) n)) := by ring
    _ ≤ (n + 1) * (16 * #{h : AffineHash (n + 1) n |
          #{x ∈ S | truncHom hk2 (h.1 *ᵥ x + h.2) = 0} = 1}) := Nat.mul_le_mul_left _ hiso
    _ ≤ (n + 1) * (16 * #{r : Choice n | #{x ∈ S | Survives r x} = 1}) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
    _ = 16 * (n + 1) * #{r : Choice n | #{x ∈ S | Survives r x} = 1} := by ring

/-- If `S` is empty, no random choice leaves a surviving element. -/
theorem card_survives_empty (r : Choice n) :
    #{x ∈ (∅ : Finset (Fin n → ZMod 2)) | Survives r x} = 0 := by
  rw [Finset.filter_empty, Finset.card_empty]

variable (P : (Fin n → ZMod 2) → Prop) [DecidablePred P]

/-- **`∃` implies a randomized parity.** If `P` has a witness, then for at least a
`3 / (16 * (n + 1))` fraction of the random choices `r`, the predicate
`P w ∧ Survives r w` has an odd number of witnesses (in fact exactly one). -/
theorem card_par_survives_of_exists (hP : ∃ w, P w) :
    3 * Fintype.card (Choice n) ≤
      16 * (n + 1) * #{r : Choice n | par fun w => P w ∧ Survives r w} := by
  have hS : (univ.filter P).Nonempty := by
    obtain ⟨w, hw⟩ := hP
    exact ⟨w, Finset.mem_filter.2 ⟨mem_univ _, hw⟩⟩
  refine (card_choice_le (univ.filter P) hS).trans (Nat.mul_le_mul_left _ ?_)
  refine Finset.card_le_card (Finset.monotone_filter_right _ fun r _ hr => ?_)
  have hr' : #{x ∈ univ.filter P | Survives r x} = 1 := hr
  rw [Finset.filter_filter] at hr'
  show Odd #{w | P w ∧ Survives r w}
  rw [hr']
  exact odd_one

/-- If `P` has no witness then for every random choice `r` the predicate
`P w ∧ Survives r w` has no witness. -/
theorem card_survives_of_not_exists (hP : ¬ ∃ w, P w) (r : Choice n) :
    #{w | P w ∧ Survives r w} = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ hw => hP ⟨w, hw.1⟩)

/-- **No witness, no parity.** If `P` has no witness then for every random choice `r` the
predicate `P w ∧ Survives r w` has an even number of witnesses (none). -/
theorem not_par_survives_of_not_exists (hP : ¬ ∃ w, P w) (r : Choice n) :
    ¬ par fun w => P w ∧ Survives r w := by
  unfold par
  rw [card_survives_of_not_exists P hP r]
  exact Nat.not_odd_zero

/-- The bad random choices are at most a `1 - 3 / (16 * (n + 1))` fraction. -/
theorem card_not_par_survives_le (hP : ∃ w, P w) :
    16 * (n + 1) * #{r : Choice n | ¬ par fun w => P w ∧ Survives r w} ≤
      (16 * (n + 1) - 3) * Fintype.card (Choice n) := by
  have h := card_par_survives_of_exists P hP
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Choice n)))
    (fun r => par fun w => P w ∧ Survives r w)
  rw [Finset.card_univ] at h2
  have h3 : 16 * (n + 1) * #{r : Choice n | ¬ par fun w => P w ∧ Survives r w} +
      3 * Fintype.card (Choice n) ≤ 16 * (n + 1) * Fintype.card (Choice n) := by
    calc 16 * (n + 1) * #{r : Choice n | ¬ par fun w => P w ∧ Survives r w} +
          3 * Fintype.card (Choice n)
        ≤ 16 * (n + 1) * #{r : Choice n | ¬ par fun w => P w ∧ Survives r w} +
          16 * (n + 1) * #{r : Choice n | par fun w => P w ∧ Survives r w} :=
          Nat.add_le_add_left h _
      _ = 16 * (n + 1) * (#{r : Choice n | par fun w => P w ∧ Survives r w} +
          #{r : Choice n | ¬ par fun w => P w ∧ Survives r w}) := by ring
      _ = 16 * (n + 1) * Fintype.card (Choice n) := by rw [h2]
  rw [Nat.sub_mul]
  exact Nat.le_sub_of_add_le h3

/-- **Amplified completeness, counting form.** If `P` has a witness, then among the
`t`-tuples `rs` of random choices at most a `(1 - 3 / (16 * (n + 1))) ^ t` fraction fail to
make the single predicate `orP fun i w => P w ∧ Survives (rs i) w` (which has
`1 + ∏ i, (1 + #{w | P w ∧ Survives (rs i) w})` witnesses) have an odd number of witnesses. -/
theorem card_not_par_amplified_le (hP : ∃ w, P w) (t : ℕ) :
    (16 * (n + 1)) ^ t *
        #{rs : Fin t → Choice n | ¬ par (orP fun i w => P w ∧ Survives (rs i) w)} ≤
      (16 * (n + 1) - 3) ^ t * Fintype.card (Fin t → Choice n) := by
  have hset : (univ.filter fun rs : Fin t → Choice n =>
      ¬ par (orP fun i w => P w ∧ Survives (rs i) w)) =
      Fintype.piFinset fun _ : Fin t =>
        (univ.filter fun r : Choice n => ¬ par fun w => P w ∧ Survives r w) := by
    ext rs
    rw [Finset.mem_filter, Fintype.mem_piFinset, par_orP]
    simp only [mem_univ, true_and, not_exists, Finset.mem_filter]
  rw [hset, Fintype.card_piFinset_const, Fintype.card_pi_const, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (card_not_par_survives_le P hP) t

/-- **Amplified soundness.** If `P` has no witness, the amplified predicate never has an odd
number of witnesses. -/
theorem not_par_amplified (hP : ¬ ∃ w, P w) {t : ℕ} (rs : Fin t → Choice n) :
    ¬ par (orP fun i w => P w ∧ Survives (rs i) w) := by
  rw [par_orP]
  rintro ⟨i, hi⟩
  exact not_par_survives_of_not_exists P hP (rs i) hi

end Randomized

/-! ## One existential quantifier decided by a single count -/

section Assembly

variable {n : ℕ}

/-- `P` has a witness exactly when some random choice leaves an odd number of surviving
witnesses (the error of the randomized parity is one-sided). -/
theorem exists_iff_card_odd_pos (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] :
    (∃ w, P w) ↔ 0 < #{r : Choice n | Odd #{w | P w ∧ Survives r w}} := by
  constructor
  · intro hP
    have h : 3 * Fintype.card (Choice n) ≤
        16 * (n + 1) * #{r : Choice n | Odd #{w | P w ∧ Survives r w}} :=
      card_par_survives_of_exists P hP
    have hpos : 0 < Fintype.card (Choice n) := Fintype.card_pos
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h
    omega
  · intro h
    by_contra hP
    have h0 : #{r : Choice n | Odd #{w | P w ∧ Survives r w}} = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun r _ hr =>
        not_par_survives_of_not_exists P hP r hr)
    omega

/-- **`∃` decided by one count (one-sided form).** Let `c r` be the number of witnesses of
`P` surviving the random choice `r`, and `2 ^ (2 ^ j)` exceed the number of random choices.
Then `P` has a witness exactly when `2 ^ (2 ^ j)` does not divide `∑ r, τ^[j] (c r)`. -/
theorem exists_iff_not_dvd (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] (j : ℕ)
    (hj : Fintype.card (Choice n) < 2 ^ 2 ^ j) :
    (∃ w, P w) ↔
      ¬ 2 ^ 2 ^ j ∣ ∑ r : Choice n, tauNat^[j] #{w | P w ∧ Survives r w} := by
  rw [exists_iff_card_odd_pos, Nat.pos_iff_ne_zero, Ne,
    card_odd_eq_zero_iff (fun r : Choice n => #{w | P w ∧ Survives r w}) j hj]

/-- The number of random choices is less than `2 ^ ((n + 1) * (n + 2))`. -/
theorem card_choice_lt (n : ℕ) : Fintype.card (Choice n) < 2 ^ ((n + 1) * (n + 2)) := by
  rw [card_choice, Isolation.card_affineHash]
  have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h2 : 0 < 2 ^ ((n + 1) * n + (n + 1)) := by positivity
  calc (n + 1) * 2 ^ ((n + 1) * n + (n + 1))
      < 2 ^ (n + 1) * 2 ^ ((n + 1) * n + (n + 1)) := Nat.mul_lt_mul_of_pos_right h1 h2
    _ = 2 ^ ((n + 1) * (n + 2)) := by rw [← pow_add]; congr 1; ring

/-- **One existential quantifier, decided by a single count.** For every `n` there is a
number `j` of iterations with `2 ^ j ≤ 4 * ((n + 1) * (n + 2) + 1)` (so the degree `4 ^ j` of
`τ^[j]` is polynomial in `n`) such that for every predicate `P` on `n`-bit vectors: `P` has a
witness exactly when `2 ^ (2 ^ j)` does not divide the number of elements of one explicit
finite type, built from the witnesses of `P` that survive each random choice. -/
theorem exists_iff_one_count (n : ℕ) :
    ∃ j, 2 ^ j ≤ 4 * ((n + 1) * (n + 2) + 1) ∧
      ∀ (P : (Fin n → ZMod 2) → Prop) [DecidablePred P],
        ((∃ w, P w) ↔ ¬ 2 ^ 2 ^ j ∣
          Fintype.card (Σ r : Choice n, TauIter {w // P w ∧ Survives r w} j)) := by
  obtain ⟨j, h1, h2⟩ := exists_iterations ((n + 1) * (n + 2))
  refine ⟨j, h1, fun P _ => ?_⟩
  rw [card_sigma_tauIter_subtype]
  exact exists_iff_not_dvd P j ((card_choice_lt n).trans h2)

/-- **`∃` decided by one count (majority form).** With `t` repetitions such that the failure
fraction `(1 - 3 / (16 * (n + 1))) ^ t` is below `1 / 2`, and `c rs` the number of witnesses
of the amplified predicate, `decision_rule` applies: `P` has a witness exactly
when the number decoded from `∑ rs, τ^[j] (c rs)` exceeds half the number of `t`-tuples. -/
theorem exists_iff_majority (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] (t j : ℕ)
    (ht : 2 * (16 * (n + 1) - 3) ^ t < (16 * (n + 1)) ^ t)
    (hj : Fintype.card (Fin t → Choice n) < 2 ^ 2 ^ j) :
    (∃ w, P w) ↔ Fintype.card (Fin t → Choice n) <
      2 * ((2 ^ 2 ^ j - (∑ rs : Fin t → Choice n,
        tauNat^[j] #{o | orP (fun i w => P w ∧ Survives (rs i) w) o}) % 2 ^ 2 ^ j) %
          2 ^ 2 ^ j) := by
  classical
  refine decision_rule (fun rs : Fin t → Choice n =>
    #{o | orP (fun i w => P w ∧ Survives (rs i) w) o}) j hj (∃ w, P w) ?_
  have hT : 0 < Fintype.card (Fin t → Choice n) := Fintype.card_pos
  by_cases hP : ∃ w, P w
  · have h1 : (univ.filter fun rs : Fin t → Choice n =>
        (Odd #{o | orP (fun i w => P w ∧ Survives (rs i) w) o} ↔ ∃ w, P w)) =
        univ.filter fun rs : Fin t → Choice n =>
          par (orP fun i w => P w ∧ Survives (rs i) w) :=
      Finset.filter_congr fun rs _ => by simp [hP, par]
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t → Choice n)))
      (fun rs => par (orP fun i w => P w ∧ Survives (rs i) w))
    rw [Finset.card_univ] at h2
    have h3 := card_not_par_amplified_le P hP t
    rw [h1]
    by_contra hcon
    have h4 : Fintype.card (Fin t → Choice n) ≤
        2 * #{rs : Fin t → Choice n | ¬ par (orP fun i w => P w ∧ Survives (rs i) w)} := by
      omega
    have h5 : (16 * (n + 1)) ^ t * Fintype.card (Fin t → Choice n) ≤
        2 * (16 * (n + 1) - 3) ^ t * Fintype.card (Fin t → Choice n) :=
      calc (16 * (n + 1)) ^ t * Fintype.card (Fin t → Choice n)
          ≤ (16 * (n + 1)) ^ t * (2 * #{rs : Fin t → Choice n |
              ¬ par (orP fun i w => P w ∧ Survives (rs i) w)}) := Nat.mul_le_mul_left _ h4
        _ = 2 * ((16 * (n + 1)) ^ t * #{rs : Fin t → Choice n |
              ¬ par (orP fun i w => P w ∧ Survives (rs i) w)}) := by ring
        _ ≤ 2 * ((16 * (n + 1) - 3) ^ t * Fintype.card (Fin t → Choice n)) :=
            Nat.mul_le_mul_left _ h3
        _ = 2 * (16 * (n + 1) - 3) ^ t * Fintype.card (Fin t → Choice n) := by ring
    have h6 := Nat.le_of_mul_le_mul_right h5 hT
    omega
  · have h1 : (univ.filter fun rs : Fin t → Choice n =>
        (Odd #{o | orP (fun i w => P w ∧ Survives (rs i) w) o} ↔ ∃ w, P w)) = univ :=
      Finset.filter_true_of_mem fun rs _ => by
        have h := not_par_amplified P hP rs
        simp only [hP, iff_false]
        exact h
    rw [h1, Finset.card_univ]
    omega

/-- A suitable number of repetitions exists. -/
theorem exists_repetitions (n : ℕ) :
    ∃ t, 2 * (16 * (n + 1) - 3) ^ t < (16 * (n + 1)) ^ t := by
  have hc : (0 : ℝ) < 16 * (n + 1) := by positivity
  have hx : ((16 * (n + 1) - 3 : ℝ) / (16 * (n + 1))) < 1 := by
    rw [div_lt_one hc]
    linarith
  have hx0 : (0 : ℝ) ≤ (16 * (n + 1) - 3 : ℝ) / (16 * (n + 1)) := by
    apply div_nonneg _ hc.le
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  refine ⟨t, ?_⟩
  rw [div_pow, div_lt_iff₀ (by positivity)] at ht
  have h3 : ((16 * (n + 1) - 3 : ℕ) : ℝ) = 16 * (n + 1) - 3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h4 : (2 : ℝ) * ((16 * (n + 1) - 3 : ℕ) : ℝ) ^ t < ((16 * (n + 1) : ℕ) : ℝ) ^ t := by
    rw [h3]
    push_cast
    linarith
  exact_mod_cast h4

/-- **The majority form with explicit existence of the parameters.** For every `n` there are
a number `t` of repetitions and a number `j` of iterations such that, for every predicate `P`
on `n`-bit vectors, `P` has a witness exactly when the number decoded from the single count
`∑ rs, τ^[j] (c rs)` exceeds half the number of `t`-tuples of random choices. -/
theorem exists_majority_rule (n : ℕ) :
    ∃ t j, ∀ (P : (Fin n → ZMod 2) → Prop) [DecidablePred P],
      ((∃ w, P w) ↔ Fintype.card (Fin t → Choice n) <
        2 * ((2 ^ 2 ^ j - (∑ rs : Fin t → Choice n,
          tauNat^[j] #{o | orP (fun i w => P w ∧ Survives (rs i) w) o}) % 2 ^ 2 ^ j) %
            2 ^ 2 ^ j)) := by
  obtain ⟨t, ht⟩ := exists_repetitions n
  obtain ⟨j, -, hj⟩ := exists_iterations (Fintype.card (Fin t → Choice n))
  exact ⟨t, j, fun P _ => exists_iff_majority P t j ht (Nat.lt_two_pow_self.trans hj)⟩

end Assembly

end PvsNP.Toda
