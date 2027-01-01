import Mathlib

/-!
# Randomized perfect matching: the isolation lemma and the Edmonds-matrix identity test

This file proves the counting and algebraic facts behind two classical randomized algorithms
for perfect matching in bipartite graphs: Lovász's determinant test (an instance of polynomial
identity testing) and the algorithm of Mulmuley, Vazirani and Vazirani (MVV). Every probability
is stated as a counting inequality over a finite type, with the division multiplied out; no
measure theory is used.

A bipartite graph on `Fin n ⊕ Fin n` is a relation `E : Fin n → Fin n → Prop`. A perfect
matching is a permutation `σ` with `∀ i, E i (σ i)` (`IsPerfectMatching`, `HasPerfectMatching`).

## What is proved

* **Part 1, the isolation lemma.** `U` is a finite type with `m` elements, `𝓕` any nonempty
  family of subsets of `U`, and a weight function is `w : U → Fin N`, the element `e` having
  weight `w e + 1 ∈ {1, …, N}`; the weight of a set is the sum of the weights of its elements.
  * `isolation_lemma`: the number of `w` for which the minimum-weight member of `𝓕` is not
    unique, times `N`, is at most `m * N ^ m`. `isolation_lemma_card_le` is the same bound
    divided by `N`: at most `m * N ^ (m - 1)` bad weight functions (for nonempty `U`).
  * `isolation_half`: if `N ≥ 2 m` then at least half of all weight functions have a unique
    minimum-weight member.
  * `isolation_lemma_general`, `isolation_half_general`, `card_not_unique_mul_le`: the same for
    labels in any finite type `ι` with an injective value map `v : ι → ℕ` (any `|ι|` distinct
    natural weights, for instance `{0, …, N - 1}`), and with `m` replaced by `|D|` for any
    finite set `D ⊆ U` that contains every member of `𝓕`.
* **Part 2, the Edmonds matrix.** `edmonds K E` has the variable `X (i, j)` at position `(i, j)`
  if `E i j` and `0` otherwise; `edmondsEval E r` is the same matrix with values `r (i, j)`.
  * `det_edmonds`, `coeff_det_edmonds`: the determinant is the sum of one monomial per perfect
    matching, with coefficient the sign of the matching; distinct matchings give distinct
    monomials, so nothing cancels.
  * `det_edmonds_eq_zero_iff`: over a nontrivial commutative ring, the determinant is the zero
    polynomial if and only if the graph has no perfect matching.
  * `hasPerfectMatching_of_det_ne_zero`: over any commutative ring, a nonzero determinant of
    the substituted matrix certifies a perfect matching (the test has no false positives).
* **Part 3, the randomized test.**
  * `schwartz_zippel_fintype`: the Schwartz–Zippel lemma for an arbitrary finite type of
    variables in counting form, derived from Mathlib's `schwartz_zippel_totalDegree`.
  * `card_det_edmondsEval_eq_zero_le` (and the divided form `card_det_edmondsEval_eq_zero_le'`):
    if the graph has a perfect matching, then among the substitutions with values in a finite
    subset `S` of an integral domain at most `n * |S| ^ (n * n - 1)` give determinant `0`.
  * `edmonds_test`: completeness and soundness together. `edmonds_test_half`: for `|S| ≥ 2 n`
    at least half of the substitutions give a nonzero determinant.
* **Part 4, MVV.** `weightMatrix E w` is the integer matrix with `2 ^ w (i, j)` on the edges.
  `IsIsolatedMatching E w σ₀` says that `σ₀` is the unique minimum-weight perfect matching.
  * `det_weightMatrix_eq`: then `det = ± 2 ^ W + 2 ^ (W + 1) * k` with `W` the weight of `σ₀`.
  * `det_weightMatrix_ne_zero`, `padicValInt_det_weightMatrix`, `pow_dvd_det_weightMatrix`,
    `not_pow_succ_dvd_det_weightMatrix`: the determinant is nonzero and the exact power of `2`
    dividing it is `2 ^ W`.
  * `isolated_edge_iff` (cofactor form), `isolated_edge_iff_minor` (minor form): an edge
    `(i, j)` lies in `σ₀` if and only if `2 ^ w (i, j) * cofactor (i, j) / 2 ^ W` is odd.
  * `existsUnique_isMinWeight_matchingFamily_iff`, `card_not_isolated_mul_le`,
    `card_isolated_ge_half`: Part 1 applied to the family of perfect matchings (as edge sets):
    if the graph has a perfect matching, at most a `(number of edges) / N` fraction of the
    weight assignments in `{1, …, N}` fail to isolate a perfect matching.
  * `mvv`: the combined statement. If the graph has a perfect matching and `N` is at least
    twice the number of edges (`mvv_of_two_mul_sq_le`: `N ≥ 2 n²` is enough), at least half of
    the weight assignments `w` have the property that the determinant and the cofactors of
    `weightMatrix E w` determine a perfect matching as described above.

## Idea of the proofs

Isolation lemma: call `e` *ambiguous* for `w` if some minimum-weight member contains `e` and
some does not (`Ambiguous`; this is the same as saying that the minimum over the members
containing `e` equals the minimum over the others). If the minimum is not unique, two different
minimum members differ in some element, which is then ambiguous (`exists_ambiguous`). With the
weights of all other elements fixed, at most one weight of `e` makes `e` ambiguous
(`ambiguous_value_unique`), so `(w, c) ↦ w[e := c]` is injective on (ambiguous `w`) × (labels),
which gives `#{w | e ambiguous} * N ≤ N ^ m` (`card_ambiguous_mul_le`); sum over `e`. Only
elements of some member of `𝓕` can be ambiguous, which gives the refinement with `|D|`.

Edmonds: expand the determinant by the Leibniz formula. The term of `σ` is `± ∏ i, X (i, σ i)`
if `σ` is a perfect matching and `0` otherwise, and the monomial determines `σ`.

Test: the determinant has total degree at most `n`, so Schwartz–Zippel applies.

MVV: in `det = ∑ σ, ± 2 ^ (weight σ)` over perfect matchings, the unique lightest term is
`± 2 ^ W` and all others are divisible by `2 ^ (W + 1)`. For an edge `(i, j)`, `2 ^ w (i, j)`
times the cofactor is the same sum restricted to the matchings through `(i, j)` (`pinEdge`).

## What is not proved

* These are only the algebraic and counting cores of the randomized (RNC) matching algorithms.
  Parallel complexity classes (NC, RNC), circuits, machine models and running times are not
  formalized: nothing here says that determinants or cofactors can be computed by shallow
  circuits, and the bit length of the entries `2 ^ w (i, j)` is not analysed.
* Only bipartite graphs with two sides of equal size are treated; the Tutte matrix for general
  graphs is not.
* Derandomizing polynomial identity testing is an open problem, and by Kabanets–Impagliazzo it
  is connected to circuit lower bounds. None of that is formalized here.
* Nothing in this file says anything about P versus NP.
-/

namespace PvsNP.MVV

open Finset

/-! ## Part 1: the isolation lemma -/

section Isolation

/-- The map `c ↦ c + 1` from `Fin N` onto `{1, …, N}` is injective. -/
theorem succ_val_injective (N : ℕ) : Function.Injective fun c : Fin N => (c : ℕ) + 1 :=
  fun _ _ h => Fin.ext (Nat.succ_injective h)

/-- Arithmetic: divide a multiplied-out bound `a * N ≤ m * N ^ k` by `N`. -/
theorem le_mul_pow_pred_of_mul_le {a m N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (h : a * N ≤ m * N ^ k) : a ≤ m * N ^ (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, ← mul_assoc] at h
  simpa using Nat.le_of_mul_le_mul_right h hN

variable {U : Type*} {ι : Type*}

/-- The weight of a set `S` when the element `e` carries the label `w e`, worth `v (w e)`. -/
def weight (v : ι → ℕ) (w : U → ι) (S : Finset U) : ℕ := ∑ e ∈ S, v (w e)

/-- `S` is a member of the family `𝓕` of minimum weight. -/
def IsMinWeight (𝓕 : Set (Finset U)) (v : ι → ℕ) (w : U → ι) (S : Finset U) : Prop :=
  S ∈ 𝓕 ∧ ∀ T ∈ 𝓕, weight v w S ≤ weight v w T

/-- The element `e` is ambiguous for `w`: some minimum-weight member of `𝓕` contains `e` and
some minimum-weight member does not. -/
def Ambiguous (𝓕 : Set (Finset U)) (v : ι → ℕ) (w : U → ι) (e : U) : Prop :=
  ∃ S T, IsMinWeight 𝓕 v w S ∧ IsMinWeight 𝓕 v w T ∧ e ∈ S ∧ e ∉ T

/-- A nonempty family has a member of minimum weight. -/
theorem exists_isMinWeight {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty) (v : ι → ℕ) (w : U → ι) :
    ∃ S, IsMinWeight 𝓕 v w S := by
  have hne : (weight v w '' 𝓕).Nonempty := h𝓕.image _
  obtain ⟨S, hS, hSw⟩ := Nat.sInf_mem hne
  refine ⟨S, hS, fun T hT => ?_⟩
  rw [hSw]
  exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- Changing the label of `e` does not change the weight of a set that misses `e`. -/
theorem weight_eq_of_notMem {v : ι → ℕ} {w w' : U → ι} {e : U} {T : Finset U}
    (hag : ∀ x, x ≠ e → w x = w' x) (he : e ∉ T) : weight v w T = weight v w' T := by
  unfold weight
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hag x (fun h => he (h ▸ hx))]

/-- Changing the label of `e` shifts the weight of a set containing `e` by the change of the
value at `e` (written without subtraction). -/
theorem weight_add_of_mem {v : ι → ℕ} {w w' : U → ι} {e : U} {S : Finset U}
    (hag : ∀ x, x ≠ e → w x = w' x) (he : e ∈ S) :
    weight v w S + v (w' e) = weight v w' S + v (w e) := by
  classical
  unfold weight
  rw [← Finset.add_sum_erase S _ he, ← Finset.add_sum_erase S (fun x => v (w' x)) he]
  have : ∑ x ∈ S.erase e, v (w x) = ∑ x ∈ S.erase e, v (w' x) :=
    Finset.sum_congr rfl fun x hx => by rw [hag x (Finset.ne_of_mem_erase hx)]
  rw [this]
  ring

/-- Two labellings that agree off `e` and both make `e` ambiguous cannot have
`v (w e) < v (w' e)`. -/
theorem ambiguous_not_lt {𝓕 : Set (Finset U)} {v : ι → ℕ} {w w' : U → ι} {e : U}
    (hag : ∀ x, x ≠ e → w x = w' x) (h : Ambiguous 𝓕 v w e) (h' : Ambiguous 𝓕 v w' e) :
    ¬ v (w e) < v (w' e) := by
  obtain ⟨-, T, -, hT, -, heT⟩ := h
  obtain ⟨S', -, hS', -, heS', -⟩ := h'
  intro hlt
  have h1 := hS'.2 T hT.1
  have h2 := weight_eq_of_notMem (v := v) hag heT
  have h3 := hT.2 S' hS'.1
  have h4 := weight_add_of_mem (v := v) hag heS'
  omega

/-- **Key step of the isolation lemma.** With the labels of all other elements fixed, at most
one value of the weight of `e` makes `e` ambiguous. -/
theorem ambiguous_value_unique {𝓕 : Set (Finset U)} {v : ι → ℕ} {w w' : U → ι} {e : U}
    (hag : ∀ x, x ≠ e → w x = w' x) (h : Ambiguous 𝓕 v w e) (h' : Ambiguous 𝓕 v w' e) :
    v (w e) = v (w' e) :=
  le_antisymm (not_lt.mp (ambiguous_not_lt (fun x hx => (hag x hx).symm) h' h))
    (not_lt.mp (ambiguous_not_lt hag h h'))

/-- If the minimum-weight member is not unique, some element is ambiguous. -/
theorem exists_ambiguous {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty) (v : ι → ℕ) (w : U → ι)
    (h : ¬ ∃! S, IsMinWeight 𝓕 v w S) : ∃ e, Ambiguous 𝓕 v w e := by
  obtain ⟨S, hS⟩ := exists_isMinWeight h𝓕 v w
  have : ∃ T, IsMinWeight 𝓕 v w T ∧ T ≠ S := by
    by_contra hno
    exact h ⟨S, hS, fun T hT => by_contra fun hne => hno ⟨T, hT, hne⟩⟩
  obtain ⟨T, hT, hne⟩ := this
  have : ∃ e, ¬ (e ∈ T ↔ e ∈ S) := by
    by_contra hno
    exact hne (Finset.ext fun e => by_contra fun he => hno ⟨e, he⟩)
  obtain ⟨e, he⟩ := this
  by_cases heT : e ∈ T
  · exact ⟨e, T, S, hT, hS, heT, fun heS => he ⟨fun _ => heS, fun _ => heT⟩⟩
  · have heS : e ∈ S := by
      by_contra heS
      exact he ⟨fun h => absurd h heT, fun h => absurd h heS⟩
    exact ⟨e, S, T, hS, hT, heS, heT⟩

/-- When `U` is empty every labelling has a unique minimum-weight member. -/
theorem existsUnique_isMinWeight_of_isEmpty [IsEmpty U] {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty)
    (v : ι → ℕ) (w : U → ι) : ∃! S, IsMinWeight 𝓕 v w S := by
  obtain ⟨S, hS⟩ := exists_isMinWeight h𝓕 v w
  exact ⟨S, hS, fun T _ => Subsingleton.elim _ _⟩

variable [Fintype U] [Fintype ι]

/-- For a fixed element `e`, at most a `1 / |ι|` fraction of all labellings make `e`
ambiguous. -/
theorem card_ambiguous_mul_le (𝓕 : Set (Finset U)) {v : ι → ℕ} (hv : Function.Injective v)
    (e : U) (A : Finset (U → ι)) (hA : ∀ w ∈ A, Ambiguous 𝓕 v w e) :
    #A * Fintype.card ι ≤ Fintype.card ι ^ Fintype.card U := by
  classical
  have hinj : Set.InjOn (fun p : (U → ι) × ι => Function.update p.1 e p.2)
      (A ×ˢ (Finset.univ : Finset ι) : Finset ((U → ι) × ι)) := by
    rintro ⟨w, a⟩ hw ⟨w', a'⟩ hw' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hw hw'
    simp only at heq
    have ha : a = a' := by
      have := congrFun heq e
      simpa using this
    have hag : ∀ x, x ≠ e → w x = w' x := by
      intro x hx
      have := congrFun heq x
      simpa [Function.update_of_ne hx] using this
    have hve := ambiguous_value_unique hag (hA w hw.1) (hA w' hw'.1)
    have hwe : w = w' := by
      funext x
      by_cases hx : x = e
      · rw [hx]; exact hv hve
      · exact hag x hx
    rw [hwe, ha]
  have := Finset.card_le_card_of_injOn _ (fun p _ => Finset.mem_univ _) hinj
  rwa [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun] at this

/-- **Isolation lemma, set form.** Let `D` be a finite set containing every member of `𝓕`
(for instance all of `U`). Any set `B` of labellings none of which has a unique minimum-weight
member of `𝓕` satisfies `|B| * |ι| ≤ |D| * |ι| ^ |U|`. -/
theorem card_not_unique_mul_le {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty) {v : ι → ℕ}
    (hv : Function.Injective v) (D : Finset U) (hD : ∀ S ∈ 𝓕, S ⊆ D) (B : Finset (U → ι))
    (hB : ∀ w ∈ B, ¬ ∃! S, IsMinWeight 𝓕 v w S) :
    #B * Fintype.card ι ≤ #D * Fintype.card ι ^ Fintype.card U := by
  classical
  have hsub : B ⊆ D.biUnion fun e => B.filter fun w => Ambiguous 𝓕 v w e := by
    intro w hw
    obtain ⟨e, he⟩ := exists_ambiguous h𝓕 v w (hB w hw)
    have heD : e ∈ D := by
      obtain ⟨S, -, hS, -, heS, -⟩ := he
      exact hD S hS.1 heS
    exact Finset.mem_biUnion.mpr ⟨e, heD, Finset.mem_filter.mpr ⟨hw, he⟩⟩
  calc #B * Fintype.card ι
      ≤ (∑ e ∈ D, #(B.filter fun w => Ambiguous 𝓕 v w e)) * Fintype.card ι :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ e ∈ D, #(B.filter fun w => Ambiguous 𝓕 v w e) * Fintype.card ι := Finset.sum_mul ..
    _ ≤ ∑ _e ∈ D, Fintype.card ι ^ Fintype.card U :=
        Finset.sum_le_sum fun e _ =>
          card_ambiguous_mul_le 𝓕 hv e _ fun w hw => (Finset.mem_filter.mp hw).2
    _ = #D * Fintype.card ι ^ Fintype.card U := by rw [Finset.sum_const, smul_eq_mul]

/-- **Isolation lemma** (Mulmuley–Vazirani–Vazirani), general form. Labels are drawn from a
finite type `ι` and the label `c` is worth `v c`, with `v` injective (so there are `|ι|`
different possible weights); `D` is any finite set containing every member of the nonempty
family `𝓕`. The number of labellings without a unique minimum-weight member of `𝓕` is at most
`|D| * |ι| ^ (|U| - 1)`, in the multiplied-out form. -/
theorem isolation_lemma_general [DecidableEq U] {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty)
    {v : ι → ℕ} (hv : Function.Injective v) (D : Finset U) (hD : ∀ S ∈ 𝓕, S ⊆ D)
    [DecidablePred fun w : U → ι => ∃! S, IsMinWeight 𝓕 v w S] :
    #{w : U → ι | ¬ ∃! S, IsMinWeight 𝓕 v w S} * Fintype.card ι ≤
      #D * Fintype.card ι ^ Fintype.card U :=
  card_not_unique_mul_le h𝓕 hv D hD _ fun _ hw => (Finset.mem_filter.mp hw).2

/-- **Isolation lemma** (Mulmuley–Vazirani–Vazirani), with weights in `{1, …, N}`: the element
`e` has weight `w e + 1` for `w e : Fin N`. Among the `N ^ |U|` weight functions, at most
`|U| * N ^ (|U| - 1)` fail to have a unique minimum-weight member of the nonempty family `𝓕`;
stated without division as `#{bad w} * N ≤ |U| * N ^ |U|`. -/
theorem isolation_lemma [DecidableEq U] {N : ℕ} {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty)
    [DecidablePred fun w : U → Fin N => ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)] :
    #{w : U → Fin N | ¬ ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)} * N ≤
      Fintype.card U * N ^ Fintype.card U := by
  have := card_not_unique_mul_le h𝓕 (succ_val_injective N) Finset.univ
    (fun S _ => Finset.subset_univ S)
    {w : U → Fin N | ¬ ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)}
    fun _ hw => (Finset.mem_filter.mp hw).2
  rwa [Fintype.card_fin, Finset.card_univ] at this

/-- **Isolation lemma**, the bound as usually stated: for nonempty `U`, at most
`|U| * N ^ (|U| - 1)` of the `N ^ |U|` weight functions with values in `{1, …, N}` fail to have
a unique minimum-weight member of the nonempty family `𝓕`. -/
theorem isolation_lemma_card_le [DecidableEq U] [Nonempty U] {N : ℕ} {𝓕 : Set (Finset U)}
    (h𝓕 : 𝓕.Nonempty)
    [DecidablePred fun w : U → Fin N => ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)] :
    #{w : U → Fin N | ¬ ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)} ≤
      Fintype.card U * N ^ (Fintype.card U - 1) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hle := Finset.card_le_univ {w : U → Fin N | ¬ ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)}
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    have h0 : N ^ Fintype.card U = 0 := by rw [hN, zero_pow Fintype.card_ne_zero]
    exact (hle.trans h0.le).trans (Nat.zero_le _)
  · exact le_mul_pow_pred_of_mul_le hN Fintype.card_pos (isolation_lemma h𝓕)

/-- **Isolation lemma, probability one half**, general form: if `D` contains every member of
the nonempty family `𝓕` and there are at least `2 * |D|` different weights, then at least half
of all labellings have a unique minimum-weight member of `𝓕`. -/
theorem isolation_half_general [DecidableEq U] {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty)
    {v : ι → ℕ} (hv : Function.Injective v) (D : Finset U) (hD : ∀ S ∈ 𝓕, S ⊆ D)
    (hN : 2 * #D ≤ Fintype.card ι)
    [DecidablePred fun w : U → ι => ∃! S, IsMinWeight 𝓕 v w S] :
    Fintype.card ι ^ Fintype.card U ≤ 2 * #{w : U → ι | ∃! S, IsMinWeight 𝓕 v w S} := by
  have hbad := isolation_lemma_general h𝓕 hv D hD
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (U → ι)))
    (fun w => ∃! S, IsMinWeight 𝓕 v w S)
  rw [Finset.card_univ, Fintype.card_fun] at hsum
  have h2 : #{w : U → ι | ¬ ∃! S, IsMinWeight 𝓕 v w S} * 2 ≤
      Fintype.card ι ^ Fintype.card U := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · rcases Nat.eq_zero_or_pos (Fintype.card U) with hU | hU
      · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU
        rw [Finset.filter_false_of_mem fun w _ =>
          not_not.mpr (existsUnique_isMinWeight_of_isEmpty h𝓕 v w)]
        simp
      · have h0' : Fintype.card ι ^ Fintype.card U = 0 := by rw [h0, zero_pow hU.ne']
        omega
    · refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc Fintype.card ι * (_ * 2) = _ * Fintype.card ι * 2 := by ring
        _ ≤ #D * Fintype.card ι ^ Fintype.card U * 2 := Nat.mul_le_mul_right _ hbad
        _ = 2 * #D * Fintype.card ι ^ Fintype.card U := by ring
        _ ≤ Fintype.card ι * Fintype.card ι ^ Fintype.card U := Nat.mul_le_mul_right _ hN
  omega

/-- **Isolation lemma, probability one half.** With `m = |U|` and weights in `{1, …, N}` where
`N ≥ 2 m` (for instance `N = 2 m`), at least half of the `N ^ m` weight functions have a unique
minimum-weight member of the nonempty family `𝓕`. -/
theorem isolation_half [DecidableEq U] {N : ℕ} {𝓕 : Set (Finset U)} (h𝓕 : 𝓕.Nonempty)
    (hN : 2 * Fintype.card U ≤ N)
    [hdec : DecidablePred fun w : U → Fin N => ∃! S, S ∈ 𝓕 ∧
      ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)] :
    N ^ Fintype.card U ≤
      2 * #{w : U → Fin N | ∃! S, S ∈ 𝓕 ∧
        ∀ T ∈ 𝓕, ∑ e ∈ S, ((w e : ℕ) + 1) ≤ ∑ e ∈ T, ((w e : ℕ) + 1)} := by
  have := @isolation_half_general U (Fin N) _ _ _ 𝓕 h𝓕 _ (succ_val_injective N) Finset.univ
    (fun S _ => Finset.subset_univ S) (by rwa [Fintype.card_fin, Finset.card_univ]) hdec
  rw [Fintype.card_fin] at this
  exact this

end Isolation

/-! ## Part 2: the Edmonds matrix and perfect matchings -/

section Edmonds

variable {n : ℕ}

/-- `σ` is a perfect matching of the bipartite graph `E` on `Fin n ⊕ Fin n`: every left vertex
`i` is joined by an edge to the right vertex `σ i`. -/
def IsPerfectMatching (E : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, E i (σ i)

instance (E : Fin n → Fin n → Prop) [DecidableRel E] (σ : Equiv.Perm (Fin n)) :
    Decidable (IsPerfectMatching E σ) :=
  inferInstanceAs (Decidable (∀ i, E i (σ i)))

/-- The bipartite graph `E` has a perfect matching. -/
def HasPerfectMatching (E : Fin n → Fin n → Prop) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsPerfectMatching E σ

/-- The Edmonds matrix with the value `r (i, j)` substituted for the variable of the edge
`(i, j)`: entry `(i, j)` is `r (i, j)` if `(i, j)` is an edge and `0` otherwise. -/
def edmondsEval {R : Type*} [Zero R] (E : Fin n → Fin n → Prop) [DecidableRel E]
    (r : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if E i j then r (i, j) else 0

/-- The **Edmonds matrix** of the bipartite graph `E`: entry `(i, j)` is the variable
`X (i, j)` if `(i, j)` is an edge and `0` otherwise. -/
noncomputable def edmonds (K : Type*) [CommRing K] (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  edmondsEval E MvPolynomial.X

/-- Leibniz formula in the form `∑ σ, sign σ * ∏ i, A i (σ i)`. -/
theorem det_eq_sum_perm {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- The product of the entries of the substituted Edmonds matrix along `σ` vanishes unless `σ`
is a perfect matching. -/
theorem prod_edmondsEval {R : Type*} [CommRing R] (E : Fin n → Fin n → Prop) [DecidableRel E]
    (r : Fin n × Fin n → R) (σ : Equiv.Perm (Fin n)) :
    ∏ i, edmondsEval E r i (σ i) =
      if IsPerfectMatching E σ then ∏ i, r (i, σ i) else 0 := by
  by_cases h : IsPerfectMatching E σ
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [edmondsEval, h i]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edmondsEval, hi])

/-- The determinant of the substituted Edmonds matrix is the signed sum, over the perfect
matchings `σ`, of the products `∏ i, r (i, σ i)`. -/
theorem det_edmondsEval {R : Type*} [CommRing R] (E : Fin n → Fin n → Prop) [DecidableRel E]
    (r : Fin n × Fin n → R) :
    (edmondsEval E r).det = ∑ σ : Equiv.Perm (Fin n),
      if IsPerfectMatching E σ then ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, r (i, σ i) else 0 := by
  rw [det_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_edmondsEval]
  split_ifs <;> simp

/-- **No false positives.** If the determinant of the substituted Edmonds matrix is nonzero
(over any commutative ring), the graph has a perfect matching. -/
theorem hasPerfectMatching_of_det_ne_zero {R : Type*} [CommRing R] (E : Fin n → Fin n → Prop)
    [DecidableRel E] (r : Fin n × Fin n → R) (h : (edmondsEval E r).det ≠ 0) :
    HasPerfectMatching E := by
  by_contra hno
  apply h
  rw [det_edmondsEval]
  exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun hσ => hno ⟨σ, hσ⟩

/-- The exponent vector of the monomial `∏ i, X (i, σ i)` of the permutation `σ`. -/
noncomputable def permExp (σ : Equiv.Perm (Fin n)) : Fin n × Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (i, σ i) 1

/-- The exponent of `X (i, j)` in the monomial of `σ` is `1` if `σ i = j` and `0` otherwise. -/
theorem permExp_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permExp σ (i, j) = if σ i = j then 1 else 0 := by
  unfold permExp
  rw [sum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, eq_comm]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The monomial of a permutation determines the permutation. -/
theorem permExp_injective : Function.Injective (permExp (n := n)) := by
  intro σ τ h
  ext i
  have h1 := permExp_apply σ i (σ i)
  rw [h, permExp_apply] at h1
  by_cases hτ : τ i = σ i
  · rw [hτ]
  · simp [hτ] at h1

/-- The total degree of the monomial of a permutation is `n`. -/
theorem permExp_degree (σ : Equiv.Perm (Fin n)) : ((permExp σ).sum fun _ e => e) = n := by
  unfold permExp
  have : ∀ s : Finset (Fin n), ((∑ i ∈ s, Finsupp.single ((i, σ i) : Fin n × Fin n) 1).sum
      fun _ e => e) = #s := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
        Finset.card_cons]
      simp [add_comm]
  simpa using this Finset.univ

/-- The product `∏ i, X (i, σ i)` is the monomial with exponent vector `permExp σ`. -/
theorem prod_X_perm (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) :
    ∏ i, (MvPolynomial.X (i, σ i) : MvPolynomial (Fin n × Fin n) K) =
      MvPolynomial.monomial (permExp σ) 1 := by
  unfold permExp
  rw [MvPolynomial.monomial_sum_one]
  rfl

/-- The determinant of the Edmonds matrix, written as a sum of distinct monomials: one for
each perfect matching, with coefficient its sign. -/
theorem det_edmonds (K : Type*) [CommRing K] (E : Fin n → Fin n → Prop) [DecidableRel E] :
    (edmonds K E).det = ∑ σ : Equiv.Perm (Fin n),
      if IsPerfectMatching E σ then
        MvPolynomial.monomial (permExp σ) (((Equiv.Perm.sign σ : ℤ) : K)) else 0 := by
  rw [edmonds, det_edmondsEval]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [prod_X_perm, ← map_intCast (MvPolynomial.C (R := K) (σ := Fin n × Fin n)),
      MvPolynomial.C_mul_monomial, mul_one]
  · rfl

/-- **No cancellation.** The coefficient of the monomial of `τ` in the determinant of the
Edmonds matrix is the sign of `τ` if `τ` is a perfect matching, and `0` otherwise. -/
theorem coeff_det_edmonds (K : Type*) [CommRing K] (E : Fin n → Fin n → Prop) [DecidableRel E]
    (τ : Equiv.Perm (Fin n)) :
    (edmonds K E).det.coeff (permExp τ) =
      if IsPerfectMatching E τ then ((Equiv.Perm.sign τ : ℤ) : K) else 0 := by
  classical
  rw [det_edmonds, MvPolynomial.coeff_sum, Finset.sum_eq_single τ]
  · split_ifs
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · simp
  · intro σ _ hσ
    split_ifs
    · rw [MvPolynomial.coeff_monomial, ite_eq_right fun h => hσ (permExp_injective h.symm)]
    · simp
  · intro h
    exact absurd (Finset.mem_univ τ) h

/-- The sign of a permutation is a nonzero element of a nontrivial ring. -/
theorem sign_cast_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (τ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign τ : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

/-- **Edmonds' theorem.** The determinant of the Edmonds matrix is the zero polynomial if and
only if the graph has no perfect matching. -/
theorem det_edmonds_eq_zero_iff (K : Type*) [CommRing K] [Nontrivial K]
    (E : Fin n → Fin n → Prop) [DecidableRel E] :
    (edmonds K E).det = 0 ↔ ¬ HasPerfectMatching E := by
  constructor
  · rintro h ⟨τ, hτ⟩
    have hc := coeff_det_edmonds K E τ
    rw [h, ite_eq_left hτ] at hc
    simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
    exact sign_cast_ne_zero K τ hc.symm
  · intro hno
    rw [det_edmonds]
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun hσ => hno ⟨σ, hσ⟩

/-- The complete bipartite graph has a perfect matching (the identity). -/
theorem hasPerfectMatching_top : HasPerfectMatching (fun _ _ : Fin n => True) :=
  ⟨1, fun _ => trivial⟩

/-- The empty bipartite graph on a nonempty vertex set has no perfect matching. -/
theorem not_hasPerfectMatching_bot (hn : 0 < n) : ¬ HasPerfectMatching (fun _ _ : Fin n => False) :=
  fun ⟨_, hσ⟩ => hσ ⟨0, hn⟩

/-- Substituting values into the determinant of the Edmonds matrix gives the determinant of
the substituted matrix. -/
theorem eval_det_edmonds {K : Type*} [CommRing K] (E : Fin n → Fin n → Prop) [DecidableRel E]
    (r : Fin n × Fin n → K) :
    MvPolynomial.eval r (edmonds K E).det = (edmondsEval E r).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, edmonds, edmondsEval, Matrix.of_apply]
  split_ifs <;> simp

end Edmonds

/-! ## Part 3: the randomized identity test -/

section Test

open MvPolynomial in
/-- **Schwartz–Zippel**, counting form, variables indexed by `Fin k` (Mathlib's
`MvPolynomial.schwartz_zippel_totalDegree` with the divisions multiplied out). -/
theorem schwartz_zippel_fin {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {k : ℕ}
    {p : MvPolynomial (Fin k) R} (hp : p ≠ 0) (S : Finset R) :
    #{f ∈ Fintype.piFinset (fun _ : Fin k => S) | eval f p = 0} * #S ≤
      p.totalDegree * #S ^ k := by
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · simp [h0]
  have h := schwartz_zippel_totalDegree hp S
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast h

open MvPolynomial in
/-- **Schwartz–Zippel**, counting form, for any finite type of variables: a nonzero polynomial
of total degree `d` vanishes on at most `d * |S| ^ (k - 1)` of the `|S| ^ k` points of `S ^ k`,
where `k` is the number of variables. -/
theorem schwartz_zippel_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [IsDomain R] [DecidableEq R] {p : MvPolynomial ι R} (hp : p ≠ 0) (S : Finset R) :
    #{f ∈ Fintype.piFinset (fun _ : ι => S) | eval f p = 0} * #S ≤
      p.totalDegree * #S ^ Fintype.card ι := by
  let e := Fintype.equivFin ι
  have hq : rename e p ≠ 0 := fun h =>
    hp (rename_injective e e.injective (by rw [h, map_zero]))
  have hcard : #{f ∈ Fintype.piFinset (fun _ : ι => S) | eval f p = 0} ≤
      #{g ∈ Fintype.piFinset (fun _ : Fin (Fintype.card ι) => S) | eval g (rename e p) = 0} := by
    refine Finset.card_le_card_of_injOn (fun f => f ∘ e.symm) ?_ ?_
    · intro f hf
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hf ⊢
      refine ⟨fun a => hf.1 _, ?_⟩
      rw [eval_rename]
      have : (f ∘ e.symm) ∘ e = f := by
        funext x
        simp
      rw [this]
      exact hf.2
    · intro f _ g _ h
      funext x
      have := congrFun h (e x)
      simpa using this
  calc _ ≤ _ * #S := Nat.mul_le_mul_right _ hcard
    _ ≤ (rename e p).totalDegree * #S ^ Fintype.card ι := schwartz_zippel_fin hq S
    _ ≤ p.totalDegree * #S ^ Fintype.card ι :=
        Nat.mul_le_mul_right _ (totalDegree_rename_le _ _)

variable {n : ℕ}

/-- The determinant of the Edmonds matrix has total degree at most `n`. -/
theorem totalDegree_det_edmonds_le (K : Type*) [CommRing K] (E : Fin n → Fin n → Prop)
    [DecidableRel E] : (edmonds K E).det.totalDegree ≤ n := by
  rw [det_edmonds]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  split_ifs
  · exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (permExp_degree σ)
  · simp

/-- **Soundness of the test.** If the graph has a perfect matching, then among the
`|S| ^ (n * n)` substitutions of values from a finite set `S` (in an integral domain) at most
`n * |S| ^ (n * n - 1)` make the determinant vanish: the test errs with probability at most
`n / |S|`. -/
theorem card_det_edmondsEval_eq_zero_le {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (E : Fin n → Fin n → Prop) [DecidableRel E] (h : HasPerfectMatching E) (S : Finset K) :
    #{r ∈ Fintype.piFinset (fun _ : Fin n × Fin n => S) | (edmondsEval E r).det = 0} * #S ≤
      n * #S ^ (n * n) := by
  have hp : (edmonds K E).det ≠ 0 := fun h0 => (det_edmonds_eq_zero_iff K E).mp h0 h
  have h1 := schwartz_zippel_fintype hp S
  simp only [eval_det_edmonds, Fintype.card_prod, Fintype.card_fin] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (totalDegree_det_edmonds_le K E))

/-- **Soundness of the test**, the bound as usually stated: for `n > 0`, at most
`n * |S| ^ (n * n - 1)` substitutions with values in `S` make the determinant vanish. -/
theorem card_det_edmondsEval_eq_zero_le' {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (E : Fin n → Fin n → Prop) [DecidableRel E] (h : HasPerfectMatching E) (S : Finset K)
    (hn : 0 < n) :
    #{r ∈ Fintype.piFinset (fun _ : Fin n × Fin n => S) | (edmondsEval E r).det = 0} ≤
      n * #S ^ (n * n - 1) := by
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · have hle := Finset.card_filter_le (Fintype.piFinset (fun _ : Fin n × Fin n => S))
      (fun r => (edmondsEval E r).det = 0)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, h0, zero_pow (Nat.mul_pos hn hn).ne'] at hle
    exact hle.trans (Nat.zero_le _)
  · exact le_mul_pow_pred_of_mul_le hpos (Nat.mul_pos hn hn)
      (card_det_edmondsEval_eq_zero_le E h S)

/-- **Soundness over a finite field** (or any finite integral domain) with `q` elements: if the
graph has a perfect matching, at most an `n / q` fraction of all substitutions make the
determinant vanish. -/
theorem card_det_edmondsEval_eq_zero_fintype_le {K : Type*} [CommRing K] [IsDomain K]
    [Fintype K] [DecidableEq K] (E : Fin n → Fin n → Prop) [DecidableRel E]
    (h : HasPerfectMatching E) :
    #{r : Fin n × Fin n → K | (edmondsEval E r).det = 0} * Fintype.card K ≤
      n * Fintype.card K ^ (n * n) := by
  have := card_det_edmondsEval_eq_zero_le E h (Finset.univ : Finset K)
  rwa [Fintype.piFinset_univ, Finset.card_univ] at this

/-- **The randomized perfect-matching test** (Lovász), completeness and soundness. If the
graph has no perfect matching, the determinant vanishes for every substitution. If it has
one, the determinant vanishes for at most an `n / |S|` fraction of the substitutions with
values in `S`. -/
theorem edmonds_test {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (E : Fin n → Fin n → Prop) [DecidableRel E] (S : Finset K) :
    (¬ HasPerfectMatching E → ∀ r : Fin n × Fin n → K, (edmondsEval E r).det = 0) ∧
    (HasPerfectMatching E →
      #{r ∈ Fintype.piFinset (fun _ : Fin n × Fin n => S) | (edmondsEval E r).det = 0} * #S ≤
        n * #S ^ (n * n)) :=
  ⟨fun hno r => by_contra fun hr => hno (hasPerfectMatching_of_det_ne_zero E r hr),
    fun h => card_det_edmondsEval_eq_zero_le E h S⟩

/-- **The test succeeds with probability at least one half** when `2 * n ≤ |S|`: if the graph
has a perfect matching, at least half of the substitutions with values in `S` give a nonzero
determinant (and a nonzero determinant always certifies a perfect matching). -/
theorem edmonds_test_half {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (E : Fin n → Fin n → Prop) [DecidableRel E] (h : HasPerfectMatching E) (S : Finset K)
    (hS : 2 * n ≤ #S) :
    #S ^ (n * n) ≤
      2 * #{r ∈ Fintype.piFinset (fun _ : Fin n × Fin n => S) | (edmondsEval E r).det ≠ 0} := by
  have hbad := card_det_edmondsEval_eq_zero_le E h S
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Fintype.piFinset (fun _ : Fin n × Fin n => S)) (fun r => (edmondsEval E r).det = 0)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hsum
  have h2 : #{r ∈ Fintype.piFinset (fun _ : Fin n × Fin n => S) | (edmondsEval E r).det = 0} * 2
      ≤ #S ^ (n * n) := by
    rcases Nat.eq_zero_or_pos #S with h0 | hpos
    · have hn : n = 0 := by omega
      subst hn
      have : ∀ r : Fin 0 × Fin 0 → K, (edmondsEval E r).det ≠ 0 := fun r => by
        rw [Matrix.det_isEmpty]
        exact one_ne_zero
      rw [Finset.filter_false_of_mem fun r _ => this r]
      simp
    · refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc #S * (_ * 2) = _ * #S * 2 := by ring
        _ ≤ n * #S ^ (n * n) * 2 := Nat.mul_le_mul_right _ hbad
        _ = 2 * n * #S ^ (n * n) := by ring
        _ ≤ #S * #S ^ (n * n) := Nat.mul_le_mul_right _ hS
  change _ ≤ 2 * #{r ∈ Fintype.piFinset (fun _ : Fin n × Fin n => S) |
    ¬ (edmondsEval E r).det = 0}
  omega

end Test

/-! ## Part 4: an isolating weight function exposes the matching 2-adically -/

section MVV

variable {n : ℕ}

/-- The weight of the perfect matching `σ`: the sum of the weights of its edges. -/
def matchingWeight (w : Fin n × Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ := ∑ i, w (i, σ i)

/-- `σ₀` is the unique minimum-weight perfect matching of `E` under the edge weights `w`:
every other perfect matching is strictly heavier. -/
def IsIsolatedMatching (E : Fin n → Fin n → Prop) (w : Fin n × Fin n → ℕ)
    (σ₀ : Equiv.Perm (Fin n)) : Prop :=
  IsPerfectMatching E σ₀ ∧
    ∀ σ, IsPerfectMatching E σ → σ ≠ σ₀ → matchingWeight w σ₀ < matchingWeight w σ

/-- The hypothesis `IsIsolatedMatching` is satisfiable in a graph with many perfect matchings:
in the complete bipartite graph with weight `0` on the diagonal and `1` elsewhere, the identity
is the unique minimum-weight perfect matching. -/
theorem isIsolatedMatching_top_one :
    IsIsolatedMatching (fun _ _ : Fin n => True) (fun p => if p.1 = p.2 then 0 else 1) 1 := by
  refine ⟨fun _ => trivial, fun σ _ hσ => ?_⟩
  have h0 : matchingWeight (fun p : Fin n × Fin n => if p.1 = p.2 then 0 else 1) 1 = 0 := by
    simp [matchingWeight]
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra hno
    exact hσ (Equiv.ext fun i => by_contra fun hi => hno ⟨i, hi⟩)
  have h1 : (fun p : Fin n × Fin n => if p.1 = p.2 then 0 else 1) (i, σ i) ≤
      matchingWeight (fun p : Fin n × Fin n => if p.1 = p.2 then 0 else 1) σ :=
    Finset.single_le_sum (f := fun k => (fun p : Fin n × Fin n => if p.1 = p.2 then 0 else 1)
      (k, σ k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (fun p : Fin n × Fin n => if p.1 = p.2 then 0 else 1) (i, σ i) = 1 := by
    simp [Ne.symm hi]
  omega

/-- The integer matrix of Mulmuley–Vazirani–Vazirani: the Edmonds matrix with `2 ^ w (i, j)`
substituted for the variable of the edge `(i, j)`. -/
def weightMatrix (E : Fin n → Fin n → Prop) [DecidableRel E] (w : Fin n × Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  edmondsEval E fun p => 2 ^ w p

/-- The determinant of the weight matrix is the signed sum of `2 ^ (weight of σ)` over the
perfect matchings `σ`. -/
theorem det_weightMatrix (E : Fin n → Fin n → Prop) [DecidableRel E] (w : Fin n × Fin n → ℕ) :
    (weightMatrix E w).det = ∑ σ : Equiv.Perm (Fin n),
      if IsPerfectMatching E σ then (Equiv.Perm.sign σ : ℤ) * 2 ^ matchingWeight w σ else 0 := by
  rw [weightMatrix, det_edmondsEval]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, Int.cast_id]
  rfl

/-- If every perfect matching has weight at least `W`, then `2 ^ W` divides the determinant of
the weight matrix. -/
theorem pow_dvd_det_weightMatrix_of_le (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (W : ℕ)
    (h : ∀ σ, IsPerfectMatching E σ → W ≤ matchingWeight w σ) :
    (2 : ℤ) ^ W ∣ (weightMatrix E w).det := by
  rw [det_weightMatrix]
  refine Finset.dvd_sum fun σ _ => ?_
  split_ifs with hσ
  · exact Dvd.dvd.mul_left (pow_dvd_pow 2 (h σ hσ)) _
  · exact dvd_zero _

/-- **The lightest term dominates 2-adically.** If `σ₀` is the unique minimum-weight perfect
matching, of weight `W`, then `det = ± 2 ^ W + 2 ^ (W + 1) * k` for an integer `k`. -/
theorem det_weightMatrix_eq (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀) :
    ∃ k : ℤ, (weightMatrix E w).det =
      (Equiv.Perm.sign σ₀ : ℤ) * 2 ^ matchingWeight w σ₀ +
        2 ^ (matchingWeight w σ₀ + 1) * k := by
  classical
  have hrest : (2 : ℤ) ^ (matchingWeight w σ₀ + 1) ∣
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase σ₀,
        if IsPerfectMatching E σ then (Equiv.Perm.sign σ : ℤ) * 2 ^ matchingWeight w σ
        else 0 := by
    refine Finset.dvd_sum fun σ hσ => ?_
    split_ifs with hσm
    · exact Dvd.dvd.mul_left (pow_dvd_pow 2 (h.2 σ hσm (Finset.ne_of_mem_erase hσ))) _
    · exact dvd_zero _
  obtain ⟨k, hk⟩ := hrest
  refine ⟨k, ?_⟩
  rw [det_weightMatrix, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀), ite_eq_left h.1, hk]

/-- The sign of a permutation is odd as an integer. -/
theorem not_two_dvd_sign (σ : Equiv.Perm (Fin n)) : ¬ (2 : ℤ) ∣ (Equiv.Perm.sign σ : ℤ) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide

/-- With a unique minimum-weight perfect matching of weight `W`, `2 ^ W` divides the
determinant of the weight matrix. -/
theorem pow_dvd_det_weightMatrix (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀) :
    (2 : ℤ) ^ matchingWeight w σ₀ ∣ (weightMatrix E w).det := by
  obtain ⟨k, hk⟩ := det_weightMatrix_eq E w σ₀ h
  rw [hk]
  exact dvd_add (Dvd.intro_left _ rfl) (Dvd.dvd.mul_right (pow_dvd_pow 2 (Nat.le_succ _)) _)

/-- With a unique minimum-weight perfect matching of weight `W`, `2 ^ (W + 1)` does not divide
the determinant of the weight matrix. -/
theorem not_pow_succ_dvd_det_weightMatrix (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀) :
    ¬ (2 : ℤ) ^ (matchingWeight w σ₀ + 1) ∣ (weightMatrix E w).det := by
  obtain ⟨k, hk⟩ := det_weightMatrix_eq E w σ₀ h
  rw [hk]
  intro hdvd
  have h1 := (dvd_add_left (Dvd.intro _ rfl)).mp hdvd
  rw [pow_succ, mul_comm (Equiv.Perm.sign σ₀ : ℤ)] at h1
  exact not_two_dvd_sign σ₀ ((mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp h1)

/-- **MVV, nonvanishing.** With a unique minimum-weight perfect matching, the determinant of
the weight matrix is nonzero. -/
theorem det_weightMatrix_ne_zero (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀) :
    (weightMatrix E w).det ≠ 0 := fun h0 =>
  not_pow_succ_dvd_det_weightMatrix E w σ₀ h (h0 ▸ dvd_zero _)

/-- **MVV, the weight of the matching.** With a unique minimum-weight perfect matching `σ₀`,
the exact power of `2` dividing the determinant of the weight matrix is `2 ^ (weight of σ₀)`. -/
theorem padicValInt_det_weightMatrix (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀) :
    padicValInt 2 (weightMatrix E w).det = matchingWeight w σ₀ := by
  have hne := det_weightMatrix_ne_zero E w σ₀ h
  have h1 := (padicValInt_dvd_iff (p := 2) _ _).mp (pow_dvd_det_weightMatrix E w σ₀ h)
  have h2 := mt (padicValInt_dvd_iff (p := 2) (matchingWeight w σ₀ + 1)
    (weightMatrix E w).det).mpr (not_pow_succ_dvd_det_weightMatrix E w σ₀ h)
  rcases h1 with h1 | h1
  · exact absurd h1 hne
  · have h3 : ¬ matchingWeight w σ₀ + 1 ≤ padicValInt 2 (weightMatrix E w).det :=
      fun hle => h2 (Or.inr hle)
    omega

/-- The graph `E` with every edge at the left vertex `i` removed except `(i, j)`. Its perfect
matchings are the perfect matchings of `E` that use the edge `(i, j)`. -/
def pinEdge (E : Fin n → Fin n → Prop) (i j : Fin n) : Fin n → Fin n → Prop :=
  fun a b => E a b ∧ (a = i → b = j)

instance (E : Fin n → Fin n → Prop) [DecidableRel E] (i j : Fin n) :
    DecidableRel (pinEdge E i j) :=
  fun a b => inferInstanceAs (Decidable (E a b ∧ (a = i → b = j)))

/-- The perfect matchings of the pinned graph are those of `E` through the edge `(i, j)`. -/
theorem isPerfectMatching_pinEdge (E : Fin n → Fin n → Prop) (i j : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    IsPerfectMatching (pinEdge E i j) σ ↔ IsPerfectMatching E σ ∧ σ i = j := by
  constructor
  · intro h
    exact ⟨fun a => (h a).1, (h i).2 rfl⟩
  · rintro ⟨h, hij⟩ a
    refine ⟨h a, fun ha => ?_⟩
    rw [ha]
    exact hij

/-- The weight matrix of the pinned graph is the weight matrix with row `i` replaced by the
single entry `2 ^ w (i, j)` in column `j`. -/
theorem weightMatrix_pinEdge (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (i j : Fin n) (hE : E i j) :
    weightMatrix (pinEdge E i j) w =
      (weightMatrix E w).updateRow i (Pi.single j (2 ^ w (i, j))) := by
  ext a b
  rw [Matrix.updateRow_apply]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = j
    · subst hb
      simp [weightMatrix, edmondsEval, pinEdge, hE]
    · simp [weightMatrix, edmondsEval, pinEdge, hb]
  · simp [weightMatrix, edmondsEval, pinEdge, ha]

/-- `2 ^ w (i, j)` times the cofactor of position `(i, j)` (Mathlib's `adjugate`, transposed) is
the determinant of the weight matrix of the pinned graph: the signed sum over the perfect
matchings through the edge `(i, j)`. -/
theorem two_pow_mul_adjugate (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (i j : Fin n) (hE : E i j) :
    2 ^ w (i, j) * (weightMatrix E w).adjugate j i = (weightMatrix (pinEdge E i j) w).det := by
  rw [weightMatrix_pinEdge E w i j hE, Matrix.adjugate_apply, ← Matrix.det_updateRow_smul,
    ← Pi.single_smul, smul_eq_mul, mul_one]

/-- For every edge `(i, j)`, `2 ^ W` divides `2 ^ w (i, j)` times the cofactor of `(i, j)`,
where `W` is the weight of the unique minimum-weight perfect matching. -/
theorem pow_dvd_two_pow_mul_adjugate (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀)
    (i j : Fin n) (hE : E i j) :
    (2 : ℤ) ^ matchingWeight w σ₀ ∣ 2 ^ w (i, j) * (weightMatrix E w).adjugate j i := by
  rw [two_pow_mul_adjugate E w i j hE]
  refine pow_dvd_det_weightMatrix_of_le _ w _ fun σ hσ => ?_
  obtain ⟨hσE, -⟩ := (isPerfectMatching_pinEdge E i j σ).mp hσ
  by_cases hσ₀ : σ = σ₀
  · rw [hσ₀]
  · exact (h.2 σ hσE hσ₀).le

/-- **MVV, reading off the edges.** Let `σ₀` be the unique minimum-weight perfect matching, of
weight `W`. An edge `(i, j)` of the graph belongs to `σ₀` if and only if `2 ^ (W + 1)` does not
divide `2 ^ w (i, j)` times the cofactor of `(i, j)` in the weight matrix; that is, if and only
if the integer `2 ^ w (i, j) * cofactor / 2 ^ W` is odd. -/
theorem isolated_edge_iff (E : Fin n → Fin n → Prop) [DecidableRel E]
    (w : Fin n × Fin n → ℕ) (σ₀ : Equiv.Perm (Fin n)) (h : IsIsolatedMatching E w σ₀)
    (i j : Fin n) (hE : E i j) :
    σ₀ i = j ↔ ¬ (2 : ℤ) ^ (matchingWeight w σ₀ + 1) ∣
      2 ^ w (i, j) * (weightMatrix E w).adjugate j i := by
  rw [two_pow_mul_adjugate E w i j hE]
  constructor
  · intro hij
    have hiso : IsIsolatedMatching (pinEdge E i j) w σ₀ :=
      ⟨(isPerfectMatching_pinEdge E i j σ₀).mpr ⟨h.1, hij⟩, fun σ hσ hne =>
        h.2 σ ((isPerfectMatching_pinEdge E i j σ).mp hσ).1 hne⟩
    exact not_pow_succ_dvd_det_weightMatrix _ w σ₀ hiso
  · intro hnd
    by_contra hij
    apply hnd
    refine pow_dvd_det_weightMatrix_of_le _ w _ fun σ hσ => ?_
    obtain ⟨hσE, hσij⟩ := (isPerfectMatching_pinEdge E i j σ).mp hσ
    exact h.2 σ hσE fun heq => hij (by rw [← heq]; exact hσij)

/-- The same criterion with the minor written out: for a graph on `Fin (n + 1) ⊕ Fin (n + 1)`,
the cofactor is `±` the determinant of the weight matrix with row `i` and column `j` deleted,
and the sign does not matter for divisibility. -/
theorem isolated_edge_iff_minor (E : Fin (n + 1) → Fin (n + 1) → Prop) [DecidableRel E]
    (w : Fin (n + 1) × Fin (n + 1) → ℕ) (σ₀ : Equiv.Perm (Fin (n + 1)))
    (h : IsIsolatedMatching E w σ₀) (i j : Fin (n + 1)) (hE : E i j) :
    σ₀ i = j ↔ ¬ (2 : ℤ) ^ (matchingWeight w σ₀ + 1) ∣
      2 ^ w (i, j) * ((weightMatrix E w).submatrix i.succAbove j.succAbove).det := by
  rw [isolated_edge_iff E w σ₀ h i j hE, Matrix.adjugate_fin_succ_eq_det_submatrix]
  rcases neg_one_pow_eq_or ℤ ((i : ℕ) + j) with hs | hs <;> rw [hs] <;> simp

/-! ### Connecting Part 1 and Part 4 -/

/-- The set of edges of the matching `σ`. -/
def matchingEdges (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i => (i, σ i)

/-- The family of all perfect matchings of `E`, each given as its set of edges. -/
def matchingFamily (E : Fin n → Fin n → Prop) : Set (Finset (Fin n × Fin n)) :=
  {S | ∃ σ, IsPerfectMatching E σ ∧ matchingEdges σ = S}

/-- `(i, j)` is an edge of the matching `σ` exactly when `σ i = j`. -/
theorem mem_matchingEdges (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ matchingEdges σ ↔ σ i = j := by
  simp [matchingEdges, Prod.ext_iff]

/-- A matching is determined by its set of edges. -/
theorem matchingEdges_injective : Function.Injective (matchingEdges (n := n)) := by
  intro σ τ h
  ext i
  have h1 : (i, σ i) ∈ matchingEdges τ := h ▸ (mem_matchingEdges σ i (σ i)).mpr rfl
  rw [(mem_matchingEdges τ i (σ i)).mp h1]

/-- The weight (Part 1) of the edge set of `σ` is the weight (Part 4) of the matching `σ`. -/
theorem weight_matchingEdges {ι : Type*} (v : ι → ℕ) (w : Fin n × Fin n → ι)
    (σ : Equiv.Perm (Fin n)) :
    weight v w (matchingEdges σ) = matchingWeight (fun p => v (w p)) σ := by
  unfold weight matchingEdges matchingWeight
  rw [Finset.sum_image fun a _ b _ h => (Prod.ext_iff.mp h).1]

/-- The family of perfect matchings has a unique minimum-weight member, in the sense of the
isolation lemma, exactly when some perfect matching is isolated. -/
theorem existsUnique_isMinWeight_matchingFamily_iff {ι : Type*} (E : Fin n → Fin n → Prop)
    (v : ι → ℕ) (w : Fin n × Fin n → ι) :
    (∃! S, IsMinWeight (matchingFamily E) v w S) ↔
      ∃ σ₀, IsIsolatedMatching E (fun p => v (w p)) σ₀ := by
  constructor
  · rintro ⟨S₀, ⟨⟨σ₀, hσ₀, rfl⟩, hmin⟩, huniq⟩
    refine ⟨σ₀, hσ₀, fun σ hσ hne => ?_⟩
    have hle := hmin _ ⟨σ, hσ, rfl⟩
    rw [weight_matchingEdges, weight_matchingEdges] at hle
    refine lt_of_le_of_ne hle fun heq => hne ?_
    apply matchingEdges_injective
    refine huniq _ ⟨⟨σ, hσ, rfl⟩, fun T hT => ?_⟩
    rw [weight_matchingEdges, ← heq, ← weight_matchingEdges]
    exact hmin T hT
  · rintro ⟨σ₀, hσ₀, hlt⟩
    have hmin : ∀ T ∈ matchingFamily E, weight v w (matchingEdges σ₀) ≤ weight v w T := by
      rintro T ⟨σ, hσ, rfl⟩
      rw [weight_matchingEdges, weight_matchingEdges]
      by_cases hσ₀' : σ = σ₀
      · rw [hσ₀']
      · exact (hlt σ hσ hσ₀').le
    refine ⟨matchingEdges σ₀, ⟨⟨σ₀, hσ₀, rfl⟩, hmin⟩, ?_⟩
    rintro T ⟨⟨σ, hσ, rfl⟩, hT⟩
    by_contra hne
    have hσne : σ ≠ σ₀ := fun h => hne (by rw [h])
    have h1 := hlt σ hσ hσne
    have h2 := hT _ ⟨σ₀, hσ₀, rfl⟩
    rw [weight_matchingEdges, weight_matchingEdges] at h2
    omega

instance (E : Fin n → Fin n → Prop) [DecidableRel E] (w : Fin n × Fin n → ℕ)
    (σ₀ : Equiv.Perm (Fin n)) : Decidable (IsIsolatedMatching E w σ₀) :=
  inferInstanceAs (Decidable (IsPerfectMatching E σ₀ ∧
    ∀ σ, IsPerfectMatching E σ → σ ≠ σ₀ → matchingWeight w σ₀ < matchingWeight w σ))

/-- A graph with a perfect matching has a nonempty family of perfect matchings. -/
theorem matchingFamily_nonempty {E : Fin n → Fin n → Prop} (hE : HasPerfectMatching E) :
    (matchingFamily E).Nonempty := by
  obtain ⟨σ, hσ⟩ := hE
  exact ⟨matchingEdges σ, σ, hσ, rfl⟩

/-- Every perfect matching, as a set of edges, is contained in the edge set of the graph. -/
theorem matchingFamily_subset_edges (E : Fin n → Fin n → Prop) [DecidableRel E] :
    ∀ S ∈ matchingFamily E, S ⊆ ({p : Fin n × Fin n | E p.1 p.2} : Finset _) := by
  rintro S ⟨σ, hσ, rfl⟩ ⟨i, j⟩ hp
  rw [mem_matchingEdges] at hp
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hp ▸ hσ i⟩

/-- A bipartite graph on `Fin n ⊕ Fin n` has at most `n * n` edges. -/
theorem card_edges_le (E : Fin n → Fin n → Prop) [DecidableRel E] :
    #{p : Fin n × Fin n | E p.1 p.2} ≤ n * n := by
  have := Finset.card_le_univ ({p : Fin n × Fin n | E p.1 p.2} : Finset _)
  rwa [Fintype.card_prod, Fintype.card_fin] at this

/-- **Isolation for perfect matchings.** If the graph has a perfect matching and `m` edges,
then among the `N ^ (n * n)` assignments of weights in `{1, …, N}` to the pairs `(i, j)`
(only the weights of edges matter), at most an `m / N` fraction fail to isolate a unique
minimum-weight perfect matching. -/
theorem card_not_isolated_mul_le (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hE : HasPerfectMatching E) (N : ℕ) :
    #{w : Fin n × Fin n → Fin N |
        ¬ ∃ σ₀, IsIsolatedMatching E (fun p => (w p : ℕ) + 1) σ₀} * N ≤
      #{p : Fin n × Fin n | E p.1 p.2} * N ^ (n * n) := by
  have := card_not_unique_mul_le (matchingFamily_nonempty hE) (succ_val_injective N) _
    (matchingFamily_subset_edges E)
    {w : Fin n × Fin n → Fin N | ¬ ∃ σ₀, IsIsolatedMatching E (fun p => (w p : ℕ) + 1) σ₀}
    fun w hw hex => (Finset.mem_filter.mp hw).2
      ((existsUnique_isMinWeight_matchingFamily_iff E _ w).mp hex)
  rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at this

/-- **Isolation for perfect matchings, probability one half.** If the graph has a perfect
matching and `N` is at least twice the number of edges (for instance `N = 2 n²`), at least half
of the weight assignments in `{1, …, N}` isolate a unique minimum-weight perfect matching. -/
theorem card_isolated_ge_half (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hE : HasPerfectMatching E) (N : ℕ) (hN : 2 * #{p : Fin n × Fin n | E p.1 p.2} ≤ N) :
    N ^ (n * n) ≤ 2 * #{w : Fin n × Fin n → Fin N |
      ∃ σ₀, IsIsolatedMatching E (fun p => (w p : ℕ) + 1) σ₀} := by
  classical
  have := isolation_half_general (ι := Fin N) (matchingFamily_nonempty hE)
    (succ_val_injective N) _ (matchingFamily_subset_edges E) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at this
  refine this.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun w hw => ?_))
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, (existsUnique_isMinWeight_matchingFamily_iff E _ w).mp hw.2⟩

/-- **Mulmuley–Vazirani–Vazirani, algebraic core.** Let the graph have a perfect matching and
let `N` be at least twice its number of edges. There is a set `G` of at least half of all
weight assignments `w : Fin n × Fin n → {1, …, N}` such that for every `w ∈ G` there is a
perfect matching `σ₀` with: the determinant `D` of the matrix with entries `2 ^ w (i, j)` on
the edges is nonzero; the exact power of two dividing `D` is `2 ^ W`, `W` the weight of `σ₀`;
and for every edge `(i, j)` the number `2 ^ w (i, j) * cofactor (i, j)` is divisible by `2 ^ W`,
and by `2 ^ (W + 1)` exactly when `(i, j)` is not in `σ₀`. So the matching can be read off from
`D` and the cofactors. -/
theorem mvv (E : Fin n → Fin n → Prop) [DecidableRel E] (hE : HasPerfectMatching E) (N : ℕ)
    (hN : 2 * #{p : Fin n × Fin n | E p.1 p.2} ≤ N) :
    ∃ G : Finset (Fin n × Fin n → Fin N), N ^ (n * n) ≤ 2 * #G ∧
      ∀ w ∈ G, ∃ σ₀ : Equiv.Perm (Fin n), IsPerfectMatching E σ₀ ∧
        (weightMatrix E fun p => (w p : ℕ) + 1).det ≠ 0 ∧
        padicValInt 2 (weightMatrix E fun p => (w p : ℕ) + 1).det =
          matchingWeight (fun p => (w p : ℕ) + 1) σ₀ ∧
        ∀ i j, E i j →
          (2 : ℤ) ^ matchingWeight (fun p => (w p : ℕ) + 1) σ₀ ∣
            2 ^ ((w (i, j) : ℕ) + 1) *
              (weightMatrix E fun p => (w p : ℕ) + 1).adjugate j i ∧
          (σ₀ i = j ↔ ¬ (2 : ℤ) ^ (matchingWeight (fun p => (w p : ℕ) + 1) σ₀ + 1) ∣
            2 ^ ((w (i, j) : ℕ) + 1) *
              (weightMatrix E fun p => (w p : ℕ) + 1).adjugate j i) := by
  refine ⟨({w : Fin n × Fin n → Fin N |
    ∃ σ₀, IsIsolatedMatching E (fun p => (w p : ℕ) + 1) σ₀} : Finset _),
    card_isolated_ge_half E hE N hN, fun w hw => ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := (Finset.mem_filter.mp hw).2
  exact ⟨σ₀, hσ₀.1, det_weightMatrix_ne_zero E _ σ₀ hσ₀,
    padicValInt_det_weightMatrix E _ σ₀ hσ₀, fun i j hij =>
      ⟨pow_dvd_two_pow_mul_adjugate E _ σ₀ hσ₀ i j hij, isolated_edge_iff E _ σ₀ hσ₀ i j hij⟩⟩

/-- `mvv` with the simpler hypothesis `N ≥ 2 n²` (a graph on `Fin n ⊕ Fin n` has at most `n²`
edges): the conclusion of `mvv` holds for at least half of the weight assignments. -/
theorem mvv_of_two_mul_sq_le (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hE : HasPerfectMatching E) (N : ℕ) (hN : 2 * (n * n) ≤ N) :
    ∃ G : Finset (Fin n × Fin n → Fin N), N ^ (n * n) ≤ 2 * #G ∧
      ∀ w ∈ G, ∃ σ₀ : Equiv.Perm (Fin n), IsPerfectMatching E σ₀ ∧
        (weightMatrix E fun p => (w p : ℕ) + 1).det ≠ 0 ∧
        padicValInt 2 (weightMatrix E fun p => (w p : ℕ) + 1).det =
          matchingWeight (fun p => (w p : ℕ) + 1) σ₀ ∧
        ∀ i j, E i j →
          (2 : ℤ) ^ matchingWeight (fun p => (w p : ℕ) + 1) σ₀ ∣
            2 ^ ((w (i, j) : ℕ) + 1) *
              (weightMatrix E fun p => (w p : ℕ) + 1).adjugate j i ∧
          (σ₀ i = j ↔ ¬ (2 : ℤ) ^ (matchingWeight (fun p => (w p : ℕ) + 1) σ₀ + 1) ∣
            2 ^ ((w (i, j) : ℕ) + 1) *
              (weightMatrix E fun p => (w p : ℕ) + 1).adjugate j i) :=
  mvv E hE N ((Nat.mul_le_mul_left 2 (card_edges_le E)).trans hN)

end MVV

end PvsNP.MVV
