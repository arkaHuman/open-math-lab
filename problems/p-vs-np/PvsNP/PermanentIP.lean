import Mathlib
import PvsNP.SumCheck

/-!
# The interactive proof for the permanent

The protocol of Lund, Fortnow, Karloff and Nisan. A prover wants to convince a verifier
that the permanent of an `n × n` matrix `A` over a finite field `F` is `v`.

The expansion along the first row (`permanent_succ_row_zero`) writes the permanent of a
matrix of size `n + 1` as `∑ i, A 0 i * permanent (minor i)`: one claim about a matrix of
size `n + 1` becomes `n + 1` claims about matrices of size `n`. To get back to a single
claim, fix distinct points `t 0, …, t n` of `F` and let `D A s` (`curve`) be the matrix of
size `n` whose entries are the polynomials of degree at most `n` in `s` that interpolate
the entries of the minors, so that `D A (t i)` is the `i`-th minor (`curve_node`). Then
`s ↦ permanent (D A s)` is a polynomial `gPoly` of degree at most `n * n`
(`eval_gPoly`, `natDegree_gPoly_le`).

One round, for the claim `permanent A = v` with `A` of size `n + 1`: the prover sends a
polynomial `g` of degree at most `n * n`; the verifier checks `∑ i, A 0 i * g (t i) = v`,
picks a random `r : F`, and the new claim is `permanent (D A r) = g r`, about a matrix of
size `n`. After `n` rounds the matrix is empty and the verifier checks the last claim
itself (`accepts`). A prover is a strategy tree `SumCheck.Prover F n`, as in
`SumCheck.lean`: each polynomial may depend on the earlier challenges. The challenges are
a vector `r : Fin n → F`, one per round.

* `permanent_succ_row_zero`, `permanent_succ_column_zero`: the expansion of the permanent
  along the first row or column, over any commutative semiring; `permanent_fin_zero`,
  `permanent_fin_one`, `permanent_fin_two` for the sizes `0`, `1`, `2`.
* `check_gPoly`: the honest polynomial passes the check for the true value. `round_sound`:
  if the claim is false and the check passes, then the next claim is true for at most
  `n * n` challenges, because two different polynomials of degree at most `n * n` agree at
  no more than `n * n` points.
* `completeness`: the honest prover is accepted for the true value, for all challenges.
* `soundness`: if `permanent A ≠ v`, every prover is accepted for at most
  `(0² + 1² + … + (n - 1)²) * |F| ^ (n - 1)` of the `|F| ^ n` challenge vectors (stated as
  `count * |F| ≤ sumSq n * |F| ^ n`). `soundness_cube`: this is at most
  `n ^ 3 * |F| ^ (n - 1)`, so a false claim survives with probability at most
  `n ^ 3 / |F|`. `soundness_third`: at most a third of the vectors if `n ^ 3 ≤ |F|`.
* `protocol`, `protocol_third`, `protocol_zmod`: both properties together, the last one
  over `ZMod p` with `n ^ 3 ≤ p` and the points `0, 1, …, n - 1`. `exists_prime`: such a
  prime exists below `2 * n ^ 3 + 2`.
* `permanent_adj`: the permanent of a 0/1 matrix is the number of perfect matchings of the
  bipartite graph, in every commutative semiring. `matching_protocol`: for a prime `p` with
  `n ^ 3 ≤ p` and `n ! < p`, the protocol over `ZMod p` is an interactive proof for the
  number of perfect matchings.

## What is not here

This is the protocol as a counting statement about accepting challenge vectors. The
verifier's running time on a machine is not measured, the classes `IP` and `#P` are not
defined, and it is not proved here that the permanent, or the number of perfect matchings,
is complete for `#P`. Nothing in this file says anything about `P` versus `NP` by itself.
-/

namespace PvsNP.PermIP

open Polynomial Finset Equiv
open PvsNP.SumCheck (Prover)

/-! ### Expansion of the permanent along the first row -/

section Laplace

variable {R : Type*} [CommSemiring R]

/-- A ring homomorphism commutes with the permanent. -/
theorem map_permanent {S : Type*} [CommSemiring S] {m : Type*} [Fintype m] [DecidableEq m]
    (f : R →+* S) (M : Matrix m m R) : f M.permanent = (M.map f).permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

/-- The permutations that send `0` to `p`, in terms of permutations of the rest. -/
theorem sum_decomposeFin_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (p : Fin (n + 1)) :
    ∑ e : Perm (Fin n), ∏ j, A (Perm.decomposeFin.symm (p, e) j) j =
      A p 0 * ∑ τ : Perm (Fin n), ∏ j, A (p.succAbove (τ j)) j.succ := by
  rw [Finset.mul_sum]
  refine Fin.cases ?_ (fun i => ?_) p
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_succ]
    simp
  · refine Fintype.sum_equiv (Equiv.mulLeft i.cycleRange) _ _ fun e => ?_
    rw [Fin.prod_univ_succ, Perm.decomposeFin_symm_apply_zero]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [Perm.decomposeFin_symm_apply_succ, Equiv.coe_mulLeft, Perm.mul_apply,
      Fin.succAbove_cycleRange]

/-- **Expansion along the first column.** -/
theorem permanent_succ_column_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  calc A.permanent
      = ∑ x : Fin (n + 1) × Perm (Fin n), ∏ j, A (Perm.decomposeFin.symm x j) j :=
        (Perm.decomposeFin.symm.sum_comp fun σ : Perm (Fin (n + 1)) => ∏ j, A (σ j) j).symm
    _ = ∑ p : Fin (n + 1), ∑ e : Perm (Fin n), ∏ j, A (Perm.decomposeFin.symm (p, e) j) j :=
        Fintype.sum_prod_type _
    _ = ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent :=
        Finset.sum_congr rfl fun p _ => sum_decomposeFin_eq A p

/-- **Expansion along the first row.** The permanent of a matrix of size `n + 1` is the sum
over the entries of the first row of the entry times the permanent of the complementary
minor. -/
theorem permanent_succ_row_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ i, A 0 i * (A.submatrix Fin.succ i.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.permanent_transpose (A.submatrix Fin.succ i.succAbove)]
  rfl

/-- The permanent of the empty matrix is `1`. -/
theorem permanent_fin_zero (A : Matrix (Fin 0) (Fin 0) R) : A.permanent = 1 :=
  Matrix.permanent_isEmpty

/-- The permanent of a matrix of size `1` is its entry. -/
theorem permanent_fin_one (A : Matrix (Fin 1) (Fin 1) R) : A.permanent = A 0 0 :=
  Matrix.permanent_unique A

/-- The permanent of a matrix of size `2`. -/
theorem permanent_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [permanent_succ_row_zero, Fin.sum_univ_two, permanent_fin_one, permanent_fin_one]
  rfl

end Laplace

variable {F : Type} [Field F]

/-! ### The curve through the minors -/

/-- Two different polynomials of degree at most `d` agree at no more than `d` points. -/
theorem card_eval_eq_le [Fintype F] {p q : F[X]} {d : ℕ} (hne : p ≠ q)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    [DecidablePred fun x : F => p.eval x = q.eval x] :
    (univ.filter fun x : F => p.eval x = q.eval x).card ≤ d := by
  classical
  have hne' : p - q ≠ 0 := sub_ne_zero.mpr hne
  calc (univ.filter fun x : F => p.eval x = q.eval x).card
      ≤ (p - q).roots.toFinset.card := Finset.card_le_card (by
        intro x hx
        rw [Multiset.mem_toFinset, mem_roots hne', IsRoot.def, eval_sub, sub_eq_zero]
        exact (Finset.mem_filter.mp hx).2)
    _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ max p.natDegree q.natDegree := natDegree_sub_le p q
    _ ≤ d := max_le hp hq

/-- The permanent of a matrix of polynomials of degree at most `d` has degree at most `d`
times the size of the matrix. -/
theorem natDegree_permanent_le {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m F[X])
    {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.permanent.natDegree ≤ Fintype.card m * d := by
  unfold Matrix.permanent
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (∏ i, M (σ i) i).natDegree
      ≤ ∑ i : m, (M (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : m, d := by exact Finset.sum_le_sum fun i _ => h (σ i) i
    _ = Fintype.card m * d := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The interpolation points `t 0, …, t n` used for matrices of size `n + 1`. -/
abbrev nodes (t : ℕ → F) (n : ℕ) : Fin (n + 1) → F := fun i => t i

omit [Field F] in
theorem nodes_injective {t : ℕ → F} {n : ℕ} (ht : Set.InjOn t (Set.Iio (n + 1))) :
    Function.Injective (nodes t n) :=
  fun i j h => Fin.ext (ht (Set.mem_Iio.mpr i.2) (Set.mem_Iio.mpr j.2) h)

/-- The matrix of polynomials of degree at most `n` whose value at the point `t i` is the
`i`-th minor of `A` along the first row: entrywise Lagrange interpolation. -/
noncomputable def curvePoly (t : ℕ → F) {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    Matrix (Fin n) (Fin n) F[X] :=
  Matrix.of fun j k =>
    Lagrange.interpolate Finset.univ (nodes t n) fun i => A j.succ (i.succAbove k)

/-- The matrix `D A s` of size `n`: the curve through the `n + 1` minors of `A`, at the
parameter `s`. -/
noncomputable def curve (t : ℕ → F) {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (s : F) : Matrix (Fin n) (Fin n) F :=
  (curvePoly t A).map (Polynomial.eval s)

/-- At the point `t i` the curve passes through the `i`-th minor. -/
theorem curve_node {t : ℕ → F} {n : ℕ} (ht : Function.Injective (nodes t n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (i : Fin (n + 1)) :
    curve t A (t i) = A.submatrix Fin.succ i.succAbove := by
  ext j k
  exact Lagrange.eval_interpolate_at_node _ ht.injOn (Finset.mem_univ i)

theorem natDegree_curvePoly_le {t : ℕ → F} {n : ℕ} (ht : Function.Injective (nodes t n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (j k : Fin n) :
    (curvePoly t A j k).natDegree ≤ n := by
  refine natDegree_le_of_degree_le ?_
  have h := Lagrange.degree_interpolate_le (s := Finset.univ) (v := nodes t n)
    (fun i => A j.succ (i.succAbove k)) ht.injOn
  rwa [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h

/-- The polynomial the honest prover sends: `s ↦ permanent (D A s)`. -/
noncomputable def gPoly (t : ℕ → F) {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    F[X] :=
  (curvePoly t A).permanent

theorem eval_gPoly (t : ℕ → F) {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (s : F) :
    (gPoly t A).eval s = (curve t A s).permanent :=
  map_permanent (Polynomial.evalRingHom s) (curvePoly t A)

/-- The honest polynomial has degree at most `n * n`. -/
theorem natDegree_gPoly_le {t : ℕ → F} {n : ℕ} (ht : Function.Injective (nodes t n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : (gPoly t A).natDegree ≤ n * n := by
  have h := natDegree_permanent_le (curvePoly t A) (natDegree_curvePoly_le ht A)
  rwa [Fintype.card_fin] at h

/-! ### One round -/

/-- **The honest polynomial passes the check of the round** for the true value of the
permanent: this is the expansion along the first row. -/
theorem check_gPoly {t : ℕ → F} {n : ℕ} (ht : Function.Injective (nodes t n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    ∑ i : Fin (n + 1), A 0 i * (gPoly t A).eval (t i) = A.permanent := by
  rw [permanent_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_gPoly, curve_node ht]

/-- **One round is sound.** If the claim `permanent A = v` is false and the prover's
polynomial `g` of degree at most `n * n` passes the check, then the next claim
`permanent (D A r) = g.eval r` is true for at most `n * n` challenges `r`. -/
theorem round_sound [Fintype F] {t : ℕ → F} {n : ℕ} (ht : Function.Injective (nodes t n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) {v : F} (hv : v ≠ A.permanent) {g : F[X]}
    (hg : g.natDegree ≤ n * n) (hcheck : ∑ i : Fin (n + 1), A 0 i * g.eval (t i) = v)
    [DecidablePred fun r : F => (curve t A r).permanent = g.eval r] :
    (univ.filter fun r : F => (curve t A r).permanent = g.eval r).card ≤ n * n := by
  classical
  have hne : gPoly t A ≠ g := by
    intro h
    rw [← h] at hcheck
    exact hv (hcheck.symm.trans (check_gPoly ht A))
  have h := card_eval_eq_le hne (natDegree_gPoly_le ht A) hg
  simp only [eval_gPoly] at h
  convert h

/-! ### The protocol -/

/-- The verifier's decision for the claim `permanent A = v`, against the prover `P`, with
the challenges `r`; one round per row of the matrix. In a round with a matrix of size
`n + 1` the prover's polynomial `g` must have degree at most `n * n` and satisfy
`∑ i, A 0 i * g (t i) = v`; the next claim is `permanent (D A r) = g r` for the challenge
`r`. For the empty matrix the verifier computes the permanent (which is `1`) itself. -/
def accepts (t : ℕ → F) :
    ∀ {n : ℕ}, Prover F n → Matrix (Fin n) (Fin n) F → F → (Fin n → F) → Prop
  | 0, .done, A, v, _ => A.permanent = v
  | n + 1, .round g next, A, v, r =>
      g.natDegree ≤ n * n ∧ ∑ i : Fin (n + 1), A 0 i * g.eval (t i) = v ∧
        accepts t (next (r 0)) (curve t A (r 0)) (g.eval (r 0)) (Fin.tail r)

theorem accepts_done (t : ℕ → F) (A : Matrix (Fin 0) (Fin 0) F) (v : F) (r : Fin 0 → F) :
    accepts t Prover.done A v r ↔ A.permanent = v :=
  Iff.rfl

theorem accepts_round (t : ℕ → F) {n : ℕ} (g : F[X]) (next : F → Prover F n)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (v : F) (r : Fin (n + 1) → F) :
    accepts t (Prover.round g next) A v r ↔
      g.natDegree ≤ n * n ∧ ∑ i : Fin (n + 1), A 0 i * g.eval (t i) = v ∧
        accepts t (next (r 0)) (curve t A (r 0)) (g.eval (r 0)) (Fin.tail r) :=
  Iff.rfl

/-- The honest prover sends the polynomials `s ↦ permanent (D A s)`. -/
noncomputable def honest (t : ℕ → F) : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) F → Prover F n
  | 0, _ => .done
  | _ + 1, A => .round (gPoly t A) fun r => honest t (curve t A r)

/-- **Completeness.** The honest prover is accepted for the true value of the permanent,
for all challenges. -/
theorem completeness (t : ℕ → F) : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) F),
    Set.InjOn t (Set.Iio n) → ∀ r : Fin n → F, accepts t (honest t A) A A.permanent r := by
  intro n
  induction n with
  | zero =>
    intro A _ r
    exact rfl
  | succ n ih =>
    intro A ht r
    have htn : Function.Injective (nodes t n) := nodes_injective ht
    refine (accepts_round t _ _ A _ r).mpr ⟨natDegree_gPoly_le htn A, check_gPoly htn A, ?_⟩
    rw [eval_gPoly]
    exact ih _ (ht.mono (Set.Iio_subset_Iio (Nat.le_succ n))) _

open Classical in
/-- The number of challenge vectors for which the verifier accepts. -/
noncomputable def count [Fintype F] (t : ℕ → F) {n : ℕ} (P : Prover F n)
    (A : Matrix (Fin n) (Fin n) F) (v : F) : ℕ :=
  (univ.filter fun r : Fin n → F => accepts t P A v r).card

/-- The sum of the degree bounds of the rounds: `0² + 1² + … + (n - 1)²`. -/
def sumSq (n : ℕ) : ℕ := ∑ k ∈ range n, k ^ 2

theorem sumSq_succ (n : ℕ) : sumSq (n + 1) = sumSq n + n ^ 2 :=
  Finset.sum_range_succ _ _

theorem six_mul_sumSq_succ (n : ℕ) : 6 * sumSq (n + 1) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [sumSq]
  | succ n ih =>
    rw [sumSq_succ, mul_add, ih]
    ring

theorem three_mul_sumSq_le (n : ℕ) : 3 * sumSq n ≤ n ^ 3 := by
  induction n with
  | zero => simp [sumSq]
  | succ n ih =>
    have h : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    rw [sumSq_succ, mul_add, h]
    linarith

open Classical in
/-- **Soundness.** If `permanent A ≠ v`, then whatever the prover does, the verifier
accepts for at most `(0² + … + (n - 1)²) * |F| ^ (n - 1)` of the `|F| ^ n` challenge
vectors. -/
theorem soundness [Fintype F] (t : ℕ → F) :
    ∀ {n : ℕ} (P : Prover F n) (A : Matrix (Fin n) (Fin n) F) (v : F),
      Set.InjOn t (Set.Iio n) → v ≠ A.permanent →
      count t P A v * Fintype.card F ≤ sumSq n * Fintype.card F ^ n := by
  intro n
  induction n with
  | zero =>
    intro P A v _ hv
    cases P
    have hno : ∀ r : Fin 0 → F, ¬ accepts t Prover.done A v r := fun r h => hv h.symm
    unfold count
    rw [Finset.filter_false_of_mem fun r _ => hno r]
    simp
  | succ n ih =>
    intro P A v ht hv
    cases P with
    | round g next =>
      have htn : Function.Injective (nodes t n) := nodes_injective ht
      have ht' : Set.InjOn t (Set.Iio n) := ht.mono (Set.Iio_subset_Iio (Nat.le_succ n))
      by_cases hp : g.natDegree ≤ n * n ∧ ∑ i : Fin (n + 1), A 0 i * g.eval (t i) = v
      · have hbad : (univ.filter fun x : F => (curve t A x).permanent = g.eval x).card ≤
            n * n := round_sound htn A hv hp.1 hp.2
        have hcount : count t (Prover.round g next) A v ≤
            ∑ x : F, count t (next x) (curve t A x) (g.eval x) :=
          SumCheck.card_cons_le _
            (fun x r' => accepts t (next x) (curve t A x) (g.eval x) r')
            fun r hr => ((accepts_round t g next A v r).mp hr).2.2
        have hgood : ∀ x : F, ¬ (curve t A x).permanent = g.eval x →
            count t (next x) (curve t A x) (g.eval x) * Fintype.card F ≤
              sumSq n * Fintype.card F ^ n :=
          fun x hx => ih (next x) _ _ ht' fun h => hx h.symm
        have hall : ∀ x : F,
            count t (next x) (curve t A x) (g.eval x) * Fintype.card F ≤
              Fintype.card F ^ (n + 1) := by
          intro x
          rw [pow_succ]
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        calc count t (Prover.round g next) A v * Fintype.card F
            ≤ (∑ x : F, count t (next x) (curve t A x) (g.eval x)) * Fintype.card F :=
              Nat.mul_le_mul_right _ hcount
          _ = ∑ x : F, count t (next x) (curve t A x) (g.eval x) * Fintype.card F :=
              Finset.sum_mul _ _ _
          _ = (∑ x ∈ univ.filter (fun x : F => (curve t A x).permanent = g.eval x),
                count t (next x) (curve t A x) (g.eval x) * Fintype.card F) +
              ∑ x ∈ univ.filter (fun x : F => ¬ (curve t A x).permanent = g.eval x),
                count t (next x) (curve t A x) (g.eval x) * Fintype.card F :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          _ ≤ (univ.filter fun x : F => (curve t A x).permanent = g.eval x).card •
                Fintype.card F ^ (n + 1) +
              (univ.filter fun x : F => ¬ (curve t A x).permanent = g.eval x).card •
                (sumSq n * Fintype.card F ^ n) :=
              Nat.add_le_add (Finset.sum_le_card_nsmul _ _ _ fun x _ => hall x)
                (Finset.sum_le_card_nsmul _ _ _ fun x hx =>
                  hgood x (Finset.mem_filter.mp hx).2)
          _ ≤ n * n * Fintype.card F ^ (n + 1) +
                Fintype.card F * (sumSq n * Fintype.card F ^ n) := by
              rw [smul_eq_mul, smul_eq_mul]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ hbad)
                (Nat.mul_le_mul_right _
                  ((Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)))
          _ = sumSq (n + 1) * Fintype.card F ^ (n + 1) := by
              rw [sumSq_succ]
              ring
      · have hno : ∀ r : Fin (n + 1) → F, ¬ accepts t (Prover.round g next) A v r :=
          fun r h => hp ⟨((accepts_round t g next A v r).mp h).1,
            ((accepts_round t g next A v r).mp h).2.1⟩
        unfold count
        rw [Finset.filter_false_of_mem fun r _ => hno r]
        simp

/-- A weaker and simpler bound: at most `n ^ 3 * |F| ^ (n - 1)` accepting challenge
vectors, so a false claim survives with probability at most `n ^ 3 / |F|`. -/
theorem soundness_cube [Fintype F] (t : ℕ → F) {n : ℕ} (P : Prover F n)
    (A : Matrix (Fin n) (Fin n) F) (v : F) (ht : Set.InjOn t (Set.Iio n))
    (hv : v ≠ A.permanent) :
    count t P A v * Fintype.card F ≤ n ^ 3 * Fintype.card F ^ n :=
  (soundness t P A v ht hv).trans (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (three_mul_sumSq_le n)))

/-- Over a field with at least `n ^ 3` elements, a false claim is accepted for at most one
third of the challenge vectors. -/
theorem soundness_third [Fintype F] (t : ℕ → F) {n : ℕ} (P : Prover F n)
    (A : Matrix (Fin n) (Fin n) F) (v : F) (ht : Set.InjOn t (Set.Iio n))
    (hv : v ≠ A.permanent) (hF : n ^ 3 ≤ Fintype.card F) :
    3 * count t P A v ≤ Fintype.card F ^ n := by
  have h := soundness t P A v ht hv
  have h1 : 3 * sumSq n * Fintype.card F ^ n ≤ Fintype.card F * Fintype.card F ^ n :=
    Nat.mul_le_mul_right _ ((three_mul_sumSq_le n).trans hF)
  by_contra hcon
  have h2 : Fintype.card F * Fintype.card F ^ n < Fintype.card F * (3 * count t P A v) :=
    mul_lt_mul_of_pos_left (Nat.lt_of_not_le hcon) Fintype.card_pos
  nlinarith [h, h1, h2]

/-- A field with at least `n` elements has interpolation points for matrices of size
`n`. -/
theorem exists_nodes [Fintype F] (n : ℕ) (hF : n ≤ Fintype.card F) :
    ∃ t : ℕ → F, Set.InjOn t (Set.Iio n) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := F)
    (by rwa [Fintype.card_fin])
  refine ⟨fun i => if h : i < n then e ⟨i, h⟩ else 0, fun i hi j hj hij => ?_⟩
  rw [Set.mem_Iio] at hi hj
  simp only [hi, hj, ↓reduceDIte] at hij
  exact congrArg Fin.val (e.injective hij)

/-- **The interactive proof for the permanent.** With distinct interpolation points
`t 0, …, t (n - 1)`: the honest prover is always accepted for the true value of the
permanent, and for every other value `v` every prover is accepted for at most
`(0² + … + (n - 1)²) * |F| ^ (n - 1)` of the `|F| ^ n` challenge vectors. -/
theorem protocol [Fintype F] (t : ℕ → F) {n : ℕ} (ht : Set.InjOn t (Set.Iio n))
    (A : Matrix (Fin n) (Fin n) F) :
    (∀ r, accepts t (honest t A) A A.permanent r) ∧
    ∀ v : F, v ≠ A.permanent → ∀ P : Prover F n,
      count t P A v * Fintype.card F ≤ sumSq n * Fintype.card F ^ n :=
  ⟨completeness t A ht, fun v hv P => soundness t P A v ht hv⟩

/-- Over a field with at least `n ^ 3` elements there are interpolation points for which
the protocol has perfect completeness and soundness error at most `1 / 3`. -/
theorem protocol_third [Fintype F] {n : ℕ} (hF : n ^ 3 ≤ Fintype.card F) :
    ∃ t : ℕ → F, ∀ A : Matrix (Fin n) (Fin n) F,
      (∀ r, accepts t (honest t A) A A.permanent r) ∧
      ∀ v : F, v ≠ A.permanent → ∀ P : Prover F n,
        3 * count t P A v ≤ Fintype.card F ^ n := by
  obtain ⟨t, ht⟩ := exists_nodes (F := F) n ((Nat.le_self_pow (by norm_num) n).trans hF)
  exact ⟨t, fun A => ⟨completeness t A ht, fun v hv P => soundness_third t P A v ht hv hF⟩⟩

/-! ### Prime fields -/

/-- The interpolation points `0, 1, 2, …` of `ZMod p`. -/
def natNodes (p : ℕ) : ℕ → ZMod p := fun i => (i : ZMod p)

theorem natNodes_injOn {p n : ℕ} (h : n ≤ p) : Set.InjOn (natNodes p) (Set.Iio n) := by
  intro i hi j hj hij
  rw [Set.mem_Iio] at hi hj
  have hmod := (ZMod.natCast_eq_natCast_iff' i j p).mp hij
  rwa [Nat.mod_eq_of_lt (hi.trans_le h), Nat.mod_eq_of_lt (hj.trans_le h)] at hmod

/-- **The protocol over a prime field.** Over `ZMod p` with `n ^ 3 ≤ p` and the
interpolation points `0, 1, …, n - 1`: the honest prover is always accepted for the true
value of the permanent, and every other value is accepted for at most one third of the
`p ^ n` challenge vectors, whatever the prover does. -/
theorem protocol_zmod (p : ℕ) [Fact p.Prime] {n : ℕ} (hp : n ^ 3 ≤ p)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    (∀ r, accepts (natNodes p) (honest (natNodes p) A) A A.permanent r) ∧
    ∀ v : ZMod p, v ≠ A.permanent → ∀ P : Prover (ZMod p) n,
      3 * count (natNodes p) P A v ≤ p ^ n := by
  have ht : Set.InjOn (natNodes p) (Set.Iio n) :=
    natNodes_injOn ((Nat.le_self_pow (by norm_num) n).trans hp)
  refine ⟨completeness _ A ht, fun v hv P => ?_⟩
  have h := soundness_third (natNodes p) P A v ht hv (by rwa [ZMod.card])
  rwa [ZMod.card] at h

/-- A prime that is large enough for `protocol_zmod`, and not much larger. -/
theorem exists_prime (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ 2 * n ^ 3 + 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 3 := ⟨_, rfl⟩
  rw [← hN]
  by_cases h0 : N = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul N h0
    exact ⟨p, hp, h1.le, by omega⟩

/-! ### Counting perfect matchings -/

/-- The matrix with the entry `1` where the relation `E` holds and `0` elsewhere: the
biadjacency matrix of a bipartite graph with `n` vertices on each side. -/
def adj (R : Type*) [Zero R] [One R] {n : ℕ} (E : Fin n → Fin n → Prop)
    [∀ i j, Decidable (E i j)] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if E i j then 1 else 0

/-- The number of perfect matchings: the permutations `σ` with `E i (σ i)` for all `i`. -/
def numMatchings {n : ℕ} (E : Fin n → Fin n → Prop) [∀ i j, Decidable (E i j)] : ℕ :=
  (univ.filter fun σ : Perm (Fin n) => ∀ i, E i (σ i)).card

/-- **The permanent of a 0/1 matrix counts perfect matchings**, in every commutative
semiring. -/
theorem permanent_adj (R : Type*) [CommSemiring R] {n : ℕ} (E : Fin n → Fin n → Prop)
    [∀ i j, Decidable (E i j)] : (adj R E).permanent = (numMatchings E : R) := by
  rw [← Matrix.permanent_transpose]
  unfold Matrix.permanent numMatchings
  simp only [Matrix.transpose_apply, adj, Matrix.of_apply, Fintype.prod_ite_zero,
    Finset.prod_const_one]
  rw [Finset.sum_boole]

theorem numMatchings_le {n : ℕ} (E : Fin n → Fin n → Prop) [∀ i j, Decidable (E i j)] :
    numMatchings E ≤ n.factorial := by
  unfold numMatchings
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **An interactive proof for the number of perfect matchings.** Let `p` be a prime with
`n ^ 3 ≤ p` and `n ! < p`. For the claim "the bipartite graph `E` has exactly `K` perfect
matchings", run the protocol for the permanent of the biadjacency matrix over `ZMod p`. If
`K` is the true number, the honest prover is always accepted; for every other `K < p`,
every prover is accepted for at most one third of the challenge vectors. -/
theorem matching_protocol (p : ℕ) [Fact p.Prime] {n : ℕ} (hp : n ^ 3 ≤ p)
    (hpf : n.factorial < p) (E : Fin n → Fin n → Prop) [∀ i j, Decidable (E i j)] :
    (∀ r, accepts (natNodes p) (honest (natNodes p) (adj (ZMod p) E)) (adj (ZMod p) E)
      (numMatchings E : ZMod p) r) ∧
    ∀ K : ℕ, K < p → K ≠ numMatchings E → ∀ P : Prover (ZMod p) n,
      3 * count (natNodes p) P (adj (ZMod p) E) (K : ZMod p) ≤ p ^ n := by
  obtain ⟨hc, hs⟩ := protocol_zmod p hp (adj (ZMod p) E)
  refine ⟨fun r => ?_, fun K hK hne P => hs _ (fun h => hne ?_) P⟩
  · rw [← permanent_adj]
    exact hc r
  · rw [permanent_adj] at h
    have hmod := (ZMod.natCast_eq_natCast_iff' K (numMatchings E) p).mp h
    rwa [Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt ((numMatchings_le E).trans_lt hpf)] at hmod

/-- Primes as in `matching_protocol` exist. -/
theorem exists_prime_matching (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ n.factorial < p := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max (n ^ 3) (n.factorial + 1))
  exact ⟨p, hp2, (le_max_left _ _).trans hp1, (le_max_right _ _).trans hp1⟩

end PvsNP.PermIP
