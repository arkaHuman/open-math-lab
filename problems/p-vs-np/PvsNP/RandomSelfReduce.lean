import Mathlib

/-!
# Random self-reduction for low-degree polynomials and the permanent

A function that is a polynomial of low degree along every line can be computed at every
input from an oracle that is right at most inputs (Lipton; Beaver and Feigenbaum). To find
`P x`, choose a random direction `y`, ask the oracle for its values at the `d + 1` points
`x + t i • y` of the line through `x`, where the `t i` are fixed distinct nonzero field
elements, interpolate, and take the value of the interpolating polynomial at `0`
(`decode`). Each single query is uniformly distributed, so it is likely that all of them
avoid the inputs where the oracle is wrong.

The setting: `F` is a field, `M` a module over `F` (the functions `ι → F`, or the square
matrices), and `P : M → F` satisfies `LineDeg d P`: for all `x y` there is a polynomial `q`
in one variable of degree at most `d` with `q.eval t = P (x + t • y)` for all `t`.

* `decode_eq`: if the oracle is right at the `d + 1` queries, then `decode t O x y = P x`,
  by the uniqueness of Lagrange interpolation. `decode_congr`: the decoder depends on the
  oracle only through these `d + 1` values.
* `card_line_mem`: for `c ≠ 0` and a fixed `x`, the point `x + c • y` lies in a set `Bad`
  for exactly `#Bad` directions `y`, because `y ↦ x + c • y` is a bijection.
* `card_decode_ne_le`: if the oracle is right outside `Bad`, then for every `x` the decoder
  is wrong for at most `(d + 1) * #Bad` directions `y`.
* `decode_wrong_le_third`, `decode_right_ge_two_thirds`: if `3 * (d + 1) * #Bad ≤ |M|`,
  then for every `x` the decoder is wrong for at most one third of the directions, and
  right for at least two thirds. `rsr_exists` also chooses the interpolation points, which
  is possible when `d + 1 < |F|` (`exists_nodes`).
* `lineDeg_eval`: the evaluation of an `MvPolynomial` of total degree `d` satisfies
  `LineDeg d`. `lineDeg_eval_of_degreeOf`: degree at most `k` in each of `n` variables gives
  `LineDeg (n * k)`. `mvPolynomial_rsr`: the reduction for polynomials, with
  `|M| = |F| ^ |ι|`.
* `lineDeg_permanent`: the permanent of `n × n` matrices satisfies `LineDeg n`.
  `permanent_rsr`, `permanent_rsr_two_thirds`, `permanent_rsr_exists`: over a field with
  more than `n + 1` elements, an oracle that gives the permanent of all but a
  `1 / (3 (n + 1))` fraction of the matrices yields, for every matrix `A`, the permanent of
  `A` for at least two thirds of the choices of `B`.
* `lineDeg_det`, `det_rsr`: the same for the determinant.

## What is not here

This is the algebraic core of random self-reducibility only. Read in the other direction it
says: if the permanent cannot be computed by a randomized procedure at every matrix, then
no procedure with comparable resources computes it correctly on a `1 - 1 / (3 (n + 1))`
fraction of the matrices. That worst-case hardness is an assumption and is not proved here.
The `#P`-hardness of the permanent is not formalized, running times are not measured (the
decoder is a function, not a machine), and the amplification of the success probability
`2/3` by repetition is not included. Nothing in this file says anything about `P` versus
`NP` by itself.
-/

namespace PvsNP.RSR

open Polynomial Finset

variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [Module F M]

/-! ### Functions of low degree along lines -/

/-- Along every line `t ↦ x + t • y` the function `P` is a polynomial of degree at most
`d`. -/
def LineDeg (d : ℕ) (P : M → F) : Prop :=
  ∀ x y : M, ∃ q : F[X], q.natDegree ≤ d ∧ ∀ t : F, q.eval t = P (x + t • y)

theorem LineDeg.mono {d d' : ℕ} {P : M → F} (hP : LineDeg d P) (hdd : d ≤ d') :
    LineDeg d' P := fun x y =>
  let ⟨q, hq1, hq2⟩ := hP x y
  ⟨q, hq1.trans hdd, hq2⟩

/-! ### The decoder -/

/-- The decoder. It asks the oracle `O` for its values at the `d + 1` points `x + t i • y`
of the line through `x` with direction `y`, interpolates them by a polynomial of degree at
most `d`, and returns the value of this polynomial at `0`. -/
noncomputable def decode {d : ℕ} (t : Fin (d + 1) → F) (O : M → F) (x y : M) : F :=
  (Lagrange.interpolate Finset.univ t fun i => O (x + t i • y)).eval 0

/-- The decoder uses the oracle only at the `d + 1` points `x + t i • y`. -/
theorem decode_congr {d : ℕ} (t : Fin (d + 1) → F) (O O' : M → F) (x y : M)
    (h : ∀ i, O (x + t i • y) = O' (x + t i • y)) : decode t O x y = decode t O' x y := by
  unfold decode
  rw [funext h]

/-- **The decoder is right when all its queries are answered correctly.** -/
theorem decode_eq {d : ℕ} {P : M → F} (hP : LineDeg d P) {t : Fin (d + 1) → F}
    (ht : Function.Injective t) (O : M → F) (x y : M)
    (hO : ∀ i, O (x + t i • y) = P (x + t i • y)) : decode t O x y = P x := by
  obtain ⟨q, hq1, hq2⟩ := hP x y
  have hdeg : q.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hq1)
  have hq : q = Lagrange.interpolate Finset.univ t fun i => O (x + t i • y) :=
    Lagrange.eq_interpolate_of_eval_eq _ ht.injOn hdeg fun i _ => by rw [hq2, hO]
  unfold decode
  rw [← hq, hq2, zero_smul, add_zero]

/-- With the function itself as oracle, the decoder is always right. -/
theorem decode_self {d : ℕ} {P : M → F} (hP : LineDeg d P) {t : Fin (d + 1) → F}
    (ht : Function.Injective t) (x y : M) : decode t P x y = P x :=
  decode_eq hP ht P x y fun _ => rfl

/-- The same with a set `Bad` outside of which the oracle is right. -/
theorem decode_eq_of_notMem {d : ℕ} {P : M → F} (hP : LineDeg d P) {t : Fin (d + 1) → F}
    (ht : Function.Injective t) (O : M → F) (Bad : Finset M)
    (hO : ∀ z, z ∉ Bad → O z = P z) (x y : M) (hy : ∀ i, x + t i • y ∉ Bad) :
    decode t O x y = P x :=
  decode_eq hP ht O x y fun i => hO _ (hy i)

/-! ### Counting the bad directions -/

/-- For `c ≠ 0`, the map `y ↦ x + c • y` is a bijection. -/
theorem bijective_line (x : M) {c : F} (hc : c ≠ 0) :
    Function.Bijective fun y : M => x + c • y := by
  refine ⟨fun y y' h => ?_, fun z => ⟨c⁻¹ • (z - x), ?_⟩⟩
  · have h' : c • y = c • y' := add_left_cancel h
    calc y = c⁻¹ • c • y := (inv_smul_smul₀ hc y).symm
      _ = c⁻¹ • c • y' := by rw [h']
      _ = y' := inv_smul_smul₀ hc y'
  · show x + c • c⁻¹ • (z - x) = z
    rw [smul_inv_smul₀ hc]
    abel

/-- So each single query of the decoder is uniformly distributed: it falls into `Bad` for
exactly `#Bad` directions `y`. -/
theorem card_line_mem [Fintype M] [DecidableEq M] (Bad : Finset M) (x : M) {c : F}
    (hc : c ≠ 0) : (univ.filter fun y : M => x + c • y ∈ Bad).card = Bad.card :=
  Finset.card_bijective (fun y : M => x + c • y) (bijective_line x hc) fun y => by simp

/-- **Counting.** If the oracle is right outside `Bad`, then for every `x` the decoder is
wrong for at most `(d + 1) * #Bad` directions `y`. -/
theorem card_decode_ne_le [Fintype M] [DecidableEq F] {d : ℕ} {P : M → F}
    (hP : LineDeg d P) {t : Fin (d + 1) → F} (ht : Function.Injective t)
    (ht0 : ∀ i, t i ≠ 0) (O : M → F) (Bad : Finset M) (hO : ∀ z, z ∉ Bad → O z = P z)
    (x : M) :
    (univ.filter fun y : M => decode t O x y ≠ P x).card ≤ (d + 1) * Bad.card := by
  classical
  calc (univ.filter fun y : M => decode t O x y ≠ P x).card
      ≤ ((univ : Finset (Fin (d + 1))).biUnion fun i =>
          univ.filter fun y : M => x + t i • y ∈ Bad).card := Finset.card_le_card (by
        intro y hy
        by_contra hcon
        have hall : ∀ i, x + t i • y ∉ Bad := fun i hi =>
          hcon (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
        exact (mem_filter.mp hy).2 (decode_eq_of_notMem hP ht O Bad hO x y hall))
    _ ≤ ∑ i : Fin (d + 1), (univ.filter fun y : M => x + t i • y ∈ Bad).card :=
        Finset.card_biUnion_le
    _ = ∑ _i : Fin (d + 1), Bad.card :=
        Finset.sum_congr rfl fun i _ => card_line_mem Bad x (ht0 i)
    _ = (d + 1) * Bad.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The same with the exact set of inputs where the oracle is wrong. -/
theorem card_decode_ne_le_errors [Fintype M] [DecidableEq F] {d : ℕ} {P : M → F}
    (hP : LineDeg d P) {t : Fin (d + 1) → F} (ht : Function.Injective t)
    (ht0 : ∀ i, t i ≠ 0) (O : M → F) (x : M) :
    (univ.filter fun y : M => decode t O x y ≠ P x).card ≤
      (d + 1) * (univ.filter fun z : M => O z ≠ P z).card :=
  card_decode_ne_le hP ht ht0 O _ (fun z hz => by
    by_contra hne
    exact hz (mem_filter.mpr ⟨mem_univ _, hne⟩)) x

/-- **Worst case from average case.** If the oracle is wrong on at most a `1 / (3 (d + 1))`
fraction of the inputs, then for every input `x` the decoder is wrong for at most one third
of the directions `y`. -/
theorem decode_wrong_le_third [Fintype M] [DecidableEq F] {d : ℕ} {P : M → F}
    (hP : LineDeg d P) {t : Fin (d + 1) → F} (ht : Function.Injective t)
    (ht0 : ∀ i, t i ≠ 0) (O : M → F) (Bad : Finset M) (hO : ∀ z, z ∉ Bad → O z = P z)
    (hBad : 3 * (d + 1) * Bad.card ≤ Fintype.card M) (x : M) :
    3 * (univ.filter fun y : M => decode t O x y ≠ P x).card ≤ Fintype.card M := by
  have h := card_decode_ne_le hP ht ht0 O Bad hO x
  calc 3 * (univ.filter fun y : M => decode t O x y ≠ P x).card
      ≤ 3 * ((d + 1) * Bad.card) := Nat.mul_le_mul_left 3 h
    _ = 3 * (d + 1) * Bad.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ Fintype.card M := hBad

/-- The same, counting the good directions: the decoder is right for at least two thirds
of the directions `y`. -/
theorem decode_right_ge_two_thirds [Fintype M] [DecidableEq F] {d : ℕ} {P : M → F}
    (hP : LineDeg d P) {t : Fin (d + 1) → F} (ht : Function.Injective t)
    (ht0 : ∀ i, t i ≠ 0) (O : M → F) (Bad : Finset M) (hO : ∀ z, z ∉ Bad → O z = P z)
    (hBad : 3 * (d + 1) * Bad.card ≤ Fintype.card M) (x : M) :
    2 * Fintype.card M ≤ 3 * (univ.filter fun y : M => decode t O x y = P x).card := by
  have h := decode_wrong_le_third hP ht ht0 O Bad hO hBad x
  have hsum : (univ.filter fun y : M => decode t O x y = P x).card +
      (univ.filter fun y : M => decode t O x y ≠ P x).card = Fintype.card M := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  omega

/-- A field with more than `d + 1` elements has `d + 1` distinct nonzero elements. -/
theorem exists_nodes [Fintype F] (d : ℕ) (hF : d + 1 < Fintype.card F) :
    ∃ t : Fin (d + 1) → F, Function.Injective t ∧ ∀ i, t i ≠ 0 := by
  classical
  have hs : d + 1 ≤ ((univ : Finset F).erase 0).card := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    omega
  refine ⟨fun i => ((((univ : Finset F).erase 0).equivFin.symm (Fin.castLE hs i) :
      ((univ : Finset F).erase 0)) : F), ?_, fun i => ?_⟩
  · exact Subtype.val_injective.comp
      ((Equiv.injective _).comp (Fin.castLE_injective hs))
  · exact (mem_erase.mp (((univ : Finset F).erase 0).equivFin.symm (Fin.castLE hs i)).2).1

/-- **Random self-reduction.** If `P` has degree at most `d` along every line and the field
has more than `d + 1` elements, there are `d + 1` interpolation points, fixed before the
oracle is given, such that: from any oracle that is right outside a set `Bad` with
`3 * (d + 1) * #Bad ≤ |M|`, the decoder gets `P x` at every `x` for at least two thirds of
the directions `y`. -/
theorem rsr_exists [Fintype F] [Fintype M] [DecidableEq F] {d : ℕ} {P : M → F}
    (hP : LineDeg d P) (hF : d + 1 < Fintype.card F) :
    ∃ t : Fin (d + 1) → F, ∀ (O : M → F) (Bad : Finset M), (∀ z, z ∉ Bad → O z = P z) →
      3 * (d + 1) * Bad.card ≤ Fintype.card M →
      ∀ x : M, 2 * Fintype.card M ≤ 3 * (univ.filter fun y : M => decode t O x y = P x).card := by
  obtain ⟨t, ht, ht0⟩ := exists_nodes d hF
  exact ⟨t, fun O Bad hO hBad x => decode_right_ge_two_thirds hP ht ht0 O Bad hO hBad x⟩

/-! ### Polynomials in several variables -/

/-- **Bridge lemma.** The evaluation of a polynomial in several variables has, along every
line, degree at most the total degree of the polynomial. -/
theorem lineDeg_eval {ι : Type} (p : MvPolynomial ι F) :
    LineDeg p.totalDegree fun x : ι → F => MvPolynomial.eval x p := by
  intro x y
  let s : ι → F[X] := fun j => C (y j) * X + C (x j)
  refine ⟨MvPolynomial.eval₂ C s p, ?_, fun t => ?_⟩
  · rw [MvPolynomial.eval₂_eq]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    calc (∏ j ∈ m.support, s j ^ m j).natDegree
        ≤ ∑ j ∈ m.support, (s j ^ m j).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum fun j _ =>
          natDegree_pow_le.trans
            ((Nat.mul_le_mul_left _ natDegree_linear_le).trans (le_of_eq (mul_one _)))
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  · have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) C s p
    have h1 : (Polynomial.evalRingHom t).comp C = RingHom.id F := RingHom.ext fun c => by simp
    have h2 : (Polynomial.evalRingHom t) ∘ s = x + t • y := by
      funext j
      simp only [Function.comp_apply, coe_evalRingHom, s, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, eval_add, eval_mul, eval_C, eval_X]
      ring
    rw [h1, h2, MvPolynomial.eval₂_id] at h
    exact h

/-- A polynomial of degree at most `k` in each of its variables has total degree at most
`k` times the number of variables. -/
theorem totalDegree_le_of_degreeOf {ι : Type} [Fintype ι] (p : MvPolynomial ι F) {k : ℕ}
    (hk : ∀ i, MvPolynomial.degreeOf i p ≤ k) : p.totalDegree ≤ Fintype.card ι * k := by
  refine Finset.sup_le fun m hm => ?_
  calc (m.sum fun _ e => e) = ∑ j ∈ m.support, m j := rfl
    _ ≤ ∑ _j ∈ m.support, k := Finset.sum_le_sum fun j _ =>
        (MvPolynomial.monomial_le_degreeOf j hm).trans (hk j)
    _ = m.support.card * k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card ι * k := Nat.mul_le_mul_right k (Finset.card_le_univ _)

/-- So a polynomial of degree at most `k` in each variable (such as the arithmetization of
a formula used in the sum-check protocol) has degree at most `|ι| * k` along every line. -/
theorem lineDeg_eval_of_degreeOf {ι : Type} [Fintype ι] (p : MvPolynomial ι F) {k : ℕ}
    (hk : ∀ i, MvPolynomial.degreeOf i p ≤ k) :
    LineDeg (Fintype.card ι * k) fun x : ι → F => MvPolynomial.eval x p :=
  (lineDeg_eval p).mono (totalDegree_le_of_degreeOf p hk)

/-- **Random self-reduction for polynomials.** Let `p` have total degree at most `d` and
let the oracle `O` give the values of `p` except on a set `Bad` with at most a
`1 / (3 (d + 1))` fraction of the `|F| ^ |ι|` inputs. Then for every input `x` the decoder
is wrong for at most one third of the directions `y`. -/
theorem mvPolynomial_rsr {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    (p : MvPolynomial ι F) {d : ℕ} (hd : p.totalDegree ≤ d) {t : Fin (d + 1) → F}
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) (O : (ι → F) → F)
    (Bad : Finset (ι → F)) (hO : ∀ z, z ∉ Bad → O z = MvPolynomial.eval z p)
    (hBad : 3 * (d + 1) * Bad.card ≤ Fintype.card F ^ Fintype.card ι) (x : ι → F) :
    3 * (univ.filter fun y : ι → F => decode t O x y ≠ MvPolynomial.eval x p).card ≤
      Fintype.card F ^ Fintype.card ι := by
  have hc : Fintype.card (ι → F) = Fintype.card F ^ Fintype.card ι := Fintype.card_fun
  rw [← hc] at hBad ⊢
  exact decode_wrong_le_third ((lineDeg_eval p).mono hd) ht ht0 O Bad hO hBad x

/-- The same, counting the good directions: at least two thirds. -/
theorem mvPolynomial_rsr_two_thirds {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype F]
    [DecidableEq F] (p : MvPolynomial ι F) {d : ℕ} (hd : p.totalDegree ≤ d)
    {t : Fin (d + 1) → F} (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (O : (ι → F) → F) (Bad : Finset (ι → F))
    (hO : ∀ z, z ∉ Bad → O z = MvPolynomial.eval z p)
    (hBad : 3 * (d + 1) * Bad.card ≤ Fintype.card F ^ Fintype.card ι) (x : ι → F) :
    2 * Fintype.card F ^ Fintype.card ι ≤
      3 * (univ.filter fun y : ι → F => decode t O x y = MvPolynomial.eval x p).card := by
  have hc : Fintype.card (ι → F) = Fintype.card F ^ Fintype.card ι := Fintype.card_fun
  rw [← hc] at hBad ⊢
  exact decode_right_ge_two_thirds ((lineDeg_eval p).mono hd) ht ht0 O Bad hO hBad x

/-! ### The permanent -/

/-- **The permanent has degree at most `n` along every line** of `n × n` matrices: it is a
sum over permutations of products of `n` entries, and each entry of `A + t • B` is a
polynomial of degree at most `1` in `t`. -/
theorem lineDeg_permanent {m : Type} [Fintype m] [DecidableEq m] :
    LineDeg (Fintype.card m) (Matrix.permanent : Matrix m m F → F) := by
  intro A B
  refine ⟨∑ σ : Equiv.Perm m, ∏ i, (C (B (σ i) i) * X + C (A (σ i) i)), ?_, fun t => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    calc (∏ i, (C (B (σ i) i) * X + C (A (σ i) i))).natDegree
        ≤ ∑ i : m, (C (B (σ i) i) * X + C (A (σ i) i)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : m, 1 := by exact Finset.sum_le_sum fun i _ => natDegree_linear_le
      _ = Fintype.card m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  · rw [eval_finsetSum]
    unfold Matrix.permanent
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_mul, eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

omit [Field F] in
/-- The number of `n × n` matrices over `F`. -/
theorem card_matrix [Fintype F] (n : ℕ) :
    Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Random self-reduction for the permanent.** Let the oracle `O` give the permanent of
`n × n` matrices over `F` except on a set `Bad` with at most a `1 / (3 (n + 1))` fraction of
the `|F| ^ (n * n)` matrices. Then for every matrix `A` the decoder, which asks the oracle
for the `n + 1` matrices `A + t i • B`, is wrong for at most one third of the matrices `B`. -/
theorem permanent_rsr [Fintype F] [DecidableEq F] {n : ℕ} {t : Fin (n + 1) → F}
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) (O : Matrix (Fin n) (Fin n) F → F)
    (Bad : Finset (Matrix (Fin n) (Fin n) F)) (hO : ∀ A, A ∉ Bad → O A = A.permanent)
    (hBad : 3 * (n + 1) * Bad.card ≤ Fintype.card F ^ (n * n))
    (A : Matrix (Fin n) (Fin n) F) :
    3 * (univ.filter fun B : Matrix (Fin n) (Fin n) F =>
      decode t O A B ≠ A.permanent).card ≤ Fintype.card F ^ (n * n) := by
  have hP : LineDeg n (Matrix.permanent : Matrix (Fin n) (Fin n) F → F) :=
    lineDeg_permanent.mono (le_of_eq (Fintype.card_fin n))
  rw [← card_matrix] at hBad ⊢
  exact decode_wrong_le_third hP ht ht0 O Bad hO hBad A

/-- The same, counting the good matrices `B`: at least two thirds. -/
theorem permanent_rsr_two_thirds [Fintype F] [DecidableEq F] {n : ℕ} {t : Fin (n + 1) → F}
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) (O : Matrix (Fin n) (Fin n) F → F)
    (Bad : Finset (Matrix (Fin n) (Fin n) F)) (hO : ∀ A, A ∉ Bad → O A = A.permanent)
    (hBad : 3 * (n + 1) * Bad.card ≤ Fintype.card F ^ (n * n))
    (A : Matrix (Fin n) (Fin n) F) :
    2 * Fintype.card F ^ (n * n) ≤ 3 * (univ.filter fun B : Matrix (Fin n) (Fin n) F =>
      decode t O A B = A.permanent).card := by
  have hP : LineDeg n (Matrix.permanent : Matrix (Fin n) (Fin n) F → F) :=
    lineDeg_permanent.mono (le_of_eq (Fintype.card_fin n))
  rw [← card_matrix] at hBad ⊢
  exact decode_right_ge_two_thirds hP ht ht0 O Bad hO hBad A

/-- **Worst case to average case for the permanent.** Over a field with more than `n + 1`
elements there are `n + 1` interpolation points, fixed before the oracle is given, such
that: from any oracle that is right on all but a `1 / (3 (n + 1))` fraction of the `n × n`
matrices, the decoder gets the permanent of every matrix `A` for at least two thirds of the
matrices `B`. -/
theorem permanent_rsr_exists [Fintype F] [DecidableEq F] {n : ℕ}
    (hF : n + 1 < Fintype.card F) :
    ∃ t : Fin (n + 1) → F, ∀ (O : Matrix (Fin n) (Fin n) F → F)
      (Bad : Finset (Matrix (Fin n) (Fin n) F)), (∀ A, A ∉ Bad → O A = A.permanent) →
      3 * (n + 1) * Bad.card ≤ Fintype.card F ^ (n * n) →
      ∀ A : Matrix (Fin n) (Fin n) F,
        2 * Fintype.card F ^ (n * n) ≤ 3 * (univ.filter fun B : Matrix (Fin n) (Fin n) F =>
          decode t O A B = A.permanent).card := by
  obtain ⟨t, ht, ht0⟩ := exists_nodes n hF
  exact ⟨t, fun O Bad hO hBad A => permanent_rsr_two_thirds ht ht0 O Bad hO hBad A⟩

/-! ### The determinant -/

/-- The determinant has degree at most `n` along every line of `n × n` matrices. -/
theorem lineDeg_det {m : Type} [Fintype m] [DecidableEq m] :
    LineDeg (Fintype.card m) (Matrix.det : Matrix m m F → F) := by
  intro A B
  refine ⟨Matrix.det ((X : F[X]) • B.map C + A.map C), natDegree_det_X_add_C_le B A,
    fun t => ?_⟩
  have h := RingHom.map_det (Polynomial.evalRingHom t) ((X : F[X]) • B.map C + A.map C)
  rw [coe_evalRingHom] at h
  rw [h]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, smul_eq_mul]
  ring

/-- Random self-reduction for the determinant, in the same form as for the permanent. -/
theorem det_rsr [Fintype F] [DecidableEq F] {n : ℕ} {t : Fin (n + 1) → F}
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) (O : Matrix (Fin n) (Fin n) F → F)
    (Bad : Finset (Matrix (Fin n) (Fin n) F)) (hO : ∀ A, A ∉ Bad → O A = A.det)
    (hBad : 3 * (n + 1) * Bad.card ≤ Fintype.card F ^ (n * n))
    (A : Matrix (Fin n) (Fin n) F) :
    3 * (univ.filter fun B : Matrix (Fin n) (Fin n) F =>
      decode t O A B ≠ A.det).card ≤ Fintype.card F ^ (n * n) := by
  have hP : LineDeg n (Matrix.det : Matrix (Fin n) (Fin n) F → F) :=
    lineDeg_det.mono (le_of_eq (Fintype.card_fin n))
  rw [← card_matrix] at hBad ⊢
  exact decode_wrong_le_third hP ht ht0 O Bad hO hBad A

end PvsNP.RSR
