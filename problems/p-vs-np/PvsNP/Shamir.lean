import Mathlib
import PvsNP.SumCheck
import PvsNP.SumCheckSAT

/-!
# Shamir's protocol for quantified Boolean formulas

The interactive protocol behind `PSPACE ⊆ IP` (Shamir, in the simplified form with
linearization operators due to Shen), as a generalization of the sum-check protocol of
`SumCheck.lean`, whose prover type `SumCheck.Prover` is used again here.

## Part 1: a protocol for operator expressions

A point is a function `a : V → F` into a field. Four operators act on a function `g` of the
point, each through one variable `i` (`applyOp`; `a[i := x]` is `Function.update a i x`):

* sum: `g (a[i := 0]) + g (a[i := 1])`,
* product: `g (a[i := 0]) * g (a[i := 1])`,
* coproduct: `1 - (1 - g (a[i := 0])) * (1 - g (a[i := 1]))`,
* linearization: `(1 - a i) * g (a[i := 0]) + a i * g (a[i := 1])`.

An expression is a list of operators applied to a base function (`value`). To convince a
verifier that an expression has the value `K` at a point `a`, the prover sends, for the
outermost operator, on the variable `i` say, a polynomial `p` in one variable, said to be
the inner expression at `a` with the variable `i` left free. The verifier checks the degree
of `p` and the equation of the operator (for a product: `p(0) * p(1) = K`), picks a random
`r`, and goes on with the claim that the inner expression has the value `p(r)` at
`a[i := r]`. After the last operator the verifier evaluates the base function once
(`accepts`).

* `completeness`: the honest prover is accepted for the true value, for all challenges.
* `soundness`: if `K` is not the true value, then whatever the prover does, the verifier
  accepts for at most `m * d * |F| ^ (m - 1)` of the `|F| ^ m` challenge vectors, where `m`
  is the number of operators and `d` the degree bound. So a false claim survives with
  probability at most `m * d / |F|`.

Both use the hypothesis `LowDeg`: for each operator, the inner expression is, in the
variable of the operator, a polynomial of degree at most `d`, whatever the values of the
other variables (`DegLE`). The proof of soundness is the one of the sum-check protocol: if
the prover's `p` is the true polynomial, the equation of the operator fails; otherwise `p`
agrees with the true polynomial at no more than `d` points, and for every other challenge
the next claim is false again.

The sum-check protocol is the case of sum operators: `value_sums_finRange` says that
summing over all variables gives `SumCheck.cubeSum`, and `sumcheck_protocol` gives back
completeness and the soundness bound `n * d / |F|` for polynomials of degree at most `d` in
each variable.

## Part 2: quantified Boolean formulas

A formula `Q₀ x₀ … Q_{n-1} x_{n-1}. φ` with a CNF `φ` (`QBF`, truth value `QBF.IsTrue`) is
turned into an expression (`qbfOps`, `QBF.ops`). The base function is the polynomial
`cnfPoly φ` of `SumCheckSAT.lean`. Going from the innermost quantifier outwards, `∀ x_i`
becomes a product over `i` and `∃ x_i` a coproduct over `i`, and after each of them all
variables that are still free are linearized. Linearization does not change the values at
points with coordinates in `{0, 1}`, and it brings the degree in its variable down to `1`,
so the degrees do not double with every quantifier.

* `value_qbfOps`, `QBF.value_ops`: at Boolean points the expression has the value `1` if
  the formula is true and `0` if it is false.
* `lowDeg_qbfOps`, `QBF.lowDeg`: the hypothesis `LowDeg` holds with
  `d = 2 * max 1 (litCount φ)`. Degrees are followed with the predicate `DegLE`, which
  behaves well under the four operators (`degLE_applyOp_of_ne`, `degLE_applyOp_same`,
  `degLE_applyOp_lin_same`); `degLE_eval` links it to `MvPolynomial.degreeOf`.
* `prefix_protocol`: completeness and soundness for any quantifier prefix over any base
  function that is `0`/`1`-valued on Boolean points and of bounded degree, also with free
  variables, whose values are then those of the Boolean starting point.
* `QBF.protocol`: over any finite field, a true formula is always accepted with the honest
  prover for the claim `1`, and for a false formula every prover is accepted for at most an
  `m * d / |F|` fraction of the challenge vectors. There are `m = n * (n + 1) / 2` rounds
  (`QBF.length_ops`).
* `QBF.protocol_zmod`: over `ZMod p` with `n * (n + 1) * d < p`, a false formula is accepted
  for less than half of the challenge vectors; `QBF.exists_prime` gives such a prime `p`
  that is at most `2 * n * (n + 1) * d + 2`.
* `QBF.isTrue_ex`, `QBF.isTrue_all`: with existential quantifiers only, truth is
  satisfiability of `φ`; with universal quantifiers only, it says that all assignments
  satisfy `φ`.

## What is not here

This is the combinatorial core of `PSPACE ⊆ IP` only. The running time and the space of
the verifier on a machine are not measured (its work is arithmetic in `F` on the prover's
polynomials and one evaluation of `cnfPoly φ`). The classes `PSPACE` and `IP` are not
defined here, it is not proved here that the truth of quantified Boolean formulas is
complete for polynomial space, and the inclusion `IP ⊆ PSPACE` is not treated. Nothing in
this file says anything about `P` versus `NP` by itself.
-/

namespace PvsNP.Shamir

open Polynomial Function
open PvsNP.SumCheck (Prover)

variable {F : Type} [Field F] {V : Type} [DecidableEq V]

/-! ### Operators and expressions -/

/-- The four kinds of operators: sum, product, coproduct and linearization. -/
inductive Kind
  | sum
  | prod
  | coprod
  | lin

/-- How an operator of kind `k` combines the value `u` (variable set to `0`) and the value
`v` (variable set to `1`); `x` is the current value of the variable, used by `lin` only. -/
def comb (k : Kind) (x u v : F) : F :=
  match k with
  | .sum => u + v
  | .prod => u * v
  | .coprod => 1 - (1 - u) * (1 - v)
  | .lin => (1 - x) * u + x * v

/-- Apply the operator `o = (kind, variable)` to the function `g`. -/
def applyOp (o : Kind × V) (g : (V → F) → F) (a : V → F) : F :=
  comb o.1 (a o.2) (g (update a o.2 0)) (g (update a o.2 1))

theorem applyOp_sum (i : V) (g : (V → F) → F) (a : V → F) :
    applyOp (Kind.sum, i) g a = g (update a i 0) + g (update a i 1) :=
  rfl

theorem applyOp_prod (i : V) (g : (V → F) → F) (a : V → F) :
    applyOp (Kind.prod, i) g a = g (update a i 0) * g (update a i 1) :=
  rfl

theorem applyOp_coprod (i : V) (g : (V → F) → F) (a : V → F) :
    applyOp (Kind.coprod, i) g a = 1 - (1 - g (update a i 0)) * (1 - g (update a i 1)) :=
  rfl

theorem applyOp_lin (i : V) (g : (V → F) → F) (a : V → F) :
    applyOp (Kind.lin, i) g a = (1 - a i) * g (update a i 0) + a i * g (update a i 1) :=
  rfl

/-- The value of the expression "the operators `ops` applied to `g`", as a function of the
point. The head of the list is the outermost operator. -/
def value : List (Kind × V) → ((V → F) → F) → (V → F) → F
  | [], g => g
  | o :: ops, g => applyOp o (value ops g)

theorem value_nil (g : (V → F) → F) : value [] g = g :=
  rfl

theorem value_cons (o : Kind × V) (ops : List (Kind × V)) (g : (V → F) → F) :
    value (o :: ops) g = applyOp o (value ops g) :=
  rfl

theorem value_append (ops ops' : List (Kind × V)) (g : (V → F) → F) :
    value (ops ++ ops') g = value ops (value ops' g) := by
  induction ops with
  | nil => rfl
  | cons o ops ih => rw [List.cons_append, value_cons, value_cons, ih]

/-! ### The protocol -/

/-- The verifier's decision for the claim "the expression `ops` applied to `g` has the value
`K` at the point `a`", against the prover `P`, with the challenges `r`. One round per
operator: the prover's polynomial must have degree at most `d` and pass the consistency
check of the operator; the next claim is about the inner expression at the point `a` with
the variable of the operator replaced by the challenge. At the end `g` is evaluated once. -/
def accepts (d : ℕ) (g : (V → F) → F) :
    ∀ ops : List (Kind × V), Prover F ops.length → (V → F) → F → (Fin ops.length → F) → Prop
  | [], _, a, K, _ => g a = K
  | o :: ops, .round p next, a, K, r =>
      p.natDegree ≤ d ∧ comb o.1 (a o.2) (p.eval 0) (p.eval 1) = K ∧
        accepts d g ops (next (r (0 : Fin (ops.length + 1))))
          (update a o.2 (r (0 : Fin (ops.length + 1))))
          (p.eval (r (0 : Fin (ops.length + 1)))) (Fin.tail (n := ops.length) r)

theorem accepts_nil (d : ℕ) (g : (V → F) → F) (P : Prover F 0) (a : V → F) (K : F)
    (r : Fin 0 → F) : accepts d g [] P a K r ↔ g a = K :=
  Iff.rfl

theorem accepts_cons (d : ℕ) (g : (V → F) → F) (o : Kind × V) (ops : List (Kind × V))
    (p : F[X]) (next : F → Prover F ops.length) (a : V → F) (K : F)
    (r : Fin (ops.length + 1) → F) :
    accepts d g (o :: ops) (Prover.round p next) a K r ↔
      p.natDegree ≤ d ∧ comb o.1 (a o.2) (p.eval 0) (p.eval 1) = K ∧
        accepts d g ops (next (r 0)) (update a o.2 (r 0)) (p.eval (r 0)) (Fin.tail r) :=
  Iff.rfl

/-- In the variable `i`, the function `h` is a polynomial of degree at most `d`, whatever
the values of the other variables. -/
def DegLE (i : V) (d : ℕ) (h : (V → F) → F) : Prop :=
  ∀ a : V → F, ∃ q : F[X], q.natDegree ≤ d ∧ ∀ x, q.eval x = h (update a i x)

/-- The low-degree hypothesis of the protocol: for every operator of the expression, the
inner expression has degree at most `d` in the variable of that operator. -/
def LowDeg (d : ℕ) (g : (V → F) → F) : List (Kind × V) → Prop
  | [] => True
  | o :: ops => DegLE o.2 d (value ops g) ∧ LowDeg d g ops

theorem lowDeg_cons (d : ℕ) (g : (V → F) → F) (o : Kind × V) (ops : List (Kind × V)) :
    LowDeg d g (o :: ops) ↔ DegLE o.2 d (value ops g) ∧ LowDeg d g ops :=
  Iff.rfl

/-- The honest prover sends the true polynomials. -/
noncomputable def honest (d : ℕ) (g : (V → F) → F) :
    ∀ ops : List (Kind × V), LowDeg d g ops → (V → F) → Prover F ops.length
  | [], _, _ => .done
  | o :: ops, h, a =>
      .round (h.1 a).choose fun r => honest d g ops h.2 (update a o.2 r)

/-- **Completeness.** The honest prover is accepted for the true value, for all
challenges. -/
theorem completeness (d : ℕ) (g : (V → F) → F) :
    ∀ (ops : List (Kind × V)) (h : LowDeg d g ops) (a : V → F) (r : Fin ops.length → F),
      accepts d g ops (honest d g ops h a) a (value ops g a) r := by
  intro ops
  induction ops with
  | nil =>
    intro h a r
    exact rfl
  | cons o ops ih =>
    intro h a r
    have hspec := (h.1 a).choose_spec
    refine (accepts_cons d g o ops _ _ a _ r).mpr ⟨hspec.1, ?_, ?_⟩
    · rw [hspec.2, hspec.2]
      rfl
    · rw [hspec.2]
      exact ih h.2 _ _

open Classical in
/-- The number of challenge vectors for which the verifier accepts. -/
noncomputable def count [Fintype F] (d : ℕ) (g : (V → F) → F) (ops : List (Kind × V))
    (P : Prover F ops.length) (a : V → F) (K : F) : ℕ :=
  (Finset.univ.filter fun r : Fin ops.length → F => accepts d g ops P a K r).card

theorem prover_succ {n : ℕ} (P : Prover F (n + 1)) :
    ∃ (p : F[X]) (next : F → Prover F n), P = Prover.round p next := by
  cases P with
  | round p next => exact ⟨p, next, rfl⟩

open Classical in
/-- **Soundness.** If `K` is not the value of the expression at `a`, then whatever the
prover does, the verifier accepts for at most an `m * d / |F|` fraction of the challenge
vectors, where `m` is the number of operators. -/
theorem soundness [Fintype F] (d : ℕ) (g : (V → F) → F) :
    ∀ (ops : List (Kind × V)) (P : Prover F ops.length) (a : V → F) (K : F),
      LowDeg d g ops → K ≠ value ops g a →
      count d g ops P a K * Fintype.card F ≤
        ops.length * d * Fintype.card F ^ ops.length := by
  intro ops
  induction ops with
  | nil =>
    intro P a K _ hK
    have hno : ∀ r : Fin ([] : List (Kind × V)).length → F, ¬ accepts d g [] P a K r :=
      fun r h => hK ((accepts_nil d g P a K r).mp h).symm
    unfold count
    rw [Finset.filter_false_of_mem fun r _ => hno r]
    simp
  | cons o ops ih =>
    intro P a K hg hK
    obtain ⟨p, next, rfl⟩ := prover_succ P
    obtain ⟨q, hq1, hq2⟩ := hg.1 a
    rw [List.length_cons]
    by_cases hp : p.natDegree ≤ d ∧ comb o.1 (a o.2) (p.eval 0) (p.eval 1) = K
    · have hval : comb o.1 (a o.2) (q.eval 0) (q.eval 1) = value (o :: ops) g a := by
        rw [hq2, hq2]
        rfl
      have hne : p - q ≠ 0 := by
        intro h
        have hpq : p = q := sub_eq_zero.mp h
        rw [hpq] at hp
        exact hK (hp.2.symm.trans hval)
      have hbad : (Finset.univ.filter fun x : F => p.eval x = q.eval x).card ≤ d := by
        calc (Finset.univ.filter fun x : F => p.eval x = q.eval x).card
            ≤ (p - q).roots.toFinset.card := Finset.card_le_card (by
              intro x hx
              rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, sub_eq_zero]
              exact (Finset.mem_filter.mp hx).2)
          _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
          _ ≤ (p - q).natDegree := card_roots' _
          _ ≤ max p.natDegree q.natDegree := natDegree_sub_le p q
          _ ≤ d := max_le hp.1 hq1
      have hcount : count d g (o :: ops) (Prover.round p next) a K ≤
          ∑ x : F, count d g ops (next x) (update a o.2 x) (p.eval x) :=
        SumCheck.card_cons_le _
          (fun x r' => accepts d g ops (next x) (update a o.2 x) (p.eval x) r')
          fun r hr => ((accepts_cons d g o ops p next a K r).mp hr).2.2
      have hgood : ∀ x : F, ¬ p.eval x = q.eval x →
          count d g ops (next x) (update a o.2 x) (p.eval x) * Fintype.card F ≤
            ops.length * d * Fintype.card F ^ ops.length :=
        fun x hx => ih (next x) _ _ hg.2 (by rw [← hq2 x]; exact hx)
      have hall : ∀ x : F,
          count d g ops (next x) (update a o.2 x) (p.eval x) * Fintype.card F ≤
            Fintype.card F ^ (ops.length + 1) := by
        intro x
        rw [pow_succ]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      calc count d g (o :: ops) (Prover.round p next) a K * Fintype.card F
          ≤ (∑ x : F, count d g ops (next x) (update a o.2 x) (p.eval x)) *
              Fintype.card F := Nat.mul_le_mul_right _ hcount
        _ = ∑ x : F, count d g ops (next x) (update a o.2 x) (p.eval x) *
              Fintype.card F := Finset.sum_mul _ _ _
        _ = (∑ x ∈ Finset.univ.filter (fun x : F => p.eval x = q.eval x),
              count d g ops (next x) (update a o.2 x) (p.eval x) * Fintype.card F) +
            ∑ x ∈ Finset.univ.filter (fun x : F => ¬ p.eval x = q.eval x),
              count d g ops (next x) (update a o.2 x) (p.eval x) * Fintype.card F :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ (Finset.univ.filter fun x : F => p.eval x = q.eval x).card •
              Fintype.card F ^ (ops.length + 1) +
            (Finset.univ.filter fun x : F => ¬ p.eval x = q.eval x).card •
              (ops.length * d * Fintype.card F ^ ops.length) :=
            Nat.add_le_add (Finset.sum_le_card_nsmul _ _ _ fun x _ => hall x)
              (Finset.sum_le_card_nsmul _ _ _ fun x hx =>
                hgood x (Finset.mem_filter.mp hx).2)
        _ ≤ d * Fintype.card F ^ (ops.length + 1) +
              Fintype.card F * (ops.length * d * Fintype.card F ^ ops.length) := by
            rw [smul_eq_mul, smul_eq_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_right _ hbad)
              (Nat.mul_le_mul_right _
                ((Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)))
        _ = (ops.length + 1) * d * Fintype.card F ^ (ops.length + 1) := by ring
    · have hno : ∀ r : Fin (ops.length + 1) → F,
          ¬ accepts d g (o :: ops) (Prover.round p next) a K r := fun r h =>
        hp ⟨((accepts_cons d g o ops p next a K r).mp h).1,
          ((accepts_cons d g o ops p next a K r).mp h).2.1⟩
      unfold count
      rw [Finset.filter_false_of_mem fun r _ => hno r]
      simp

/-- Over a field with more than `2 * m * d` elements, a false claim is accepted for less
than half of the challenge vectors. -/
theorem soundness_half [Fintype F] (d : ℕ) (g : (V → F) → F) (ops : List (Kind × V))
    (P : Prover F ops.length) (a : V → F) (K : F) (hg : LowDeg d g ops)
    (hK : K ≠ value ops g a) (hF : 2 * (ops.length * d) < Fintype.card F) :
    2 * count d g ops P a K < Fintype.card F ^ ops.length := by
  have h := soundness d g ops P a K hg hK
  have hpos : 0 < Fintype.card F ^ ops.length := pow_pos Fintype.card_pos _
  by_contra hcon
  have h1 : 2 * (ops.length * d) * Fintype.card F ^ ops.length <
      Fintype.card F * Fintype.card F ^ ops.length := Nat.mul_lt_mul_of_pos_right hF hpos
  have h2 : Fintype.card F * Fintype.card F ^ ops.length ≤
      Fintype.card F * (2 * count d g ops P a K) :=
    Nat.mul_le_mul_left _ (Nat.le_of_not_lt hcon)
  nlinarith [h, h1, h2]

/-! ### Degree bounds for the four operators -/

theorem DegLE.mono {i : V} {d d' : ℕ} {h : (V → F) → F} (hd : DegLE i d h) (hdd : d ≤ d') :
    DegLE i d' h := fun a =>
  let ⟨q, hq1, hq2⟩ := hd a
  ⟨q, hq1.trans hdd, hq2⟩

/-- The operator `comb` on polynomials in one variable. -/
noncomputable def combPoly (k : Kind) (x : F) (u v : F[X]) : F[X] :=
  match k with
  | .sum => u + v
  | .prod => u * v
  | .coprod => 1 - (1 - u) * (1 - v)
  | .lin => C (1 - x) * u + C x * v

theorem eval_combPoly (k : Kind) (x t : F) (u v : F[X]) :
    (combPoly k x u v).eval t = comb k x (u.eval t) (v.eval t) := by
  cases k <;> simp [combPoly, comb]

/-- The factor by which an operator on another variable can multiply the degree. -/
def Kind.mult : Kind → ℕ
  | .sum => 1
  | .prod => 2
  | .coprod => 2
  | .lin => 1

theorem Kind.mult_le_two (k : Kind) : k.mult ≤ 2 := by
  cases k <;> simp [Kind.mult]

theorem natDegree_combPoly_le (k : Kind) (x : F) {u v : F[X]} {d : ℕ}
    (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d) :
    (combPoly k x u v).natDegree ≤ k.mult * d := by
  cases k
  · exact (natDegree_add_le u v).trans (by simpa [Kind.mult] using max_le hu hv)
  · refine natDegree_mul_le.trans ?_
    simp only [Kind.mult]
    omega
  · have h1 : ∀ w : F[X], w.natDegree ≤ d → (1 - w).natDegree ≤ d := fun w hw =>
      (natDegree_sub_le _ _).trans (max_le (by simp) hw)
    refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    have h1u := h1 u hu
    have h1v := h1 v hv
    simp only [Kind.mult]
    omega
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simpa [Kind.mult] using hu)
    · exact (natDegree_C_mul_le _ _).trans (by simpa [Kind.mult] using hv)

/-- An operator on the variable `j` multiplies the degree in another variable `i` by at
most `k.mult`. -/
theorem degLE_applyOp_of_ne {i j : V} (hji : j ≠ i) (k : Kind) {d : ℕ} {h : (V → F) → F}
    (hd : DegLE i d h) : DegLE i (k.mult * d) (applyOp (k, j) h) := by
  intro a
  obtain ⟨q0, h01, h02⟩ := hd (update a j 0)
  obtain ⟨q1, h11, h12⟩ := hd (update a j 1)
  refine ⟨combPoly k (a j) q0 q1, natDegree_combPoly_le k _ h01 h11, fun x => ?_⟩
  rw [eval_combPoly, h02, h12]
  show _ = comb k (update a i x j) (h (update (update a i x) j 0))
    (h (update (update a i x) j 1))
  rw [update_of_ne hji, update_comm hji, update_comm hji]

theorem degLE_applyOp_two {i j : V} (hji : j ≠ i) (k : Kind) {d : ℕ} {h : (V → F) → F}
    (hd : DegLE i d h) : DegLE i (2 * d) (applyOp (k, j) h) :=
  (degLE_applyOp_of_ne hji k hd).mono (Nat.mul_le_mul_right d k.mult_le_two)

theorem degLE_applyOp_lin_of_ne {i j : V} (hji : j ≠ i) {d : ℕ} {h : (V → F) → F}
    (hd : DegLE i d h) : DegLE i d (applyOp (Kind.lin, j) h) :=
  (degLE_applyOp_of_ne hji Kind.lin hd).mono (le_of_eq (one_mul d))

theorem applyOp_update_same (k : Kind) (i : V) (h : (V → F) → F) (a : V → F) (x : F) :
    applyOp (k, i) h (update a i x) = comb k x (h (update a i 0)) (h (update a i 1)) := by
  simp [applyOp]

/-- After linearization of the variable `i` the degree in `i` is at most `1`. -/
theorem degLE_applyOp_lin_same (i : V) (h : (V → F) → F) :
    DegLE i 1 (applyOp (Kind.lin, i) h) := by
  intro a
  refine ⟨(1 - X) * C (h (update a i 0)) + X * C (h (update a i 1)), ?_, fun x => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le (by simp) natDegree_X_le)))
      ((natDegree_mul_C_le _ _).trans natDegree_X_le))
  · rw [applyOp_update_same]
    simp only [comb, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]

/-- After a sum, product or coproduct over the variable `i`, the result does not depend on
`i` any more. -/
theorem degLE_applyOp_same {k : Kind} (hk : k ≠ Kind.lin) (i : V) (h : (V → F) → F) :
    DegLE i 0 (applyOp (k, i) h) := by
  intro a
  refine ⟨C (comb k 0 (h (update a i 0)) (h (update a i 1))), by simp, fun x => ?_⟩
  rw [applyOp_update_same, eval_C]
  cases k
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hk

/-- The evaluation of a polynomial in several variables has, in each variable, the degree
that `MvPolynomial.degreeOf` gives. -/
theorem degLE_eval (p : MvPolynomial V F) (i : V) :
    DegLE i (MvPolynomial.degreeOf i p) fun a => MvPolynomial.eval a p := by
  intro a
  let s : V → F[X] := fun j => if j = i then X else C (a j)
  refine ⟨MvPolynomial.eval₂ C s p, ?_, fun x => ?_⟩
  · rw [MvPolynomial.eval₂_eq]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    calc (∏ j ∈ m.support, s j ^ m j).natDegree
        ≤ ∑ j ∈ m.support, (s j ^ m j).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ j ∈ m.support, if j = i then m i else 0 := Finset.sum_le_sum fun j _ => by
          by_cases hj : j = i
          · subst hj
            simp [s]
          · simp only [s, hj, ↓reduceIte]
            rw [← C_pow, natDegree_C]
      _ ≤ m i := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ MvPolynomial.degreeOf i p := MvPolynomial.monomial_le_degreeOf i hm
  · have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom x) C s p
    have h1 : (Polynomial.evalRingHom x).comp C = RingHom.id F := RingHom.ext fun c => by simp
    have h2 : (Polynomial.evalRingHom x) ∘ s = update a i x := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [s]
      · simp [s, hj]
    rw [h1, h2, MvPolynomial.eval₂_id] at h
    exact h

/-! ### The sum-check protocol as a special case -/

/-- Summation over all the variables of the list `l`. -/
def sums (l : List V) : List (Kind × V) := l.map fun j => (Kind.sum, j)

omit [DecidableEq V] in
theorem sums_cons (j : V) (l : List V) : sums (j :: l) = (Kind.sum, j) :: sums l :=
  rfl

omit [DecidableEq V] in
theorem length_sums (l : List V) : (sums l).length = l.length :=
  List.length_map _

theorem degLE_sums {j : V} {d : ℕ} {h : (V → F) → F} {l : List V} (hd : DegLE j d h)
    (hjl : j ∉ l) : DegLE j d (value (sums l) h) := by
  induction l with
  | nil => exact hd
  | cons j0 l ih =>
    rw [sums_cons, value_cons]
    have hjj : j0 ≠ j := fun h' => hjl (by rw [h']; exact List.mem_cons_self)
    exact (degLE_applyOp_of_ne hjj Kind.sum
      (ih fun hm => hjl (List.mem_cons_of_mem _ hm))).mono (le_of_eq (one_mul d))

/-- Sums over distinct variables keep the low-degree hypothesis. -/
theorem lowDeg_sums {d : ℕ} (g : (V → F) → F) (hg : ∀ j, DegLE j d g) {l : List V}
    (hl : l.Nodup) : LowDeg d g (sums l) := by
  induction l with
  | nil => exact trivial
  | cons j0 l ih =>
    rw [sums_cons, lowDeg_cons]
    exact ⟨degLE_sums (hg j0) (List.nodup_cons.mp hl).1, ih (List.nodup_cons.mp hl).2⟩

/-- An expression in the variables `1, …, n` of a function of the variables `0, …, n`. -/
theorem value_map_succ {n : ℕ} (ops : List (Kind × Fin n)) (g : (Fin (n + 1) → F) → F) :
    ∀ a : Fin (n + 1) → F, value (ops.map fun o => (o.1, o.2.succ)) g a =
      value ops (fun y => g (Fin.cons (a 0) y)) (Fin.tail a) := by
  induction ops with
  | nil =>
    intro a
    show g a = g (Fin.cons (a 0) (Fin.tail a))
    rw [Fin.cons_self_tail]
  | cons o ops ih =>
    intro a
    have h0 : ∀ x : F, update a o.2.succ x 0 = a 0 := fun x =>
      update_of_ne (Fin.succ_ne_zero o.2).symm x a
    rw [List.map_cons, value_cons, value_cons]
    show comb o.1 (a o.2.succ) (value _ g (update a o.2.succ 0))
        (value _ g (update a o.2.succ 1)) =
      comb o.1 (Fin.tail a o.2) (value ops _ (update (Fin.tail a) o.2 0))
        (value ops _ (update (Fin.tail a) o.2 1))
    rw [ih, ih, h0, h0, Fin.tail_update_succ, Fin.tail_update_succ]
    rfl

/-- With sum operators on all variables, the value of the expression is the sum over the
Boolean cube, at every point. -/
theorem value_sums_finRange : ∀ {n : ℕ} (g : (Fin n → F) → F) (a : Fin n → F),
    value (sums (List.finRange n)) g a = SumCheck.cubeSum g := by
  intro n
  induction n with
  | zero =>
    intro g a
    rw [SumCheck.cubeSum_zero, List.finRange_zero]
    show g a = g Fin.elim0
    rw [Subsingleton.elim a Fin.elim0]
  | succ n ih =>
    intro g a
    have hmap : sums ((List.finRange n).map Fin.succ) =
        (sums (List.finRange n)).map fun o => (o.1, o.2.succ) := by
      simp [sums, List.map_map]
    rw [List.finRange_succ, sums_cons, value_cons, applyOp_sum, hmap, value_map_succ,
      value_map_succ, ih, ih, update_self, update_self, SumCheck.cubeSum_succ]

theorem lowDeg_sums_eval {n : ℕ} (p : MvPolynomial (Fin n) F) (d : ℕ)
    (hd : ∀ i, MvPolynomial.degreeOf i p ≤ d) :
    LowDeg d (fun x => MvPolynomial.eval x p) (sums (List.finRange n)) :=
  lowDeg_sums _ (fun j => (degLE_eval p j).mono (hd j)) (List.nodup_finRange n)

/-- **The sum-check protocol is the case of sum operators.** For a polynomial of degree at
most `d` in each variable, the honest prover is accepted for the sum over the Boolean cube,
and every other claim is accepted for at most an `n * d / |F|` fraction of the challenge
vectors. -/
theorem sumcheck_protocol [Fintype F] {n : ℕ} (p : MvPolynomial (Fin n) F) (d : ℕ)
    (hd : ∀ i, MvPolynomial.degreeOf i p ≤ d) (a : Fin n → F) :
    (∀ r, accepts d (fun x => MvPolynomial.eval x p) (sums (List.finRange n))
      (honest d _ _ (lowDeg_sums_eval p d hd) a) a
      (SumCheck.cubeSum fun x => MvPolynomial.eval x p) r) ∧
    ∀ K : F, K ≠ SumCheck.cubeSum (fun x => MvPolynomial.eval x p) →
      ∀ P : Prover F (sums (List.finRange n)).length,
        count d (fun x => MvPolynomial.eval x p) (sums (List.finRange n)) P a K *
          Fintype.card F ≤ n * d * Fintype.card F ^ n := by
  refine ⟨fun r => ?_, fun K hK P => ?_⟩
  · have h := completeness d _ _ (lowDeg_sums_eval p d hd) a r
    rwa [value_sums_finRange] at h
  · have h := soundness d _ _ P a K (lowDeg_sums_eval p d hd) (by rwa [value_sums_finRange])
    rwa [length_sums, List.length_finRange] at h

/-! ### Linearization blocks -/

/-- Linearization of all the variables of the list `l`. -/
def lins (l : List V) : List (Kind × V) := l.map fun j => (Kind.lin, j)

omit [DecidableEq V] in
theorem lins_cons (j : V) (l : List V) : lins (j :: l) = (Kind.lin, j) :: lins l :=
  rfl

omit [DecidableEq V] in
theorem length_lins (l : List V) : (lins l).length = l.length :=
  List.length_map _

theorem degLE_lins_of_mem (h : (V → F) → F) {l : List V} {j : V} (hj : j ∈ l) :
    DegLE j 1 (value (lins l) h) := by
  induction l with
  | nil => exact absurd hj List.not_mem_nil
  | cons j0 l ih =>
    rw [lins_cons, value_cons]
    by_cases hjj : j0 = j
    · subst hjj
      exact degLE_applyOp_lin_same _ _
    · rcases List.mem_cons.mp hj with h' | h'
      · exact absurd h'.symm hjj
      · exact degLE_applyOp_lin_of_ne hjj (ih h')

theorem degLE_lins {j : V} {d : ℕ} {h : (V → F) → F} (l : List V) (hd : DegLE j d h)
    (hjl : 1 ≤ d ∨ j ∉ l) : DegLE j d (value (lins l) h) := by
  induction l with
  | nil => exact hd
  | cons j0 l ih =>
    rw [lins_cons, value_cons]
    by_cases hjj : j0 = j
    · subst hjj
      rcases hjl with h1 | hn
      · exact (degLE_applyOp_lin_same _ _).mono h1
      · exact absurd List.mem_cons_self hn
    · exact degLE_applyOp_lin_of_ne hjj
        (ih (hjl.imp id fun hn hm => hn (List.mem_cons_of_mem _ hm)))

theorem lowDeg_lins_append {d : ℕ} (hd : 1 ≤ d) (g : (V → F) → F) (l : List V)
    (rest : List (Kind × V)) (hl : ∀ j ∈ l, DegLE j d (value rest g))
    (hrest : LowDeg d g rest) : LowDeg d g (lins l ++ rest) := by
  induction l with
  | nil => exact hrest
  | cons j0 l ih =>
    rw [lins_cons, List.cons_append, lowDeg_cons]
    refine ⟨?_, ih fun j hj => hl j (List.mem_cons_of_mem _ hj)⟩
    rw [value_append]
    exact degLE_lins l (hl j0 List.mem_cons_self) (Or.inl hd)

/-! ### Quantifier prefixes -/

/-- The two quantifiers. -/
inductive Quant
  | all
  | ex

/-- The operator of a quantifier: product for `∀`, coproduct for `∃`. -/
def Quant.kind : Quant → Kind
  | .all => .prod
  | .ex => .coprod

theorem Quant.kind_ne_lin (Q : Quant) : Q.kind ≠ Kind.lin := by
  cases Q <;> exact fun h => Kind.noConfusion h

/-- The operators for a quantifier prefix `qs` (outermost quantifier first) inside a formula
whose free variables are `free`: for each quantifier, first (outermost) the linearization
of all variables that are free at that place, then the operator of the quantifier. -/
def qbfOps : List V → List (Quant × V) → List (Kind × V)
  | _, [] => []
  | free, Qi :: qs => lins free ++ (Qi.1.kind, Qi.2) :: qbfOps (free ++ [Qi.2]) qs

omit [DecidableEq V] in
theorem qbfOps_cons (free : List V) (Q : Quant) (i : V) (qs : List (Quant × V)) :
    qbfOps free ((Q, i) :: qs) = lins free ++ (Q.kind, i) :: qbfOps (free ++ [i]) qs :=
  rfl

omit [DecidableEq V] in
/-- The number of operators: one per quantifier, plus one linearization for every pair
(quantifier, variable free at that quantifier). -/
theorem length_qbfOps (qs : List (Quant × V)) : ∀ free : List V,
    2 * (qbfOps free qs).length =
      2 * qs.length * free.length + qs.length * (qs.length + 1) := by
  induction qs with
  | nil => intro free; simp [qbfOps]
  | cons Qi qs ih =>
    intro free
    obtain ⟨Q, i⟩ := Qi
    have h := ih (free ++ [i])
    rw [List.length_append, List.length_singleton] at h
    rw [qbfOps_cons, List.length_append, List.length_cons, length_lins, List.length_cons]
    nlinarith [h]

/-- **Degrees stay small.** If the base function has degree at most `B` in each variable
and every variable is free or quantified, then the low-degree hypothesis of the protocol
holds with `d = 2 * B`; moreover the whole expression has degree at most `B` in its free
variables and does not depend on the others. -/
theorem lowDeg_qbfOps {B : ℕ} (hB : 1 ≤ B) (g : (V → F) → F) (hg : ∀ j, DegLE j B g) :
    ∀ (qs : List (Quant × V)) (free : List V), (∀ j, j ∈ free ∨ j ∈ qs.map Prod.snd) →
      LowDeg (2 * B) g (qbfOps free qs) ∧
        ∀ j, (j ∈ free → DegLE j B (value (qbfOps free qs) g)) ∧
          (j ∉ free → DegLE j 0 (value (qbfOps free qs) g)) := by
  intro qs
  induction qs with
  | nil =>
    intro free hcover
    refine ⟨trivial, fun j => ⟨fun _ => hg j, fun hj => ?_⟩⟩
    rcases hcover j with h | h
    · exact absurd h hj
    · exact absurd h List.not_mem_nil
  | cons Qi qs ih =>
    intro free hcover
    obtain ⟨Q, i⟩ := Qi
    have hcover' : ∀ j, j ∈ free ++ [i] ∨ j ∈ qs.map Prod.snd := by
      intro j
      rcases hcover j with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rw [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact Or.inl (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self i))
        · exact Or.inr h
    obtain ⟨ihlow, ihdeg⟩ := ih (free ++ [i]) hcover'
    have hi : i ∈ free ++ [i] := List.mem_append_right _ (List.mem_singleton_self i)
    -- the expression just after the quantifier operator
    have ha : ∀ j ∈ free,
        DegLE j (2 * B) (value ((Q.kind, i) :: qbfOps (free ++ [i]) qs) g) := by
      intro j hj
      rw [value_cons]
      by_cases hji : i = j
      · subst hji
        exact (degLE_applyOp_same Q.kind_ne_lin _ _).mono (Nat.zero_le _)
      · exact degLE_applyOp_two hji _ ((ihdeg j).1 (List.mem_append_left _ hj))
    have hb : ∀ j, j ∉ free →
        DegLE j 0 (value ((Q.kind, i) :: qbfOps (free ++ [i]) qs) g) := by
      intro j hj
      rw [value_cons]
      by_cases hji : i = j
      · subst hji
        exact degLE_applyOp_same Q.kind_ne_lin _ _
      · have hj' : j ∉ free ++ [i] := by
          rw [List.mem_append, List.mem_singleton]
          rintro (h | h)
          · exact hj h
          · exact hji h.symm
        exact degLE_applyOp_two hji _ ((ihdeg j).2 hj')
    rw [qbfOps_cons]
    refine ⟨lowDeg_lins_append (by omega) g free _ ha ?_, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · exact (lowDeg_cons _ g _ _).mpr ⟨((ihdeg i).1 hi).mono (by omega), ihlow⟩
    · rw [value_append]
      exact (degLE_lins_of_mem _ hj).mono hB
    · rw [value_append]
      exact degLE_lins free (hb j hj) (Or.inr hj)

/-! ### Truth values -/

/-- A Boolean assignment as a point with coordinates `0` and `1`. -/
def pt (b : V → Bool) : V → F := fun i => if b i then 1 else 0

theorem update_pt (b : V → Bool) (i : V) (x : Bool) :
    update (pt b : V → F) i (if x then 1 else 0) = pt (update b i x) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [pt]
  · simp [pt, update_of_ne hj]

/-- Linearization does not change the value at a Boolean point. -/
theorem applyOp_lin_pt (j : V) (h : (V → F) → F) (b : V → Bool) :
    applyOp (Kind.lin, j) h (pt b) = h (pt b) := by
  rw [applyOp_lin]
  cases hb : b j
  · have h0 : (pt b : V → F) j = 0 := by simp [pt, hb]
    have e : update (pt b : V → F) j 0 = pt b := update_eq_self_iff.mpr h0.symm
    rw [e, h0]
    ring
  · have h1 : (pt b : V → F) j = 1 := by simp [pt, hb]
    have e : update (pt b : V → F) j 1 = pt b := update_eq_self_iff.mpr h1.symm
    rw [e, h1]
    ring

theorem value_lins_pt (l : List V) (h : (V → F) → F) (b : V → Bool) :
    value (lins l) h (pt b) = h (pt b) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [lins_cons, value_cons, applyOp_lin_pt, ih]

/-- The field element `x` is the truth value of `p`: `1` if `p` holds and `0` if not. -/
def IsInd (p : Prop) (x : F) : Prop := (p → x = 1) ∧ (¬ p → x = 0)

theorem IsInd.congr {p q : Prop} {x : F} (hx : IsInd p x) (hpq : p ↔ q) : IsInd q x :=
  ⟨fun hq => hx.1 (hpq.mpr hq), fun hq => hx.2 fun hp => hq (hpq.mp hp)⟩

theorem IsInd.prod {p q : Prop} {x y : F} (hx : IsInd p x) (hy : IsInd q y) :
    IsInd (p ∧ q) (x * y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hx.1 h.1, hy.1 h.2, mul_one]
  · by_cases hp : p
    · rw [hy.2 fun hq => h ⟨hp, hq⟩, mul_zero]
    · rw [hx.2 hp, zero_mul]

theorem IsInd.coprod {p q : Prop} {x y : F} (hx : IsInd p x) (hy : IsInd q y) :
    IsInd (p ∨ q) (1 - (1 - x) * (1 - y)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · rw [hx.1 h]
      ring
    · rw [hy.1 h]
      ring
  · rw [hx.2 fun hp => h (Or.inl hp), hy.2 fun hq => h (Or.inr hq)]
    ring

theorem IsInd.eq_one_iff {p : Prop} {x : F} (hx : IsInd p x) : x = 1 ↔ p := by
  refine ⟨fun h => ?_, hx.1⟩
  by_contra hp
  exact one_ne_zero (h.symm.trans (hx.2 hp))

/-- Truth of the quantified statement `Q₁ x_{i₁} … Q_k x_{i_k}. R` under the assignment `b`
of the free variables. The head of the list is the outermost quantifier. -/
def holds (R : (V → Bool) → Prop) : List (Quant × V) → (V → Bool) → Prop
  | [], b => R b
  | (.all, i) :: qs, b => ∀ x : Bool, holds R qs (update b i x)
  | (.ex, i) :: qs, b => ∃ x : Bool, holds R qs (update b i x)

theorem holds_all (R : (V → Bool) → Prop) (i : V) (qs : List (Quant × V)) (b : V → Bool) :
    holds R ((Quant.all, i) :: qs) b ↔
      holds R qs (update b i false) ∧ holds R qs (update b i true) :=
  Bool.forall_bool

theorem holds_ex (R : (V → Bool) → Prop) (i : V) (qs : List (Quant × V)) (b : V → Bool) :
    holds R ((Quant.ex, i) :: qs) b ↔
      holds R qs (update b i false) ∨ holds R qs (update b i true) :=
  Bool.exists_bool

/-- The truth of a quantified statement depends only on the variables that are not
quantified. -/
theorem holds_congr (R : (V → Bool) → Prop) : ∀ (qs : List (Quant × V)) (b b' : V → Bool),
    (∀ j, j ∉ qs.map Prod.snd → b j = b' j) → (holds R qs b ↔ holds R qs b') := by
  intro qs
  induction qs with
  | nil =>
    intro b b' h
    have hbb : b = b' := funext fun j => h j List.not_mem_nil
    rw [hbb]
  | cons Qi qs ih =>
    intro b b' h
    obtain ⟨Q, i⟩ := Qi
    have hstep : ∀ x : Bool, holds R qs (update b i x) ↔ holds R qs (update b' i x) := by
      intro x
      refine ih _ _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        rw [update_self, update_self]
      · rw [update_of_ne hji, update_of_ne hji]
        refine h j ?_
        rw [List.map_cons, List.mem_cons]
        rintro (h' | h')
        · exact hji h'
        · exact hj h'
    cases Q
    · exact forall_congr' hstep
    · exact exists_congr hstep

/-- **Correctness of the arithmetization.** If the base function gives the truth value of
`R` at Boolean points, then the expression gives the truth value of the quantified
statement at Boolean points. -/
theorem value_qbfOps (R : (V → Bool) → Prop) (g : (V → F) → F)
    (hg : ∀ b, IsInd (R b) (g (pt b))) :
    ∀ (qs : List (Quant × V)) (free : List V) (b : V → Bool),
      IsInd (holds R qs b) (value (qbfOps free qs) g (pt b)) := by
  intro qs
  induction qs with
  | nil =>
    intro free b
    exact hg b
  | cons Qi qs ih =>
    intro free b
    obtain ⟨Q, i⟩ := Qi
    have h0 := ih (free ++ [i]) (update b i false)
    have h1 := ih (free ++ [i]) (update b i true)
    have hv : value (qbfOps free ((Q, i) :: qs)) g (pt b) =
        comb Q.kind (pt b i) (value (qbfOps (free ++ [i]) qs) g (pt (update b i false)))
          (value (qbfOps (free ++ [i]) qs) g (pt (update b i true))) := by
      rw [qbfOps_cons, value_append, value_lins_pt, value_cons, ← update_pt, ← update_pt]
      rfl
    rw [hv]
    cases Q
    · exact (h0.prod h1).congr (holds_all R i qs b).symm
    · exact (h0.coprod h1).congr (holds_ex R i qs b).symm

/-- **The protocol for a quantifier prefix.** Let the base function `g` give the truth value
of `R` at Boolean points and have degree at most `B` in each variable, and let `qs` be a
quantifier prefix over a formula whose free variables are in the list `free`. Start from a
Boolean point `pt b` and claim the value `1`. If the quantified statement holds at `b`, the
honest prover is always accepted; if not, every prover is accepted for at most an
`m * (2 * B) / |F|` fraction of the challenge vectors, `m` being the number of operators. -/
theorem prefix_protocol [Fintype F] {B : ℕ} (hB : 1 ≤ B) (R : (V → Bool) → Prop)
    (g : (V → F) → F) (hg : ∀ b, IsInd (R b) (g (pt b))) (hdeg : ∀ j, DegLE j B g)
    (qs : List (Quant × V)) (free : List V) (hcover : ∀ j, j ∈ free ∨ j ∈ qs.map Prod.snd)
    (b : V → Bool) :
    (holds R qs b → ∀ r, accepts (2 * B) g (qbfOps free qs)
        (honest (2 * B) g (qbfOps free qs) (lowDeg_qbfOps hB g hdeg qs free hcover).1 (pt b))
        (pt b) 1 r) ∧
    (¬ holds R qs b → ∀ P : Prover F (qbfOps free qs).length,
      count (2 * B) g (qbfOps free qs) P (pt b) 1 * Fintype.card F ≤
        (qbfOps free qs).length * (2 * B) * Fintype.card F ^ (qbfOps free qs).length) := by
  have hlow := (lowDeg_qbfOps hB g hdeg qs free hcover).1
  have hval := value_qbfOps R g hg qs free b
  refine ⟨fun ht r => ?_, fun hf P => ?_⟩
  · have h := completeness (2 * B) g (qbfOps free qs) hlow (pt b) r
    rwa [hval.1 ht] at h
  · refine soundness (2 * B) g (qbfOps free qs) P (pt b) 1 hlow ?_
    rw [hval.2 hf]
    exact one_ne_zero

/-- A block of existential quantifiers asks for one assignment of the quantified
variables. -/
theorem holds_ex_list (R : (V → Bool) → Prop) : ∀ (l : List V) (b : V → Bool),
    holds R (l.map fun i => (Quant.ex, i)) b ↔ ∃ b', (∀ j, j ∉ l → b' j = b j) ∧ R b' := by
  intro l
  induction l with
  | nil =>
    intro b
    constructor
    · intro h
      exact ⟨b, fun _ _ => rfl, h⟩
    · rintro ⟨b', hb', hR⟩
      have hbb : b' = b := funext fun j => hb' j List.not_mem_nil
      rw [← hbb]
      exact hR
  | cons i l ih =>
    intro b
    rw [List.map_cons]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨b', hb', hR⟩ := (ih _).mp hx
      refine ⟨b', fun j hj => ?_, hR⟩
      rw [hb' j fun hm => hj (List.mem_cons_of_mem _ hm)]
      exact update_of_ne (fun hji => hj (by rw [hji]; exact List.mem_cons_self)) _ _
    · rintro ⟨b', hb', hR⟩
      refine ⟨b' i, (ih _).mpr ⟨b', fun j hj => ?_, hR⟩⟩
      by_cases hji : j = i
      · subst hji
        rw [update_self]
      · rw [update_of_ne hji]
        refine hb' j ?_
        rw [List.mem_cons]
        rintro (h' | h')
        · exact hji h'
        · exact hj h'

/-- A block of universal quantifiers asks for all assignments of the quantified
variables. -/
theorem holds_all_list (R : (V → Bool) → Prop) : ∀ (l : List V) (b : V → Bool),
    holds R (l.map fun i => (Quant.all, i)) b ↔ ∀ b', (∀ j, j ∉ l → b' j = b j) → R b' := by
  intro l
  induction l with
  | nil =>
    intro b
    constructor
    · intro h b' hb'
      have hbb : b' = b := funext fun j => hb' j List.not_mem_nil
      rw [hbb]
      exact h
    · intro h
      exact h b fun _ _ => rfl
  | cons i l ih =>
    intro b
    rw [List.map_cons]
    constructor
    · intro h b' hb'
      refine (ih _).mp (h (b' i)) b' fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        rw [update_self]
      · rw [update_of_ne hji]
        refine hb' j ?_
        rw [List.mem_cons]
        rintro (h' | h')
        · exact hji h'
        · exact hj h'
    · intro h x
      refine (ih _).mpr fun b' hb' => h b' fun j hj => ?_
      rw [hb' j fun hm => hj (List.mem_cons_of_mem _ hm)]
      exact update_of_ne (fun hji => hj (by rw [hji]; exact List.mem_cons_self)) _ _

/-! ### Quantified Boolean formulas -/

/-- A quantified Boolean formula `Q₀ x₀ Q₁ x₁ … Q_{n-1} x_{n-1}. φ` with a CNF matrix `φ`. -/
structure QBF (n : ℕ) where
  /-- The quantifier of each variable. -/
  quant : Fin n → Quant
  /-- The matrix. -/
  matrix : SAT.CNF (Fin n)

namespace QBF

variable {n : ℕ}

/-- The quantifier prefix, outermost quantifier first. -/
def pref (q : QBF n) : List (Quant × Fin n) := List.ofFn fun i => (q.quant i, i)

/-- The truth value of a quantified Boolean formula. -/
def IsTrue (q : QBF n) : Prop :=
  holds (fun b => SAT.satCNF b q.matrix) q.pref fun _ => false

theorem length_pref (q : QBF n) : q.pref.length = n :=
  List.length_ofFn

theorem mem_pref (q : QBF n) (j : Fin n) : j ∈ q.pref.map Prod.snd :=
  List.mem_map.mpr ⟨(q.quant j, j), List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩

/-- All variables are quantified, so the assignment at which truth is evaluated does not
matter. -/
theorem isTrue_iff (q : QBF n) (b : Fin n → Bool) :
    q.IsTrue ↔ holds (fun b => SAT.satCNF b q.matrix) q.pref b :=
  holds_congr _ _ _ _ fun j hj => absurd (q.mem_pref j) hj

/-- With existential quantifiers only, truth is satisfiability of the matrix. -/
theorem isTrue_ex (φ : SAT.CNF (Fin n)) :
    (QBF.mk (fun _ => Quant.ex) φ).IsTrue ↔ SAT.Satisfiable φ := by
  unfold IsTrue pref
  rw [List.ofFn_eq_map, holds_ex_list]
  constructor
  · rintro ⟨b, -, hb⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun j hj => absurd (List.mem_finRange j) hj, hb⟩

/-- With universal quantifiers only, truth means that every assignment satisfies the
matrix. -/
theorem isTrue_all (φ : SAT.CNF (Fin n)) :
    (QBF.mk (fun _ => Quant.all) φ).IsTrue ↔ ∀ b, SAT.satCNF b φ := by
  unfold IsTrue pref
  rw [List.ofFn_eq_map, holds_all_list]
  constructor
  · intro h b
    exact h b fun j hj => absurd (List.mem_finRange j) hj
  · intro h b _
    exact h b

/-- `∀ x₀ ∃ x₁. (x₀ ∨ x₁) ∧ (¬ x₀ ∨ ¬ x₁)` is true. -/
example : (QBF.mk ![Quant.all, Quant.ex]
    [[(0, true), (1, true)], [(0, false), (1, false)]] : QBF 2).IsTrue := by
  simp [IsTrue, pref, holds, SAT.satCNF, SAT.satClause, List.ofFn_succ]

/-- `∃ x₀ ∀ x₁. (x₀ ∨ x₁) ∧ (¬ x₀ ∨ ¬ x₁)` is false. -/
example : ¬ (QBF.mk ![Quant.ex, Quant.all]
    [[(0, true), (1, true)], [(0, false), (1, false)]] : QBF 2).IsTrue := by
  simp [IsTrue, pref, holds, SAT.satCNF, SAT.satClause, List.ofFn_succ]

/-- The operators of the protocol for `q`: reading the prefix from the inside, the product
or coproduct for each quantifier, followed by the linearization of the variables that are
still free. -/
def ops (q : QBF n) : List (Kind × Fin n) := qbfOps [] q.pref

/-- The base function of the protocol: the arithmetization of the matrix. -/
noncomputable def base (F : Type) [Field F] (q : QBF n) : (Fin n → F) → F :=
  fun a => MvPolynomial.eval a (SumCheck.cnfPoly F q.matrix)

/-- The degree bound of the protocol. -/
def deg (q : QBF n) : ℕ := 2 * max 1 (SumCheck.litCount q.matrix)

/-- The number of rounds is `n * (n + 1) / 2`. -/
theorem length_ops (q : QBF n) : 2 * q.ops.length = n * (n + 1) := by
  have h := length_qbfOps q.pref ([] : List (Fin n))
  rw [q.length_pref] at h
  simpa [ops] using h

theorem isInd_base (q : QBF n) (b : Fin n → Bool) :
    IsInd (SAT.satCNF b q.matrix) (q.base F (pt b)) := by
  have h : q.base F (pt b) = _ := SumCheck.eval_cnfPoly (F := F) b q.matrix
  rw [h]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · simp only [hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte]

/-- **The arithmetization is correct.** At every Boolean point the expression has the
value `1` if the formula is true and `0` if it is false. -/
theorem value_ops (q : QBF n) (b : Fin n → Bool) :
    IsInd q.IsTrue (value q.ops (q.base F) (pt b)) :=
  (value_qbfOps _ (q.base F) q.isInd_base q.pref [] b).congr (q.isTrue_iff b).symm

/-- The expression has the value `1` exactly when the formula is true. -/
theorem value_ops_eq_one_iff (q : QBF n) (b : Fin n → Bool) :
    value q.ops (q.base F) (pt b) = 1 ↔ q.IsTrue :=
  (q.value_ops b).eq_one_iff

/-- **The low-degree hypothesis holds** with `d = 2 * max 1 (litCount φ)`. -/
theorem lowDeg (q : QBF n) : LowDeg q.deg (q.base F) q.ops :=
  (lowDeg_qbfOps (le_max_left 1 (SumCheck.litCount q.matrix)) (q.base F)
    (fun j => (degLE_eval _ j).mono
      ((SumCheck.degreeOf_cnfPoly j q.matrix).trans (le_max_right _ _)))
    q.pref [] fun j => Or.inr (q.mem_pref j)).1

/-- **Shamir's protocol for quantified Boolean formulas.** Start from any Boolean point and
claim the value `1`. If the formula is true, the honest prover is accepted for all
challenges. If it is false, then whatever the prover does, the verifier accepts for at most
`m * d * |F| ^ (m - 1)` of the `|F| ^ m` challenge vectors, where `m = n * (n + 1) / 2` is
the number of rounds and `d = 2 * max 1 (litCount φ)`. -/
theorem protocol [Fintype F] (q : QBF n) (b : Fin n → Bool) :
    (q.IsTrue → ∀ r, accepts q.deg (q.base F) q.ops
        (honest q.deg (q.base F) q.ops q.lowDeg (pt b)) (pt b) 1 r) ∧
    (¬ q.IsTrue → ∀ P : Prover F q.ops.length,
      count q.deg (q.base F) q.ops P (pt b) 1 * Fintype.card F ≤
        q.ops.length * q.deg * Fintype.card F ^ q.ops.length) := by
  refine ⟨fun ht r => ?_, fun hf P => ?_⟩
  · have h := completeness q.deg (q.base F) q.ops q.lowDeg (pt b) r
    rwa [(q.value_ops b).1 ht] at h
  · refine soundness q.deg (q.base F) q.ops P (pt b) 1 q.lowDeg ?_
    rw [(q.value_ops b).2 hf]
    exact one_ne_zero

/-- Over a field with more than `2 * m * d` elements, a false formula is accepted for less
than half of the challenge vectors. -/
theorem protocol_half [Fintype F] (q : QBF n) (b : Fin n → Bool)
    (hF : 2 * (q.ops.length * q.deg) < Fintype.card F) (hf : ¬ q.IsTrue)
    (P : Prover F q.ops.length) :
    2 * count q.deg (q.base F) q.ops P (pt b) 1 < Fintype.card F ^ q.ops.length := by
  refine soundness_half q.deg (q.base F) q.ops P (pt b) 1 q.lowDeg ?_ hF
  rw [(q.value_ops b).2 hf]
  exact one_ne_zero

/-- **Shamir's protocol over a prime field.** Over `ZMod p` with `n * (n + 1) * d < p`: a
true formula is always accepted with the honest prover, and a false formula is accepted
for less than half of the challenge vectors, whatever the prover does. -/
theorem protocol_zmod (p : ℕ) [Fact p.Prime] (q : QBF n) (b : Fin n → Bool)
    (hp : n * (n + 1) * q.deg < p) :
    (q.IsTrue → ∀ r, accepts q.deg (q.base (ZMod p)) q.ops
        (honest q.deg (q.base (ZMod p)) q.ops q.lowDeg (pt b)) (pt b) 1 r) ∧
    (¬ q.IsTrue → ∀ P : Prover (ZMod p) q.ops.length,
      2 * count q.deg (q.base (ZMod p)) q.ops P (pt b) 1 < p ^ q.ops.length) := by
  refine ⟨(q.protocol b).1, fun hf P => ?_⟩
  have h := q.protocol_half (F := ZMod p) b (by
    rw [ZMod.card, ← Nat.mul_assoc, q.length_ops]
    exact hp) hf P
  rwa [ZMod.card] at h

/-- A prime that is large enough for `protocol_zmod`, and not much larger. -/
theorem exists_prime (q : QBF n) :
    ∃ p : ℕ, p.Prime ∧ n * (n + 1) * q.deg < p ∧ p ≤ 2 * (n * (n + 1) * q.deg) + 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n * (n + 1) * q.deg := ⟨_, rfl⟩
  rw [← hN]
  by_cases h0 : N = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul N h0
    exact ⟨p, hp, h1, by omega⟩

end QBF

end PvsNP.Shamir
