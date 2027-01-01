import Mathlib
import PvsNP.Query
import PvsNP.Sensitivity

/-!
# Randomized decision trees: Yao's principle, OR, and the NAND tree

Everything in this file is about the decision tree (query) model, where the cost of an
algorithm is the number of input bits it reads. It says nothing about Turing machines or
running time, and in particular nothing about P versus BPP or P versus NP.

## The model

A randomized decision tree is a finite family `T : R → DTree n` of deterministic trees,
indexed by a finite type `R` of random seeds; the seed is uniform (other weights are simulated
by repeating seeds). Its depth is at most `d` if every `T r` has depth at most `d`.
`ComputesWithError T f a b` says that on every input at most an `a / b` fraction of the seeds
gives a wrong answer: `b * #{r | (T r).eval x ≠ f x} ≤ a * |R|`.

## Main results

Part 1, Yao's principle (easy direction, counting form):
* `yao`: if `T` computes `f` with error at most `a / b`, then for every finite family of
  inputs `X : I → (Fin n → Bool)` (a distribution with multiplicities) some seed `r` has
  `b * #{i | (T r).eval (X i) ≠ f (X i)} ≤ a * |I|`. Proof: double counting.
* `yao_lower_bound`: so if every deterministic tree of depth at most `d` errs on at least `e`
  members of the family, a randomized tree of depth at most `d` has `b * e ≤ a * |I|`.

Part 2, OR needs linearly many queries even with randomness:
* `or_det_errors`: on the family `orHard n` (`n` copies of the all-`false` input and the `n`
  inputs with one `true`) a deterministic tree `t` errs at least `n - t.depth` times.
* `or_rand_bound`: error at most `a / b` and depth at most `d` give `b * (n - d) ≤ a * (2 * n)`.
* `or_rand_needs_linear`: with error at most `1/3`, `n ≤ 3 * d`.

Part 3, the complete binary NAND tree `nandTree h` on `leaves h = 2 ^ h` leaves. Inputs are
functions `Fin (leaves h) → Bool`, where `leaves (h + 1)` is `leaves h + leaves h` by
definition, so the two halves of an input are `lft x` and `rgt x` with no casts.
* `ecost h x`: by definition, the expected number of leaves read on `x` by the algorithm
  "evaluate a uniformly random child first, and the other child only if the first is `true`".
* `ecost_bounds`, `ecost_le`: `ecost h x ≤ (19/16) * (27/16) ^ h`. The invariant is
  `(27/16) ^ h` on inputs of value `true` and `(19/16) * (27/16) ^ h` on inputs of value
  `false`. In terms of the number `N = 2 ^ h` of leaves this is about `N ^ 0.755`.
* `rtree h : Seed h → DTree (leaves h)`: the algorithm as an explicit family of deterministic
  trees. `rtree_eval`: every member computes `nandTree h` (zero error). `sum_cost_rtree`,
  `avg_cost_rtree`: the average over the seeds of the number of queries made on `x` is exactly
  `ecost h x`. So `ecost` is a genuine expected cost, not only a recursion.
* `nandTree_needs_all_queries`, `D_nandTree`: every deterministic tree for `nandTree h` has
  depth at least `2 ^ h`, and `D (nandTree h) = 2 ^ h`. Proof: the signed sum of `nandTree`
  over the cube satisfies `signedSum (h + 1) = -(signedSum h) ^ 2`, so it is nonzero, so the
  degree is full (criterion from `PvsNP.Sensitivity`).
* `nandTree_det_reads_all`: every deterministic tree for `nandTree h` reads every leaf on some
  input (`exists_D_le_card_path`: a tree for `f` queries `D f` distinct positions on some
  input; proved by pruning repeated queries).
* `nandTree_separation`: for `h ≥ 2`, worst-case deterministic cost at least `2 ^ h` against
  average randomized cost below `2 ^ h` on every input, with zero error.
* `computesWithError_truncate` (Markov), `exists_rand_tree_nandTree`,
  `nandTree_bounded_error_separation`: cutting `rtree` at depth `d ≤ (57/16) * (27/16) ^ h`
  gives a randomized tree in the sense of Part 1 with error at most `1/3`; for `h ≥ 8` its
  depth is below the deterministic bound `2 ^ h`.

## What is not proved

* The hard direction of Yao's principle (which needs the minimax theorem).
* Any lower bound for randomized evaluation of the NAND tree. The optimal growth rate
  `(1 + √33) / 4 ≈ 1.686` per level (Saks and Wigderson) is not proved; `27/16 = 1.6875` is a
  rational upper bound for it.
* The constant `3` in `or_rand_needs_linear` is what the hard family here gives; it is not
  claimed to be optimal.
* Nothing about time-bounded computation: separations in the query model are unconditional and
  do not transfer to P versus BPP or P versus NP.
-/

namespace PvsNP.RandQuery

open Finset

variable {n : ℕ}

/-! ## Part 1: randomized trees and Yao's principle (easy direction) -/

/-- A randomized decision tree is a family `T : R → DTree n` of deterministic trees indexed by
a finite type `R` of random seeds, the seed being uniform. `ComputesWithError T f a b` says
that `T` computes `f` with error probability at most `a / b`: on every input, the wrong seeds
are at most an `a / b` fraction of all seeds. -/
def ComputesWithError {R : Type*} [Fintype R] (T : R → DTree n) (f : (Fin n → Bool) → Bool)
    (a b : ℕ) : Prop :=
  ∀ x, b * #{r | (T r).eval x ≠ f x} ≤ a * Fintype.card R

/-- A deterministic tree computing `f` is a randomized tree with one seed and error `0`. -/
theorem computesWithError_of_eval_eq {f : (Fin n → Bool) → Bool} (t : DTree n)
    (ht : t.eval = f) : ComputesWithError (fun _ : Unit => t) f 0 1 := by
  intro x
  simp [ht]

/-- The hypothesis `ComputesWithError` with a positive error bound is satisfiable for every
function: by the full tree of depth `n`. -/
example (f : (Fin n → Bool) → Bool) :
    ∃ T : Unit → DTree n, (∀ r, (T r).depth ≤ n) ∧ ComputesWithError T f 1 3 := by
  obtain ⟨t, hd, ht⟩ := Sens.exists_dtree_depth_le_n f
  exact ⟨fun _ => t, fun _ => hd, fun x => by simp [ht]⟩

/-- Double counting: the wrong (seed, input) pairs counted by seed and by input. -/
theorem sum_card_errors {R I : Type*} [Fintype R] [Fintype I] (T : R → DTree n)
    (f : (Fin n → Bool) → Bool) (X : I → (Fin n → Bool)) :
    ∑ r, #{i | (T r).eval (X i) ≠ f (X i)} = ∑ i, #{r | (T r).eval (X i) ≠ f (X i)} := by
  simp only [card_filter]
  exact sum_comm

/-- **Yao's principle, easy direction (counting form).** If the randomized tree `T` computes
`f` with error at most `a / b` on every input, then for every finite family `X` of inputs
(a distribution with multiplicities) some single seed `r` gives a deterministic tree `T r`
that is wrong on at most an `a / b` fraction of the family. -/
theorem yao {R I : Type*} [Fintype R] [Nonempty R] [Fintype I] (T : R → DTree n)
    (f : (Fin n → Bool) → Bool) (a b : ℕ) (hT : ComputesWithError T f a b)
    (X : I → (Fin n → Bool)) :
    ∃ r, b * #{i | (T r).eval (X i) ≠ f (X i)} ≤ a * Fintype.card I := by
  have hsum : ∑ r, b * #{i | (T r).eval (X i) ≠ f (X i)} ≤ ∑ _r : R, a * Fintype.card I := by
    calc ∑ r, b * #{i | (T r).eval (X i) ≠ f (X i)}
        = ∑ i, b * #{r | (T r).eval (X i) ≠ f (X i)} := by
          rw [← mul_sum, sum_card_errors, mul_sum]
      _ ≤ ∑ _i : I, a * Fintype.card R := sum_le_sum fun i _ => hT (X i)
      _ = ∑ _r : R, a * Fintype.card I := by
          simp only [sum_const, card_univ, smul_eq_mul]
          ring
  obtain ⟨r, -, hr⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨r, hr⟩

/-- **Yao's principle as a lower bound tool.** Suppose every deterministic tree of depth at
most `d` is wrong on at least `e` members of the input family `X`. Then a randomized tree of
depth at most `d` computing `f` with error at most `a / b` forces `b * e ≤ a * |I|`: its
error is at least `e / |I|`. -/
theorem yao_lower_bound {R I : Type*} [Fintype R] [Nonempty R] [Fintype I] (T : R → DTree n)
    (f : (Fin n → Bool) → Bool) (a b d e : ℕ) (hd : ∀ r, (T r).depth ≤ d)
    (hT : ComputesWithError T f a b) (X : I → (Fin n → Bool))
    (hard : ∀ t : DTree n, t.depth ≤ d → e ≤ #{i | t.eval (X i) ≠ f (X i)}) :
    b * e ≤ a * Fintype.card I := by
  obtain ⟨r, hr⟩ := yao T f a b hT X
  exact (Nat.mul_le_mul_left b (hard (T r) (hd r))).trans hr

/-! ## Part 2: OR needs linearly many queries even with randomness -/

/-- The hard family for OR: `n` copies of the all-`false` input, and the `n` inputs with a
single `true`. -/
def orHard (n : ℕ) : Fin n ⊕ Fin n → (Fin n → Bool)
  | Sum.inl _ => fun _ => false
  | Sum.inr i => spike i

theorem orFn_zero (n : ℕ) : orFn n (fun _ => false) = false := by
  simp [orFn]

theorem orFn_spike (i : Fin n) : orFn n (spike i) = true := by
  simp only [orFn, decide_eq_true_eq]
  exact ⟨i, by simp [spike]⟩

/-- A deterministic tree is wrong on at least `n - depth` members of the hard family: if it
answers `true` on the all-`false` input it is wrong on its `n` copies, and otherwise it is
wrong on every single-`true` input whose `true` position it does not query on that path. -/
theorem or_det_errors (t : DTree n) :
    n - t.depth ≤ #{i : Fin n ⊕ Fin n | t.eval (orHard n i) ≠ orFn n (orHard n i)} := by
  cases h0 : t.eval (fun _ => false)
  · -- answers `false` on zero: wrong on the unqueried spikes
    have hsub : ((t.path fun _ => false)ᶜ).image Sum.inr ⊆
        ({i : Fin n ⊕ Fin n | t.eval (orHard n i) ≠ orFn n (orHard n i)} :
          Finset (Fin n ⊕ Fin n)) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      show t.eval (spike i) ≠ orFn n (spike i)
      have hagree : t.eval (spike i) = t.eval (fun _ => false) :=
        t.eval_eq_of_agree_path _ _ fun j hj => by
          have hji : j ≠ i := fun e => mem_compl.mp hi (e ▸ hj)
          simp [spike, hji]
      rw [hagree, h0, orFn_spike]
      simp
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ Sum.inr_injective, card_compl, Fintype.card_fin] at hcard
    have hpath := t.card_path_le fun _ => false
    omega
  · -- answers `true` on zero: wrong on all copies of zero
    have hsub : (univ : Finset (Fin n)).image Sum.inl ⊆
        ({i : Fin n ⊕ Fin n | t.eval (orHard n i) ≠ orFn n (orHard n i)} :
          Finset (Fin n ⊕ Fin n)) := by
      intro j hj
      obtain ⟨i, -, rfl⟩ := mem_image.mp hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      show t.eval (fun _ => false) ≠ orFn n (fun _ => false)
      rw [h0, orFn_zero]
      simp
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin] at hcard
    omega

/-- **Randomized lower bound for OR, general error.** A randomized tree of depth at most `d`
computing the OR of `n` bits with error at most `a / b` satisfies `b * (n - d) ≤ a * (2 * n)`:
its error is at least `(n - d) / (2 * n)`. -/
theorem or_rand_bound {R : Type*} [Fintype R] [Nonempty R] (T : R → DTree n) (a b d : ℕ)
    (hd : ∀ r, (T r).depth ≤ d) (hT : ComputesWithError T (orFn n) a b) :
    b * (n - d) ≤ a * (2 * n) := by
  have h := yao_lower_bound T (orFn n) a b d (n - d) hd hT (orHard n) fun t ht =>
    (Nat.sub_le_sub_left ht n).trans (or_det_errors t)
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    ring
  rwa [hcard] at h

/-- **OR needs `n / 3` queries even with randomness.** A randomized tree of depth at most `d`
computing the OR of `n` bits with error at most `1 / 3` has `n ≤ 3 * d`. -/
theorem or_rand_needs_linear {R : Type*} [Fintype R] [Nonempty R] (T : R → DTree n) (d : ℕ)
    (hd : ∀ r, (T r).depth ≤ d) (hT : ComputesWithError T (orFn n) 1 3) : n ≤ 3 * d := by
  have h := or_rand_bound T 1 3 d hd hT
  omega

/-! ## Part 3: the NAND tree

The complete binary NAND tree of height `h` has `leaves h = 2 ^ h` leaves. Its inputs are
indexed by `Fin (leaves h)`, where `leaves` is defined so that `leaves (h + 1)` is
`leaves h + leaves h` by definition: the two halves of an input of height `h + 1` are then
obtained with `Fin.castAdd` and `Fin.natAdd`, without casts. -/

/-- The number of leaves of the complete binary tree of height `h`, written so that
`leaves (h + 1) = leaves h + leaves h` holds by definition. It equals `2 ^ h` (`leaves_eq`). -/
def leaves : ℕ → ℕ
  | 0 => 1
  | h + 1 => leaves h + leaves h

theorem leaves_eq (h : ℕ) : leaves h = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    show leaves h + leaves h = 2 ^ (h + 1)
    rw [ih, pow_succ]
    ring

theorem leaves_pos (h : ℕ) : 0 < leaves h := by
  rw [leaves_eq]
  exact Nat.pos_of_ne_zero (by positivity)

/-- The left half of an input: the leaves of the left subtree. -/
def lft {h : ℕ} (x : Fin (leaves (h + 1)) → Bool) : Fin (leaves h) → Bool :=
  fun i => x (Fin.castAdd (leaves h) i)

/-- The right half of an input: the leaves of the right subtree. -/
def rgt {h : ℕ} (x : Fin (leaves (h + 1)) → Bool) : Fin (leaves h) → Bool :=
  fun i => x (Fin.natAdd (leaves h) i)

/-- The complete binary NAND tree of height `h`: a leaf is its input bit, and an internal
node is the NAND of its two subtrees. -/
def nandTree : (h : ℕ) → (Fin (leaves h) → Bool) → Bool
  | 0, x => x ⟨0, Nat.one_pos⟩
  | h + 1, x => !(nandTree h (lft x) && nandTree h (rgt x))

theorem nandTree_succ (h : ℕ) (x : Fin (leaves (h + 1)) → Bool) :
    nandTree (h + 1) x = !(nandTree h (lft x) && nandTree h (rgt x)) :=
  rfl

/-! ### (a) A randomized evaluation and its expected cost -/

/-- The expected number of leaves read on input `x` by the following randomized algorithm for
the NAND tree: at a leaf, read it; at an internal node, pick one of the two children uniformly
at random and evaluate it recursively; if its value is `false` the node is `true` and the
other child is not evaluated; otherwise evaluate the other child too. This is a definition by
recursion of that expectation; `sum_cost_rtree` below shows that it is the average number of
queries of an explicit family of deterministic decision trees. -/
def ecost : (h : ℕ) → (Fin (leaves h) → Bool) → ℚ
  | 0, _ => 1
  | h + 1, x =>
    1 / 2 * (ecost h (lft x) + if nandTree h (lft x) then ecost h (rgt x) else 0) +
      1 / 2 * (ecost h (rgt x) + if nandTree h (rgt x) then ecost h (lft x) else 0)

theorem ecost_succ (h : ℕ) (x : Fin (leaves (h + 1)) → Bool) :
    ecost (h + 1) x =
      1 / 2 * (ecost h (lft x) + if nandTree h (lft x) then ecost h (rgt x) else 0) +
        1 / 2 * (ecost h (rgt x) + if nandTree h (rgt x) then ecost h (lft x) else 0) :=
  rfl

/-! ### (b) The expected cost is at most `(19/16) · (27/16) ^ h` -/

/-- The invariant behind the bound. If a node is `false`, both children are `true` and both
are read: cost at most twice the `true` bound one level down. If a node is `true`, some child
is `false`, and with probability at least `1/2` it is read first: cost at most the `false`
bound plus half the `true` bound one level down. With `ρ = 27/16` and `κ = 19/16` both
recurrences close: `2 ≤ κ · ρ` and `κ + 1/2 = ρ`. -/
theorem ecost_bounds (h : ℕ) (x : Fin (leaves h) → Bool) :
    0 ≤ ecost h x ∧ (nandTree h x = true → ecost h x ≤ (27 / 16) ^ h) ∧
      (nandTree h x = false → ecost h x ≤ 19 / 16 * (27 / 16) ^ h) := by
  induction h with
  | zero =>
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num [ecost]
  | succ h ih =>
    obtain ⟨hL0, hLt, hLf⟩ := ih (lft x)
    obtain ⟨hR0, hRt, hRf⟩ := ih (rgt x)
    have hP : (0 : ℚ) < (27 / 16) ^ h := by positivity
    rw [ecost_succ, nandTree_succ, pow_succ]
    cases hvL : nandTree h (lft x) <;> cases hvR : nandTree h (rgt x)
    · have h1 := hLf hvL
      have h2 := hRf hvR
      refine ⟨?_, fun _ => ?_, fun hv => ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp at hv
    · have h1 := hLf hvL
      have h2 := hRt hvR
      refine ⟨?_, fun _ => ?_, fun hv => ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp at hv
    · have h1 := hLt hvL
      have h2 := hRf hvR
      refine ⟨?_, fun _ => ?_, fun hv => ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp at hv
    · have h1 := hLt hvL
      have h2 := hRt hvR
      refine ⟨?_, fun hv => ?_, fun _ => ?_⟩
      · simp only [↓reduceIte]
        linarith
      · simp at hv
      · simp only [↓reduceIte]
        linarith

/-- **The expected cost of the randomized evaluation is at most `(19/16) · (27/16) ^ h`**, on
every input. -/
theorem ecost_le (h : ℕ) (x : Fin (leaves h) → Bool) :
    ecost h x ≤ 19 / 16 * (27 / 16) ^ h := by
  obtain ⟨-, ht, hf⟩ := ecost_bounds h x
  have hP : (0 : ℚ) < (27 / 16) ^ h := by positivity
  cases hv : nandTree h x
  · exact hf hv
  · have := ht hv
    linarith

/-- The bound in the form `2 * (27/16) ^ h`. -/
theorem ecost_le_two_mul (h : ℕ) (x : Fin (leaves h) → Bool) : ecost h x ≤ 2 * (27 / 16) ^ h := by
  have h1 := ecost_le h x
  have hP : (0 : ℚ) < (27 / 16) ^ h := by positivity
  linarith

/-- The same bound, relative to the number of leaves: the expected cost is at most
`(19/16) · (27/32) ^ h` times the number `2 ^ h` of leaves. The factor tends to `0`. -/
theorem ecost_le_mul_leaves (h : ℕ) (x : Fin (leaves h) → Bool) :
    ecost h x ≤ 19 / 16 * (27 / 32) ^ h * (leaves h : ℚ) := by
  have h1 := ecost_le h x
  have h2 : (27 / 16 : ℚ) ^ h = (27 / 32) ^ h * (leaves h : ℚ) := by
    rw [leaves_eq, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [h2, ← mul_assoc] at h1
  exact h1

/-- For `h ≥ 2` the bound `(19/16) · (27/16) ^ h` is below `2 ^ h`. -/
theorem bound_lt_two_pow (h : ℕ) (hh : 2 ≤ h) : (19 / 16 : ℚ) * (27 / 16) ^ h < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    have hQ : (0 : ℚ) < 2 ^ h := by positivity
    rw [pow_succ, pow_succ]
    linarith

/-- For height at least `2` the expected cost is strictly less than the number of leaves. -/
theorem ecost_lt_leaves (h : ℕ) (hh : 2 ≤ h) (x : Fin (leaves h) → Bool) :
    ecost h x < (leaves h : ℚ) := by
  refine lt_of_le_of_lt (ecost_le h x) ?_
  rw [leaves_eq, Nat.cast_pow, Nat.cast_ofNat]
  exact bound_lt_two_pow h hh

/-! ### (c) Deterministic trees must read every leaf -/

/-- The sign of a concatenated input is the product of the signs. -/
theorem sign_append {m k : ℕ} (u : Fin m → Bool) (v : Fin k → Bool) :
    Sens.sign (Fin.append u v) = Sens.sign u * Sens.sign v := by
  simp [Sens.sign, Fin.prod_univ_add]

/-- A sum over the cube of dimension `m + k` is a double sum over the two factors. -/
theorem sum_append {m k : ℕ} (F : (Fin (m + k) → Bool) → ℚ) :
    ∑ x, F x = ∑ u : Fin m → Bool, ∑ v : Fin k → Bool, F (Fin.append u v) := by
  rw [← Fintype.sum_prod_type
    (f := fun p : (Fin m → Bool) × (Fin k → Bool) => F (Fin.append p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.appendEquiv m k) _ _ fun _ => rfl).symm

/-- Glue two inputs of height `h` into an input of height `h + 1`. -/
def join {h : ℕ} (u v : Fin (leaves h) → Bool) : Fin (leaves (h + 1)) → Bool :=
  Fin.append u v

theorem lft_join {h : ℕ} (u v : Fin (leaves h) → Bool) : lft (join u v) = u :=
  funext fun i => Fin.append_left u v i

theorem rgt_join {h : ℕ} (u v : Fin (leaves h) → Bool) : rgt (join u v) = v :=
  funext fun i => Fin.append_right u v i

theorem sign_join {h : ℕ} (u v : Fin (leaves h) → Bool) :
    Sens.sign (join u v) = Sens.sign u * Sens.sign v :=
  sign_append u v

theorem sum_join {h : ℕ} (F : (Fin (leaves (h + 1)) → Bool) → ℚ) :
    ∑ x, F x = ∑ u : Fin (leaves h) → Bool, ∑ v : Fin (leaves h) → Bool, F (join u v) :=
  sum_append (m := leaves h) (k := leaves h) F

/-- The signed sum of the NAND tree over the cube. -/
def signedSum (h : ℕ) : ℚ :=
  ∑ x : Fin (leaves h) → Bool, Sens.sign x * (if nandTree h x then (1 : ℚ) else 0)

theorem signedSum_zero : signedSum 0 = 1 := by
  have h : ∀ x : Fin 1 → Bool, nandTree 0 x = Sens.andFn 1 x := by
    intro x
    have h0 : nandTree 0 x = x 0 := rfl
    rw [h0, Sens.andFn]
    cases hx : x 0 <;> simp [Fin.forall_fin_one, hx]
  show ∑ x : Fin 1 → Bool, Sens.sign x * (if nandTree 0 x then (1 : ℚ) else 0) = 1
  simp only [h]
  exact Sens.sum_sign_and 1

/-- The signed sum of a NAND is minus the product of the signed sums of its two arguments,
because the signs alone sum to zero. -/
theorem signedSum_succ (h : ℕ) : signedSum (h + 1) = -(signedSum h) ^ 2 := by
  have hterm : ∀ u v : Fin (leaves h) → Bool,
      Sens.sign (join u v) * (if nandTree (h + 1) (join u v) then (1 : ℚ) else 0) =
        Sens.sign u * Sens.sign v -
          Sens.sign u * (if nandTree h u then (1 : ℚ) else 0) *
            (Sens.sign v * (if nandTree h v then (1 : ℚ) else 0)) := by
    intro u v
    rw [sign_join, nandTree_succ, lft_join, rgt_join]
    cases nandTree h u <;> cases nandTree h v <;> simp
  unfold signedSum
  rw [sum_join]
  simp only [hterm, sum_sub_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum, Sens.sum_sign_eq_zero (leaves_pos h)]
  ring

theorem signedSum_ne_zero (h : ℕ) : signedSum h ≠ 0 := by
  induction h with
  | zero =>
    rw [signedSum_zero]
    exact one_ne_zero
  | succ h ih =>
    rw [signedSum_succ]
    exact neg_ne_zero.mpr (pow_ne_zero 2 ih)

/-- **The NAND tree is evasive.** Every deterministic decision tree computing the NAND tree of
height `h` has depth at least the number of leaves: the NAND tree has full degree. -/
theorem nandTree_needs_all_queries (h : ℕ) (t : DTree (leaves h)) (ht : t.eval = nandTree h) :
    leaves h ≤ t.depth := by
  obtain ⟨P, hd, hP⟩ := Sens.exists_represents_of_dtree t ht
  exact (Sens.le_totalDegree_of_sum_sign_ne_zero hP (signedSum_ne_zero h)).trans hd

/-- The deterministic query complexity of the NAND tree of height `h` is exactly `2 ^ h`. -/
theorem D_nandTree (h : ℕ) : Sens.D (nandTree h) = 2 ^ h := by
  rw [← leaves_eq]
  refine le_antisymm (Sens.D_le_n _) ?_
  obtain ⟨t, hd, ht⟩ := Sens.exists_dtree_depth_le_D (nandTree h)
  exact (nandTree_needs_all_queries h t ht).trans hd

/-! ### The randomized evaluation as an explicit family of decision trees

So far `ecost` is a number defined by recursion. Here the randomized algorithm is built as a
family `rtree h : Seed h → DTree (leaves h)` of deterministic decision trees, each of which
computes the NAND tree exactly, and `ecost h x` is shown to be the average over the seeds of
the number of queries made on `x`. -/

/-- The number of queries the tree `t` makes on input `x`. -/
def cost {n : ℕ} : DTree n → (Fin n → Bool) → ℕ
  | .leaf _, _ => 0
  | .query i t₀ t₁, x => (if x i then cost t₁ x else cost t₀ x) + 1

theorem cost_le_depth (t : DTree n) (x : Fin n → Bool) : cost t x ≤ t.depth := by
  induction t with
  | leaf b => exact Nat.le_refl 0
  | query i t₀ t₁ ih₀ ih₁ =>
    have h₀ : t₀.depth ≤ max t₀.depth t₁.depth := le_max_left _ _
    have h₁ : t₁.depth ≤ max t₀.depth t₁.depth := le_max_right _ _
    simp only [cost, DTree.depth]
    split_ifs <;> omega

/-- Rename the variables of a tree along `g`. -/
def rename {m n : ℕ} (g : Fin m → Fin n) : DTree m → DTree n
  | .leaf b => .leaf b
  | .query i t₀ t₁ => .query (g i) (rename g t₀) (rename g t₁)

theorem eval_rename {m n : ℕ} (g : Fin m → Fin n) (t : DTree m) (x : Fin n → Bool) :
    (rename g t).eval x = t.eval fun i => x (g i) := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [rename, DTree.eval, ih₀, ih₁]

theorem cost_rename {m n : ℕ} (g : Fin m → Fin n) (t : DTree m) (x : Fin n → Bool) :
    cost (rename g t) x = cost t fun i => x (g i) := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [rename, cost, ih₀, ih₁]

/-- Run `t`, then continue with the tree `k b`, where `b` is the answer of `t`. -/
def andThen {n : ℕ} : DTree n → (Bool → DTree n) → DTree n
  | .leaf b, k => k b
  | .query i t₀ t₁, k => .query i (andThen t₀ k) (andThen t₁ k)

theorem eval_andThen (t : DTree n) (k : Bool → DTree n) (x : Fin n → Bool) :
    (andThen t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [andThen, DTree.eval, ih₀, ih₁]
    split_ifs <;> rfl

theorem cost_andThen (t : DTree n) (k : Bool → DTree n) (x : Fin n → Bool) :
    cost (andThen t k) x = cost t x + cost (k (t.eval x)) x := by
  induction t with
  | leaf b => simp [andThen, cost, DTree.eval]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [andThen, DTree.eval, cost, ih₀, ih₁]
    split_ifs <;> omega

/-- Evaluate `t₁`; if it answers `false`, answer `true`; otherwise evaluate `t₂` and answer
its negation. This computes the NAND of the two answers, reading `t₂` only when needed. -/
def nandThen {n : ℕ} (t₁ t₂ : DTree n) : DTree n :=
  andThen t₁ fun v => if v then andThen t₂ fun w => .leaf (!w) else .leaf true

theorem eval_nandThen (t₁ t₂ : DTree n) (x : Fin n → Bool) :
    (nandThen t₁ t₂).eval x = !(t₁.eval x && t₂.eval x) := by
  rw [nandThen, eval_andThen]
  cases t₁.eval x
  · rfl
  · simp [eval_andThen, DTree.eval]

theorem cost_nandThen (t₁ t₂ : DTree n) (x : Fin n → Bool) :
    cost (nandThen t₁ t₂) x = cost t₁ x + if t₁.eval x then cost t₂ x else 0 := by
  rw [nandThen, cost_andThen]
  cases t₁.eval x
  · simp [cost]
  · simp [cost_andThen, cost]

/-- A tree on the left half of the leaves, as a tree on all the leaves. -/
def liftL {h : ℕ} (t : DTree (leaves h)) : DTree (leaves (h + 1)) :=
  rename (Fin.castAdd (leaves h)) t

/-- A tree on the right half of the leaves, as a tree on all the leaves. -/
def liftR {h : ℕ} (t : DTree (leaves h)) : DTree (leaves (h + 1)) :=
  rename (Fin.natAdd (leaves h)) t

theorem eval_liftL {h : ℕ} (t : DTree (leaves h)) (x : Fin (leaves (h + 1)) → Bool) :
    (liftL t).eval x = t.eval (lft x) :=
  eval_rename _ t x

theorem eval_liftR {h : ℕ} (t : DTree (leaves h)) (x : Fin (leaves (h + 1)) → Bool) :
    (liftR t).eval x = t.eval (rgt x) :=
  eval_rename _ t x

theorem cost_liftL {h : ℕ} (t : DTree (leaves h)) (x : Fin (leaves (h + 1)) → Bool) :
    cost (liftL t) x = cost t (lft x) :=
  cost_rename _ t x

theorem cost_liftR {h : ℕ} (t : DTree (leaves h)) (x : Fin (leaves (h + 1)) → Bool) :
    cost (liftR t) x = cost t (rgt x) :=
  cost_rename _ t x

/-- The random seeds for height `h`: one bit per level of the tree. The bit of a level says
which child is evaluated first at the nodes of that level. Using the same bit for all nodes of
a level does not change the expected cost, by linearity of expectation. -/
def Seed : ℕ → Type
  | 0 => Unit
  | h + 1 => Bool × Seed h

instance instFintypeSeed : (h : ℕ) → Fintype (Seed h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 =>
    letI := instFintypeSeed h
    inferInstanceAs (Fintype (Bool × Seed h))

instance instNonemptySeed : (h : ℕ) → Nonempty (Seed h)
  | 0 => ⟨()⟩
  | h + 1 =>
    let ⟨σ⟩ := instNonemptySeed h
    ⟨((true, σ) : Bool × Seed h)⟩

theorem sum_seed_succ (h : ℕ) (F : Seed (h + 1) → ℚ) :
    ∑ σ, F σ = ∑ σ : Seed h, (F (true, σ) + F (false, σ)) := by
  have key : ∀ G : Bool × Seed h → ℚ,
      ∑ σ, G σ = ∑ σ : Seed h, (G (true, σ) + G (false, σ)) := by
    intro G
    rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  exact key F

theorem card_seed (h : ℕ) : Fintype.card (Seed h) = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    show Fintype.card (Bool × Seed h) = 2 ^ (h + 1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    ring

/-- The deterministic decision tree run by the randomized evaluation with seed `σ`: at a leaf,
query it; at an internal node, evaluate first the left subtree if the top bit of the seed is
`true` and the right subtree otherwise, and evaluate the other subtree only if the first one
is `true`. -/
def rtree : (h : ℕ) → Seed h → DTree (leaves h)
  | 0, _ => .query ⟨0, Nat.one_pos⟩ (.leaf false) (.leaf true)
  | h + 1, σ =>
    if σ.1 then nandThen (liftL (rtree h σ.2)) (liftR (rtree h σ.2))
    else nandThen (liftR (rtree h σ.2)) (liftL (rtree h σ.2))

theorem rtree_succ_true (h : ℕ) (σ : Seed h) :
    rtree (h + 1) (true, σ) = nandThen (liftL (rtree h σ)) (liftR (rtree h σ)) :=
  rfl

theorem rtree_succ_false (h : ℕ) (σ : Seed h) :
    rtree (h + 1) (false, σ) = nandThen (liftR (rtree h σ)) (liftL (rtree h σ)) :=
  rfl

/-- **Zero error.** For every seed, the tree `rtree h σ` computes the NAND tree exactly. -/
theorem rtree_eval (h : ℕ) (σ : Seed h) (x : Fin (leaves h) → Bool) :
    (rtree h σ).eval x = nandTree h x := by
  induction h with
  | zero =>
    show (if x ⟨0, Nat.one_pos⟩ then true else false) = x ⟨0, Nat.one_pos⟩
    cases x ⟨0, Nat.one_pos⟩ <;> rfl
  | succ h ih =>
    revert σ
    show ∀ σ : Bool × Seed h, (rtree (h + 1) σ).eval x = nandTree (h + 1) x
    rintro ⟨b, σ⟩
    cases b
    · rw [rtree_succ_false, eval_nandThen, eval_liftL, eval_liftR, ih, ih, nandTree_succ,
        Bool.and_comm]
    · rw [rtree_succ_true, eval_nandThen, eval_liftL, eval_liftR, ih, ih, nandTree_succ]

/-- **`ecost` is the average cost.** The total number of queries made on `x` by the `2 ^ h`
trees `rtree h σ` is `2 ^ h * ecost h x`. -/
theorem sum_cost_rtree (h : ℕ) (x : Fin (leaves h) → Bool) :
    ∑ σ : Seed h, (cost (rtree h σ) x : ℚ) = 2 ^ h * ecost h x := by
  induction h with
  | zero =>
    show ∑ _σ : Unit, (cost (rtree 0 ()) x : ℚ) = 2 ^ 0 * ecost 0 x
    simp [rtree, cost, ecost]
  | succ h ih =>
    have hL := ih (lft x)
    have hR := ih (rgt x)
    have hterm : ∀ σ : Seed h,
        (cost (rtree (h + 1) (true, σ)) x : ℚ) + (cost (rtree (h + 1) (false, σ)) x : ℚ) =
          ((cost (rtree h σ) (lft x) : ℚ) +
            (if nandTree h (lft x) then (cost (rtree h σ) (rgt x) : ℚ) else 0)) +
          ((cost (rtree h σ) (rgt x) : ℚ) +
            (if nandTree h (rgt x) then (cost (rtree h σ) (lft x) : ℚ) else 0)) := by
      intro σ
      rw [rtree_succ_true, rtree_succ_false, cost_nandThen, cost_nandThen, eval_liftL,
        eval_liftR, cost_liftL, cost_liftR, rtree_eval, rtree_eval]
      cases nandTree h (lft x) <;> cases nandTree h (rgt x) <;> simp
    rw [sum_seed_succ, ecost_succ]
    simp only [hterm]
    cases nandTree h (lft x) <;> cases nandTree h (rgt x) <;>
      simp only [sum_add_distrib, hL, hR, sum_const_zero, Bool.false_eq_true, ↓reduceIte] <;>
      ring

/-- The average number of queries over the seeds is exactly `ecost`. -/
theorem avg_cost_rtree (h : ℕ) (x : Fin (leaves h) → Bool) :
    (∑ σ : Seed h, (cost (rtree h σ) x : ℚ)) / Fintype.card (Seed h) = ecost h x := by
  rw [sum_cost_rtree, card_seed, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-! ### Worst-case cost of deterministic trees -/

/-- The input `x` agrees with the partial assignment `ρ`. -/
def Consistent (ρ : Fin n → Option Bool) (x : Fin n → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

/-- Remove from `t` the queries whose answer is already recorded in the partial assignment
`ρ`, recording new answers on the way down. The result never asks the same position twice. -/
def prune {n : ℕ} : DTree n → (Fin n → Option Bool) → DTree n
  | .leaf b, _ => .leaf b
  | .query i t₀ t₁, ρ =>
    if ρ i = some true then prune t₁ ρ
    else if ρ i = some false then prune t₀ ρ
    else .query i (prune t₀ (Function.update ρ i (some false)))
      (prune t₁ (Function.update ρ i (some true)))

theorem consistent_update {ρ : Fin n → Option Bool} {x : Fin n → Bool} (hx : Consistent ρ x)
    (i : Fin n) : Consistent (Function.update ρ i (some (x i))) x := by
  intro j b hj
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self] at hj
    exact Option.some.inj hj
  · rw [Function.update_of_ne hji] at hj
    exact hx j b hj

/-- Pruning does not change the answer on inputs consistent with the recorded answers. -/
theorem eval_prune (t : DTree n) (ρ : Fin n → Option Bool) (x : Fin n → Bool)
    (hx : Consistent ρ x) : (prune t ρ).eval x = t.eval x := by
  induction t generalizing ρ with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [prune]
    split_ifs with h1 h0
    · rw [ih₁ ρ hx, DTree.eval, hx i true h1]
      rfl
    · rw [ih₀ ρ hx, DTree.eval, hx i false h0]
      rfl
    · have hupd := consistent_update hx i
      cases hxi : x i
      · rw [hxi] at hupd
        simp only [DTree.eval, hxi, Bool.false_eq_true, ↓reduceIte]
        exact ih₀ _ hupd
      · rw [hxi] at hupd
        simp only [DTree.eval, hxi, ↓reduceIte]
        exact ih₁ _ hupd

/-- Some input consistent with `ρ` makes `t` query at least as many positions not recorded in
`ρ` as the depth of the pruned tree. -/
theorem exists_depth_prune_le_card_path (t : DTree n) (ρ : Fin n → Option Bool) :
    ∃ x, Consistent ρ x ∧ (prune t ρ).depth ≤ #{j ∈ t.path x | ρ j = none} := by
  induction t generalizing ρ with
  | leaf b =>
    refine ⟨fun i => (ρ i).getD false, fun i b hi => ?_, Nat.zero_le _⟩
    simp [hi]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [prune]
    split_ifs with h1 h0
    · obtain ⟨x, hx, hle⟩ := ih₁ ρ
      refine ⟨x, hx, hle.trans (card_le_card (filter_subset_filter _ ?_))⟩
      simp only [DTree.path, hx i true h1, ↓reduceIte]
      exact subset_insert _ _
    · obtain ⟨x, hx, hle⟩ := ih₀ ρ
      refine ⟨x, hx, hle.trans (card_le_card (filter_subset_filter _ ?_))⟩
      simp only [DTree.path, hx i false h0, Bool.false_eq_true, ↓reduceIte]
      exact subset_insert _ _
    · -- a new query: follow the deeper pruned subtree
      have hnone : ρ i = none := by
        rcases hρ : ρ i with _ | b
        · rfl
        · cases b
          · exact absurd hρ h0
          · exact absurd hρ h1
      -- one step: an input for the subtree `s` reached by answering `b` works for the node
      have step : ∀ (b : Bool) (s : DTree n) (x : Fin n → Bool),
          Consistent (Function.update ρ i (some b)) x →
          Consistent ρ x ∧ x i = b ∧
            #{j ∈ s.path x | Function.update ρ i (some b) j = none} + 1 ≤
              #{j ∈ insert i (s.path x) | ρ j = none} := by
        intro b s x hx
        refine ⟨fun j c hj => ?_, hx i b (Function.update_self ..), ?_⟩
        · have hji : j ≠ i := by
            rintro rfl
            rw [hnone] at hj
            exact (Option.some_ne_none c hj.symm).elim
          exact hx j c (by rw [Function.update_of_ne hji]; exact hj)
        · have hi : i ∉ ({j ∈ s.path x | Function.update ρ i (some b) j = none} :
              Finset (Fin n)) := by
            intro hmem
            have h2 := (mem_filter.mp hmem).2
            rw [Function.update_self] at h2
            exact Option.some_ne_none b h2
          rw [← card_insert_of_notMem hi]
          refine card_le_card fun j hj => ?_
          rcases mem_insert.mp hj with rfl | hj
          · exact mem_filter.mpr ⟨mem_insert_self _ _, hnone⟩
          · obtain ⟨hjp, hjn⟩ := mem_filter.mp hj
            have hji : j ≠ i := by
              rintro rfl
              rw [Function.update_self] at hjn
              exact Option.some_ne_none b hjn
            rw [Function.update_of_ne hji] at hjn
            exact mem_filter.mpr ⟨mem_insert_of_mem hjp, hjn⟩
      simp only [DTree.depth]
      by_cases hmax : (prune t₀ (Function.update ρ i (some false))).depth ≤
          (prune t₁ (Function.update ρ i (some true))).depth
      · obtain ⟨x, hx, hle⟩ := ih₁ (Function.update ρ i (some true))
        obtain ⟨hρ, hxi, hcard⟩ := step true t₁ x hx
        refine ⟨x, hρ, ?_⟩
        simp only [DTree.path, hxi, ↓reduceIte]
        rw [max_eq_right hmax]
        omega
      · obtain ⟨x, hx, hle⟩ := ih₀ (Function.update ρ i (some false))
        obtain ⟨hρ, hxi, hcard⟩ := step false t₀ x hx
        refine ⟨x, hρ, ?_⟩
        simp only [DTree.path, hxi, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_left (Nat.le_of_not_le hmax)]
        omega

/-- **A tree for `f` queries `D f` distinct positions on some input.** (The depth of a tree
can exceed this when a path repeats a query; pruning removes that slack.) -/
theorem exists_D_le_card_path {f : (Fin n → Bool) → Bool} (t : DTree n) (ht : t.eval = f) :
    ∃ x, Sens.D f ≤ #(t.path x) := by
  obtain ⟨x, -, hx⟩ := exists_depth_prune_le_card_path t fun _ => none
  refine ⟨x, le_trans (Sens.D_le_iff.mpr ⟨prune t fun _ => none, le_rfl, ?_⟩)
    (hx.trans (card_le_card (filter_subset _ _)))⟩
  funext y
  rw [eval_prune t _ y (fun i b hi => by simp at hi), ht]

/-- The number of queries on `x` is at least the number of distinct positions queried. -/
theorem card_path_le_cost (t : DTree n) (x : Fin n → Bool) : #(t.path x) ≤ cost t x := by
  induction t with
  | leaf b => simp [DTree.path]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [DTree.path, cost]
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    split_ifs
    · exact ih₁
    · exact ih₀

/-- **Worst-case cost is at least `D`.** A deterministic tree computing `f` makes at least
`D f` queries on some input. -/
theorem exists_D_le_cost {f : (Fin n → Bool) → Bool} (t : DTree n) (ht : t.eval = f) :
    ∃ x, Sens.D f ≤ cost t x := by
  obtain ⟨x, hx⟩ := exists_D_le_card_path t ht
  exact ⟨x, hx.trans (card_path_le_cost t x)⟩

/-! ### The separation -/

/-- **Deterministic side.** Every deterministic decision tree computing the NAND tree of
height `h` reads every leaf on some input. -/
theorem nandTree_det_reads_all (h : ℕ) (t : DTree (leaves h)) (ht : t.eval = nandTree h) :
    ∃ x, t.path x = univ := by
  obtain ⟨x, hx⟩ := exists_D_le_card_path t ht
  rw [D_nandTree, ← leaves_eq] at hx
  refine ⟨x, eq_univ_of_card _ (le_antisymm ?_ ?_)⟩
  · exact card_le_univ _
  · rwa [Fintype.card_fin]

/-- Every deterministic decision tree computing the NAND tree of height `h` makes at least
`2 ^ h` queries on some input. -/
theorem nandTree_det_cost (h : ℕ) (t : DTree (leaves h)) (ht : t.eval = nandTree h) :
    ∃ x, 2 ^ h ≤ cost t x := by
  obtain ⟨x, hx⟩ := exists_D_le_cost t ht
  rw [D_nandTree] at hx
  exact ⟨x, hx⟩

/-- **Randomized side.** The trees `rtree h σ` all compute the NAND tree of height `h` exactly,
and on every input their average number of queries is at most `(19/16) · (27/16) ^ h`. -/
theorem nandTree_rand_cost (h : ℕ) :
    (∀ σ : Seed h, (rtree h σ).eval = nandTree h) ∧
      ∀ x, (∑ σ : Seed h, (cost (rtree h σ) x : ℚ)) / Fintype.card (Seed h) ≤
        19 / 16 * (27 / 16) ^ h :=
  ⟨fun σ => funext fun x => rtree_eval h σ x, fun x => by
    rw [avg_cost_rtree]
    exact ecost_le h x⟩

/-- **Randomization helps for the NAND tree.** For height `h ≥ 2`: every deterministic tree
computing the NAND tree makes at least `2 ^ h` queries on some input, while the zero-error
randomized tree `rtree h` makes, on every input, fewer than `2 ^ h` queries on average. -/
theorem nandTree_separation (h : ℕ) (hh : 2 ≤ h) :
    (∀ t : DTree (leaves h), t.eval = nandTree h → ∃ x, 2 ^ h ≤ cost t x) ∧
      (∀ σ : Seed h, (rtree h σ).eval = nandTree h) ∧
      ∀ x, (∑ σ : Seed h, (cost (rtree h σ) x : ℚ)) / Fintype.card (Seed h) < 2 ^ h := by
  refine ⟨fun t ht => nandTree_det_cost h t ht, (nandTree_rand_cost h).1, fun x => ?_⟩
  exact lt_of_le_of_lt ((nandTree_rand_cost h).2 x) (bound_lt_two_pow h hh)

/-! ### Back to the bounded-error model of Part 1

Cutting the trees `rtree h σ` at a depth of about three times their average cost turns the
zero-error algorithm with small expected cost into a randomized tree of small depth with error
at most `1/3`, by Markov's inequality. -/

/-- Cut a tree at depth `d`: a query that would be the `(d + 1)`-st on its path is replaced by
the answer `false`. -/
def truncate {n : ℕ} : ℕ → DTree n → DTree n
  | _, .leaf b => .leaf b
  | 0, .query _ _ _ => .leaf false
  | d + 1, .query i t₀ t₁ => .query i (truncate d t₀) (truncate d t₁)

theorem depth_truncate (d : ℕ) (t : DTree n) : (truncate d t).depth ≤ d := by
  induction t generalizing d with
  | leaf b => simp [truncate, DTree.depth]
  | query i t₀ t₁ ih₀ ih₁ =>
    cases d with
    | zero => simp [truncate, DTree.depth]
    | succ d =>
      simp only [truncate, DTree.depth]
      exact Nat.succ_le_succ (max_le (ih₀ d) (ih₁ d))

/-- The cut tree gives the same answer on inputs on which the original tree asks at most `d`
queries. -/
theorem eval_truncate (d : ℕ) (t : DTree n) (x : Fin n → Bool) (h : cost t x ≤ d) :
    (truncate d t).eval x = t.eval x := by
  induction t generalizing d with
  | leaf b => simp [truncate]
  | query i t₀ t₁ ih₀ ih₁ =>
    cases d with
    | zero => simp [cost] at h
    | succ d =>
      simp only [cost] at h
      simp only [truncate, DTree.eval]
      split_ifs with hx
      · exact ih₁ d (by simpa [hx] using h)
      · exact ih₀ d (by simpa [hx] using h)

/-- Markov's inequality, counting form. -/
theorem markov_count {R : Type*} [Fintype R] (c : R → ℕ) (d : ℕ) :
    (d + 1) * #{r | d < c r} ≤ ∑ r, c r :=
  calc (d + 1) * #{r | d < c r} = ∑ _r ∈ ({r | d < c r} : Finset R), (d + 1) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ ({r | d < c r} : Finset R), c r :=
        sum_le_sum fun r hr => Nat.succ_le_of_lt (mem_filter.mp hr).2
    _ ≤ ∑ r, c r := sum_le_sum_of_subset (filter_subset _ _)

/-- **From expected cost to bounded error.** Let `T` be a zero-error randomized tree for `f`
whose total cost over the seeds, on every input, satisfies
`b * ∑ r, cost (T r) x ≤ a * ((d + 1) * |R|)` (average cost at most `(a / b) · (d + 1)`).
Then cutting every `T r` at depth `d` gives a randomized tree with error at most `a / b`. -/
theorem computesWithError_truncate {R : Type*} [Fintype R] (T : R → DTree n)
    (f : (Fin n → Bool) → Bool) (hT : ∀ r, (T r).eval = f) (a b d : ℕ)
    (hcost : ∀ x, b * ∑ r, cost (T r) x ≤ a * ((d + 1) * Fintype.card R)) :
    ComputesWithError (fun r => truncate d (T r)) f a b := by
  intro x
  have hsub : #{r | (truncate d (T r)).eval x ≠ f x} ≤ #{r | d < cost (T r) x} :=
    card_le_card fun r hr => by
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      by_contra hle
      exact hr (by rw [eval_truncate d (T r) x (Nat.le_of_not_lt hle), hT r])
  have hmarkov := markov_count (fun r => cost (T r) x) d
  have h1 : (d + 1) * (b * #{r | (truncate d (T r)).eval x ≠ f x}) ≤
      (d + 1) * (a * Fintype.card R) :=
    calc (d + 1) * (b * #{r | (truncate d (T r)).eval x ≠ f x})
        ≤ (d + 1) * (b * #{r | d < cost (T r) x}) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
      _ = b * ((d + 1) * #{r | d < cost (T r) x}) := by ring
      _ ≤ b * ∑ r, cost (T r) x := Nat.mul_le_mul_left _ hmarkov
      _ ≤ a * ((d + 1) * Fintype.card R) := hcost x
      _ = (d + 1) * (a * Fintype.card R) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos d)

/-- **A bounded-error randomized tree for the NAND tree.** If `(57/16) · (27/16) ^ h ≤ d + 1`,
the trees `rtree h σ` cut at depth `d` form a randomized decision tree of depth at most `d`
that computes the NAND tree of height `h` with error at most `1/3`. -/
theorem nandTree_bounded_error (h d : ℕ) (hd : (57 / 16 : ℚ) * (27 / 16) ^ h ≤ d + 1) :
    (∀ σ : Seed h, (truncate d (rtree h σ)).depth ≤ d) ∧
      ComputesWithError (fun σ : Seed h => truncate d (rtree h σ)) (nandTree h) 1 3 := by
  refine ⟨fun σ => depth_truncate d _,
    computesWithError_truncate _ _ (nandTree_rand_cost h).1 1 3 d fun x => ?_⟩
  have h1 := sum_cost_rtree h x
  have h2 := ecost_le h x
  have h3 : (0 : ℚ) < 2 ^ h := by positivity
  have h4 : 3 * ecost h x ≤ d + 1 := by linarith
  have h5 : (3 * ∑ σ : Seed h, (cost (rtree h σ) x : ℚ)) ≤ 1 * (((d : ℚ) + 1) * 2 ^ h) :=
    calc (3 * ∑ σ : Seed h, (cost (rtree h σ) x : ℚ)) = 2 ^ h * (3 * ecost h x) := by
          rw [h1]
          ring
      _ ≤ 2 ^ h * ((d : ℚ) + 1) := mul_le_mul_of_nonneg_left h4 h3.le
      _ = 1 * (((d : ℚ) + 1) * 2 ^ h) := by ring
  rw [card_seed]
  exact_mod_cast h5

/-- For `h ≥ 8` the depth bound `(57/16) · (27/16) ^ h` is below `2 ^ h`. -/
theorem bound3_lt_two_pow (h : ℕ) (hh : 8 ≤ h) : (57 / 16 : ℚ) * (27 / 16) ^ h < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    have hQ : (0 : ℚ) < 2 ^ h := by positivity
    rw [pow_succ, pow_succ]
    linarith

/-- **Randomization helps in the bounded-error model.** For every height `h` there is a
randomized decision tree for the NAND tree with error at most `1/3` and depth
`d ≤ (57/16) · (27/16) ^ h`. -/
theorem exists_rand_tree_nandTree (h : ℕ) :
    ∃ (d : ℕ) (T : Seed h → DTree (leaves h)), (d : ℚ) ≤ 57 / 16 * (27 / 16) ^ h ∧
      (∀ σ, (T σ).depth ≤ d) ∧ ComputesWithError T (nandTree h) 1 3 := by
  refine ⟨⌊(57 / 16 : ℚ) * (27 / 16) ^ h⌋₊,
    fun σ => truncate ⌊(57 / 16 : ℚ) * (27 / 16) ^ h⌋₊ (rtree h σ),
    Nat.floor_le (by positivity), ?_⟩
  exact nandTree_bounded_error h _ (Nat.lt_floor_add_one _).le

/-- **Separation for the NAND tree in the bounded-error model.** For height `h ≥ 8` there is a
randomized decision tree with error at most `1/3` and depth `d < 2 ^ h`, while by
`nandTree_needs_all_queries` every deterministic decision tree has depth at least `2 ^ h`. -/
theorem nandTree_bounded_error_separation (h : ℕ) (hh : 8 ≤ h) :
    (∃ d < 2 ^ h, ∃ T : Seed h → DTree (leaves h),
        (∀ σ, (T σ).depth ≤ d) ∧ ComputesWithError T (nandTree h) 1 3) ∧
      ∀ t : DTree (leaves h), t.eval = nandTree h → 2 ^ h ≤ t.depth := by
  constructor
  · obtain ⟨d, T, hd, hdepth, herr⟩ := exists_rand_tree_nandTree h
    refine ⟨d, ?_, T, hdepth, herr⟩
    have hlt : (d : ℚ) < 2 ^ h := lt_of_le_of_lt hd (bound3_lt_two_pow h hh)
    exact_mod_cast hlt
  · intro t ht
    rw [← leaves_eq]
    exact nandTree_needs_all_queries h t ht

end PvsNP.RandQuery
