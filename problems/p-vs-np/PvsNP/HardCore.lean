import Mathlib
import PvsNP.GoldreichLevin

/-!
# The Goldreich–Levin hard-core predicate theorem as a reduction, in counting form

Let `f : (Fin n → ZMod 2) → Y` be ANY function into any type `Y` (think of a candidate one-way
function) and let `P : Y → (Fin n → ZMod 2) → ZMod 2` be any *predictor*: given `f x` and `r`
it guesses the inner product `lin x r = ∑ i, x i * r i`. This file proves the reduction
"a predictor with noticeable advantage yields an inverter for `f`", by counting.

The inverter is `inverter P y s = candidates (P y) s`, the Goldreich–Levin candidate list of
`PvsNP.GoldreichLevin` for the function `P y`, computed from `y` and `k` seeds `s`. It never
sees `x`. It outputs at most `2 ^ k` candidates (`card_inverter_le`) and looks at `P y` only at
the at most `(2 ^ k - 1) * n` points `queries s` (`inverter_congr`, `card_queries_le`).

Everything is a counting statement. Throughout `ε = t / 2 ^ n`:
"`P` is right on at least a `1/2 + ε` fraction of the pairs `(x, r)`" is written
`4 ^ n + 2 ^ n * (2 * t) ≤ 2 * #{(x, r) | P (f x) r = lin x r}`.

## Results

* Part 1, `card_good_add_ge` and `card_good_ge` (averaging): if `P` is right on at least a
  `1/2 + ε` fraction of the pairs, then at least `t = ε * 2 ^ n` inputs `x` are *good*:
  `2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}`, i.e. `P (f x)` agrees with `lin x` on at least
  a `1/2 + ε/2` fraction of the points. General form: with advantage parameter `T` and
  threshold `t`, `T ≤ #Good + t`.
* Part 2, `good_seeds`: for a good `x`, if `2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2` (that is,
  `2 ^ k - 1 ≥ 2 * n / ε ^ 2`), then `x ∈ inverter P (f x) s` for at least half of the seed
  tuples `s`. This is `gl_decode_half` applied to the function `P (f x)` and `a = x`.
* Part 3, `hardcore_reduction`: under the two hypotheses above,
  `t * (2 ^ n) ^ k ≤ 2 * #{(x, s) | ∃ z ∈ inverter P (f x) s, f z = f x}`: the inverter
  inverts `f` on at least an `ε / 2` fraction of all `2 ^ n * (2 ^ n) ^ k` pairs `(x, s)`.
  `hardcore_reduction_mem` is the same for "the list contains `x` itself" and needs no
  decidable equality on `Y`; `predictor_inverts` and `predictor_inverts_mem` are the general
  forms with separate `T` and `t`.
* `hardcore_bit`, the contrapositive: if the inverter built from `P` inverts `f` on fewer than
  an `ε / 2` fraction of the pairs `(x, s)`, then `P` is right on fewer than a `1/2 + ε`
  fraction of the pairs `(x, r)`. In words: if `f` is hard to invert by these inverters, then
  the inner product `lin x r` is hard to predict from `(f x, r)`.
* Part 4, non-vacuity: `perfect_predictor` and the example after it (for `f = id` and
  `P y r = lin y r` all hypotheses of `hardcore_reduction` hold), and `zero_predictor_fails`
  with the example after it (for `f = id` and `P = 0` the hypotheses of `hardcore_bit` hold
  for every `t ≥ 5` and a suitable `k`).

## What is not formalised

This is the reduction "predictor ⇒ inverter" in counting form for arbitrary functions `f`.
The statements are per predictor, with the explicit inverter above; they do not quantify over
"all efficient inverters", because without a bound on computation every function can be
inverted by brute force, so such a hypothesis would be unsatisfiable. One-way functions as a
complexity-theoretic notion (polynomial time, negligible success probability), the running
time of the inverter, and the usual asymptotic statement of the Goldreich–Levin theorem are
NOT formalised. The existence of one-way functions, which would imply P ≠ NP, is not addressed
at all; nothing in this file says anything about P versus NP.
-/

namespace PvsNP.GL

open Finset PvsNP.BLR

variable {n k : ℕ} {Y : Type*}

/-! ## Part 1: averaging over the inputs -/

/-- Counting pairs row by row. -/
theorem card_pairs_eq_sum {α β : Type*} [Fintype α] [Fintype β] (Q : α → β → Prop)
    [∀ a, DecidablePred (Q a)] :
    #{p : α × β | Q p.1 p.2} = ∑ a, #{b | Q a b} := by
  simp only [card_filter]
  exact Fintype.sum_prod_type _

/-- **Averaging (Markov).** Suppose the predictor `P` is right on at least
`(4 ^ n + 2 ^ n * T) / 2` of the `4 ^ n` pairs `(x, r)`, that is, on a `1/2 + T / (2 * 2 ^ n)`
fraction. Call `x` *good* (for the threshold `t`) if `P (f x)` agrees with `lin x` on at least
`(2 ^ n + t) / 2` points `r`. Then at least `T - t` inputs are good. -/
theorem card_good_add_ge (f : (Fin n → ZMod 2) → Y) (P : Y → (Fin n → ZMod 2) → ZMod 2)
    (T t : ℕ)
    (hP : 4 ^ n + 2 ^ n * T
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2}) :
    T ≤ #{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} + t := by
  have hrow : ∀ x : Fin n → ZMod 2, 2 * #{r | P (f x) r = lin x r}
      ≤ 2 ^ n + 2 ^ n * (if 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r} then 1 else 0) + t := by
    intro x
    have hle : #{r | P (f x) r = lin x r} ≤ 2 ^ n := by
      rw [← card_points]
      exact card_le_univ _
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ n := ⟨_, rfl⟩
    rw [← hN] at hle ⊢
    split_ifs with h <;> omega
  have hsum : 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2}
      ≤ 2 ^ n * 2 ^ n + 2 ^ n * #{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}}
        + 2 ^ n * t := by
    rw [card_pairs_eq_sum (fun x r => P (f x) r = lin x r), mul_sum]
    refine (sum_le_sum fun x _ => hrow x).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, sum_boole,
      card_univ, card_points]
    simp only [smul_eq_mul, Nat.cast_id]
  rw [four_pow_nat] at hP
  have h3 : 2 ^ n * T
      ≤ 2 ^ n * (#{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} + t) := by
    rw [mul_add]
    linarith
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- **Averaging**, the case `T = 2 * t`: if `P` is right on a `1/2 + ε` fraction of the pairs
(`ε = t / 2 ^ n`), then at least an `ε` fraction of the inputs `x` are good in the sense that
`P (f x)` agrees with `lin x` on a `1/2 + ε/2` fraction of the points. -/
theorem card_good_ge (f : (Fin n → ZMod 2) → Y) (P : Y → (Fin n → ZMod 2) → ZMod 2) (t : ℕ)
    (hP : 4 ^ n + 2 ^ n * (2 * t)
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2}) :
    t ≤ #{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} := by
  have h := card_good_add_ge f P (2 * t) t hP
  omega

/-! ## Part 2: the inverter, and inversion on good inputs -/

/-- The inverter built from a predictor `P`. Given `y` (meant to be `f x`) and seeds `s`, it
outputs the Goldreich–Levin candidate list for the function `P y`. It does not see `x`. -/
def inverter (P : Y → (Fin n → ZMod 2) → ZMod 2) (y : Y) (s : Fin k → Fin n → ZMod 2) :
    Finset (Fin n → ZMod 2) :=
  candidates (P y) s

/-- The inverter outputs at most `2 ^ k` candidates. -/
theorem card_inverter_le (P : Y → (Fin n → ZMod 2) → ZMod 2) (y : Y)
    (s : Fin k → Fin n → ZMod 2) : #(inverter P y s) ≤ 2 ^ k :=
  card_candidates_le _ _

/-- **Inversion on a good input.** If `P (f x)` agrees with `lin x` on at least
`(2 ^ n + t) / 2` points and `2 ^ k - 1 ≥ 2 * n * 4 ^ n / t ^ 2`, then for at least half of the
seed tuples the inverter's list for `f x` contains `x`. -/
theorem good_seeds (f : (Fin n → ZMod 2) → Y) (P : Y → (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hx : 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r})
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2) :
    (2 ^ n) ^ k ≤ 2 * #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s} := by
  have h := gl_decode_half (k := k) (P (f x)) x t ht hx hk
  have hsplit : #{s : Fin k → Fin n → ZMod 2 | decode (P (f x)) s (fun j => lin x (s j)) = x}
      + #{s : Fin k → Fin n → ZMod 2 | decode (P (f x)) s (fun j => lin x (s j)) ≠ x}
      = (2 ^ n) ^ k := by
    rw [← card_seeds, ← card_univ]
    exact card_filter_add_card_filter_not _
  have hsub : #{s : Fin k → Fin n → ZMod 2 | decode (P (f x)) s (fun j => lin x (s j)) = x}
      ≤ #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s} := by
    refine card_le_card fun s hs => ?_
    rw [mem_filter] at hs ⊢
    exact ⟨mem_univ _, mem_image.mpr ⟨fun j => lin x (s j), mem_univ _, hs.2⟩⟩
  omega

/-! ## Part 3: predictor implies inverter -/

/-- The reduction, general form, counting the pairs `(x, s)` for which the inverter's list
for `f x` contains `x` itself: if `P` is right on at least `(4 ^ n + 2 ^ n * T) / 2` pairs
`(x, r)`, then for every threshold `t > 0` with `2 ^ k - 1 ≥ 2 * n * 4 ^ n / t ^ 2` the
inverter finds `x` for at least `(T - t) * (2 ^ n) ^ k / 2` pairs `(x, s)`. -/
theorem predictor_inverts_mem (f : (Fin n → ZMod 2) → Y)
    (P : Y → (Fin n → ZMod 2) → ZMod 2) (T t : ℕ) (ht : 0 < t)
    (hP : 4 ^ n + 2 ^ n * T
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2})
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2) :
    T * (2 ^ n) ^ k
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) | p.1 ∈ inverter P (f p.1) p.2}
        + t * (2 ^ n) ^ k := by
  rw [card_pairs_eq_sum (fun x (s : Fin k → Fin n → ZMod 2) => x ∈ inverter P (f x) s)]
  have h1 := card_good_add_ge f P T t hP
  have h2 : #{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} * (2 ^ n) ^ k
      ≤ 2 * ∑ x, #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s} := by
    calc #{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} * (2 ^ n) ^ k
        = ∑ _x ∈ ({x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} :
            Finset (Fin n → ZMod 2)), (2 ^ n) ^ k := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ ({x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} :
            Finset (Fin n → ZMod 2)),
            2 * #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s} :=
          sum_le_sum fun x hx => good_seeds f P x t ht (mem_filter.mp hx).2 hk
      _ ≤ ∑ x, 2 * #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s} :=
          sum_le_sum_of_subset (subset_univ _)
      _ = 2 * ∑ x, #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s} :=
          (mul_sum _ _ _).symm
  calc T * (2 ^ n) ^ k
      ≤ (#{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} + t) * (2 ^ n) ^ k :=
        Nat.mul_le_mul_right _ h1
    _ = #{x | 2 ^ n + t ≤ 2 * #{r | P (f x) r = lin x r}} * (2 ^ n) ^ k
          + t * (2 ^ n) ^ k := add_mul _ _ _
    _ ≤ 2 * ∑ x, #{s : Fin k → Fin n → ZMod 2 | x ∈ inverter P (f x) s}
          + t * (2 ^ n) ^ k := Nat.add_le_add_right h2 _

/-- The reduction, general form: the same bound for the pairs `(x, s)` on which the inverter
*inverts* `f`, meaning that its list for `f x` contains some preimage `z` of `f x`. -/
theorem predictor_inverts [DecidableEq Y] (f : (Fin n → ZMod 2) → Y)
    (P : Y → (Fin n → ZMod 2) → ZMod 2) (T t : ℕ) (ht : 0 < t)
    (hP : 4 ^ n + 2 ^ n * T
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2})
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2) :
    T * (2 ^ n) ^ k
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
            ∃ z ∈ inverter P (f p.1) p.2, f z = f p.1}
        + t * (2 ^ n) ^ k := by
  refine (predictor_inverts_mem f P T t ht hP hk).trans ?_
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card ?_)) _
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨mem_univ _, p.1, hp.2, rfl⟩

/-- **The Goldreich–Levin theorem as a reduction (predictor ⇒ inverter), counting form.**
Let `f` be any function on `(ZMod 2)^n` and `P` any predictor. Put `ε = t / 2 ^ n`. If
`P (f x) r = lin x r` for at least a `1/2 + ε` fraction of the pairs `(x, r)`, and
`2 ^ k - 1 ≥ 2 * n * 4 ^ n / t ^ 2 = 2 * n / ε ^ 2`, then the inverter built from `P`, which
outputs at most `2 ^ k` candidates, inverts `f` on at least an `ε / 2` fraction of the pairs
`(x, s)` of an input and a seed tuple. -/
theorem hardcore_reduction [DecidableEq Y] (f : (Fin n → ZMod 2) → Y)
    (P : Y → (Fin n → ZMod 2) → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hP : 4 ^ n + 2 ^ n * (2 * t)
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2})
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2) :
    t * (2 ^ n) ^ k
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
            ∃ z ∈ inverter P (f p.1) p.2, f z = f p.1} := by
  have h := predictor_inverts (k := k) f P (2 * t) t ht hP hk
  have e : 2 * t * (2 ^ n) ^ k = t * (2 ^ n) ^ k + t * (2 ^ n) ^ k := by ring
  rw [e] at h
  exact Nat.le_of_add_le_add_right h

/-- The same statement for the pairs `(x, s)` on which the inverter's list contains `x`
itself; this needs no decidable equality on the codomain. -/
theorem hardcore_reduction_mem (f : (Fin n → ZMod 2) → Y)
    (P : Y → (Fin n → ZMod 2) → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hP : 4 ^ n + 2 ^ n * (2 * t)
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2})
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2) :
    t * (2 ^ n) ^ k
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
            p.1 ∈ inverter P (f p.1) p.2} := by
  have h := predictor_inverts_mem (k := k) f P (2 * t) t ht hP hk
  have e : 2 * t * (2 ^ n) ^ k = t * (2 ^ n) ^ k + t * (2 ^ n) ^ k := by ring
  rw [e] at h
  exact Nat.le_of_add_le_add_right h

/-- **Hard-core bit, contrapositive form.** Put `ε = t / 2 ^ n` and let
`2 ^ k - 1 ≥ 2 * n / ε ^ 2`. If the inverter built from the predictor `P` inverts `f` on fewer
than an `ε / 2` fraction of the pairs `(x, s)`, then `P` guesses the inner product `lin x r`
from `(f x, r)` on fewer than a `1/2 + ε` fraction of the pairs `(x, r)`. -/
theorem hardcore_bit [DecidableEq Y] (f : (Fin n → ZMod 2) → Y)
    (P : Y → (Fin n → ZMod 2) → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2)
    (hinv : 2 * #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
        ∃ z ∈ inverter P (f p.1) p.2, f z = f p.1} < t * (2 ^ n) ^ k) :
    2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (f p.1) p.2 = lin p.1 p.2}
      < 4 ^ n + 2 ^ n * (2 * t) := by
  by_contra hc
  exact absurd (hardcore_reduction f P t ht (not_lt.mp hc) hk) (not_le.mpr hinv)

/-! ## The inverter uses the predictor only as an oracle, at few points -/

/-- The points at which the decoder evaluates its function: `r_J + e_i` for nonempty
`J ⊆ Fin k` and coordinates `i`. -/
def queries (s : Fin k → Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  (subsets k ×ˢ (univ : Finset (Fin n))).image fun p => rsum p.1 s + Pi.single p.2 1

/-- There are at most `(2 ^ k - 1) * n` query points. -/
theorem card_queries_le (s : Fin k → Fin n → ZMod 2) : #(queries s) ≤ (2 ^ k - 1) * n := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, card_subsets, card_univ, Fintype.card_fin]

/-- The candidate list depends on the function only through its values at the query
points. -/
theorem candidates_congr (g g' : (Fin n → ZMod 2) → ZMod 2) (s : Fin k → Fin n → ZMod 2)
    (h : ∀ q ∈ queries s, g q = g' q) : candidates g s = candidates g' s := by
  have hd : decode g s = decode g' s := by
    funext b i
    show majority g (Pi.single i 1) s b = majority g' (Pi.single i 1) s b
    have e : ({J ∈ subsets k | vote g (Pi.single i 1) s b J = 1} : Finset (Finset (Fin k)))
        = {J ∈ subsets k | vote g' (Pi.single i 1) s b J = 1} := by
      refine filter_congr fun J hJ => ?_
      have hq : g (rsum J s + Pi.single i 1) = g' (rsum J s + Pi.single i 1) :=
        h _ (mem_image.mpr ⟨(J, i), mem_product.mpr ⟨hJ, mem_univ _⟩, rfl⟩)
      unfold vote
      rw [hq]
    unfold majority
    rw [e]
  unfold candidates
  rw [hd]

/-- The inverter consults the predictor `P y` only at the at most `(2 ^ k - 1) * n` query
points determined by the seeds. -/
theorem inverter_congr (P P' : Y → (Fin n → ZMod 2) → ZMod 2) (y : Y)
    (s : Fin k → Fin n → ZMod 2) (h : ∀ q ∈ queries s, P y q = P' y q) :
    inverter P y s = inverter P' y s :=
  candidates_congr _ _ s h

/-! ## Part 4: the hypotheses are satisfiable -/

/-- For the identity function and the perfect predictor `P y r = lin y r` every pair is
predicted correctly, so the hypothesis of `hardcore_reduction` holds whenever
`2 * t ≤ 2 ^ n`. -/
theorem perfect_predictor (t : ℕ) (ht : 2 * t ≤ 2 ^ n) :
    4 ^ n + 2 ^ n * (2 * t)
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
          (fun (y : Fin n → ZMod 2) r => lin y r) (id p.1) p.2 = lin p.1 p.2} := by
  have h : #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
      (fun (y : Fin n → ZMod 2) r => lin y r) (id p.1) p.2 = lin p.1 p.2} = 2 ^ n * 2 ^ n := by
    have hall : ({p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
        (fun (y : Fin n → ZMod 2) r => lin y r) (id p.1) p.2 = lin p.1 p.2} :
        Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = univ :=
      filter_true_of_mem fun p _ => rfl
    rw [hall, card_univ, Fintype.card_prod, card_points]
  rw [h, four_pow_nat]
  have h2 : 2 ^ n * (2 * t) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ ht
  omega

/-- All hypotheses of `hardcore_reduction` hold together for `f = id`, the perfect predictor,
`t = 1` and a suitable `k`, for every `n ≥ 1`. -/
example (hn : 0 < n) : ∃ t k : ℕ, 0 < t ∧
    4 ^ n + 2 ^ n * (2 * t)
      ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
          (fun (y : Fin n → ZMod 2) r => lin y r) (id p.1) p.2 = lin p.1 p.2} ∧
    2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2 := by
  obtain ⟨k, hk⟩ := exists_k_large (2 * (n * 4 ^ n)) (1 ^ 2) (by norm_num)
  refine ⟨1, k, one_pos, perfect_predictor 1 ?_, hk.le⟩
  calc 2 * 1 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

/-- For `f = id` and the constant predictor `P = 0` the inverter's lists contain only constant
vectors, so it inverts at most `2 * (2 ^ n) ^ k` of the `2 ^ n * (2 ^ n) ^ k` pairs. -/
theorem zero_predictor_fails :
    #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
        ∃ z ∈ inverter (fun (_ _ : Fin n → ZMod 2) => (0 : ZMod 2)) (id p.1) p.2, id z = id p.1}
      ≤ 2 * (2 ^ n) ^ k := by
  have hconst : ∀ (s : Fin k → Fin n → ZMod 2) (z : Fin n → ZMod 2),
      z ∈ candidates (fun _ : Fin n → ZMod 2 => (0 : ZMod 2)) s → ∀ i i', z i = z i' := by
    intro s z hz i i'
    obtain ⟨b, -, rfl⟩ := mem_image.mp hz
    rfl
  have hsub : ({p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
        ∃ z ∈ inverter (fun (_ _ : Fin n → ZMod 2) => (0 : ZMod 2)) (id p.1) p.2,
          id z = id p.1} : Finset ((Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2)))
      ⊆ ({(fun _ => 0), (fun _ => 1)} : Finset (Fin n → ZMod 2))
        ×ˢ (univ : Finset (Fin k → Fin n → ZMod 2)) := by
    intro p hp
    obtain ⟨z, hz, hzx⟩ := (mem_filter.mp hp).2
    have hzx' : z = p.1 := hzx
    rw [hzx'] at hz
    have hc := hconst p.2 p.1 hz
    rw [mem_product, mem_insert, mem_singleton]
    refine ⟨?_, mem_univ _⟩
    rcases isEmpty_or_nonempty (Fin n) with hE | ⟨⟨i₀⟩⟩
    · left
      funext i
      exact (hE.false i).elim
    · have h01 : p.1 i₀ = 0 ∨ p.1 i₀ = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _
      rcases h01 with h0 | h1
      · left
        funext i
        rw [hc i i₀, h0]
      · right
        funext i
        rw [hc i i₀, h1]
  calc _ ≤ #(({(fun _ => 0), (fun _ => 1)} : Finset (Fin n → ZMod 2))
          ×ˢ (univ : Finset (Fin k → Fin n → ZMod 2))) := card_le_card hsub
    _ = #({(fun _ => 0), (fun _ => 1)} : Finset (Fin n → ZMod 2)) * (2 ^ n) ^ k := by
        rw [card_product, card_univ, card_seeds]
    _ ≤ 2 * (2 ^ n) ^ k := Nat.mul_le_mul_right _ card_le_two

/-- The hypotheses `hk` and `hinv` of `hardcore_bit` are satisfiable together with a small
threshold: for `f = id` and the constant predictor `P = 0` they hold for every `t ≥ 5` and a
suitable `k`. -/
example (t : ℕ) (ht : 5 ≤ t) : ∃ k : ℕ, 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2 ∧
    2 * #{p : (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) |
        ∃ z ∈ inverter (fun (_ _ : Fin n → ZMod 2) => (0 : ZMod 2)) (id p.1) p.2, id z = id p.1}
      < t * (2 ^ n) ^ k := by
  obtain ⟨k, hk⟩ := exists_k_large (2 * (n * 4 ^ n)) (t ^ 2) (pow_pos (by omega) 2)
  refine ⟨k, hk.le, ?_⟩
  have h := zero_predictor_fails (n := n) (k := k)
  have hpos : 0 < (2 ^ n) ^ k := by positivity
  have h5 : 5 * (2 ^ n) ^ k ≤ t * (2 ^ n) ^ k := Nat.mul_le_mul_right _ ht
  omega

end PvsNP.GL
