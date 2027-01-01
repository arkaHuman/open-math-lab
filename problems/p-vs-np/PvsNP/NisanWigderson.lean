import Mathlib
import PvsNP.Designs

/-!
# The Nisan–Wigderson generator: distinguisher ⇒ approximator

This file formalizes, in counting form, the reduction "distinguisher ⇒ approximator" behind
the Nisan–Wigderson theorem ("hardness versus randomness"). A test that tells the output of
the generator from uniform bits is turned into a function that agrees with the underlying
function `f` on noticeably more than half of the inputs, and that consists of one call to the
test applied to functions of few input bits.

All probabilities are counting statements over finite types: `Pr[T (G z)] = A / |Z|` and
`Pr[T u] = U / 2 ^ m` are compared through the integer `|A * 2 ^ m - U * |Z||`, called the
*gap* `Δ` below.

## Part 1: Yao's hybrid argument and next-bit prediction (any generator)

For a finite type `Z` of seeds, a generator `G : Z → (Fin m → Bool)` and a test
`T : (Fin m → Bool) → Bool` with `|A * 2 ^ m - U * |Z|| ≥ Δ` and `0 < m`:

* `exists_hybrid_gap` (hybrids): the `k`-th hybrid `hybrid k (G z) u` is `G z` on the
  coordinates `< k` and `u` on the others; `hybridCount G T k` counts the pairs `(z, u)` whose
  `k`-th hybrid is accepted. There is `k < m` with
  `|hybridCount G T (k + 1) - hybridCount G T k| * m ≥ Δ`.
* `exists_next_bit_predictor` (next-bit predictor): there are `k` and a bit `c` with
  `2 * #{(z, u) | predictor T k c (G z) u = G z k} * m ≥ |Z| * 2 ^ m * m + 2 * Δ`,
  so the predictor is right with probability at least `1 / 2 + Δ / (m * |Z| * 2 ^ m)`.
  Here `predictor T k c w u = xor c (xor (u k) (T (hybrid k w u)))`; for `c = true` this is the
  classical predictor (answer `u k` if `T` accepts, else its complement). It reads `w` only on
  the coordinates `< k` (`predictor_congr`).
* `exists_next_bit_predictor_fixed` (averaging): the random bits can be fixed to some `u₀`,
  with `2 * #{z | predictor T k c (G z) u₀ = G z k} * m * 2 ^ m ≥ |Z| * 2 ^ m * m + 2 * Δ`.

The proof of the second item is the exact identity `predictor_count_total`:
`2 * #{(z, u) | the classical predictor is right} + 2 * hybridCount k =
|Z| * 2 ^ m + 2 * hybridCount (k + 1)`, obtained by pairing each `u` with the string that
differs from it in position `k`. `pos_of_distinguishes` shows that `0 < m` follows from
`0 < Δ`.

## Part 2: the Nisan–Wigderson generator

For `f : (Fin ℓ → Bool) → Bool` and embeddings `e i : Fin ℓ ↪ Fin d` (`i : Fin m`; the design
sets are `S i = range (e i)`), the generator is `gen f e z i = f (z ∘ e i)`.

* `exists_approximator`: if `|#{z | T (gen f e z)} * 2 ^ m - #{u | T u} * 2 ^ d| ≥ Δ`, there are
  `k`, an assignment `y : Fin d → Bool`, bits `u₀` and a bit `c` with
  `2 * m * 2 ^ (m + d) * #{x | approximator f e T k y u₀ c x = f x} ≥
  2 ^ ℓ * (m * 2 ^ (m + d) + 2 * Δ)`, where
  `approximator f e T k y u₀ c x = xor c (T fun i => if i < k then f (seed (e k) y x ∘ e i)
  else u₀ i)` and `seed (e k) y x` is the seed holding `x` on `S k` and `y` elsewhere. So the
  approximator equals `f` with probability at least `1 / 2 + Δ / (m * 2 ^ (m + d))`.
* `distinguisher_gives_approximator`: the same, together with the statement that, if the sets
  `S i` pairwise share at most `a` points, each inner function `x ↦ f (seed (e k) y x ∘ e i)`
  with `i ≠ k` depends only on the at most `a` coordinates in `depSet e k i`
  (`card_depSet_le`, `seed_comp_congr`; `exists_table` gives the table).
* `gap_le_of_approximators_le`: the contrapositive form, bounding the gap of `T` when no
  approximator built from `T` is right on more than `B` inputs.
* `gap_const_true` and the `example` after it: the hypotheses hold together with a large gap
  for a constant `f`, so the statements are not vacuous.

The proof applies Part 1 to `gen f e` and then averages over the seed positions outside `S k`
(`exists_seed_average`), using that the `k`-th output bit on the seed `seed (e k) y x` is `f x`.

Interpretation (not formalized): each inner function is a table of size `2 ^ a`, so the
approximator is a small circuit with one `T`-gate; if `f` is hard to approximate for circuits
of that size, no small test tells the generator's output from uniform bits.

## Part 3: the polynomial design

`exists_polynomial_design` turns the design `PvsNP.Monotone.nw_design` (graphs of polynomials
of degree `< r` over a field with `q` elements) into embeddings, giving the parameters
`ℓ = q`, `d = q ^ 2`, `m = q ^ r`, `a = r - 1`; `nw_polynomial_design` states the reduction
for these parameters and `exists_prime_design` is the case of the field `ZMod p`.

## What is not proved

This is only the reduction "distinguisher ⇒ approximator", in counting form. Circuits, the
definition of hardness, and the conclusion `P = BPP` under a hardness assumption are not
formalized. No hardness assumption is proved, and nothing here says anything about P versus NP
by itself.
-/

namespace PvsNP.NW

open Finset

/-! ## General counting tools -/

section Counting

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Counting pairs fibrewise: the pairs satisfying `R` are counted by summing over the first
coordinate. -/
theorem card_filter_prod (R : α → β → Prop) [∀ a, DecidablePred (R a)] :
    #{p : α × β | R p.1 p.2} = ∑ a, #{b | R a b} := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- Counting pairs fibrewise, summing over the second coordinate. -/
theorem card_filter_prod' (R : α → β → Prop) [∀ a, DecidablePred (R a)] :
    #{p : α × β | R p.1 p.2} = ∑ b, #{a | R a b} := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type_right _

/-- Pairs whose first coordinate satisfies `Q`. -/
theorem card_filter_fst (Q : α → Prop) [DecidablePred Q] :
    #{p : α × β | Q p.1} = #{a | Q a} * Fintype.card β := by
  rw [card_filter_prod fun a _ => Q a]
  rw [Finset.sum_congr rfl fun a _ => (?_ : #{_b : β | Q a} = if Q a then Fintype.card β else 0)]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  · by_cases h : Q a <;> simp [h]

/-- Pairs whose second coordinate satisfies `Q`. -/
theorem card_filter_snd (Q : β → Prop) [DecidablePred Q] :
    #{p : α × β | Q p.2} = #{b | Q b} * Fintype.card α := by
  rw [card_filter_prod' fun _ b => Q b]
  rw [Finset.sum_congr rfl fun b _ => (?_ : #{_a : α | Q b} = if Q b then Fintype.card α else 0)]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  · by_cases h : Q b <;> simp [h]

/-- **Averaging**: some value `b` of the second coordinate does at least as well as the
average. -/
theorem exists_snd_average [Nonempty β] (R : α → β → Prop) [∀ a, DecidablePred (R a)] :
    ∃ b, #{p : α × β | R p.1 p.2} ≤ Fintype.card β * #{a | R a b} := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (univ : Finset β) (fun b => #{a | R a b})
    univ_nonempty
  refine ⟨b, ?_⟩
  rw [card_filter_prod']
  calc ∑ b', #{a | R a b'} ≤ (univ : Finset β).card • #{a | R a b} :=
        Finset.sum_le_card_nsmul _ _ _ fun b' hb' => hb b' hb'
    _ = Fintype.card β * #{a | R a b} := by rw [smul_eq_mul, card_univ]

end Counting

/-- **Telescoping**: one of the `m` steps from `s 0` to `s m` is at least `1 / m` of the
total change. -/
theorem exists_step_ge (s : ℕ → ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ k, k < m ∧ |s m - s 0| ≤ |s (k + 1) - s k| * m := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (range m) (fun k => |s (k + 1) - s k|)
    ⟨0, mem_range.mpr hm⟩
  refine ⟨k, mem_range.mp hk, ?_⟩
  calc |s m - s 0| = |∑ i ∈ range m, (s (i + 1) - s i)| := by rw [Finset.sum_range_sub]
    _ ≤ ∑ i ∈ range m, |s (i + 1) - s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (range m).card • |s (k + 1) - s k| := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = |s (k + 1) - s k| * m := by rw [card_range, nsmul_eq_mul, mul_comm]

/-! ## Part 1: hybrids and next-bit prediction -/

section Hybrid

variable {m : ℕ}

/-- The `k`-th hybrid of `w` and `u`: the coordinates `< k` come from `w` (a generator
output), the coordinates `≥ k` from `u` (independent random bits). -/
def hybrid (k : ℕ) (w u : Fin m → Bool) : Fin m → Bool :=
  fun i => if (i : ℕ) < k then w i else u i

/-- The last hybrid is the generator output. -/
theorem hybrid_last (w u : Fin m → Bool) : hybrid m w u = w := by
  funext i
  simp [hybrid]

/-- The hybrid number `0` is the random string. -/
theorem hybrid_zero (w u : Fin m → Bool) : hybrid 0 w u = u := by
  funext i
  simp [hybrid]

/-- Position `k` of the `k`-th hybrid is the random bit `u k`. -/
theorem hybrid_apply_self (k : Fin m) (w u : Fin m → Bool) : hybrid k w u k = u k := by
  simp [hybrid]

/-- The hybrid `k + 1` is the hybrid `k` with position `k` overwritten by `w k`. -/
theorem hybrid_succ (k : Fin m) (w u : Fin m → Bool) :
    hybrid (k + 1) w u = Function.update (hybrid k w u) k (w k) := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [hybrid]
  · rw [Function.update_of_ne hik]
    have hne : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    by_cases hlt : (i : ℕ) < k
    · have hlt' : (i : ℕ) < k + 1 := by omega
      simp only [hybrid, hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ (i : ℕ) < k + 1 := by omega
      simp only [hybrid, hlt, hlt', ↓reduceIte]

/-- Changing the random bit `u k` changes position `k` of the `k`-th hybrid. -/
theorem hybrid_update (k : Fin m) (w u : Fin m → Bool) (b : Bool) :
    hybrid k w (Function.update u k b) = Function.update (hybrid k w u) k b := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [hybrid]
  · rw [Function.update_of_ne hik]
    simp only [hybrid, Function.update_of_ne hik]

/-- The `k`-th hybrid reads `w` only on the coordinates `< k`. -/
theorem hybrid_congr (k : ℕ) {w w' : Fin m → Bool} (h : ∀ i : Fin m, (i : ℕ) < k → w i = w' i)
    (u : Fin m → Bool) : hybrid k w u = hybrid k w' u := by
  funext i
  by_cases hlt : (i : ℕ) < k
  · simp only [hybrid, hlt, ↓reduceIte, h i hlt]
  · simp only [hybrid, hlt, ↓reduceIte]

/-- The next-bit predictor obtained from a test `T`. It sees a string `w` (of which it reads
only the coordinates `< k`) and random bits `u`, runs `T` on the `k`-th hybrid, and guesses the
bit `w k`. For `c = true` this is the classical predictor: answer `u k` if `T` accepts and the
complement of `u k` otherwise. For `c = false` it is the complement of that guess. -/
def predictor (T : (Fin m → Bool) → Bool) (k : Fin m) (c : Bool) (w u : Fin m → Bool) : Bool :=
  xor c (xor (u k) (T (hybrid k w u)))

/-- The predictor reads its input `w` only on the coordinates `< k`. -/
theorem predictor_congr (T : (Fin m → Bool) → Bool) (k : Fin m) (c : Bool) {w w' : Fin m → Bool}
    (h : ∀ i : Fin m, i < k → w i = w' i) (u : Fin m → Bool) :
    predictor T k c w u = predictor T k c w' u := by
  unfold predictor
  rw [hybrid_congr k (fun i hi => h i (Fin.lt_def.mpr hi)) u]

/-- The two predictors `c = false` and `c = true` are complements of each other. -/
theorem predictor_false (T : (Fin m → Bool) → Bool) (k : Fin m) (w u : Fin m → Bool) :
    predictor T k false w u = !predictor T k true w u := by
  simp [predictor]

/-- Flipping the `k`-th bit of a string. -/
def flipAt (k : Fin m) (u : Fin m → Bool) : Fin m → Bool :=
  Function.update u k (!u k)

/-- Flipping a bit twice gives the string back. -/
theorem flipAt_involutive (k : Fin m) : Function.Involutive (flipAt k) := by
  intro u
  simp [flipAt]

/-- Twice a count is the count over the pairs `{u, flipAt k u}`. -/
theorem two_mul_card_filter_flip (k : Fin m) (p : (Fin m → Bool) → Prop) [DecidablePred p] :
    2 * #{u | p u} =
      ∑ u : Fin m → Bool, ((if p u then 1 else 0) + if p (flipAt k u) then 1 else 0) := by
  have h : ∑ u : Fin m → Bool, (if p (flipAt k u) then 1 else 0) =
      ∑ u : Fin m → Bool, if p u then 1 else 0 :=
    Equiv.sum_comp (flipAt_involutive k).toPerm (fun u => if p u then 1 else 0)
  rw [Finset.sum_add_distrib, h, ← Finset.card_filter, two_mul]

/-- The counting identity behind the next-bit predictor, for one fixed string `w`: over the
random bits `u`, twice the number of correct guesses of `w k` is `2 ^ m` plus twice the
difference of the acceptance counts of the hybrids `k + 1` and `k`. -/
theorem predictor_count (T : (Fin m → Bool) → Bool) (k : Fin m) (w : Fin m → Bool) :
    2 * #{u | predictor T k true w u = w k} + 2 * #{u | T (hybrid k w u) = true} =
      2 ^ m + 2 * #{u | T (hybrid (k + 1) w u) = true} := by
  have hcard : (2 : ℕ) ^ m = ∑ _u : Fin m → Bool, 1 := by simp
  rw [two_mul_card_filter_flip k, two_mul_card_filter_flip k, two_mul_card_filter_flip k, hcard,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : hybrid (k + 1) w (flipAt k u) = hybrid (k + 1) w u := by
    rw [hybrid_succ, hybrid_succ, flipAt, hybrid_update, Function.update_idem]
  have h2 : hybrid k w (flipAt k u) = Function.update (hybrid k w u) k (!u k) := by
    rw [flipAt, hybrid_update]
  have h3 : flipAt k u k = !u k := by simp [flipAt]
  rw [h1]
  unfold predictor
  rw [h2, h3]
  by_cases hb : u k = w k
  · have h4 : hybrid (k + 1) w u = hybrid k w u := by
      rw [hybrid_succ, ← hb, ← hybrid_apply_self k w u, Function.update_eq_self]
    rw [h4, ← hb]
    generalize T (hybrid k w u) = p
    generalize T (Function.update (hybrid k w u) k (!u k)) = q
    generalize u k = b
    revert b p q
    decide
  · have hb' : w k = !u k := by
      revert hb
      cases u k <;> cases w k <;> simp
    rw [hybrid_succ, hb']
    generalize T (hybrid k w u) = p
    generalize T (Function.update (hybrid k w u) k (!u k)) = q
    generalize u k = b
    revert b p q
    decide

end Hybrid

section Yao

variable {m : ℕ} {Z : Type*} [Fintype Z]

/-- The number of pairs (seed `z`, random string `u`) whose `k`-th hybrid is accepted by the
test `T`. -/
def hybridCount (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) (k : ℕ) : ℕ :=
  #{p : Z × (Fin m → Bool) | T (hybrid k (G p.1) p.2) = true}

/-- The last hybrid count is the acceptance count of the generator, times `2 ^ m`. -/
theorem hybridCount_last (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) :
    hybridCount G T m = #{z | T (G z) = true} * 2 ^ m := by
  unfold hybridCount
  simp only [hybrid_last]
  rw [card_filter_fst fun z => T (G z) = true]
  simp

/-- The hybrid count number `0` is the acceptance count of uniform strings, times `|Z|`. -/
theorem hybridCount_zero (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) :
    hybridCount G T 0 = #{u | T u = true} * Fintype.card Z := by
  unfold hybridCount
  simp only [hybrid_zero]
  exact card_filter_snd fun u => T u = true

/-- A test on strings of length `0` distinguishes nothing: a positive gap forces `0 < m`. -/
theorem pos_of_distinguishes (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) (Δ : ℕ)
    (hΔ : 0 < Δ)
    (hdist : (Δ : ℤ) ≤
      |(#{z | T (G z) = true} : ℤ) * 2 ^ m - #{u | T u = true} * Fintype.card Z|) :
    0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have h := (hybridCount_last G T).symm.trans (hybridCount_zero G T)
  have h0 : (#{z | T (G z) = true} : ℤ) * 2 ^ 0 - #{u | T u = true} * Fintype.card Z = 0 := by
    rw [sub_eq_zero]
    exact_mod_cast h
  rw [h0, abs_zero] at hdist
  omega

/-- **Yao's hybrid argument (Part 1a).** If the test `T` tells the generator `G` from uniform
strings with gap `Δ`, i.e. `|A * 2 ^ m - U * |Z|| ≥ Δ` where `A` and `U` count the accepted
seeds and the accepted strings, then two consecutive hybrids `k`, `k + 1` are told apart with
gap at least `Δ / m`: `|hybridCount G T (k + 1) - hybridCount G T k| * m ≥ Δ`, where both
counts are over the `|Z| * 2 ^ m` pairs (seed, random string). -/
theorem exists_hybrid_gap (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) (Δ : ℕ)
    (hm : 0 < m)
    (hdist : (Δ : ℤ) ≤
      |(#{z | T (G z) = true} : ℤ) * 2 ^ m - #{u | T u = true} * Fintype.card Z|) :
    ∃ k : Fin m, (Δ : ℤ) ≤ |(hybridCount G T (k + 1) : ℤ) - hybridCount G T k| * m := by
  obtain ⟨k, hk, hstep⟩ := exists_step_ge (fun k => (hybridCount G T k : ℤ)) hm
  refine ⟨⟨k, hk⟩, le_trans hdist ?_⟩
  rw [hybridCount_last, hybridCount_zero] at hstep
  push_cast at hstep
  exact hstep

/-- Summing `predictor_count` over the seeds: twice the number of pairs (seed, random string)
on which the classical predictor guesses the `k`-th output bit is `|Z| * 2 ^ m` plus twice the
difference of the hybrid counts `k + 1` and `k`. -/
theorem predictor_count_total (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) (k : Fin m) :
    2 * #{p : Z × (Fin m → Bool) | predictor T k true (G p.1) p.2 = G p.1 k} +
        2 * hybridCount G T k =
      Fintype.card Z * 2 ^ m + 2 * hybridCount G T (k + 1) := by
  unfold hybridCount
  rw [card_filter_prod fun z u => predictor T k true (G z) u = G z k,
    card_filter_prod fun z u => T (hybrid k (G z) u) = true,
    card_filter_prod fun z u => T (hybrid (k + 1) (G z) u) = true,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun z _ => predictor_count T k (G z),
    Finset.sum_add_distrib, Finset.sum_const, card_univ, smul_eq_mul]

/-- The predictor with `c = false` is right exactly where the one with `c = true` is wrong. -/
theorem predictor_count_compl (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) (k : Fin m) :
    #{p : Z × (Fin m → Bool) | predictor T k true (G p.1) p.2 = G p.1 k} +
        #{p : Z × (Fin m → Bool) | predictor T k false (G p.1) p.2 = G p.1 k} =
      Fintype.card Z * 2 ^ m := by
  have hiff : ∀ p : Z × (Fin m → Bool), predictor T k false (G p.1) p.2 = G p.1 k ↔
      ¬ predictor T k true (G p.1) p.2 = G p.1 k := by
    intro p
    rw [predictor_false]
    cases predictor T k true (G p.1) p.2 <;> cases G p.1 k <;> simp
  simp only [hiff]
  rw [Finset.card_filter_add_card_filter_not]
  simp

/-- **Next-bit prediction (Part 1b).** If `T` tells `G` from uniform with gap `Δ`, then for
some position `k` and some bit `c` the predictor `predictor T k c`, which reads only the
output bits before position `k` and random bits `u`, guesses the `k`-th output bit on at least
a `1 / 2 + Δ / (m * |Z| * 2 ^ m)` fraction of the pairs (seed, random string):
`2 * #{(z, u) | predictor T k c (G z) u = G z k} * m ≥ |Z| * 2 ^ m * m + 2 * Δ`. -/
theorem exists_next_bit_predictor (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool) (Δ : ℕ)
    (hm : 0 < m)
    (hdist : (Δ : ℤ) ≤
      |(#{z | T (G z) = true} : ℤ) * 2 ^ m - #{u | T u = true} * Fintype.card Z|) :
    ∃ (k : Fin m) (c : Bool),
      Fintype.card Z * 2 ^ m * m + 2 * Δ ≤
        2 * #{p : Z × (Fin m → Bool) | predictor T k c (G p.1) p.2 = G p.1 k} * m := by
  obtain ⟨k, hk⟩ := exists_hybrid_gap G T Δ hm hdist
  have h1 := predictor_count_total G T k
  have h2 := predictor_count_compl G T k
  rcases le_total (hybridCount G T k) (hybridCount G T (k + 1)) with hle | hle
  · obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
    rw [hD] at h1 hk
    have hk' : Δ ≤ D * m := by
      have h3 : ((hybridCount G T k + D : ℕ) : ℤ) - hybridCount G T k = D := by
        push_cast
        ring
      rw [h3, Nat.abs_cast] at hk
      exact_mod_cast hk
    refine ⟨k, true, ?_⟩
    nlinarith
  · obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
    rw [hD] at h1 hk
    have hk' : Δ ≤ D * m := by
      have h3 : (hybridCount G T (k + 1) : ℤ) - (hybridCount G T (k + 1) + D : ℕ) = -(D : ℤ) := by
        push_cast
        ring
      rw [h3, abs_neg, Nat.abs_cast] at hk
      exact_mod_cast hk
    refine ⟨k, false, ?_⟩
    nlinarith

/-- **Fixing the random bits (Part 1c).** The random string of the predictor can be fixed: for
some position `k`, bit `c` and fixed string `u₀`, the function `z ↦ predictor T k c (G z) u₀`
equals the `k`-th output bit `G z k` on at least a `1 / 2 + Δ / (m * |Z| * 2 ^ m)` fraction of
the seeds `z`: `2 * #{z | predictor T k c (G z) u₀ = G z k} * m * 2 ^ m ≥
|Z| * 2 ^ m * m + 2 * Δ`. -/
theorem exists_next_bit_predictor_fixed (G : Z → Fin m → Bool) (T : (Fin m → Bool) → Bool)
    (Δ : ℕ) (hm : 0 < m)
    (hdist : (Δ : ℤ) ≤
      |(#{z | T (G z) = true} : ℤ) * 2 ^ m - #{u | T u = true} * Fintype.card Z|) :
    ∃ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      Fintype.card Z * 2 ^ m * m + 2 * Δ ≤
        2 * #{z | predictor T k c (G z) u₀ = G z k} * m * 2 ^ m := by
  obtain ⟨k, c, h⟩ := exists_next_bit_predictor G T Δ hm hdist
  obtain ⟨u₀, hu⟩ := exists_snd_average
    fun (z : Z) (u : Fin m → Bool) => predictor T k c (G z) u = G z k
  have hc : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  rw [hc] at hu
  refine ⟨k, c, u₀, h.trans ?_⟩
  calc 2 * #{p : Z × (Fin m → Bool) | predictor T k c (G p.1) p.2 = G p.1 k} * m
      ≤ 2 * (2 ^ m * #{z | predictor T k c (G z) u₀ = G z k}) * m := by gcongr
    _ = 2 * #{z | predictor T k c (G z) u₀ = G z k} * m * 2 ^ m := by ring

end Yao

/-! ## Part 2: the Nisan–Wigderson generator -/

section Generator

variable {ℓ d m : ℕ}

/-- The Nisan–Wigderson generator. The `i`-th output bit is `f` applied to the seed bits in
the `i`-th set of the design, `S i = range (e i)`, read in the order given by `e i`. -/
def gen (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d)) (z : Fin d → Bool) :
    Fin m → Bool :=
  fun i => f (z ∘ e i)

/-- The seed that carries the input `x` on the set `S = range ι` (position `ι t` holds `x t`)
and agrees with the fixed assignment `y` outside `S`. -/
noncomputable def seed (ι : Fin ℓ ↪ Fin d) (y : Fin d → Bool) (x : Fin ℓ → Bool) : Fin d → Bool :=
  Function.extend ι x y

/-- On the set `S`, the seed holds `x`. -/
theorem seed_apply (ι : Fin ℓ ↪ Fin d) (y : Fin d → Bool) (x : Fin ℓ → Bool) (t : Fin ℓ) :
    seed ι y x (ι t) = x t :=
  ι.injective.extend_apply x y t

/-- Outside the set `S`, the seed holds `y`. -/
theorem seed_apply_of_notMem (ι : Fin ℓ ↪ Fin d) (y : Fin d → Bool) (x : Fin ℓ → Bool)
    {j : Fin d} (hj : ¬ ∃ t, ι t = j) : seed ι y x j = y j :=
  Function.extend_apply' x y j hj

/-- Reading the seed back on `S` returns `x`. -/
theorem seed_comp (ι : Fin ℓ ↪ Fin d) (y : Fin d → Bool) (x : Fin ℓ → Bool) :
    seed ι y x ∘ ι = x :=
  funext (seed_apply ι y x)

/-- Putting the `S`-part of `y` back into a seed built from `y` gives `y` again. -/
theorem seed_seed (ι : Fin ℓ ↪ Fin d) (y : Fin d → Bool) (x : Fin ℓ → Bool) :
    seed ι (seed ι y x) (y ∘ ι) = y := by
  funext j
  by_cases hj : ∃ t, ι t = j
  · obtain ⟨t, rfl⟩ := hj
    rw [seed_apply]
    rfl
  · rw [seed_apply_of_notMem _ _ _ hj, seed_apply_of_notMem _ _ _ hj]

/-- Double counting: the pairs `(x, y)` whose seed `seed ι y x` satisfies `Q` are `2 ^ ℓ` times
the seeds satisfying `Q`. -/
theorem card_filter_seed (ι : Fin ℓ ↪ Fin d) (Q : (Fin d → Bool) → Prop) [DecidablePred Q] :
    #{p : (Fin ℓ → Bool) × (Fin d → Bool) | Q (seed ι p.2 p.1)} = 2 ^ ℓ * #{z | Q z} := by
  have hinv : Function.Involutive
      fun p : (Fin ℓ → Bool) × (Fin d → Bool) => (p.2 ∘ ι, seed ι p.2 p.1) := by
    rintro ⟨x, y⟩
    exact Prod.ext (seed_comp ι y x) (seed_seed ι y x)
  rw [Finset.card_bijective _ hinv.bijective
      (t := ({p : (Fin ℓ → Bool) × (Fin d → Bool) | Q p.2} : Finset _))
      (fun p => by simp only [mem_filter, mem_univ, true_and]),
    card_filter_snd Q, mul_comm]
  simp

/-- **Averaging over the seed outside `S`.** For every property `Q` of seeds there is a fixed
assignment `y` such that the fraction of inputs `x` with `Q (seed ι y x)` is at least the
fraction of seeds with `Q`. -/
theorem exists_seed_average (ι : Fin ℓ ↪ Fin d) (Q : (Fin d → Bool) → Prop) [DecidablePred Q] :
    ∃ y : Fin d → Bool, 2 ^ ℓ * #{z | Q z} ≤ 2 ^ d * #{x | Q (seed ι y x)} := by
  obtain ⟨y, hy⟩ := exists_snd_average
    fun (x : Fin ℓ → Bool) (y : Fin d → Bool) => Q (seed ι y x)
  have hc : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [card_filter_seed, hc] at hy
  exact ⟨y, hy⟩

/-- The approximator for `f` extracted from a test `T`: plug `x` into the seed positions
`S k`, fix all other seed positions by `y`, compute the output bits before position `k` with
the generator, fill the other positions with the fixed bits `u₀`, run `T` once, and xor the
answer with the constant `c`. -/
noncomputable def approximator (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d))
    (T : (Fin m → Bool) → Bool) (k : Fin m) (y : Fin d → Bool) (u₀ : Fin m → Bool) (c : Bool)
    (x : Fin ℓ → Bool) : Bool :=
  xor c (T fun i => if i < k then f (seed (e k) y x ∘ e i) else u₀ i)

/-- The next-bit predictor of Part 1, run on the generator with the seed `seed (e k) y x`, is
the approximator (with the constant `c` adjusted by the fixed bit `u₀ k`). -/
theorem predictor_gen_seed (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d))
    (T : (Fin m → Bool) → Bool) (k : Fin m) (y : Fin d → Bool) (u₀ : Fin m → Bool) (c : Bool)
    (x : Fin ℓ → Bool) :
    predictor T k c (gen f e (seed (e k) y x)) u₀ =
      approximator f e T k y u₀ (xor c (u₀ k)) x := by
  unfold predictor approximator
  rw [Bool.xor_assoc]
  rfl

/-- The `k`-th output bit of the generator on the seed `seed (e k) y x` is `f x`. -/
theorem gen_seed_self (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d)) (k : Fin m)
    (y : Fin d → Bool) (x : Fin ℓ → Bool) : gen f e (seed (e k) y x) k = f x := by
  unfold gen
  rw [seed_comp]

/-- The coordinates `t` of the input `x` whose seed position `e k t` also lies in the design
set `S i`. The `i`-th output bit, as a function of `x`, depends only on these. -/
def depSet (e : Fin m → (Fin ℓ ↪ Fin d)) (k i : Fin m) : Finset (Fin ℓ) :=
  {t | e k t ∈ univ.map (e i)}

/-- In a design with intersections of size at most `a`, the dependence set has at most `a`
elements. -/
theorem card_depSet_le (e : Fin m → (Fin ℓ ↪ Fin d)) {a : ℕ}
    (ha : ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a) {k i : Fin m} (hik : i ≠ k) :
    #(depSet e k i) ≤ a := by
  calc #(depSet e k i) = #((depSet e k i).map (e k)) := (card_map _).symm
    _ ≤ #(univ.map (e i) ∩ univ.map (e k)) := by
        refine card_le_card fun j hj => ?_
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hj
        exact mem_inter.mpr ⟨(mem_filter.mp ht).2, mem_map_of_mem _ (mem_univ t)⟩
    _ ≤ a := ha i k hik

/-- **The inner functions depend on few inputs.** If `x` and `x'` agree on `depSet e k i`, the
seeds built from them agree on the design set `S i`. -/
theorem seed_comp_congr (e : Fin m → (Fin ℓ ↪ Fin d)) (k i : Fin m) (y : Fin d → Bool)
    {x x' : Fin ℓ → Bool} (h : ∀ t ∈ depSet e k i, x t = x' t) :
    seed (e k) y x ∘ e i = seed (e k) y x' ∘ e i := by
  funext s
  simp only [Function.comp_apply]
  by_cases hs : ∃ t, e k t = e i s
  · obtain ⟨t, ht⟩ := hs
    rw [← ht, seed_apply, seed_apply]
    refine h t (mem_filter.mpr ⟨mem_univ t, ?_⟩)
    rw [ht]
    exact mem_map_of_mem _ (mem_univ s)
  · rw [seed_apply_of_notMem _ _ _ hs, seed_apply_of_notMem _ _ _ hs]

/-- The `i`-th inner function `x ↦ f (seed (e k) y x ∘ e i)` is given by a table indexed by the
values of `x` on `depSet e k i`. -/
theorem exists_table (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d)) (k i : Fin m)
    (y : Fin d → Bool) :
    ∃ g : (depSet e k i → Bool) → Bool,
      ∀ x : Fin ℓ → Bool, f (seed (e k) y x ∘ e i) = g fun t => x t := by
  refine ⟨fun r => f (seed (e k) y (fun t => if h : t ∈ depSet e k i then r ⟨t, h⟩ else false) ∘
    e i), fun x => ?_⟩
  refine congrArg f (seed_comp_congr e k i y fun t ht => ?_)
  simp only [ht, ↓reduceDIte]

/-- **The counting core of the Nisan–Wigderson reduction.** If the test `T` tells the outputs
of the generator `gen f e` from uniform strings with gap `Δ`, that is
`|#{z | T (gen f e z)} * 2 ^ m - #{u | T u} * 2 ^ d| ≥ Δ`, then for some position `k`,
assignment `y` to the seed, fixed bits `u₀` and bit `c`, the approximator satisfies
`2 * m * 2 ^ (m + d) * #{x | approximator f e T k y u₀ c x = f x} ≥
2 ^ ℓ * (m * 2 ^ (m + d) + 2 * Δ)`: it equals `f` on at least a
`1 / 2 + Δ / (m * 2 ^ (m + d))` fraction of the `2 ^ ℓ` inputs. No assumption on the sets
`range (e i)` is needed for this part. -/
theorem exists_approximator (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d))
    (T : (Fin m → Bool) → Bool) (Δ : ℕ) (hm : 0 < m)
    (hdist : (Δ : ℤ) ≤
      |(#{z : Fin d → Bool | T (gen f e z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 2 ^ d|) :
    ∃ (k : Fin m) (y : Fin d → Bool) (u₀ : Fin m → Bool) (c : Bool),
      2 ^ ℓ * (m * 2 ^ (m + d) + 2 * Δ) ≤
        2 * m * 2 ^ (m + d) * #{x | approximator f e T k y u₀ c x = f x} := by
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  obtain ⟨k, c, u₀, h⟩ := exists_next_bit_predictor_fixed (gen f e) T Δ hm
    (by rw [hcard]; push_cast; exact hdist)
  rw [hcard] at h
  obtain ⟨y, hy⟩ := exists_seed_average (e k)
    fun z => predictor T k c (gen f e z) u₀ = gen f e z k
  simp only [predictor_gen_seed, gen_seed_self] at hy
  refine ⟨k, y, u₀, xor c (u₀ k), ?_⟩
  calc 2 ^ ℓ * (m * 2 ^ (m + d) + 2 * Δ)
      = 2 ^ ℓ * (2 ^ d * 2 ^ m * m + 2 * Δ) := by rw [pow_add]; ring
    _ ≤ 2 ^ ℓ * (2 * #{z | predictor T k c (gen f e z) u₀ = gen f e z k} * m * 2 ^ m) :=
        Nat.mul_le_mul_left _ h
    _ = 2 * m * 2 ^ m * (2 ^ ℓ * #{z | predictor T k c (gen f e z) u₀ = gen f e z k}) := by ring
    _ ≤ 2 * m * 2 ^ m *
          (2 ^ d * #{x | approximator f e T k y u₀ (xor c (u₀ k)) x = f x}) :=
        Nat.mul_le_mul_left _ hy
    _ = 2 * m * 2 ^ (m + d) * #{x | approximator f e T k y u₀ (xor c (u₀ k)) x = f x} := by
        rw [pow_add]; ring

/-- **The Nisan–Wigderson reduction: distinguisher ⇒ approximator.** Let `e` be a design with
`m` sets of size `ℓ` in `Fin d` and pairwise intersections of size at most `a`, and let `T` tell
the outputs of the generator `gen f e` from uniform strings with gap `Δ`, that is
`|#{z | T (gen f e z)} * 2 ^ m - #{u | T u} * 2 ^ d| ≥ Δ`. Then there are a position `k`, an
assignment `y` to the seed, bits `u₀` and a bit `c` such that the function
`approximator f e T k y u₀ c`, which makes one call to `T`, equals `f` on at least a
`1 / 2 + Δ / (m * 2 ^ (m + d))` fraction of the `2 ^ ℓ` inputs; and every inner function
`x ↦ f (seed (e k) y x ∘ e i)` with `i ≠ k` (the approximator uses those with `i < k`) depends
on at most `a` coordinates of `x`, namely those in `depSet e k i`.

Interpretation (not formalized): each inner function is a table of size `2 ^ a`, so the
approximator is a small circuit with one `T`-gate. If `f` cannot be approximated that well by
circuits of that size, no small test tells the generator's output from uniform bits. -/
theorem distinguisher_gives_approximator (f : (Fin ℓ → Bool) → Bool)
    (e : Fin m → (Fin ℓ ↪ Fin d)) {a : ℕ}
    (ha : ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a)
    (T : (Fin m → Bool) → Bool) (Δ : ℕ) (hm : 0 < m)
    (hdist : (Δ : ℤ) ≤
      |(#{z : Fin d → Bool | T (gen f e z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 2 ^ d|) :
    ∃ (k : Fin m) (y : Fin d → Bool) (u₀ : Fin m → Bool) (c : Bool),
      2 ^ ℓ * (m * 2 ^ (m + d) + 2 * Δ) ≤
          2 * m * 2 ^ (m + d) * #{x | approximator f e T k y u₀ c x = f x} ∧
        ∀ i : Fin m, i ≠ k →
          #(depSet e k i) ≤ a ∧
            ∀ x x' : Fin ℓ → Bool, (∀ t ∈ depSet e k i, x t = x' t) →
              f (seed (e k) y x ∘ e i) = f (seed (e k) y x' ∘ e i) := by
  obtain ⟨k, y, u₀, c, h⟩ := exists_approximator f e T Δ hm hdist
  exact ⟨k, y, u₀, c, h, fun i hik =>
    ⟨card_depSet_le e ha hik, fun x x' hx => congrArg f (seed_comp_congr e k i y hx)⟩⟩

/-- **Contrapositive form: a bound on approximators bounds the gap.** If none of the
approximators built from the test `T` equals `f` on more than `B` inputs, then the gap of `T`
between the generator and uniform strings satisfies
`2 ^ ℓ * (m * 2 ^ (m + d) + 2 * gap) ≤ 2 * m * 2 ^ (m + d) * B`; for `B = 2 ^ ℓ / 2 + ε * 2 ^ ℓ`
this reads `gap / 2 ^ (m + d) ≤ m * ε`. The hypothesis speaks only about the functions
`approximator f e T k y u₀ c`; no notion of circuit or of hardness is involved. -/
theorem gap_le_of_approximators_le (f : (Fin ℓ → Bool) → Bool) (e : Fin m → (Fin ℓ ↪ Fin d))
    (T : (Fin m → Bool) → Bool) (hm : 0 < m) (B : ℕ)
    (hB : ∀ (k : Fin m) (y : Fin d → Bool) (u₀ : Fin m → Bool) (c : Bool),
      #{x | approximator f e T k y u₀ c x = f x} ≤ B) :
    (2 : ℤ) ^ ℓ * (m * 2 ^ (m + d) +
        2 * |(#{z : Fin d → Bool | T (gen f e z) = true} : ℤ) * 2 ^ m -
          #{u : Fin m → Bool | T u = true} * 2 ^ d|) ≤ 2 * m * 2 ^ (m + d) * B := by
  obtain ⟨k, y, u₀, c, h⟩ := exists_approximator f e T
    (Int.natAbs ((#{z : Fin d → Bool | T (gen f e z) = true} : ℤ) * 2 ^ m -
      #{u : Fin m → Bool | T u = true} * 2 ^ d)) hm (by rw [Int.natCast_natAbs])
  have h' := h.trans (Nat.mul_le_mul_left _ (hB k y u₀ c))
  rw [← Int.natCast_natAbs]
  exact_mod_cast h'

/-- Exactly half of the strings have a `true` at a given position. -/
theorem two_mul_card_filter_bit (k : Fin m) : 2 * #{u : Fin m → Bool | u k = true} = 2 ^ m := by
  rw [two_mul_card_filter_flip k]
  have h1 : ∀ u : Fin m → Bool,
      ((if u k = true then 1 else 0) + if flipAt k u k = true then 1 else 0) = 1 := by
    intro u
    have h2 : flipAt k u k = !u k := by simp [flipAt]
    rw [h2]
    cases u k <;> simp
  simp [h1]

/-- **Sanity check: the hypothesis of the reduction is satisfiable with a large gap.** For the
constant function `f = true` the generator always outputs the all-`true` string, and the test
`T u := u k₀` ("is bit `k₀` equal to `true`?") tells it from uniform with gap exactly
`2 ^ (m + d - 1)`, half of the largest value `2 ^ (m + d)` that the gap can take. -/
theorem gap_const_true (e : Fin m → (Fin ℓ ↪ Fin d)) (k₀ : Fin m) :
    |(#{z : Fin d → Bool | gen (fun _ => true) e z k₀ = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | u k₀ = true} * 2 ^ d| = ((2 ^ (m + d - 1) : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := k₀.pos; omega⟩
  have hA : #{z : Fin d → Bool | gen (fun _ => true) e z k₀ = true} = 2 ^ d := by
    simp [gen]
  have hU := two_mul_card_filter_bit k₀
  have hU' : #{u : Fin (n + 1) → Bool | u k₀ = true} = 2 ^ n := by
    rw [pow_succ] at hU
    omega
  have hexp : n + 1 + d - 1 = n + d := by omega
  have h3 : ((2 ^ d : ℕ) : ℤ) * 2 ^ (n + 1) - ((2 ^ n : ℕ) : ℤ) * 2 ^ d =
      ((2 ^ (n + d) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hA, hU', hexp, h3, Nat.abs_cast]

/-- The reduction applied to the sanity check: all hypotheses of
`distinguisher_gives_approximator` hold together, with the gap `Δ = 2 ^ (m + d - 1)`. -/
example (e : Fin m → (Fin ℓ ↪ Fin d)) (k₀ : Fin m) :
    ∃ (k : Fin m) (y : Fin d → Bool) (u₀ : Fin m → Bool) (c : Bool),
      2 ^ ℓ * (m * 2 ^ (m + d) + 2 * 2 ^ (m + d - 1)) ≤
        2 * m * 2 ^ (m + d) *
          #{x | approximator (fun _ => true) e (fun u => u k₀) k y u₀ c x = true} := by
  obtain ⟨k, y, u₀, c, h, -⟩ := distinguisher_gives_approximator (fun _ => true) e (a := ℓ)
    (fun i j _ => (card_le_card inter_subset_left).trans (by simp)) (fun u => u k₀)
    (2 ^ (m + d - 1)) k₀.pos (le_of_eq (gap_const_true e k₀).symm)
  exact ⟨k, y, u₀, c, h⟩

end Generator

/-! ## Part 3: the polynomial design -/

section Design

/-- A design given as a family of `M` subsets of size `L` of a type with `D` elements, with
pairwise intersections of size at most `a`, can be written as `M` embeddings `Fin L ↪ Fin D`
whose ranges have pairwise intersections of size at most `a`. -/
theorem exists_embeddings_of_design {α : Type*} [Fintype α] [DecidableEq α] {D M L a : ℕ}
    (hα : Fintype.card α = D) (𝒮 : Finset (Finset α)) (hM : #𝒮 = M) (hL : ∀ A ∈ 𝒮, #A = L)
    (hint : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → #(A ∩ B) ≤ a) :
    ∃ e : Fin M → (Fin L ↪ Fin D), ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a := by
  let φ : α ≃ Fin D := Fintype.equivFinOfCardEq hα
  let σ : 𝒮 ≃ Fin M := 𝒮.equivFinOfCardEq hM
  have hcard : ∀ i, #(σ.symm i : Finset α) = L := fun i => hL _ (σ.symm i).2
  let e : Fin M → (Fin L ↪ Fin D) := fun i =>
    (((σ.symm i : Finset α).equivFinOfCardEq (hcard i)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)).trans φ.toEmbedding
  have hmap : ∀ i, univ.map (e i) = (σ.symm i : Finset α).map φ.toEmbedding := by
    intro i
    ext j
    simp only [mem_map, mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (((σ.symm i : Finset α).equivFinOfCardEq (hcard i)).symm t).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨((σ.symm i : Finset α).equivFinOfCardEq (hcard i)) ⟨x, hx⟩, by simp⟩
  refine ⟨e, fun i j hij => ?_⟩
  rw [hmap, hmap, ← Finset.map_inter, card_map]
  exact hint _ (σ.symm i).2 _ (σ.symm j).2 fun h => hij (σ.symm.injective (Subtype.ext h))

/-- **The polynomial design in embedding form.** From a field with `q` elements and `r ≤ q`
one gets `q ^ r` embeddings `Fin q ↪ Fin (q ^ 2)` (the graphs of the polynomials of degree
less than `r`) whose ranges pairwise share at most `r - 1` points. -/
theorem exists_polynomial_design (F : Type) [Field F] [Fintype F] [DecidableEq F] {q r : ℕ}
    (hq : Fintype.card F = q) (hr : r ≤ q) :
    ∃ e : Fin (q ^ r) → (Fin q ↪ Fin (q ^ 2)),
      ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ r - 1 := by
  subst hq
  obtain ⟨𝒮, hM, hL, hint⟩ := PvsNP.Monotone.nw_design (F := F) hr
  refine exists_embeddings_of_design (by rw [Fintype.card_prod, sq]) 𝒮 hM hL
    fun A hA B hB hAB => ?_
  have := hint A hA B hB hAB
  omega

/-- **The Nisan–Wigderson reduction with the polynomial design.** For a field with `q`
elements and `r ≤ q` there is a design with parameters `ℓ = q`, `d = q ^ 2`, `m = q ^ r`,
`a = r - 1` such that for every function `f` on `q` bits and every test `T` that tells the
`q ^ r` output bits of the generator from uniform with gap `Δ`, some approximator built from
one call to `T` equals `f` on at least a `1 / 2 + Δ / (m * 2 ^ (m + d))` fraction of the
inputs, and its inner functions depend on at most `r - 1` input bits each. -/
theorem nw_polynomial_design (F : Type) [Field F] [Fintype F] [DecidableEq F] {q r : ℕ}
    (hq : Fintype.card F = q) (hr : r ≤ q) :
    ∃ e : Fin (q ^ r) → (Fin q ↪ Fin (q ^ 2)),
      (∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ r - 1) ∧
        ∀ (f : (Fin q → Bool) → Bool) (T : (Fin (q ^ r) → Bool) → Bool) (Δ : ℕ),
          (Δ : ℤ) ≤
            |(#{z : Fin (q ^ 2) → Bool | T (gen f e z) = true} : ℤ) * 2 ^ (q ^ r) -
              #{u : Fin (q ^ r) → Bool | T u = true} * 2 ^ (q ^ 2)| →
          ∃ (k : Fin (q ^ r)) (y : Fin (q ^ 2) → Bool) (u₀ : Fin (q ^ r) → Bool) (c : Bool),
            2 ^ q * (q ^ r * 2 ^ (q ^ r + q ^ 2) + 2 * Δ) ≤
                2 * q ^ r * 2 ^ (q ^ r + q ^ 2) *
                  #{x | approximator f e T k y u₀ c x = f x} ∧
              ∀ i : Fin (q ^ r), i ≠ k →
                #(depSet e k i) ≤ r - 1 ∧
                  ∀ x x' : Fin q → Bool, (∀ t ∈ depSet e k i, x t = x' t) →
                    f (seed (e k) y x ∘ e i) = f (seed (e k) y x' ∘ e i) := by
  obtain ⟨e, he⟩ := exists_polynomial_design F hq hr
  have hqpos : 0 < q := hq ▸ Fintype.card_pos
  exact ⟨e, he, fun f T Δ hdist =>
    distinguisher_gives_approximator f e he T Δ (pow_pos hqpos r) hdist⟩

/-- The polynomial design for a prime `p`: `p ^ r` embeddings `Fin p ↪ Fin (p ^ 2)` with
pairwise intersections of size at most `r - 1`, for every `r ≤ p`. -/
theorem exists_prime_design (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : r ≤ p) :
    ∃ e : Fin (p ^ r) → (Fin p ↪ Fin (p ^ 2)),
      ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ r - 1 :=
  exists_polynomial_design (ZMod p) (ZMod.card p) hr

end Design

end PvsNP.NW
