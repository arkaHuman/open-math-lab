import Mathlib
import PvsNP.BLR

/-!
# List decoding of the Hadamard code: the Goldreich–Levin decoding lemma

Notation as in `PvsNP.BLR`: `f : (Fin n → ZMod 2) → ZMod 2` is an arbitrary function,
`lin a x = ∑ i, a i * x i` are the linear functions (the codewords of the Hadamard code) and
`hat f a = 2 * #{x | f x = lin a x} - 2 ^ n` is the unnormalised Fourier coefficient
(`hat_eq_agree`). "`lin a` agrees with `f` on at least `(2 ^ n + t) / 2` points" is written
`2 ^ n + t ≤ 2 * #{x | f x = lin a x}`; it is the same as `t ≤ hat f a` (`le_hat_iff`). With
`t = 2 * ε * 2 ^ n` it says: agreement at least `1/2 + ε`. Everything is stated by counting,
so there is no division and no probability space.

## Part 1: list size

* `johnson_hat`: `#{a | t ≤ hat f a} * t ^ 2 ≤ 4 ^ n` for every integer `t > 0`.
* `johnson_agree`: `#{a | 2 ^ n + t ≤ 2 * #{x | f x = lin a x}} * t ^ 2 ≤ 4 ^ n`.
* `johnson_fraction`: at most `1 / (4 ε²)` linear functions agree with `f` on a `1/2 + ε`
  fraction of the points.

All three are Parseval's identity (`PvsNP.BLR.parseval`) plus Markov's inequality.

## Part 2: the decoder

Fix `k` seeds `s : Fin k → (Fin n → ZMod 2)` and put `r_J = rsum J s = ∑ j ∈ J, s j` for
`J : Finset (Fin k)`. Given advice bits `b : Fin k → ZMod 2` (meant to be `b j = lin a (s j)`;
an algorithm would try all `2 ^ k` strings) and a direction `e`, the subset `J` casts the vote
`vote f e s b J = f (r_J + e) + ∑ j ∈ J, b j`. `majority f e s b` is the majority of the votes
over the `2 ^ k - 1` nonempty `J`, and `decode f s b i = majority f (Pi.single i 1) s b`.
None of `vote`, `majority`, `decode` mentions the hidden `a`.

* (a) `rsum_uniform`, `rsum_pair_uniform`: over all `(2 ^ n) ^ k` seed tuples each `r_J`
  (`J` nonempty) is uniform, and `(r_J, r_J')` is uniform on pairs for nonempty `J ≠ J'`:
  `#{s | r_J = u ∧ r_J' = v} * 4 ^ n = (2 ^ n) ^ k`.
* (b) `second_moment`, `chebyshev_core`, `gl_votes`: if `2 ^ n + t ≤ 2 * #{x | f x = lin a x}`
  and `t > 0`, then with the correct advice the number of seed tuples for which at most half
  of the votes equal `lin a e`, times `(2 ^ k - 1) * t ^ 2`, is at most `(2 ^ n) ^ k * 4 ^ n`.
  That is: failure probability at most `4 ^ n / ((2 ^ k - 1) * t ^ 2) = 1 / (4 ε² (2 ^ k - 1))`.
* (c) `gl_majority` (same bound for "the majority vote differs from `lin a e`"), `gl_decode`
  (`#{s | decode f s (correct advice) ≠ a} * ((2 ^ k - 1) * t ^ 2) ≤ n * ((2 ^ n) ^ k * 4 ^ n)`,
  a union bound over the `n` coordinates), `gl_decode_half` (at least half of the seed tuples
  decode `a` once `2 * n * 4 ^ n ≤ (2 ^ k - 1) * t ^ 2`), `gl_list` and `gl_exists_seed`: if
  `n * 16 ^ n < (2 ^ k - 1) * t ^ 4` there is one seed tuple `s` whose candidate list
  `candidates f s = {decode f s b | b}` (at most `2 ^ k` elements, `card_candidates_le`)
  contains every `a` with `2 ^ n + t ≤ 2 * #{x | f x = lin a x}`.

Proof of (b). Let `agr x = ±1` record whether `f x = lin a x`, so `∑ x, agr x = hat f a`, and
let `dev x = 2 ^ n * agr (x + e) - hat f a`, which sums to zero. The vote of `J` is correct
iff `agr (r_J + e) = 1` (`vote_eq_iff`). By (a) the cross terms of
`∑ s, (∑ J, dev (r_J)) ^ 2` vanish and the diagonal terms are averages of `dev ^ 2`, giving
`(∑ s, (∑ J, dev (r_J)) ^ 2) * 2 ^ n = N * (2 ^ n) ^ k * 2 ^ n * (4 ^ n - hat f a ^ 2)` with
`N = 2 ^ k - 1`. If at most half of the votes are correct then `∑ J, dev (r_J) ≤ -N * t`, so
its square is at least `N ^ 2 * t ^ 2`; Markov's inequality finishes.

## Scope

This is the combinatorial decoding lemma behind the Goldreich–Levin theorem (every one-way
function yields a hard-core predicate). One-way functions, hard-core predicates, the reduction
that turns a predictor into an inverter, and the running time or query complexity of the
decoder are NOT formalised here: `decode` is a mathematical function, and only the counting
statements above are proved. Nothing in this file says anything about P versus NP by itself.
-/

namespace PvsNP.GL

open Finset PvsNP.BLR

variable {n k : ℕ}

/-! ## Part 1: the list-size (Johnson) bound -/

theorem four_pow_int (n : ℕ) : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num

theorem four_pow_nat (n : ℕ) : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num

/-- The Fourier coefficient in terms of the number of agreements with `lin a`. -/
theorem hat_eq_agree (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    hat f a = 2 * (#{x | f x = lin a x} : ℤ) - 2 ^ n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod 2)))
    (fun x => f x = lin a x)
  have h' : (#{x | f x = lin a x} : ℤ) + (#{x | f x ≠ lin a x} : ℤ) = 2 ^ n := by
    rw [← card_vec, ← card_univ]
    exact_mod_cast h
  rw [hat_eq]
  linarith

/-- `lin a` agrees with `f` on at least `(2 ^ n + t) / 2` points iff `t ≤ hat f a`. -/
theorem le_hat_iff (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) (t : ℕ) :
    (t : ℤ) ≤ hat f a ↔ 2 ^ n + t ≤ 2 * #{x | f x = lin a x} := by
  rw [hat_eq_agree]
  constructor
  · intro h
    have h' : ((2 ^ n + t : ℕ) : ℤ) ≤ ((2 * #{x | f x = lin a x} : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : ((2 ^ n + t : ℕ) : ℤ) ≤ ((2 * #{x | f x = lin a x} : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    linarith

/-- **List-size bound**, Fourier form: at most `4 ^ n / t ^ 2` Fourier coefficients of `f` are
at least `t`. -/
theorem johnson_hat (f : (Fin n → ZMod 2) → ZMod 2) (t : ℤ) (ht : 0 < t) :
    (#{a | t ≤ hat f a} : ℤ) * t ^ 2 ≤ 4 ^ n := by
  calc (#{a | t ≤ hat f a} : ℤ) * t ^ 2
      = ∑ _a ∈ ({a | t ≤ hat f a} : Finset (Fin n → ZMod 2)), t ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ ({a | t ≤ hat f a} : Finset (Fin n → ZMod 2)), hat f a ^ 2 := by
        refine sum_le_sum fun a ha => ?_
        have h := (mem_filter.mp ha).2
        nlinarith
    _ ≤ ∑ a, hat f a ^ 2 :=
        sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
    _ = 4 ^ n := by rw [parseval, four_pow_int]

/-- **List-size bound**, counting form: the number of linear functions that agree with `f` on at
least `(2 ^ n + t) / 2` points is at most `4 ^ n / t ^ 2`. -/
theorem johnson_agree (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ) (ht : 0 < t) :
    #{a | 2 ^ n + t ≤ 2 * #{x | f x = lin a x}} * t ^ 2 ≤ 4 ^ n := by
  have h := johnson_hat f (t : ℤ) (by exact_mod_cast ht)
  have e : #{a | 2 ^ n + t ≤ 2 * #{x | f x = lin a x}} = #{a | (t : ℤ) ≤ hat f a} :=
    congrArg card (filter_congr fun a _ => (le_hat_iff f a t).symm)
  rw [e]
  exact_mod_cast h

/-- **List-size bound**, fraction form: at most `1 / (4 ε²)` linear functions agree with `f`
on at least a `1/2 + ε` fraction of the points. -/
theorem johnson_fraction (f : (Fin n → ZMod 2) → ZMod 2) (ε : ℚ) (hε : 0 < ε) :
    (#{a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} : ℚ) * (4 * ε ^ 2) ≤ 1 := by
  have hpar : ∑ a, ((hat f a : ℤ) : ℚ) ^ 2 = 2 ^ n * 2 ^ n := by
    have := parseval f
    exact_mod_cast this
  have hN : (0 : ℚ) < 2 ^ n := by positivity
  have key : (#{a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} : ℚ)
      * ((2 * ε * 2 ^ n) ^ 2) ≤ 2 ^ n * 2 ^ n := by
    calc (#{a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} : ℚ) * ((2 * ε * 2 ^ n) ^ 2)
        = ∑ _a ∈ ({a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} :
            Finset (Fin n → ZMod 2)), (2 * ε * 2 ^ n) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ ({a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} :
            Finset (Fin n → ZMod 2)), ((hat f a : ℤ) : ℚ) ^ 2 := by
          refine sum_le_sum fun a ha => ?_
          have h := (mem_filter.mp ha).2
          have hh : ((hat f a : ℤ) : ℚ) = 2 * (#{x | f x = lin a x} : ℚ) - 2 ^ n := by
            rw [hat_eq_agree]; push_cast; ring
          have h1 : 2 * ε * 2 ^ n ≤ ((hat f a : ℤ) : ℚ) := by rw [hh]; linarith
          have h0 : 0 ≤ 2 * ε * (2 : ℚ) ^ n := by positivity
          exact pow_le_pow_left₀ h0 h1 2
      _ ≤ ∑ a, ((hat f a : ℤ) : ℚ) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
      _ = 2 ^ n * 2 ^ n := hpar
  have hpos : (0 : ℚ) < 2 ^ n * 2 ^ n := by positivity
  have key' : (2 ^ n * 2 ^ n) *
      ((#{a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} : ℚ) * (4 * ε ^ 2))
        ≤ (2 ^ n * 2 ^ n) * 1 := by
    calc _ = (#{a | (1 / 2 + ε) * 2 ^ n ≤ (#{x | f x = lin a x} : ℚ)} : ℚ)
          * ((2 * ε * 2 ^ n) ^ 2) := by ring
      _ ≤ 2 ^ n * 2 ^ n := key
      _ = _ := by ring
  exact le_of_mul_le_mul_left key' hpos

/-! ## Fibres of surjective additive maps between finite groups -/

section Fibres

variable {S W : Type*} [AddCommGroup S] [Fintype S] [AddCommGroup W] [DecidableEq W]

/-- All fibres of a surjective additive map have the same size. -/
theorem card_fiber_eq (T : S → W) (hadd : ∀ s d, T (s + d) = T s + T d)
    (hsurj : Function.Surjective T) (w w' : W) :
    #{s | T s = w} = #{s | T s = w'} := by
  obtain ⟨d, hd⟩ := hsurj (w' - w)
  refine card_equiv (Equiv.addRight d) fun s => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, hadd, hd]
  constructor
  · rintro rfl
    abel
  · intro h
    rw [eq_sub_of_add_eq h, sub_sub_cancel]

variable [Fintype W]

/-- Each fibre of a surjective additive map `T : S → W` has `|S| / |W|` elements. -/
theorem card_fiber_mul (T : S → W) (hadd : ∀ s d, T (s + d) = T s + T d)
    (hsurj : Function.Surjective T) (w : W) :
    #{s | T s = w} * Fintype.card W = Fintype.card S := by
  have h := card_eq_sum_card_fiberwise (f := T) (s := (univ : Finset S)) (t := (univ : Finset W))
    (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_univ] at h
  rw [h, sum_congr rfl (fun w' _ => card_fiber_eq T hadd hsurj w' w), sum_const, card_univ,
    smul_eq_mul, mul_comm]

/-- A sum of `ψ ∘ T` is the sum of `ψ` weighted by the fibre sizes of `T`. -/
theorem sum_comp_eq {S W : Type*} [Fintype S] [Fintype W] [DecidableEq W] (T : S → W)
    (ψ : W → ℤ) : ∑ s, ψ (T s) = ∑ w, (#{s | T s = w} : ℤ) * ψ w := by
  rw [← sum_fiberwise (univ : Finset S) T (fun s => ψ (T s))]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2]), sum_const, nsmul_eq_mul]

end Fibres

/-! ## Part 2 (a): subset sums of random seeds are pairwise independent -/

/-- The sum `r_J = ∑ j ∈ J, s j` of the seeds indexed by `J`. -/
def rsum (J : Finset (Fin k)) (s : Fin k → Fin n → ZMod 2) : Fin n → ZMod 2 := ∑ j ∈ J, s j

theorem rsum_add (J : Finset (Fin k)) (s d : Fin k → Fin n → ZMod 2) :
    rsum J (s + d) = rsum J s + rsum J d := by
  simp only [rsum, Pi.add_apply, sum_add_distrib]

theorem rsum_single (J : Finset (Fin k)) (j : Fin k) (c : Fin n → ZMod 2) :
    rsum J (Pi.single j c) = if j ∈ J then c else 0 :=
  sum_pi_single' j c J

/-- `lin a` of a subset sum is the sum of the bits `lin a (s j)`. -/
theorem lin_rsum (a : Fin n → ZMod 2) (J : Finset (Fin k)) (s : Fin k → Fin n → ZMod 2) :
    lin a (rsum J s) = ∑ j ∈ J, lin a (s j) := by
  simp only [lin, rsum, Finset.sum_apply, Finset.mul_sum]
  exact sum_comm

/-- The number of seed tuples. -/
theorem card_seeds : Fintype.card (Fin k → Fin n → ZMod 2) = (2 ^ n) ^ k := by
  simp [ZMod.card]

/-- The number of points of `(ZMod 2)^n`. -/
theorem card_points : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

theorem rsum_surjective (J : Finset (Fin k)) (hJ : J.Nonempty) :
    Function.Surjective (rsum (n := n) J) := by
  obtain ⟨j, hj⟩ := hJ
  intro u
  refine ⟨Pi.single j u, ?_⟩
  simp only [rsum_single, hj, ↓reduceIte]

/-- If some index lies in `J` but not in `J'`, and `J'` is nonempty, then
`s ↦ (r_J, r_J')` is onto. -/
theorem rsum_pair_surjective (J J' : Finset (Fin k)) (j₁ : Fin k) (h₁ : j₁ ∈ J)
    (h₁' : j₁ ∉ J') (hJ' : J'.Nonempty) :
    Function.Surjective fun s : Fin k → Fin n → ZMod 2 => (rsum J s, rsum J' s) := by
  obtain ⟨j₂, h₂⟩ := hJ'
  rintro ⟨u, v⟩
  have hvv : v + v = 0 := (add_eq_zero_iff_eq v v).mpr rfl
  refine ⟨Pi.single j₁ (u + if j₂ ∈ J then v else 0) + Pi.single j₂ v, ?_⟩
  simp only [rsum_add, rsum_single, h₁, h₁', h₂, ↓reduceIte, zero_add]
  refine Prod.ext ?_ rfl
  show (u + if j₂ ∈ J then v else 0) + (if j₂ ∈ J then v else 0) = u
  split_ifs
  · rw [add_assoc, hvv, add_zero]
  · rw [add_zero, add_zero]

/-- **Uniformity**: for nonempty `J`, every value of `r_J` is taken by exactly a `2 ^ (-n)`
fraction of the seed tuples. -/
theorem rsum_uniform (J : Finset (Fin k)) (hJ : J.Nonempty) (u : Fin n → ZMod 2) :
    #{s : Fin k → Fin n → ZMod 2 | rsum J s = u} * 2 ^ n = (2 ^ n) ^ k := by
  have h := card_fiber_mul (rsum (n := n) J) (rsum_add J) (rsum_surjective J hJ) u
  rwa [card_points, card_seeds] at h

/-- Pairwise independence when some index lies in `J` but not in `J'`. -/
theorem rsum_pair_uniform_aux (J J' : Finset (Fin k)) (j₁ : Fin k) (h₁ : j₁ ∈ J)
    (h₁' : j₁ ∉ J') (hJ' : J'.Nonempty) (u v : Fin n → ZMod 2) :
    #{s : Fin k → Fin n → ZMod 2 | rsum J s = u ∧ rsum J' s = v} * 4 ^ n = (2 ^ n) ^ k := by
  have h := card_fiber_mul (fun s : Fin k → Fin n → ZMod 2 => (rsum J s, rsum J' s))
    (fun s d => by rw [rsum_add, rsum_add]; rfl)
    (rsum_pair_surjective J J' j₁ h₁ h₁' hJ') (u, v)
  rw [Fintype.card_prod, card_points, card_seeds, ← four_pow_nat] at h
  have e : ({s | rsum J s = u ∧ rsum J' s = v} : Finset (Fin k → Fin n → ZMod 2))
      = ({s | (rsum J s, rsum J' s) = (u, v)} : Finset (Fin k → Fin n → ZMod 2)) :=
    filter_congr fun s _ => by rw [Prod.mk.injEq]
  rw [e]
  exact h

/-- **Pairwise independence**: for distinct nonempty `J` and `J'`, the pair `(r_J, r_J')` is
uniformly distributed over all pairs of points as the seeds range over all tuples. -/
theorem rsum_pair_uniform (J J' : Finset (Fin k)) (hJ : J.Nonempty) (hJ' : J'.Nonempty)
    (hne : J ≠ J') (u v : Fin n → ZMod 2) :
    #{s : Fin k → Fin n → ZMod 2 | rsum J s = u ∧ rsum J' s = v} * 4 ^ n = (2 ^ n) ^ k := by
  by_cases h : ∃ j ∈ J, j ∉ J'
  · obtain ⟨j, hj, hj'⟩ := h
    exact rsum_pair_uniform_aux J J' j hj hj' hJ' u v
  · have hsub : J ⊆ J' := fun j hj => by_contra fun hj' => h ⟨j, hj, hj'⟩
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ J', j ∉ J := by
      by_contra hc
      exact hne (Subset.antisymm hsub fun j hj => by_contra fun hj' => hc ⟨j, hj, hj'⟩)
    have h' := rsum_pair_uniform_aux J' J j hj hj' hJ v u
    have e : ({s | rsum J s = u ∧ rsum J' s = v} : Finset (Fin k → Fin n → ZMod 2))
        = ({s | rsum J' s = v ∧ rsum J s = u} : Finset (Fin k → Fin n → ZMod 2)) :=
      filter_congr fun s _ => and_comm
    rw [e]
    exact h'

/-! ## Part 2 (b): second moment and Chebyshev's inequality, in counting form -/

/-- Pushing a sum forward along `r_J`: the average of `ψ (r_J)` over seeds is the average
of `ψ`. -/
theorem sum_rsum (J : Finset (Fin k)) (hJ : J.Nonempty) (ψ : (Fin n → ZMod 2) → ℤ) :
    (∑ s : Fin k → Fin n → ZMod 2, ψ (rsum J s)) * 2 ^ n = (2 ^ n) ^ k * ∑ u, ψ u := by
  rw [sum_comp_eq (rsum (n := n) J) ψ, sum_mul, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hc : ((#{s : Fin k → Fin n → ZMod 2 | rsum J s = u} : ℕ) : ℤ) * 2 ^ n = (2 ^ n) ^ k := by
    exact_mod_cast rsum_uniform J hJ u
  rw [← hc]
  ring

/-- For distinct nonempty `J`, `J'` the values at `r_J` and `r_J'` are uncorrelated: the
average of a product is the product of the averages. -/
theorem sum_rsum_pair (J J' : Finset (Fin k)) (hJ : J.Nonempty) (hJ' : J'.Nonempty)
    (hne : J ≠ J') (φ ψ : (Fin n → ZMod 2) → ℤ) :
    (∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) * ψ (rsum J' s)) * 4 ^ n
      = (2 ^ n) ^ k * ((∑ u, φ u) * ∑ v, ψ v) := by
  have h : ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) * ψ (rsum J' s)
      = ∑ w : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          (#{s : Fin k → Fin n → ZMod 2 | (rsum J s, rsum J' s) = w} : ℤ) * (φ w.1 * ψ w.2) :=
    sum_comp_eq (fun s : Fin k → Fin n → ZMod 2 => (rsum J s, rsum J' s))
      (fun w => φ w.1 * ψ w.2)
  rw [h, sum_mul, Fintype.sum_prod_type, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have e : ({s | (rsum J s, rsum J' s) = (u, v)} : Finset (Fin k → Fin n → ZMod 2))
      = ({s | rsum J s = u ∧ rsum J' s = v} : Finset (Fin k → Fin n → ZMod 2)) :=
    filter_congr fun s _ => by rw [Prod.mk.injEq]
  have hc : ((#{s : Fin k → Fin n → ZMod 2 | (rsum J s, rsum J' s) = (u, v)} : ℕ) : ℤ) * 4 ^ n
      = (2 ^ n) ^ k := by
    rw [e]
    exact_mod_cast rsum_pair_uniform J J' hJ hJ' hne u v
  rw [← hc]
  ring

/-- **Second moment.** If `φ` sums to zero, the cross terms vanish by pairwise independence:
`E_s (∑ J ∈ P, φ (r_J)) ^ 2 = #P * E_x φ x ^ 2` for any family `P` of nonempty subsets. -/
theorem second_moment (P : Finset (Finset (Fin k))) (hP : ∀ J ∈ P, J.Nonempty)
    (φ : (Fin n → ZMod 2) → ℤ) (hφ : ∑ u, φ u = 0) :
    (∑ s : Fin k → Fin n → ZMod 2, (∑ J ∈ P, φ (rsum J s)) ^ 2) * 2 ^ n
      = #P * ((2 ^ n) ^ k * ∑ u, φ u ^ 2) := by
  have cross : ∀ J ∈ P, ∀ J' ∈ P,
      ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) * φ (rsum J' s)
        = if J = J' then ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) ^ 2 else 0 := by
    intro J hJ J' hJ'
    split_ifs with h
    · subst h
      exact sum_congr rfl fun s _ => (sq _).symm
    · have h0 := sum_rsum_pair J J' (hP J hJ) (hP J' hJ') h φ φ
      rw [hφ, mul_zero, mul_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by positivity)
  have expand : ∑ s : Fin k → Fin n → ZMod 2, (∑ J ∈ P, φ (rsum J s)) ^ 2
      = ∑ J ∈ P, ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) ^ 2 := by
    calc ∑ s : Fin k → Fin n → ZMod 2, (∑ J ∈ P, φ (rsum J s)) ^ 2
        = ∑ s : Fin k → Fin n → ZMod 2, ∑ J ∈ P, ∑ J' ∈ P, φ (rsum J s) * φ (rsum J' s) := by
          refine sum_congr rfl fun s _ => ?_
          rw [sq, sum_mul_sum]
      _ = ∑ J ∈ P, ∑ J' ∈ P, ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) * φ (rsum J' s) := by
          rw [sum_comm]
          exact sum_congr rfl fun J _ => sum_comm
      _ = ∑ J ∈ P, ∑ J' ∈ P,
            if J = J' then ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) ^ 2 else 0 :=
          sum_congr rfl fun J hJ => sum_congr rfl fun J' hJ' => cross J hJ J' hJ'
      _ = ∑ J ∈ P, ∑ s : Fin k → Fin n → ZMod 2, φ (rsum J s) ^ 2 := by
          refine sum_congr rfl fun J hJ => ?_
          rw [sum_ite_eq]
          simp only [hJ, ↓reduceIte]
  rw [expand, sum_mul, sum_congr rfl fun J hJ => sum_rsum J (hP J hJ) (fun u => φ u ^ 2),
    sum_const, nsmul_eq_mul]

/-- `agr f a x` is `1` if `f x = lin a x` and `-1` otherwise. -/
def agr (f : (Fin n → ZMod 2) → ZMod 2) (a x : Fin n → ZMod 2) : ℤ :=
  if f x = lin a x then 1 else -1

theorem sum_agr (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    ∑ x, agr f a x = hat f a := by
  simp only [hat, chi, sgn_mul_eq, agr]

theorem sum_agr_shift (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2) :
    ∑ x, agr f a (x + e) = hat f a := by
  rw [← sum_agr]
  exact Equiv.sum_comp (Equiv.addRight e) (agr f a)

theorem agr_sq (f : (Fin n → ZMod 2) → ZMod 2) (a x : Fin n → ZMod 2) : agr f a x ^ 2 = 1 := by
  unfold agr
  split_ifs <;> norm_num

/-- The centred and rescaled agreement sign at the shifted point `x + e`:
`2 ^ n * agr f a (x + e) - hat f a`. It sums to zero over `x`. -/
def dev (f : (Fin n → ZMod 2) → ZMod 2) (a e x : Fin n → ZMod 2) : ℤ :=
  2 ^ n * agr f a (x + e) - hat f a

theorem sum_dev (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2) :
    ∑ x, dev f a e x = 0 := by
  simp only [dev, sum_sub_distrib, ← mul_sum, sum_agr_shift, sum_const, card_univ,
    nsmul_eq_mul, card_vec]
  ring

theorem sum_dev_sq (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2) :
    ∑ x, dev f a e x ^ 2 = 2 ^ n * (2 ^ n * 2 ^ n - hat f a ^ 2) := by
  have h2 : ∀ x, dev f a e x ^ 2
      = 2 ^ n * 2 ^ n + hat f a ^ 2 - 2 * 2 ^ n * hat f a * agr f a (x + e) := by
    intro x
    have h := agr_sq f a (x + e)
    unfold dev
    linear_combination (2 ^ n * 2 ^ n) * h
  simp only [h2, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ← mul_sum,
    sum_agr_shift, nsmul_eq_mul, card_vec]
  ring

/-- **Chebyshev's inequality, counting form.** Let `P` be a family of nonempty subsets of
`Fin k` and suppose `0 < t ≤ hat f a`. The number of seed tuples for which the signed count
`∑ J ∈ P, agr f a (r_J + e)` of correct minus incorrect points is `≤ 0`, times `#P * t ^ 2`,
is at most `(2 ^ n) ^ k * 4 ^ n`. -/
theorem chebyshev_core (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2) (t : ℤ)
    (ht : 0 < t) (hta : t ≤ hat f a) (P : Finset (Finset (Fin k)))
    (hP : ∀ J ∈ P, J.Nonempty) :
    (#{s : Fin k → Fin n → ZMod 2 | ∑ J ∈ P, agr f a (rsum J s + e) ≤ 0} : ℤ) * (#P * t ^ 2)
      ≤ (2 ^ n) ^ k * 4 ^ n := by
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin k → Fin n → ZMod 2),
      B = ({s : Fin k → Fin n → ZMod 2 | ∑ J ∈ P, agr f a (rsum J s + e) ≤ 0} :
        Finset (Fin k → Fin n → ZMod 2)) := ⟨_, rfl⟩
  rw [← hB]
  have hZ : ∀ s : Fin k → Fin n → ZMod 2, ∑ J ∈ P, dev f a e (rsum J s)
      = 2 ^ n * ∑ J ∈ P, agr f a (rsum J s + e) - #P * hat f a := by
    intro s
    simp only [dev, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hP0 : (0 : ℤ) ≤ #P := Nat.cast_nonneg _
  have hlow : ∀ s ∈ B, ((#P : ℤ) * t) ^ 2 ≤ (∑ J ∈ P, dev f a e (rsum J s)) ^ 2 := by
    intro s hs
    rw [hB] at hs
    have h1 : ∑ J ∈ P, agr f a (rsum J s + e) ≤ 0 := (mem_filter.mp hs).2
    have h2 : (2 : ℤ) ^ n * ∑ J ∈ P, agr f a (rsum J s + e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    have h3 : (#P : ℤ) * t ≤ #P * hat f a := mul_le_mul_of_nonneg_left hta hP0
    have h4 : (#P : ℤ) * t ≤ -(∑ J ∈ P, dev f a e (rsum J s)) := by
      rw [hZ]; linarith
    have h5 : (0 : ℤ) ≤ #P * t := mul_nonneg hP0 ht.le
    calc ((#P : ℤ) * t) ^ 2 ≤ (-(∑ J ∈ P, dev f a e (rsum J s))) ^ 2 :=
          pow_le_pow_left₀ h5 h4 2
      _ = (∑ J ∈ P, dev f a e (rsum J s)) ^ 2 := neg_sq _
  have hsum : (#B : ℤ) * ((#P : ℤ) * t) ^ 2
      ≤ ∑ s : Fin k → Fin n → ZMod 2, (∑ J ∈ P, dev f a e (rsum J s)) ^ 2 := by
    calc (#B : ℤ) * ((#P : ℤ) * t) ^ 2 = ∑ _s ∈ B, ((#P : ℤ) * t) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ B, (∑ J ∈ P, dev f a e (rsum J s)) ^ 2 := sum_le_sum hlow
      _ ≤ ∑ s : Fin k → Fin n → ZMod 2, (∑ J ∈ P, dev f a e (rsum J s)) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun s => sq_nonneg _
  have hmom := second_moment (k := k) P hP (dev f a e) (sum_dev f a e)
  rw [sum_dev_sq] at hmom
  rw [four_pow_int]
  rcases Nat.eq_zero_or_pos #P with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul, mul_zero]
    positivity
  · have hpos' : (0 : ℤ) < #P * 2 ^ n := by positivity
    refine le_of_mul_le_mul_left ?_ hpos'
    have h5 : (#B : ℤ) * ((#P : ℤ) * t) ^ 2 * 2 ^ n
        ≤ #P * ((2 ^ n) ^ k * (2 ^ n * (2 ^ n * 2 ^ n - hat f a ^ 2))) := by
      rw [← hmom]
      exact mul_le_mul_of_nonneg_right hsum (by positivity)
    have h6 : (0 : ℤ) ≤ #P * ((2 ^ n) ^ k * (2 ^ n * hat f a ^ 2)) := by positivity
    calc (#P : ℤ) * 2 ^ n * ((#B : ℤ) * (#P * t ^ 2))
        = (#B : ℤ) * ((#P : ℤ) * t) ^ 2 * 2 ^ n := by ring
      _ ≤ #P * ((2 ^ n) ^ k * (2 ^ n * (2 ^ n * 2 ^ n - hat f a ^ 2))) := h5
      _ ≤ #P * 2 ^ n * ((2 ^ n) ^ k * (2 ^ n * 2 ^ n)) := by linarith

/-! ## Part 2 (b), continued: the votes of the decoder -/

/-- The family of nonempty subsets of `Fin k`; there are `2 ^ k - 1` of them. -/
def subsets (k : ℕ) : Finset (Finset (Fin k)) := univ.erase ∅

theorem mem_subsets {J : Finset (Fin k)} : J ∈ subsets k ↔ J.Nonempty := by
  rw [subsets, mem_erase, ← ne_empty_iff_nonempty]
  exact and_iff_left (mem_univ _)

theorem card_subsets (k : ℕ) : #(subsets k) = 2 ^ k - 1 := by
  simp [subsets, card_erase_of_mem]

/-- The vote of the subset `J` for the value of the hidden linear function at `e`, given the
seeds `s` and advice bits `b` (which are meant to be `b j = lin a (s j)`):
`f (r_J + e) + ∑ j ∈ J, b j`. -/
def vote (f : (Fin n → ZMod 2) → ZMod 2) (e : Fin n → ZMod 2) (s : Fin k → Fin n → ZMod 2)
    (b : Fin k → ZMod 2) (J : Finset (Fin k)) : ZMod 2 :=
  f (rsum J s + e) + ∑ j ∈ J, b j

/-- With the correct advice, the vote of `J` is right iff `f` agrees with `lin a` at the
point `r_J + e`. -/
theorem vote_eq_iff (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2)
    (s : Fin k → Fin n → ZMod 2) (J : Finset (Fin k)) :
    vote f e s (fun j => lin a (s j)) J = lin a e
      ↔ f (rsum J s + e) = lin a (rsum J s + e) := by
  rw [vote, ← lin_rsum, lin_add_right]
  generalize f (rsum J s + e) = p
  generalize lin a (rsum J s) = q
  generalize lin a e = w
  revert p q w
  decide

theorem agr_eq_vote (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2)
    (s : Fin k → Fin n → ZMod 2) (J : Finset (Fin k)) :
    agr f a (rsum J s + e)
      = if vote f e s (fun j => lin a (s j)) J = lin a e then 1 else -1 := by
  unfold agr
  simp only [vote_eq_iff]

/-- A sum of signs over a finset: twice the number of `+1`s minus the size. -/
theorem sum_ite_pm {α : Type*} (P : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ J ∈ P, (if p J then (1 : ℤ) else -1) = 2 * (#{J ∈ P | p J} : ℤ) - #P := by
  have h : ∀ J, (if p J then (1 : ℤ) else -1) = 2 * (if p J then 1 else 0) - 1 := by
    intro J
    split_ifs <;> norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]

/-- **The Goldreich–Levin decoding lemma, vote form.** Suppose `lin a` agrees with `f` on at
least `(2 ^ n + t) / 2` points, `t > 0`. Give the decoder the correct advice bits
`lin a (s j)`. Then the seed tuples `s` for which at most half of the `2 ^ k - 1` votes equal
`lin a e` make up at most a `4 ^ n / ((2 ^ k - 1) * t ^ 2)` fraction of all `(2 ^ n) ^ k`
tuples. -/
theorem gl_votes (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hta : 2 ^ n + t ≤ 2 * #{x | f x = lin a x}) :
    #{s : Fin k → Fin n → ZMod 2 |
        2 * #{J ∈ subsets k | vote f e s (fun j => lin a (s j)) J = lin a e} ≤ #(subsets k)}
      * ((2 ^ k - 1) * t ^ 2) ≤ (2 ^ n) ^ k * 4 ^ n := by
  have h := chebyshev_core (k := k) f a e (t : ℤ) (by exact_mod_cast ht)
    ((le_hat_iff f a t).mpr hta) (subsets k) (fun J hJ => mem_subsets.mp hJ)
  have e1 : ({s : Fin k → Fin n → ZMod 2 |
        2 * #{J ∈ subsets k | vote f e s (fun j => lin a (s j)) J = lin a e} ≤ #(subsets k)} :
        Finset (Fin k → Fin n → ZMod 2))
      = ({s : Fin k → Fin n → ZMod 2 | ∑ J ∈ subsets k, agr f a (rsum J s + e) ≤ 0} :
        Finset (Fin k → Fin n → ZMod 2)) := by
    refine filter_congr fun s _ => ?_
    simp only [agr_eq_vote, sum_ite_pm, sub_nonpos]
    exact_mod_cast Iff.rfl
  rw [e1, ← card_subsets k]
  exact_mod_cast h

/-! ## Part 2 (c): the majority decoder -/

/-- The majority of the votes over all nonempty subsets: `1` iff more than half of the votes
are `1`. -/
def majority (f : (Fin n → ZMod 2) → ZMod 2) (e : Fin n → ZMod 2) (s : Fin k → Fin n → ZMod 2)
    (b : Fin k → ZMod 2) : ZMod 2 :=
  if #(subsets k) < 2 * #{J ∈ subsets k | vote f e s b J = 1} then 1 else 0

/-- If more than half of the votes equal `c`, the majority is `c`. -/
theorem majority_eq_of_most (f : (Fin n → ZMod 2) → ZMod 2) (e : Fin n → ZMod 2)
    (s : Fin k → Fin n → ZMod 2) (b : Fin k → ZMod 2) (c : ZMod 2)
    (h : #(subsets k) < 2 * #{J ∈ subsets k | vote f e s b J = c}) :
    majority f e s b = c := by
  have hc : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
  rcases hc with rfl | rfl
  · have hsplit := card_filter_add_card_filter_not (s := subsets k)
      (fun J => vote f e s b J = 0)
    have e1 : ({J ∈ subsets k | ¬vote f e s b J = 0} : Finset (Finset (Fin k)))
        = {J ∈ subsets k | vote f e s b J = 1} :=
      filter_congr fun J _ => by
        generalize vote f e s b J = v
        revert v
        decide
    rw [e1] at hsplit
    have hnot : ¬#(subsets k) < 2 * #{J ∈ subsets k | vote f e s b J = 1} := by omega
    simp only [majority, hnot, ↓reduceIte]
  · simp only [majority, h, ↓reduceIte]

/-- **The Goldreich–Levin decoding lemma, one bit.** Under the hypothesis of `gl_votes`, the
majority vote with the correct advice differs from `lin a e` for at most a
`4 ^ n / ((2 ^ k - 1) * t ^ 2)` fraction of the seed tuples. -/
theorem gl_majority (f : (Fin n → ZMod 2) → ZMod 2) (a e : Fin n → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hta : 2 ^ n + t ≤ 2 * #{x | f x = lin a x}) :
    #{s : Fin k → Fin n → ZMod 2 | majority f e s (fun j => lin a (s j)) ≠ lin a e}
      * ((2 ^ k - 1) * t ^ 2) ≤ (2 ^ n) ^ k * 4 ^ n := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (gl_votes f a e t ht hta)
  intro s hs
  rw [mem_filter] at hs ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hc
  exact hs.2 (majority_eq_of_most f e s _ _ (not_le.mp hc))

/-- The decoder: coordinate `i` of the output is the majority vote in direction
`Pi.single i 1`. -/
def decode (f : (Fin n → ZMod 2) → ZMod 2) (s : Fin k → Fin n → ZMod 2) (b : Fin k → ZMod 2) :
    Fin n → ZMod 2 :=
  fun i => majority f (Pi.single i 1) s b

/-- **The Goldreich–Levin decoding lemma.** If `lin a` agrees with `f` on at least
`(2 ^ n + t) / 2` points, `t > 0`, then the decoder with the correct advice bits
`lin a (s j)` outputs `a` for all but an `n * 4 ^ n / ((2 ^ k - 1) * t ^ 2)` fraction of the
seed tuples. -/
theorem gl_decode (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hta : 2 ^ n + t ≤ 2 * #{x | f x = lin a x}) :
    #{s : Fin k → Fin n → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a}
      * ((2 ^ k - 1) * t ^ 2) ≤ n * ((2 ^ n) ^ k * 4 ^ n) := by
  have hsub : ({s | decode f s (fun j => lin a (s j)) ≠ a} : Finset (Fin k → Fin n → ZMod 2))
      ⊆ (univ : Finset (Fin n)).biUnion fun i =>
        ({s | majority f (Pi.single i 1) s (fun j => lin a (s j)) ≠ lin a (Pi.single i 1)} :
          Finset (Fin k → Fin n → ZMod 2)) := by
    intro s hs
    rw [mem_filter] at hs
    rw [mem_biUnion]
    by_contra hc
    apply hs.2
    funext i
    by_contra hi
    refine hc ⟨i, mem_univ _, ?_⟩
    rw [mem_filter, lin_single]
    exact ⟨mem_univ _, hi⟩
  calc #{s : Fin k → Fin n → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a}
        * ((2 ^ k - 1) * t ^ 2)
      ≤ (∑ i : Fin n, #{s : Fin k → Fin n → ZMod 2 |
          majority f (Pi.single i 1) s (fun j => lin a (s j)) ≠ lin a (Pi.single i 1)})
        * ((2 ^ k - 1) * t ^ 2) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i : Fin n, #{s : Fin k → Fin n → ZMod 2 |
          majority f (Pi.single i 1) s (fun j => lin a (s j)) ≠ lin a (Pi.single i 1)}
        * ((2 ^ k - 1) * t ^ 2) := sum_mul _ _ _
    _ ≤ ∑ _i : Fin n, (2 ^ n) ^ k * 4 ^ n :=
        sum_le_sum fun i _ => gl_majority f a (Pi.single i 1) t ht hta
    _ = n * ((2 ^ n) ^ k * 4 ^ n) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- If `2 ^ k - 1 ≥ 2 * n * 4 ^ n / t ^ 2`, the decoder with the correct advice outputs `a`
for at least half of the seed tuples. -/
theorem gl_decode_half (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) (t : ℕ)
    (ht : 0 < t) (hta : 2 ^ n + t ≤ 2 * #{x | f x = lin a x})
    (hk : 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2) :
    2 * #{s : Fin k → Fin n → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a}
      ≤ (2 ^ n) ^ k := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hB : #{s : Fin k → Fin 0 → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s _
      exact not_not.mpr (Subsingleton.elim _ _)
    rw [hB]
    positivity
  · have h := gl_decode (k := k) f a t ht hta
    have hpos : 0 < n * 4 ^ n := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc n * 4 ^ n
          * (2 * #{s : Fin k → Fin n → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a})
        = #{s : Fin k → Fin n → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a}
          * (2 * (n * 4 ^ n)) := by ring
      _ ≤ #{s : Fin k → Fin n → ZMod 2 | decode f s (fun j => lin a (s j)) ≠ a}
          * ((2 ^ k - 1) * t ^ 2) := Nat.mul_le_mul_left _ hk
      _ ≤ n * ((2 ^ n) ^ k * 4 ^ n) := h
      _ = n * 4 ^ n * (2 ^ n) ^ k := by ring

/-! ## List decoding: all good linear functions from one seed tuple -/

/-- The candidate list produced from the seeds `s`: the outputs of the decoder over all
`2 ^ k` advice strings. -/
def candidates (f : (Fin n → ZMod 2) → ZMod 2) (s : Fin k → Fin n → ZMod 2) :
    Finset (Fin n → ZMod 2) :=
  univ.image (decode f s)

/-- The candidate list has at most `2 ^ k` elements. -/
theorem card_candidates_le (f : (Fin n → ZMod 2) → ZMod 2) (s : Fin k → Fin n → ZMod 2) :
    #(candidates f s) ≤ 2 ^ k := by
  refine card_image_le.trans ?_
  simp [ZMod.card]

/-- If `lin a` agrees with `f` on at least `(2 ^ n + t) / 2` points, `t > 0`, then `a` is in
the candidate list for all but an `n * 4 ^ n / ((2 ^ k - 1) * t ^ 2)` fraction of the seed
tuples. -/
theorem gl_list (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hta : 2 ^ n + t ≤ 2 * #{x | f x = lin a x}) :
    #{s : Fin k → Fin n → ZMod 2 | a ∉ candidates f s} * ((2 ^ k - 1) * t ^ 2)
      ≤ n * ((2 ^ n) ^ k * 4 ^ n) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (gl_decode f a t ht hta)
  intro s hs
  rw [mem_filter] at hs ⊢
  refine ⟨mem_univ _, fun h => hs.2 ?_⟩
  rw [← h]
  exact mem_image_of_mem _ (mem_univ _)

/-- **List decoding of the Hadamard code from one seed tuple.** If
`(2 ^ k - 1) * t ^ 4 > n * 16 ^ n`, there is a single tuple of `k` seeds whose candidate list
(of size at most `2 ^ k`) contains every `a` such that `lin a` agrees with `f` on at least
`(2 ^ n + t) / 2` points. This combines `gl_list` with the list-size bound `johnson_agree`. -/
theorem gl_exists_seed (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ) (ht : 0 < t)
    (hk : n * 16 ^ n < (2 ^ k - 1) * t ^ 4) :
    ∃ s : Fin k → Fin n → ZMod 2,
      ∀ a, 2 ^ n + t ≤ 2 * #{x | f x = lin a x} → a ∈ candidates f s := by
  by_contra hc
  push Not at hc
  obtain ⟨L, hL⟩ : ∃ L : Finset (Fin n → ZMod 2),
      L = ({a | 2 ^ n + t ≤ 2 * #{x | f x = lin a x}} : Finset (Fin n → ZMod 2)) := ⟨_, rfl⟩
  have hLcard : #L * t ^ 2 ≤ 4 ^ n := by
    rw [hL]
    exact johnson_agree f t ht
  have hcover : (univ : Finset (Fin k → Fin n → ZMod 2))
      ⊆ L.biUnion fun a =>
        ({s | a ∉ candidates f s} : Finset (Fin k → Fin n → ZMod 2)) := by
    intro s _
    obtain ⟨a, ha, has⟩ := hc s
    rw [mem_biUnion]
    refine ⟨a, ?_, ?_⟩
    · rw [hL, mem_filter]
      exact ⟨mem_univ _, ha⟩
    · rw [mem_filter]
      exact ⟨mem_univ _, has⟩
  have h1 : (2 ^ n) ^ k * ((2 ^ k - 1) * t ^ 2) ≤ #L * (n * ((2 ^ n) ^ k * 4 ^ n)) := by
    calc (2 ^ n) ^ k * ((2 ^ k - 1) * t ^ 2)
        = #(univ : Finset (Fin k → Fin n → ZMod 2)) * ((2 ^ k - 1) * t ^ 2) := by
          rw [card_univ, card_seeds]
      _ ≤ (∑ a ∈ L, #{s : Fin k → Fin n → ZMod 2 | a ∉ candidates f s})
            * ((2 ^ k - 1) * t ^ 2) :=
          Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
      _ = ∑ a ∈ L, #{s : Fin k → Fin n → ZMod 2 | a ∉ candidates f s}
            * ((2 ^ k - 1) * t ^ 2) := sum_mul _ _ _
      _ ≤ ∑ _a ∈ L, n * ((2 ^ n) ^ k * 4 ^ n) := by
          refine sum_le_sum fun a ha => gl_list f a t ht ?_
          rw [hL] at ha
          exact (mem_filter.mp ha).2
      _ = #L * (n * ((2 ^ n) ^ k * 4 ^ n)) := by rw [sum_const, smul_eq_mul]
  have hA : 0 < (2 ^ n) ^ k := by positivity
  have h16 : (16 : ℕ) ^ n = 4 ^ n * 4 ^ n := by
    rw [← mul_pow]; norm_num
  have h2 : (2 ^ n) ^ k * ((2 ^ k - 1) * t ^ 4) ≤ (2 ^ n) ^ k * (n * 16 ^ n) := by
    calc (2 ^ n) ^ k * ((2 ^ k - 1) * t ^ 4)
        = ((2 ^ n) ^ k * ((2 ^ k - 1) * t ^ 2)) * t ^ 2 := by ring
      _ ≤ (#L * (n * ((2 ^ n) ^ k * 4 ^ n))) * t ^ 2 := Nat.mul_le_mul_right _ h1
      _ = (#L * t ^ 2) * (n * ((2 ^ n) ^ k * 4 ^ n)) := by ring
      _ ≤ 4 ^ n * (n * ((2 ^ n) ^ k * 4 ^ n)) := Nat.mul_le_mul_right _ hLcard
      _ = (2 ^ n) ^ k * (n * 16 ^ n) := by rw [h16]; ring
  exact absurd (Nat.le_of_mul_le_mul_left h2 hA) (not_le.mpr hk)

/-! ## The hypotheses are satisfiable -/

/-- For every bound `m` and every `c > 0` some `k` has `m < (2 ^ k - 1) * c`. So the
hypotheses on `k` in `gl_decode_half` and `gl_exists_seed` can always be met. -/
theorem exists_k_large (m c : ℕ) (hc : 0 < c) : ∃ k, m < (2 ^ k - 1) * c := by
  refine ⟨m + 1, ?_⟩
  have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  calc m < 2 ^ (m + 1) - 1 := Nat.lt_sub_of_add_lt h1
    _ = (2 ^ (m + 1) - 1) * 1 := (mul_one _).symm
    _ ≤ (2 ^ (m + 1) - 1) * c := Nat.mul_le_mul_left _ hc

example (n t : ℕ) (ht : 0 < t) : ∃ k, n * 16 ^ n < (2 ^ k - 1) * t ^ 4 :=
  exists_k_large _ _ (by positivity)

example (n t : ℕ) (ht : 0 < t) : ∃ k, 2 * (n * 4 ^ n) ≤ (2 ^ k - 1) * t ^ 2 := by
  obtain ⟨k, hk⟩ := exists_k_large (2 * (n * 4 ^ n)) (t ^ 2) (by positivity)
  exact ⟨k, hk.le⟩

/-- The agreement hypothesis is satisfiable with the largest possible `t = 2 ^ n`: a linear
function agrees with itself everywhere. -/
example (a : Fin n → ZMod 2) : 2 ^ n + 2 ^ n ≤ 2 * #{x | lin a x = lin a x} := by
  simp [ZMod.card, two_mul]

end PvsNP.GL
