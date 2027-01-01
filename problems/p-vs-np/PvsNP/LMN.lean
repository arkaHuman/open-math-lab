import Mathlib
import PvsNP.Switching
import PvsNP.ParityAC0

/-!
# The Linial–Mansour–Nisan theorem

A Boolean function computed by a small circuit of constant depth has almost all of its
Fourier weight on sets of few variables (Linial, Mansour and Nisan, 1989). This file proves
it from the switching lemma of `PvsNP/Switching.lean`, with the circuits `PvsNP.AC0.Ckt` of
`PvsNP/ParityAC0.lean` (unbounded fan-in AND/OR gates over literals; a circuit is a list of
gates closed under inputs, `Ckt.SubClosed`, so shared gates are counted once).

## Setting

For `f : (Fin n → Bool) → Bool` we use the `±1` encoding `sgn (f x)` (`true ↦ -1`), the
characters `chi S x = ∏ i ∈ S, sgn (x i)` and the *unnormalized* coefficients
`coef f S = ∑ x, sgn (f x) * chi S x`, so the usual Fourier coefficient is `coef f S / 2 ^ n`
and Parseval reads `∑ S, coef f S ^ 2 = 4 ^ n` (`parseval_coef`). The weight above level `t`
is `Wgt t f = ∑ S with t < #S, coef f S ^ 2`; the normalized weight is `Wgt t f / 4 ^ n`.

## Main results

* **Part 1, shallow trees have low degree.** `coef_eq_zero_of_dtree`: a function computed by
  a decision tree of depth `k` has `coef f S = 0` whenever `#S > k`.
  `coef_restrict_eq_zero_of_shallow` is the relative form: if a tree of depth `< s` computes
  `f` on the inputs agreeing with a restriction `ρ`, the restricted function `restrict f ρ`
  has no coefficient on sets of size `≥ s`.
* **Part 2, restrictions and Fourier weight.** `sum_coef_restrict_sq`: for a fixed set `J`
  of free variables, the average over the restrictions `ρ` with `stars ρ = J` of the squared
  normalized coefficient of `restrict f ρ` on `T` is the sum of the squared normalized
  coefficients of `f` on the sets `S` with `S ∩ J = T`. `choose_le_two_mul_card_inter`: if
  `2 * s * n ≤ ℓ * #S`, at least half of the `ℓ`-sets `J` have `#(S ∩ J) ≥ s`
  (hypergeometric lower tail). `card_R_mul_Wgt_le` and `Wgt_div_le`: if
  `2 * s * n ≤ ℓ * (t + 1)`, the normalized weight of `f` above level `t` is at most twice
  the fraction of the restrictions with `ℓ` free variables under which `f` is not computed
  by a decision tree of depth `< s`. `Wgt_dnf_le`: for a DNF of width `k`, with any number
  of terms, the normalized weight above level `t` is therefore at most
  `2 * (8 * k * ℓ / (n - ℓ)) ^ s`, by the switching lemma.
* **Part 3, random restrictions make a circuit shallow.** `card_not_shallow_circuit` and
  `card_filter_not_shallow_le`: for `s ≥ 2`, `m ≥ 1` and `n ≥ 17 * m * (16 * s + 1) ^ (d - 1)`,
  at most a `G.length / 2 ^ s` fraction of the restrictions with `m` free variables leave
  some gate of depth `≤ d` without a decision tree of depth `< s`. The rounds are composed
  by `choose_mul_card_R` (a uniform restriction followed by a uniform extension is uniform)
  and `card_bad_step`.
* **Part 4, the theorem.** `lmn_circuit`: if `68 * s * (16 * s + 1) ^ (d - 1) ≤ t + 1` then
  `Wgt t C.eval * 2 ^ s ≤ 2 * G.length * 4 ^ n` for every gate `C` of depth `≤ d` of the
  circuit `G`, for every number of variables. `lmn_circuit_pow` has the hypothesis
  `(68 * s) ^ d ≤ t`, and `lmn_circuit_real` is the classical shape
  `Wgt t f / 4 ^ n ≤ 4 * M * 2 ^ (- t ^ (1 / d) / 68)`. `lmn_formula` is the version for
  formulas, `lmn_param` the parametric form.
* **Parity.** `coef_parity`, `Wgt_parity`: parity has all its weight on the set of all
  variables. `correlation_parity_le`: a gate of a small constant-depth circuit agrees with
  parity on nearly half of the inputs (correlation at most `√(2 * M / 2 ^ s)`), and
  `two_pow_le_of_parity` re-derives that such circuits do not compute parity.

## Proof idea

Part 1 is an induction on the tree: a query on `x i` writes the `±1` function as
`((1 + χ_i) / 2) F₀ + ((1 - χ_i) / 2) F₁`, which raises the degree by at most one. Part 2
expands `f` in characters; `χ_S` of a mixed input factors as `χ_{S ∩ J}` of the free part
times `χ_{S \ J}` of the fixed part, and Parseval in the fixed part gives the identity. The
hypergeometric tail is proved by comparing consecutive terms: below half the mean the
number of `ℓ`-sets meeting `S` in exactly `j` points at least doubles with `j`. Part 3
double counts pairs (restriction, extension) and applies the relative switching lemma
`PvsNP.AC0.card_bad_union_le` to the gates of one more level in each round; round `j` pays
only for the gates of depth exactly `j + 1`, so the failure fractions add up to at most
`G.length / 2 ^ s`. Part 4 chooses `m = n / (17 * (16 * s + 1) ^ (d - 1))`.

## What is not proved

This is a statement about constant-depth circuits only. The constant `68` is not optimized,
and the exponent `1 / d` is that of the original argument, not the optimal `1 / (d - 1)`
(Håstad, Tal). The consequences for learning (the quasi-polynomial time learning algorithm
for `AC⁰` under the uniform distribution) are not formalized. Nothing here says anything
about P versus NP.
-/

namespace PvsNP.LMN

open Finset PvsNP.Switching PvsNP.AC0

open PvsNP.AC0.Ckt (SubClosed rep_of_children shallow_lit depth_lt_of_mem_children
  eq_lit_of_depth_eq_zero mem_gates_self_or_lit subClosed_gates)

variable {n : ℕ}

/-! ## Fourier analysis on the Boolean cube -/

/-- The sign of a bit: `true ↦ -1`, `false ↦ 1`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> rfl

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> rfl

theorem sgn_false : sgn false = 1 := rfl

theorem sgn_true : sgn true = -1 := rfl

/-- The character `χ_S x = ∏ i ∈ S, (-1) ^ (x i)`. -/
def chi (S : Finset (Fin n)) (x : Fin n → Bool) : ℤ := ∏ i ∈ S, sgn (x i)

/-- The unnormalized Fourier coefficient `∑ x, F x * χ_S x` of an integer-valued function
(the usual coefficient is this number divided by `2 ^ n`). -/
def fc (F : (Fin n → Bool) → ℤ) (S : Finset (Fin n)) : ℤ := ∑ x, F x * chi S x

/-- The unnormalized Fourier coefficient of a Boolean function in the `±1` encoding. -/
def coef (f : BoolFn n) (S : Finset (Fin n)) : ℤ := fc (fun x => sgn (f x)) S

theorem chi_singleton (i : Fin n) (x : Fin n → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

theorem chi_eq_prod_univ (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  rw [chi, Finset.prod_ite_mem, Finset.univ_inter]

/-- Characters multiply by symmetric difference of the index sets. -/
theorem chi_mul (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, sgn_mul_self]

theorem chi_flip {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Fin n → Bool) :
    chi S (AC0.flip x i) = -chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S (fun j => sgn (x j)) hi,
    flip_self, sgn_not]
  have h : ∏ j ∈ S.erase i, sgn (AC0.flip x i j) = ∏ j ∈ S.erase i, sgn (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [flip_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  ring

/-- Flipping bit `i`, as a permutation of the cube. -/
def flipEquiv (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x => AC0.flip x i) fun x => flip_flip x i

theorem sum_flip (i : Fin n) (H : (Fin n → Bool) → ℤ) :
    ∑ x, H (AC0.flip x i) = ∑ x, H x :=
  Equiv.sum_comp (flipEquiv i) H

/-- A function that changes sign when bit `i` is flipped sums to zero. -/
theorem sum_eq_zero_of_flip {H : (Fin n → Bool) → ℤ} (i : Fin n)
    (h : ∀ x, H (AC0.flip x i) = -H x) : ∑ x, H x = 0 := by
  have h1 := sum_flip i H
  simp only [h, Finset.sum_neg_distrib] at h1
  omega

theorem sum_chi (S : Finset (Fin n)) : ∑ x, chi S x = if S = ∅ then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [chi]
  · obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty h
    exact sum_eq_zero_of_flip i (chi_flip hi)

/-- Orthogonality of characters. -/
theorem sum_chi_mul_chi (A B : Finset (Fin n)) :
    ∑ x, chi A x * chi B x = if A = B then 2 ^ n else 0 := by
  simp only [chi_mul, sum_chi]
  have h : symmDiff A B = ∅ ↔ A = B := symmDiff_eq_bot
  simp only [h]

/-- Orthogonality in the dual variable. -/
theorem sum_chi_dual (x y : Fin n → Bool) :
    ∑ S, chi S x * chi S y = if x = y then 2 ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, sgn (x i) * sgn (y i) :=
    fun S => by rw [chi, chi, Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with h
  · subst h
    simp [sgn_mul_self]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [sgn]

/-- Fourier inversion. -/
theorem inversion (F : (Fin n → Bool) → ℤ) (y : Fin n → Bool) :
    ∑ S, fc F S * chi S y = 2 ^ n * F y := by
  simp only [fc, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, sum_chi_dual]
  simp [mul_comm]

/-- Parseval's identity. -/
theorem parseval (F : (Fin n → Bool) → ℤ) : ∑ S, fc F S ^ 2 = 2 ^ n * ∑ x, F x ^ 2 := by
  have h1 : ∀ S, fc F S ^ 2 = ∑ x, F x * (fc F S * chi S x) := by
    intro S
    have : fc F S ^ 2 = fc F S * ∑ x, F x * chi S x := by
      rw [sq]
      rfl
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, inversion]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Parseval for a Boolean function: the squared coefficients sum to `4 ^ n`. -/
theorem parseval_coef (f : BoolFn n) : ∑ S, coef f S ^ 2 = 4 ^ n := by
  unfold coef
  rw [parseval]
  simp only [sgn_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [this]
  push_cast
  ring

/-! ## Part 1: shallow decision trees have low degree -/

/-- The input `x` with the values prescribed by the restriction `ρ` written over it. -/
def override (ρ : Restr n) (x : Fin n → Bool) : Fin n → Bool := fun i => (ρ i).getD (x i)

theorem agrees_override (ρ : Restr n) (x : Fin n → Bool) : Agrees ρ (override ρ x) := by
  intro i b h
  simp [override, h]

/-- The function `f` restricted by `ρ`, as a function on the whole cube that ignores the
variables set by `ρ`. -/
def restrict (f : BoolFn n) (ρ : Restr n) : BoolFn n := fun x => f (override ρ x)

theorem card_le_card_symmDiff_singleton (S : Finset (Fin n)) (i : Fin n) :
    #S ≤ #(symmDiff S {i}) + 1 := by
  have hsub : S ⊆ symmDiff S {i} ∪ {i} := by
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp [hj, hji]
  calc #S ≤ #(symmDiff S {i} ∪ {i}) := Finset.card_le_card hsub
    _ ≤ #(symmDiff S {i}) + #({i} : Finset (Fin n)) := Finset.card_union_le _ _
    _ = #(symmDiff S {i}) + 1 := by simp

/-- The `±1` form of a decision tree of depth `k`, restricted by `ρ`, has no Fourier
coefficients on sets of more than `k` variables. -/
theorem fc_tree_eq_zero (ρ : Restr n) (tr : DTree n) :
    ∀ S : Finset (Fin n), tr.depth < #S →
      fc (fun x => sgn (tr.eval (override ρ x))) S = 0 := by
  induction tr with
  | leaf b =>
    intro S hS
    have hne : S ≠ ∅ := by
      rintro rfl
      simp at hS
    simp only [fc, DTree.eval]
    rw [← Finset.mul_sum, sum_chi]
    simp [hne]
  | query i t₀ t₁ ih₀ ih₁ =>
    intro S hS
    simp only [DTree.depth] at hS
    cases hρ : ρ i with
    | some b =>
      have hov : ∀ x, override ρ x i = b := fun x => by simp [override, hρ]
      cases b
      · have e : (fun x => sgn ((DTree.query i t₀ t₁).eval (override ρ x))) =
            fun x => sgn (t₀.eval (override ρ x)) := by
          funext x
          simp [DTree.eval, hov]
        rw [e]
        exact ih₀ S (by omega)
      · have e : (fun x => sgn ((DTree.query i t₀ t₁).eval (override ρ x))) =
            fun x => sgn (t₁.eval (override ρ x)) := by
          funext x
          simp [DTree.eval, hov]
        rw [e]
        exact ih₁ S (by omega)
    | none =>
      have hov : ∀ x, override ρ x i = x i := fun x => by simp [override, hρ]
      have hcard := card_le_card_symmDiff_singleton S i
      have h0 := ih₀ S (by omega)
      have h0' := ih₀ (symmDiff S {i}) (by omega)
      have h1 := ih₁ S (by omega)
      have h1' := ih₁ (symmDiff S {i}) (by omega)
      have key : ∀ x, 2 * (sgn ((DTree.query i t₀ t₁).eval (override ρ x)) * chi S x) =
          (sgn (t₀.eval (override ρ x)) * chi S x +
            sgn (t₀.eval (override ρ x)) * chi (symmDiff S {i}) x) +
          (sgn (t₁.eval (override ρ x)) * chi S x -
            sgn (t₁.eval (override ρ x)) * chi (symmDiff S {i}) x) := by
        intro x
        rw [← chi_mul, chi_singleton]
        simp only [DTree.eval, hov]
        cases hx : x i
        · simp only [Bool.false_eq_true, ↓reduceIte, sgn_false]
          ring
        · simp only [↓reduceIte, sgn_true]
          ring
      have h2 : 2 * fc (fun x => sgn ((DTree.query i t₀ t₁).eval (override ρ x))) S = 0 := by
        simp only [fc] at h0 h0' h1 h1' ⊢
        rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => key x, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, h0, h0', h1, h1']
        simp
      omega

/-- **Part 1 (relative form).** If, on the inputs agreeing with `ρ`, `f` is computed by a
decision tree of depth less than `s`, then the restricted function has no Fourier
coefficient on any set of at least `s` variables. -/
theorem coef_restrict_eq_zero_of_shallow {ρ : Restr n} {s : ℕ} {f : BoolFn n}
    (h : Shallow ρ s f) {S : Finset (Fin n)} (hS : s ≤ #S) : coef (restrict f ρ) S = 0 := by
  obtain ⟨tr, hd, he⟩ := h
  have e : (fun x => sgn (restrict f ρ x)) = fun x => sgn (tr.eval (override ρ x)) := by
    funext x
    rw [restrict, he _ (agrees_override ρ x)]
  rw [coef, e]
  exact fc_tree_eq_zero ρ tr S (by omega)

theorem override_flip {ρ : Restr n} {i : Fin n} (hi : ρ i ≠ none) (x : Fin n → Bool) :
    override ρ (AC0.flip x i) = override ρ x := by
  funext j
  by_cases hj : j = i
  · subst hj
    cases h : ρ j with
    | none => exact absurd h hi
    | some b => simp [override, h]
  · simp [override, flip_of_ne hj]

/-- The restricted function depends only on the free variables of `ρ`: its coefficients
vanish on every set that is not contained in `stars ρ`. -/
theorem coef_restrict_eq_zero_of_not_subset (f : BoolFn n) (ρ : Restr n)
    {T : Finset (Fin n)} (hT : ¬ T ⊆ stars ρ) : coef (restrict f ρ) T = 0 := by
  obtain ⟨i, hiT, hi⟩ := Finset.not_subset.1 hT
  have hρi : ρ i ≠ none := fun h => hi (mem_stars.2 h)
  unfold coef fc
  apply sum_eq_zero_of_flip i
  intro x
  simp only [restrict, override_flip hρi, chi_flip hiT, mul_neg]

theorem override_allStar (x : Fin n → Bool) : override (allStar n) x = x := by
  funext i
  simp [override, allStar]

/-- **Part 1.** A function computed by a decision tree of depth `k` has no Fourier
coefficient on any set of more than `k` variables. -/
theorem coef_eq_zero_of_dtree {tr : DTree n} {f : BoolFn n} (h : ∀ x, tr.eval x = f x)
    {S : Finset (Fin n)} (hS : tr.depth < #S) : coef f S = 0 := by
  have h1 := coef_restrict_eq_zero_of_shallow (ρ := allStar n) (s := tr.depth + 1) (f := f)
    ⟨tr, by omega, fun x _ => h x⟩ (S := S) (by omega)
  have e : restrict f (allStar n) = f := by
    funext x
    rw [restrict, override_allStar]
  rwa [e] at h1

/-! ## Part 2: restrictions and Fourier weight -/

/-- The input that equals `x` on `J` and `z` off `J`. -/
def mix (J : Finset (Fin n)) (x z : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ J then x i else z i

/-- The restriction that leaves the variables in `J` free and sets the others as in `z`. -/
def rho (J : Finset (Fin n)) (z : Fin n → Bool) : Restr n :=
  fun i => if i ∈ J then none else some (z i)

theorem override_rho (J : Finset (Fin n)) (z x : Fin n → Bool) :
    override (rho J z) x = mix J x z := by
  funext i
  by_cases hi : i ∈ J <;> simp [override, rho, mix, hi]

theorem stars_rho (J : Finset (Fin n)) (z : Fin n → Bool) : stars (rho J z) = J := by
  ext i
  by_cases hi : i ∈ J <;> simp [stars, rho, hi]

theorem chi_mix (S J : Finset (Fin n)) (x z : Fin n → Bool) :
    chi S (mix J x z) = chi (S ∩ J) x * chi (S \ J) z := by
  unfold chi
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ J), Finset.filter_mem_eq_inter,
    Finset.filter_notMem_eq_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [mix, (Finset.mem_inter.1 hi).2]
  · exact Finset.prod_congr rfl fun i hi => by simp [mix, (Finset.mem_sdiff.1 hi).2]

/-- The coefficients of a restricted function: the coefficient on `T` of `x ↦ F (mix J x z)`
is the sum of `fc F S * χ_{S \ J} z` over the sets `S` with `S ∩ J = T`. -/
theorem sum_mix_mul_chi (F : (Fin n → Bool) → ℤ) (J T : Finset (Fin n)) (z : Fin n → Bool) :
    ∑ x, F (mix J x z) * chi T x = ∑ S with S ∩ J = T, fc F S * chi (S \ J) z := by
  have h2 : (2 : ℤ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  calc 2 ^ n * ∑ x, F (mix J x z) * chi T x
      = ∑ x, (∑ S, fc F S * chi S (mix J x z)) * chi T x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [inversion]; ring
    _ = ∑ S, fc F S * chi (S \ J) z * ∑ x, chi (S ∩ J) x * chi T x := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [chi_mix]; ring
    _ = ∑ S, if S ∩ J = T then 2 ^ n * (fc F S * chi (S \ J) z) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sum_chi_mul_chi]
        split_ifs <;> ring
    _ = 2 ^ n * ∑ S with S ∩ J = T, fc F S * chi (S \ J) z := by
        rw [Finset.mul_sum, Finset.sum_filter]

/-- Parseval in the variables outside `J`. -/
theorem sum_sq_mix (F : (Fin n → Bool) → ℤ) (J T : Finset (Fin n)) :
    ∑ z, (∑ x, F (mix J x z) * chi T x) ^ 2 = 2 ^ n * ∑ S with S ∩ J = T, fc F S ^ 2 := by
  simp only [sum_mix_mul_chi, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSJ := (Finset.mem_filter.1 hS).2
  rw [Finset.sum_comm]
  have hpull : ∀ S' : Finset (Fin n),
      ∑ z, fc F S * chi (S \ J) z * (fc F S' * chi (S' \ J) z) =
        fc F S * fc F S' * if S \ J = S' \ J then 2 ^ n else 0 := by
    intro S'
    rw [← sum_chi_mul_chi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [hpull]
  rw [Finset.sum_eq_single S]
  · simp only [↓reduceIte]
    ring
  · intro S' hS' hne
    have hS'J := (Finset.mem_filter.1 hS').2
    have hne' : S \ J ≠ S' \ J := by
      intro heq
      apply hne
      rw [← Finset.sdiff_union_inter S' J, ← Finset.sdiff_union_inter S J, heq, hSJ, hS'J]
    simp only [hne', ↓reduceIte, mul_zero]
  · intro h
    exact absurd hS h

theorem coef_restrict_rho (f : BoolFn n) (J T : Finset (Fin n)) (z : Fin n → Bool) :
    coef (restrict f (rho J z)) T = ∑ x, sgn (f (mix J x z)) * chi T x := by
  simp only [coef, fc, restrict, override_rho]

theorem sum_coef_restrict_rho_sq (f : BoolFn n) (J T : Finset (Fin n)) :
    ∑ z, coef (restrict f (rho J z)) T ^ 2 = 2 ^ n * ∑ S with S ∩ J = T, coef f S ^ 2 := by
  simp only [coef_restrict_rho]
  exact sum_sq_mix (fun y => sgn (f y)) J T

/-- Each restriction with set of free variables `J` is `rho J z` for exactly `2 ^ #J`
inputs `z`. -/
theorem card_rho_eq {J : Finset (Fin n)} {ρ : Restr n} (hρ : stars ρ = J) :
    #{z : Fin n → Bool | rho J z = ρ} = 2 ^ #J := by
  have h : ({z : Fin n → Bool | rho J z = ρ} : Finset (Fin n → Bool)) =
      Fintype.piFinset fun i => if i ∈ J then univ else {(ρ i).getD false} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : i ∈ J <;> simp [rho, hi]
    · intro h
      funext i
      have hi' := h i
      by_cases hi : i ∈ J
      · have hnone : ρ i = none := by
          rw [← mem_stars, hρ]
          exact hi
        simp [rho, hi, hnone]
      · have hsome : ρ i ≠ none := fun hn => hi (by rw [← hρ]; exact mem_stars.2 hn)
        simp only [hi, ↓reduceIte, mem_singleton] at hi'
        cases hρi : ρ i with
        | none => exact absurd hρi hsome
        | some b => simp [rho, hi, hi', hρi]
  have hc : ∀ i : Fin n, #(if i ∈ J then (univ : Finset Bool) else {(ρ i).getD false}) =
      if i ∈ J then 2 else 1 := by
    intro i
    split_ifs <;> simp
  rw [h, Fintype.card_piFinset]
  simp only [hc]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- A sum over all `z` of a function of `rho J z` counts each restriction `2 ^ #J` times. -/
theorem sum_rho (J : Finset (Fin n)) (H : Restr n → ℤ) :
    ∑ z, H (rho J z) = 2 ^ #J * ∑ ρ with stars ρ = J, H ρ := by
  have hmaps : ∀ z ∈ (univ : Finset (Fin n → Bool)),
      rho J z ∈ ({ρ | stars ρ = J} : Finset (Restr n)) := fun z _ => by simp [stars_rho]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' := (Finset.mem_filter.1 hρ).2
  have hconst : ∀ z ∈ ({z | rho J z = ρ} : Finset (Fin n → Bool)), H (rho J z) = H ρ :=
    fun z hz => by rw [(Finset.mem_filter.1 hz).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_rho_eq hρ', nsmul_eq_mul]
  push_cast
  ring

/-- **Part 2, fixed set `J` of free variables.** Summed over the restrictions `ρ` whose set
of free variables is `J`, the squared coefficient of the restricted function on `T` is
`2 ^ (n - #J)` times the sum of the squared coefficients of `f` on the sets `S` with
`S ∩ J = T`. (Normalized: the average over `ρ` of `(f|ρ)^(T) ^ 2` is `∑_{S ∩ J = T} f^(S) ^ 2`.) -/
theorem sum_coef_restrict_sq (f : BoolFn n) (J T : Finset (Fin n)) :
    2 ^ #J * ∑ ρ with stars ρ = J, coef (restrict f ρ) T ^ 2 =
      2 ^ n * ∑ S with S ∩ J = T, coef f S ^ 2 := by
  rw [← sum_rho J fun ρ => coef (restrict f ρ) T ^ 2, sum_coef_restrict_rho_sq]

/-- The (unnormalized) Fourier weight of `f` on the sets of size at least `s`. -/
def Wge (s : ℕ) (f : BoolFn n) : ℤ := ∑ S with s ≤ #S, coef f S ^ 2

/-- The (unnormalized) Fourier weight of `f` above level `t`: the sum of `coef f S ^ 2` over
the sets `S` with more than `t` elements. The normalized weight is `Wgt t f / 4 ^ n`. -/
def Wgt (t : ℕ) (f : BoolFn n) : ℤ := ∑ S with t < #S, coef f S ^ 2

theorem Wgt_eq_Wge (t : ℕ) (f : BoolFn n) : Wgt t f = Wge (t + 1) f := rfl

theorem Wge_nonneg (s : ℕ) (f : BoolFn n) : 0 ≤ Wge s f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Wgt_nonneg (t : ℕ) (f : BoolFn n) : 0 ≤ Wgt t f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Wge_le (s : ℕ) (f : BoolFn n) : Wge s f ≤ 4 ^ n := by
  rw [← parseval_coef f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _

theorem Wgt_le (t : ℕ) (f : BoolFn n) : Wgt t f ≤ 4 ^ n := Wge_le (t + 1) f

/-- A restricted function that is computed by a shallow decision tree has no weight on
large sets. -/
theorem Wge_restrict_eq_zero {ρ : Restr n} {s : ℕ} {f : BoolFn n} (h : Shallow ρ s f) :
    Wge s (restrict f ρ) = 0 :=
  Finset.sum_eq_zero fun S hS => by
    rw [coef_restrict_eq_zero_of_shallow h (Finset.mem_filter.1 hS).2]
    rfl

/-- The fixed-`J` identity for the weight on large sets. -/
theorem sum_Wge_restrict (f : BoolFn n) (J : Finset (Fin n)) (s : ℕ) :
    2 ^ #J * ∑ ρ with stars ρ = J, Wge s (restrict f ρ) =
      2 ^ n * ∑ S with s ≤ #(S ∩ J), coef f S ^ 2 := by
  unfold Wge
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [sum_coef_restrict_sq]
  rw [← Finset.mul_sum, Finset.sum_fiberwise_eq_sum_filter]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Part 2, averaged over the restrictions with `ℓ` free variables.** -/
theorem sum_Wge_restrict_R (f : BoolFn n) (ℓ s : ℕ) :
    2 ^ ℓ * ∑ ρ ∈ R n ℓ, Wge s (restrict f ρ) =
      2 ^ n * ∑ S, coef f S ^ 2 *
        #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)} := by
  have hmaps : ∀ ρ ∈ R n ℓ, stars ρ ∈ powersetCard ℓ (univ : Finset (Fin n)) := fun ρ hρ => by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, mem_R.1 hρ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  have h1 : ∀ J ∈ powersetCard ℓ (univ : Finset (Fin n)),
      2 ^ ℓ * ∑ ρ ∈ R n ℓ with stars ρ = J, Wge s (restrict f ρ) =
        2 ^ n * ∑ S with s ≤ #(S ∩ J), coef f S ^ 2 := by
    intro J hJ
    have hJ' := (mem_powersetCard.1 hJ).2
    have e : ({ρ ∈ R n ℓ | stars ρ = J} : Finset (Restr n)) =
        ({ρ | stars ρ = J} : Finset (Restr n)) := by
      ext ρ
      simp only [mem_filter, mem_R, mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      rw [h]
      exact hJ'
    rw [e, ← hJ', sum_Wge_restrict]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Hypergeometric counting: most `ℓ`-sets meet a large set in many points -/

/-- The number of `ℓ`-subsets of the variables that meet `S` in exactly `j` points. -/
theorem card_inter_eq (S : Finset (Fin n)) {ℓ j : ℕ} (hj : j ≤ ℓ) :
    #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = j} =
      (#S).choose j * (n - #S).choose (ℓ - j) := by
  have hprod : #(powersetCard j S ×ˢ powersetCard (ℓ - j) Sᶜ) =
      (#S).choose j * (n - #S).choose (ℓ - j) := by
    rw [card_product, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin]
  rw [← hprod]
  refine Finset.card_nbij' (fun J => (S ∩ J, J \ S)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_coe, mem_filter, mem_powersetCard] at hJ
    rw [Finset.mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
    obtain ⟨⟨_, hc⟩, hi⟩ := hJ
    refine ⟨⟨inter_subset_left, hi⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      rw [mem_sdiff] at hi
      rw [mem_compl]
      exact hi.2
    · have := Finset.card_sdiff_add_card_inter J S
      rw [Finset.inter_comm] at this
      change #(J \ S) = ℓ - j
      omega
  · intro p hp
    rw [Finset.mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
    obtain ⟨⟨hA, hAc⟩, hB, hBc⟩ := hp
    rw [Finset.mem_coe, mem_filter, mem_powersetCard]
    have hdisj : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (mem_compl.1 (hB hi2)) (hA hi1)
    have hinter : S ∩ (p.1 ∪ p.2) = p.1 := by
      ext i
      rw [mem_inter, mem_union]
      constructor
      · rintro ⟨hS, h | h⟩
        · exact h
        · exact absurd hS (mem_compl.1 (hB h))
      · intro h
        exact ⟨hA h, Or.inl h⟩
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hdisj]
      omega
    · rw [hinter]
      exact hAc
  · intro J _
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro p hp
    rw [Finset.mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
    obtain ⟨⟨hA, hAc⟩, hB, hBc⟩ := hp
    refine Prod.ext ?_ ?_
    · ext i
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hS, h | h⟩
        · exact h
        · exact absurd hS (mem_compl.1 (hB h))
      · intro h
        exact ⟨hA h, Or.inl h⟩
    · ext i
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hS⟩
        · exact absurd (hA h) hS
        · exact h
      · intro h
        exact ⟨Or.inr h, mem_compl.1 (hB h)⟩

/-- Consecutive hypergeometric counts: the ratio is at least `2` below half the mean. -/
theorem two_mul_choose_mul_le {m r j b : ℕ} (hpos : b < r)
    (hkey : 2 * ((j + 1) * (r - b)) ≤ (m - j) * (b + 1)) :
    2 * (m.choose j * r.choose (b + 1)) ≤ m.choose (j + 1) * r.choose b := by
  have h1 := Nat.choose_succ_right_eq m j
  have h2 := Nat.choose_succ_right_eq r b
  have hD : 0 < (j + 1) * (r - b) := Nat.mul_pos (Nat.succ_pos j) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hD
  calc 2 * (m.choose j * r.choose (b + 1)) * ((j + 1) * (r - b))
      = (m.choose j * r.choose (b + 1)) * (2 * ((j + 1) * (r - b))) := by ring
    _ ≤ (m.choose j * r.choose (b + 1)) * ((m - j) * (b + 1)) := Nat.mul_le_mul_left _ hkey
    _ = (m.choose j * (m - j)) * (r.choose (b + 1) * (b + 1)) := by ring
    _ = (m.choose (j + 1) * (j + 1)) * (r.choose b * (r - b)) := by rw [h1, h2]
    _ = m.choose (j + 1) * r.choose b * ((j + 1) * (r - b)) := by ring

/-- Below half the mean `ℓ * #S / n`, the number of `ℓ`-sets meeting `S` in exactly `j`
points at least doubles when `j` grows by one. -/
theorem two_mul_card_inter_le (S : Finset (Fin n)) {ℓ j : ℕ} (hn : 0 < n) (hℓ : ℓ ≤ n)
    (h : 2 * (j + 1) * n ≤ ℓ * #S) :
    2 * #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = j} ≤
      #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = j + 1} := by
  have hm : #S ≤ n := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  have hjℓ : 2 * (j + 1) ≤ ℓ := by
    have : 2 * (j + 1) * n ≤ ℓ * n := h.trans (Nat.mul_le_mul_left _ hm)
    exact Nat.le_of_mul_le_mul_right this hn
  have hjm : 2 * (j + 1) ≤ #S := by
    have : 2 * (j + 1) * n ≤ #S * n := by
      calc 2 * (j + 1) * n ≤ ℓ * #S := h
        _ ≤ n * #S := Nat.mul_le_mul_right _ hℓ
        _ = #S * n := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right this hn
  rw [card_inter_eq S (by omega : j ≤ ℓ), card_inter_eq S (by omega : j + 1 ≤ ℓ)]
  obtain ⟨b, hb⟩ : ∃ b, ℓ = j + b + 1 := ⟨ℓ - j - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, #S = j + a := ⟨#S - j, by omega⟩
  have e1 : ℓ - j = b + 1 := by omega
  have e2 : ℓ - (j + 1) = b := by omega
  rw [e1, e2]
  by_cases hbr : b < n - #S
  · apply two_mul_choose_mul_le hbr
    obtain ⟨c, hc⟩ : ∃ c, n = j + a + b + 1 + c := ⟨n - #S - b - 1, by omega⟩
    have e3 : n - #S - b = c + 1 := by omega
    have e4 : #S - j = a := by omega
    rw [e3, e4]
    rw [hb, ha, hc] at h
    nlinarith [Nat.zero_le (j * j), Nat.zero_le (j * a), Nat.zero_le (j * b),
      Nat.zero_le (a * b)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - #S < b + 1)]
    simp

/-- The sets meeting `S` in fewer than `s` points are at most as many as those meeting it
in exactly `s` points, when `s` is at most half the mean. -/
theorem sum_card_inter_le (S : Finset (Fin n)) {ℓ s : ℕ} (hn : 0 < n) (hℓ : ℓ ≤ n)
    (h : 2 * s * n ≤ ℓ * #S) : ∀ s' ≤ s,
      ∑ j ∈ range s', #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = j} ≤
        #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = s'} := by
  intro s'
  induction s' with
  | zero => intro _; simp
  | succ s' ih =>
    intro hs'
    have h1 := ih (by omega)
    have h2 : 2 * (s' + 1) * n ≤ ℓ * #S :=
      (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hs')).trans h
    have h3 := two_mul_card_inter_le S hn hℓ h2
    rw [Finset.sum_range_succ]
    omega

/-- **Hypergeometric lower tail.** If `s` is at most half of the mean `ℓ * #S / n`, then at
least half of the `ℓ`-subsets `J` of the variables satisfy `#(S ∩ J) ≥ s`. -/
theorem choose_le_two_mul_card_inter (S : Finset (Fin n)) {ℓ s : ℕ} (hn : 0 < n)
    (h : 2 * s * n ≤ ℓ * #S) :
    n.choose ℓ ≤ 2 * #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)} := by
  by_cases hℓ : ℓ ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  have htot : #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)} +
      #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | ¬ s ≤ #(S ∩ J)} = n.choose ℓ := by
    rw [Finset.card_filter_add_card_filter_not, card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hlt : #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | ¬ s ≤ #(S ∩ J)} =
      ∑ j ∈ range s, #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = j} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun J => #(S ∩ J)) (t := range s)
      (fun J hJ => by
        rw [Finset.mem_coe, mem_filter] at hJ
        rw [Finset.mem_coe, mem_range]
        beta_reduce
        omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    congr 1
    ext J
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hs : #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | #(S ∩ J) = s} ≤
      #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)} := by
    apply Finset.card_le_card
    intro J hJ
    rw [mem_filter] at hJ ⊢
    exact ⟨hJ.1, hJ.2.ge⟩
  have hsum := sum_card_inter_le S hn hℓ h s le_rfl
  omega

/-- **Part 2 (weight above level `t` from random restrictions).** Let `2 * s * n ≤ ℓ * (t + 1)`
and let `B` contain every restriction with `ℓ` free variables under which `f` is *not*
computed by a decision tree of depth less than `s`. Then
`#(R n ℓ) * Wgt t f ≤ 2 * 4 ^ n * #B`: the normalized weight of `f` above level `t` is at
most twice the fraction of restrictions that fail to make `f` shallow. -/
theorem card_R_mul_Wgt_le (f : BoolFn n) {ℓ s t : ℕ} (hℓ : ℓ ≤ n)
    (h : 2 * s * n ≤ ℓ * (t + 1)) (B : Finset (Restr n))
    (hB : ∀ ρ ∈ R n ℓ, ¬ Shallow ρ s f → ρ ∈ B) :
    (#(R n ℓ) : ℤ) * Wgt t f ≤ 2 * 4 ^ n * #B := by
  have hup : ∑ ρ ∈ R n ℓ, Wge s (restrict f ρ) ≤ 4 ^ n * #B := by
    calc ∑ ρ ∈ R n ℓ, Wge s (restrict f ρ)
        ≤ ∑ ρ ∈ R n ℓ, (if ρ ∈ B then (4 : ℤ) ^ n else 0) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          by_cases hρB : ρ ∈ B
          · simp only [hρB, ↓reduceIte]
            exact Wge_le _ _
          · simp only [hρB, ↓reduceIte]
            have hsh : Shallow ρ s f := by
              by_contra hsh
              exact hρB (hB ρ hρ hsh)
            rw [Wge_restrict_eq_zero hsh]
      _ = #(R n ℓ ∩ B) * 4 ^ n := by
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 ^ n * #B := by
          rw [mul_comm]
          have : (#(R n ℓ ∩ B) : ℤ) ≤ #B := by exact_mod_cast Finset.card_le_card inter_subset_right
          exact mul_le_mul_of_nonneg_left this (by positivity)
  have hlow : (n.choose ℓ : ℤ) * Wgt t f ≤ 2 * ∑ S, coef f S ^ 2 *
      #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)} := by
    unfold Wgt
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hS
    · have hn : 0 < n := by
        obtain ⟨i, _⟩ := Finset.card_pos.1 (by omega : 0 < #S)
        exact i.pos
      have h' : 2 * s * n ≤ ℓ * #S := h.trans (Nat.mul_le_mul_left _ hS)
      have hc := choose_le_two_mul_card_inter S hn h'
      have hc' : (n.choose ℓ : ℤ) ≤
          2 * (#{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)} : ℕ) := by
        exact_mod_cast hc
      nlinarith [sq_nonneg (coef f S)]
    · positivity
  have hid := sum_Wge_restrict_R f ℓ s
  have hR : (2 : ℤ) ^ ℓ * #(R n ℓ) = n.choose ℓ * 2 ^ n := by
    rw [card_R]
    push_cast
    have : (2 : ℤ) ^ n = 2 ^ ℓ * 2 ^ (n - ℓ) := by rw [← pow_add, Nat.add_sub_of_le hℓ]
    rw [this]
    ring
  have h2 : (0 : ℤ) < 2 ^ ℓ := by positivity
  have h2n : (0 : ℤ) ≤ 2 ^ n := by positivity
  apply le_of_mul_le_mul_left _ h2
  calc (2 : ℤ) ^ ℓ * (#(R n ℓ) * Wgt t f) = 2 ^ n * (n.choose ℓ * Wgt t f) := by
        rw [← mul_assoc, hR]
        ring
    _ ≤ 2 ^ n * (2 * ∑ S, coef f S ^ 2 *
          #{J ∈ powersetCard ℓ (univ : Finset (Fin n)) | s ≤ #(S ∩ J)}) :=
        mul_le_mul_of_nonneg_left hlow h2n
    _ = 2 * (2 ^ ℓ * ∑ ρ ∈ R n ℓ, Wge s (restrict f ρ)) := by
        rw [hid]
        ring
    _ ≤ 2 * (2 ^ ℓ * (4 ^ n * #B)) := by
        have := mul_le_mul_of_nonneg_left hup h2.le
        linarith
    _ = 2 ^ ℓ * (2 * 4 ^ n * #B) := by ring

open Classical in
/-- **Part 2, normalized.** If `2 * s * n ≤ ℓ * (t + 1)`, the normalized Fourier weight of
`f` above level `t` is at most twice the fraction of the restrictions with `ℓ` free
variables under which `f` is not computed by a decision tree of depth less than `s`. -/
theorem Wgt_div_le (f : BoolFn n) {ℓ s t : ℕ} (hℓ : ℓ ≤ n) (h : 2 * s * n ≤ ℓ * (t + 1)) :
    (Wgt t f : ℚ) / 4 ^ n ≤ 2 * (#{ρ ∈ R n ℓ | ¬ Shallow ρ s f} / #(R n ℓ)) := by
  have h1 := card_R_mul_Wgt_le f hℓ h {ρ ∈ R n ℓ | ¬ Shallow ρ s f}
    fun ρ hρ hns => mem_filter.2 ⟨hρ, hns⟩
  have h1' : (#(R n ℓ) : ℚ) * Wgt t f ≤ 2 * 4 ^ n * #{ρ ∈ R n ℓ | ¬ Shallow ρ s f} := by
    exact_mod_cast h1
  have hRpos : (0 : ℚ) < #(R n ℓ) := by
    have : 0 < #(R n ℓ) := by
      rw [card_R]
      exact Nat.mul_pos (Nat.choose_pos hℓ) (Nat.two_pow_pos _)
    exact_mod_cast this
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hRpos]
  linarith

/-- **Depth 2: DNFs of small width, with no condition on the number of terms.** For a DNF
`F` whose terms have at most `k` literals on distinct variables, and `2 * s * n ≤ ℓ * (t + 1)`,
the normalized weight above level `t` is at most `2 * (8 * k * ℓ / (n - ℓ)) ^ s`: Part 2
combined with one application of the switching lemma. -/
theorem Wgt_dnf_le (F : List (Term n)) (k : ℕ) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) {ℓ s t : ℕ} (hℓ : ℓ ≤ n) (h : 2 * s * n ≤ ℓ * (t + 1)) :
    Wgt t (evalDNF F) * ((n - ℓ : ℕ) : ℤ) ^ s ≤ 2 * 4 ^ n * ((8 * k * ℓ : ℕ) : ℤ) ^ s := by
  have h2 := card_R_mul_Wgt_le (evalDNF F) hℓ h {ρ ∈ R n ℓ | s ≤ depth F ρ}
    fun ρ hρ hns => by
      rw [mem_filter]
      refine ⟨hρ, ?_⟩
      by_contra hlt
      obtain ⟨tr, htr, he⟩ := exists_dtree F ρ
      exact hns ⟨tr, by omega, he⟩
  have h1 := switching_lemma F k hk hnd ℓ s
  have h1' : (#{ρ ∈ R n ℓ | s ≤ depth F ρ} : ℤ) * ((n - ℓ : ℕ) : ℤ) ^ s ≤
      #(R n ℓ) * ((8 * k * ℓ : ℕ) : ℤ) ^ s := by exact_mod_cast h1
  have hRpos : (0 : ℤ) < #(R n ℓ) := by
    have : 0 < #(R n ℓ) := by
      rw [card_R]
      exact Nat.mul_pos (Nat.choose_pos hℓ) (Nat.two_pow_pos _)
    exact_mod_cast this
  apply le_of_mul_le_mul_left _ hRpos
  calc (#(R n ℓ) : ℤ) * (Wgt t (evalDNF F) * ((n - ℓ : ℕ) : ℤ) ^ s)
      = #(R n ℓ) * Wgt t (evalDNF F) * ((n - ℓ : ℕ) : ℤ) ^ s := by ring
    _ ≤ 2 * 4 ^ n * #{ρ ∈ R n ℓ | s ≤ depth F ρ} * ((n - ℓ : ℕ) : ℤ) ^ s :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * 4 ^ n * (#{ρ ∈ R n ℓ | s ≤ depth F ρ} * ((n - ℓ : ℕ) : ℤ) ^ s) := by ring
    _ ≤ 2 * 4 ^ n * (#(R n ℓ) * ((8 * k * ℓ : ℕ) : ℤ) ^ s) :=
        mul_le_mul_of_nonneg_left h1' (by positivity)
    _ = #(R n ℓ) * (2 * 4 ^ n * ((8 * k * ℓ : ℕ) : ℤ) ^ s) := by ring

/-! ## Part 3: random restrictions make a circuit shallow -/

/-- The restrictions with `ℓ` free variables that are extended by a given restriction `ρ'`
with `ℓ' ≤ ℓ` free variables are counted by a binomial coefficient: only their set of free
variables is to be chosen. -/
theorem card_extended_by {ℓ ℓ' : ℕ} (hℓ : ℓ' ≤ ℓ) {ρ' : Restr n} (hρ' : ρ' ∈ R n ℓ') :
    #{ρ ∈ R n ℓ | Extends ρ ρ'} = (n - ℓ').choose (ℓ - ℓ') := by
  rw [mem_R] at hρ'
  have hcard : #(powersetCard (ℓ - ℓ') (stars ρ')ᶜ) = (n - ℓ').choose (ℓ - ℓ') := by
    rw [card_powersetCard, card_compl, Fintype.card_fin, hρ']
  rw [← hcard]
  refine Finset.card_nbij' (fun ρ => stars ρ \ stars ρ')
    (fun B i => if i ∈ B then none else ρ' i) ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_coe, mem_filter, mem_R] at hρ
    rw [Finset.mem_coe, mem_powersetCard]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [mem_sdiff] at hi
      rw [mem_compl]
      exact hi.2
    · rw [Finset.card_sdiff_of_subset hρ.2.stars_subset]
      omega
  · intro B hB
    rw [Finset.mem_coe, mem_powersetCard] at hB
    rw [Finset.mem_coe, mem_filter, mem_R]
    have hst : stars (fun i => if i ∈ B then none else ρ' i) = B ∪ stars ρ' := by
      ext i
      rw [mem_stars, mem_union, mem_stars]
      by_cases hi : i ∈ B <;> simp [hi]
    have hdisj : Disjoint B (stars ρ') := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (mem_compl.1 (hB.1 hi1)) hi2
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hst, card_union_of_disjoint hdisj]
      omega
    · by_cases hiB : i ∈ B
      · simp [hiB] at hi
      · simp [hiB]
  · intro ρ hρ
    rw [Finset.mem_coe, mem_filter, mem_R] at hρ
    funext i
    by_cases hi : ρ i = none
    · by_cases hi' : ρ' i = none
      · simp [mem_stars, hi, hi']
      · simp [mem_stars, hi, hi']
    · have := hρ.2 i hi
      simp [mem_stars, hi, this]
  · intro B hB
    rw [Finset.mem_coe, mem_powersetCard] at hB
    ext i
    rw [mem_sdiff, mem_stars, mem_stars]
    by_cases hiB : i ∈ B
    · have : ρ' i ≠ none := fun h => (mem_compl.1 (hB.1 hiB)) (mem_stars.2 h)
      simp [hiB, this]
    · simp [hiB]

/-- Double counting of the pairs `ρ ∈ R n ℓ`, `ρ' ∈ B` with `ρ'` extending `ρ`. -/
theorem choose_mul_card_eq_sum {ℓ ℓ' : ℕ} (hℓ : ℓ' ≤ ℓ) (B : Finset (Restr n))
    (hB : B ⊆ R n ℓ') :
    (n - ℓ').choose (ℓ - ℓ') * #B = ∑ ρ ∈ R n ℓ, #{ρ' ∈ B | Extends ρ ρ'} := by
  have h1 : ∑ ρ' ∈ B, #{ρ ∈ R n ℓ | Extends ρ ρ'} =
      ∑ ρ ∈ R n ℓ, #{ρ' ∈ B | Extends ρ ρ'} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← h1, Finset.sum_congr rfl fun ρ' hρ' => card_extended_by hℓ (hB hρ'), Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- **Composition of random restrictions.** A uniform `ρ ∈ R n ℓ` followed by a uniform
extension with `ℓ'` free variables is uniform on `R n ℓ'`: every `ρ' ∈ R n ℓ'` extends the
same number of `ρ ∈ R n ℓ`, and every `ρ ∈ R n ℓ` has the same number of extensions. -/
theorem choose_mul_card_R {ℓ ℓ' : ℕ} (hℓ : ℓ' ≤ ℓ) :
    (n - ℓ').choose (ℓ - ℓ') * #(R n ℓ') = #(R n ℓ) * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')) := by
  rw [choose_mul_card_eq_sum hℓ (R n ℓ') (Finset.Subset.refl _)]
  have h : ∀ ρ ∈ R n ℓ, #{ρ' ∈ R n ℓ' | Extends ρ ρ'} = ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') := by
    intro ρ hρ
    have := card_RExt ρ ℓ'
    rw [mem_R.1 hρ] at this
    exact this
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

/-- **One round, counting form.** Suppose that all but `c / 2 ^ s` of the restrictions with
`ℓ` free variables are good (`P`), that under a good restriction every function of the list
`fs` is a `k`-DNF or a `k`-CNF, and that `ℓ ≥ (16 k + 1) ℓ'`. Then all but
`(c + fs.length) / 2 ^ s` of the restrictions `ρ'` with `ℓ'` free variables make every
function of `fs` shallow, in the following sense: any set `B ⊆ R n ℓ'` whose members, as
soon as they extend a good restriction, fail to make some `f ∈ fs` shallow has at most
`(c + fs.length) / 2 ^ s * #(R n ℓ')` elements. -/
theorem card_bad_step {s k ℓ ℓ' c : ℕ} (hk : 1 ≤ k) (hℓ' : 1 ≤ ℓ') (hℓ : ℓ ≤ n)
    (hratio : 16 * k * ℓ' + ℓ' ≤ ℓ) (P : Restr n → Prop) (fs : List (BoolFn n))
    (hrep : ∀ ρ ∈ R n ℓ, P ρ → ∀ f ∈ fs, Rep ρ k f)
    (A : Finset (Restr n)) (hA : ∀ ρ ∈ R n ℓ, ¬ P ρ → ρ ∈ A)
    (hprev : #A * 2 ^ s ≤ c * #(R n ℓ))
    (B : Finset (Restr n)) (hB : B ⊆ R n ℓ')
    (hbad : ∀ ρ ∈ R n ℓ, P ρ → ∀ ρ' ∈ B, Extends ρ ρ' → ∃ f ∈ fs, ¬ Shallow ρ' s f) :
    #B * 2 ^ s ≤ (c + fs.length) * #(R n ℓ') := by
  have hℓℓ' : ℓ' ≤ ℓ := by omega
  have hN : 0 < (n - ℓ').choose (ℓ - ℓ') := Nat.choose_pos (by omega)
  have hE : ∀ ρ ∈ R n ℓ, #(RExt ρ ℓ') = ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') := by
    intro ρ hρ
    have := card_RExt ρ ℓ'
    rw [mem_R.1 hρ] at this
    exact this
  have hsub : ∀ ρ : Restr n, ({ρ' ∈ B | Extends ρ ρ'} : Finset (Restr n)) ⊆ RExt ρ ℓ' := by
    intro ρ ρ' hρ'
    rw [mem_filter] at hρ'
    rw [mem_RExt]
    exact ⟨mem_R.1 (hB hρ'.1), hρ'.2⟩
  have hper : ∀ ρ ∈ R n ℓ, #{ρ' ∈ B | Extends ρ ρ'} * 2 ^ s ≤
      (if ρ ∈ A then ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') * 2 ^ s else 0) +
        fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')) := by
    intro ρ hρ
    by_cases hP : P ρ
    · have h1 := card_bad_union_le ℓ' s fs (hrep ρ hρ hP) _ (hsub ρ) fun ρ' hρ' =>
        hbad ρ hρ hP ρ' (mem_filter.1 hρ').1 (mem_filter.1 hρ').2
      rw [mem_R.1 hρ, hE ρ hρ] at h1
      have hpos : 0 < (8 * k * ℓ') ^ s := Nat.pow_pos (by positivity)
      have h16 : 2 * (8 * k * ℓ') = 16 * k * ℓ' := by ring
      have hpow : (2 * (8 * k * ℓ')) ^ s ≤ (ℓ - ℓ') ^ s := Nat.pow_le_pow_left (by omega) s
      rw [Nat.mul_pow] at hpow
      have h2 : #{ρ' ∈ B | Extends ρ ρ'} * 2 ^ s * (8 * k * ℓ') ^ s ≤
          fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')) * (8 * k * ℓ') ^ s := by
        calc #{ρ' ∈ B | Extends ρ ρ'} * 2 ^ s * (8 * k * ℓ') ^ s
            = #{ρ' ∈ B | Extends ρ ρ'} * (2 ^ s * (8 * k * ℓ') ^ s) := by ring
          _ ≤ #{ρ' ∈ B | Extends ρ ρ'} * (ℓ - ℓ') ^ s := Nat.mul_le_mul_left _ hpow
          _ ≤ fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') * (8 * k * ℓ') ^ s) := h1
          _ = fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')) * (8 * k * ℓ') ^ s := by ring
      have h3 := Nat.le_of_mul_le_mul_right h2 hpos
      exact h3.trans (Nat.le_add_left _ _)
    · have hρA := hA ρ hρ hP
      simp only [hρA, ↓reduceIte]
      have h1 := Finset.card_le_card (hsub ρ)
      rw [hE ρ hρ] at h1
      exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _)
  apply Nat.le_of_mul_le_mul_left _ hN
  calc (n - ℓ').choose (ℓ - ℓ') * (#B * 2 ^ s)
      = ∑ ρ ∈ R n ℓ, #{ρ' ∈ B | Extends ρ ρ'} * 2 ^ s := by
        rw [← mul_assoc, choose_mul_card_eq_sum hℓℓ' B hB, Finset.sum_mul]
    _ ≤ ∑ ρ ∈ R n ℓ, ((if ρ ∈ A then ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') * 2 ^ s else 0) +
          fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ'))) := Finset.sum_le_sum hper
    _ = #(R n ℓ ∩ A) * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') * 2 ^ s) +
          #(R n ℓ) * (fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ'))) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    _ ≤ #A * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ') * 2 ^ s) +
          #(R n ℓ) * (fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ'))) :=
        Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Finset.card_le_card inter_subset_right)) _
    _ = #A * 2 ^ s * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')) +
          #(R n ℓ) * (fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ'))) := by ring
    _ ≤ c * #(R n ℓ) * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')) +
          #(R n ℓ) * (fs.length * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ'))) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hprev) _
    _ = (c + fs.length) * (#(R n ℓ) * (ℓ.choose ℓ' * 2 ^ (ℓ - ℓ'))) := by ring
    _ = (n - ℓ').choose (ℓ - ℓ') * ((c + fs.length) * #(R n ℓ')) := by
        rw [← choose_mul_card_R hℓℓ']
        ring

theorem length_filter_depth_succ (G : List (Ckt n)) (j : ℕ) :
    (G.filter fun g => g.depth ≤ j).length + (G.filter fun g => g.depth = j + 1).length =
      (G.filter fun g => g.depth ≤ j + 1).length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> first | (simp only [List.length_cons]; omega) | omega

/-- **Part 3, level by level.** Let `G` be a list of gates closed under inputs, `s ≥ 2`,
`m ≥ 1` and `n ≥ 17 * m * (16 * s + 1) ^ j`. Among the restrictions with `m` free
variables, those under which some gate of depth at most `j + 1` is not computed by a
decision tree of depth less than `s` are at most a `(number of gates) / 2 ^ s` fraction.
The first round keeps one variable in `17` (the bottom gates have width `1`), each later
round one in `16 * s + 1`; the failure fractions of the rounds add up, and round `j` only
pays for the gates of depth exactly `j + 1`. -/
theorem card_not_shallow_level {G : List (Ckt n)} (hG : SubClosed G) {s : ℕ} (hs : 2 ≤ s) :
    ∀ j m, 1 ≤ m → 17 * m * (16 * s + 1) ^ j ≤ n → ∀ B : Finset (Restr n), B ⊆ R n m →
      (∀ ρ ∈ B, ∃ g ∈ G, g.depth ≤ j + 1 ∧ ¬ Shallow ρ s g.eval) →
      #B * 2 ^ s ≤ (G.filter fun g => g.depth ≤ j + 1).length * #(R n m) := by
  intro j
  induction j with
  | zero =>
    intro m hm hn B hB hbad
    rw [pow_zero, mul_one] at hn
    have hrep : ∀ ρ ∈ R n n, True →
        ∀ f ∈ (G.filter fun g => g.depth ≤ 0 + 1).map Ckt.eval, Rep ρ 1 f := by
      intro ρ _ _ f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [List.mem_filter] at hg
      have hgd : g.depth ≤ 0 + 1 := of_decide_eq_true hg.2
      refine rep_of_children le_rfl g fun c hc => ?_
      have hc0 : c.depth = 0 := by
        have := depth_lt_of_mem_children hc
        omega
      obtain ⟨i, b, rfl⟩ := eq_lit_of_depth_eq_zero hc0
      exact shallow_lit ρ i b
    have h := card_bad_step (s := s) (c := 0) le_rfl hm le_rfl (by omega) (fun _ => True) _
      hrep ∅ (fun _ _ h => absurd trivial h) (by simp) B hB (fun ρ _ _ ρ' hρ' _ => by
        obtain ⟨g, hg, hgd, hns⟩ := hbad ρ' hρ'
        exact ⟨g.eval, List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, decide_eq_true hgd⟩, rfl⟩,
          hns⟩)
    rw [List.length_map, Nat.zero_add] at h
    exact h
  | succ j ih =>
    intro m hm hn B hB hbad
    classical
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = m * (16 * s + 1) := ⟨_, rfl⟩
    have hℓn : 17 * ℓ * (16 * s + 1) ^ j ≤ n := by
      calc 17 * ℓ * (16 * s + 1) ^ j = 17 * m * (16 * s + 1) ^ (j + 1) := by
            rw [hℓdef, pow_succ]
            ring
        _ ≤ n := hn
    have hℓ1 : 1 ≤ ℓ := by
      rw [hℓdef]
      exact Nat.mul_pos hm (by omega)
    have hℓle : ℓ ≤ n := by
      have h1 : 1 ≤ (16 * s + 1) ^ j := Nat.one_le_pow _ _ (by omega)
      calc ℓ = ℓ * 1 := (Nat.mul_one ℓ).symm
        _ ≤ 17 * ℓ * (16 * s + 1) ^ j := Nat.mul_le_mul (by omega) h1
        _ ≤ n := hℓn
    have hratio : 16 * (s - 1) * m + m ≤ ℓ := by
      have : 16 * (s - 1) * m ≤ 16 * s * m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      calc 16 * (s - 1) * m + m ≤ 16 * s * m + m := Nat.add_le_add_right this _
        _ = ℓ := by
          rw [hℓdef]
          ring
    have hprev : #{ρ ∈ R n ℓ | ¬ ∀ g ∈ G, g.depth ≤ j + 1 → Shallow ρ s g.eval} * 2 ^ s ≤
        (G.filter fun g => g.depth ≤ j + 1).length * #(R n ℓ) :=
      ih ℓ hℓ1 hℓn _ (Finset.filter_subset _ _) fun ρ hρ => by
        by_contra hcon
        apply (mem_filter.1 hρ).2
        intro g hg hgd
        by_contra hns
        exact hcon ⟨g, hg, hgd, hns⟩
    have hrep : ∀ ρ ∈ R n ℓ, (∀ g ∈ G, g.depth ≤ j + 1 → Shallow ρ s g.eval) →
        ∀ f ∈ (G.filter fun g => g.depth = j + 1 + 1).map Ckt.eval, Rep ρ (s - 1) f := by
      intro ρ _ hP f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rw [List.mem_filter] at hg
      have hgd : g.depth = j + 1 + 1 := of_decide_eq_true hg.2
      refine rep_of_children (by omega) g fun c hc => ?_
      have hcd := depth_lt_of_mem_children hc
      rw [show s - 1 + 1 = s by omega]
      rcases hG g hg.1 c hc with hcG | ⟨i, b, rfl⟩
      · exact hP c hcG (by omega)
      · exact (shallow_lit ρ i b).mono hs
    have h := card_bad_step (s := s) (k := s - 1) (by omega) hm hℓle hratio
      (fun ρ => ∀ g ∈ G, g.depth ≤ j + 1 → Shallow ρ s g.eval) _ hrep _
      (fun ρ hρ hP => mem_filter.2 ⟨hρ, hP⟩) hprev B hB (fun ρ _ hP ρ' hρ' hext => by
        obtain ⟨g, hg, hgd, hns⟩ := hbad ρ' hρ'
        have hgd' : g.depth = j + 1 + 1 := by
          by_contra hne
          exact hns ((hP g hg (by omega)).mono_ext hext)
        exact ⟨g.eval, List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, decide_eq_true hgd'⟩, rfl⟩,
          hns⟩)
    rw [List.length_map, length_filter_depth_succ] at h
    exact h

/-- **Part 3 (random restrictions make a circuit shallow).** Let `G` be a list of gates
closed under inputs (a circuit), `s ≥ 2`, `m ≥ 1` and `n ≥ 17 * m * (16 * s + 1) ^ (d - 1)`.
Any set `B` of restrictions with `m` free variables, each of which leaves some gate of depth
at most `d` not computed by a decision tree of depth less than `s`, has at most
`G.length / 2 ^ s * #(R n m)` elements. -/
theorem card_not_shallow_circuit {G : List (Ckt n)} (hG : SubClosed G) {d s m : ℕ}
    (hs : 2 ≤ s) (hm : 1 ≤ m) (hn : 17 * m * (16 * s + 1) ^ (d - 1) ≤ n)
    (B : Finset (Restr n)) (hB : B ⊆ R n m)
    (hbad : ∀ ρ ∈ B, ∃ g ∈ G, g.depth ≤ d ∧ ¬ Shallow ρ s g.eval) :
    #B * 2 ^ s ≤ G.length * #(R n m) := by
  have h := card_not_shallow_level hG hs (d - 1) m hm hn B hB fun ρ hρ => by
    obtain ⟨g, hg, hgd, hns⟩ := hbad ρ hρ
    exact ⟨g, hg, by omega, hns⟩
  exact h.trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

open Classical in
/-- Part 3 as a count: the number of restrictions with `m` free variables that leave some
gate of depth at most `d` without a decision tree of depth less than `s` is at most
`G.length / 2 ^ s * #(R n m)`. -/
theorem card_filter_not_shallow_le {G : List (Ckt n)} (hG : SubClosed G) {d s m : ℕ}
    (hs : 2 ≤ s) (hm : 1 ≤ m) (hn : 17 * m * (16 * s + 1) ^ (d - 1) ≤ n) :
    #{ρ ∈ R n m | ∃ g ∈ G, g.depth ≤ d ∧ ¬ Shallow ρ s g.eval} * 2 ^ s ≤
      G.length * #(R n m) :=
  card_not_shallow_circuit hG hs hm hn _ (filter_subset _ _) fun _ hρ => (mem_filter.1 hρ).2

/-! ## Part 4: the Linial–Mansour–Nisan theorem -/

/-- **LMN, parametric form.** Let `G` be a circuit (a list of gates closed under inputs),
`C ∈ G` a gate of depth at most `d`, and `s ≥ 2`, `m ≥ 1` with
`17 * m * (16 * s + 1) ^ (d - 1) ≤ n` and `2 * s * n ≤ m * (t + 1)`. Then the Fourier weight
of `C.eval` above level `t` is at most `2 * G.length / 2 ^ s` (normalized). -/
theorem lmn_param {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n} (hC : C ∈ G)
    {d s m t : ℕ} (hd : C.depth ≤ d) (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hn : 17 * m * (16 * s + 1) ^ (d - 1) ≤ n) (ht : 2 * s * n ≤ m * (t + 1)) :
    Wgt t C.eval * 2 ^ s ≤ 2 * G.length * 4 ^ n := by
  classical
  have hmn : m ≤ n := by
    have h1 : 1 ≤ (16 * s + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ 17 * m * (16 * s + 1) ^ (d - 1) := Nat.mul_le_mul (by omega) h1
      _ ≤ n := hn
  have h3 := card_not_shallow_circuit hG hs hm hn {ρ ∈ R n m | ¬ Shallow ρ s C.eval}
    (filter_subset _ _) fun ρ hρ => ⟨C, hC, hd, (mem_filter.1 hρ).2⟩
  have h2 := card_R_mul_Wgt_le C.eval hmn ht {ρ ∈ R n m | ¬ Shallow ρ s C.eval}
    fun ρ hρ hns => mem_filter.2 ⟨hρ, hns⟩
  have hRpos : 0 < #(R n m) := by
    rw [card_R]
    exact Nat.mul_pos (Nat.choose_pos hmn) (Nat.two_pow_pos _)
  have hR' : (0 : ℤ) < #(R n m) := by exact_mod_cast hRpos
  have h3' : (#{ρ ∈ R n m | ¬ Shallow ρ s C.eval} : ℤ) * 2 ^ s ≤ G.length * #(R n m) := by
    exact_mod_cast h3
  apply le_of_mul_le_mul_left _ hR'
  calc (#(R n m) : ℤ) * (Wgt t C.eval * 2 ^ s) = #(R n m) * Wgt t C.eval * 2 ^ s := by ring
    _ ≤ 2 * 4 ^ n * #{ρ ∈ R n m | ¬ Shallow ρ s C.eval} * 2 ^ s :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * 4 ^ n * (#{ρ ∈ R n m | ¬ Shallow ρ s C.eval} * 2 ^ s) := by ring
    _ ≤ 2 * 4 ^ n * (G.length * #(R n m)) := mul_le_mul_of_nonneg_left h3' (by positivity)
    _ = #(R n m) * (2 * G.length * 4 ^ n) := by ring

theorem Wgt_eq_zero_of_le {t : ℕ} (ht : n ≤ t) (f : BoolFn n) : Wgt t f = 0 := by
  unfold Wgt
  have : ({S : Finset (Fin n) | t < #S} : Finset (Finset (Fin n))) = ∅ := by
    apply Finset.filter_false_of_mem
    intro S _
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  rw [this, Finset.sum_empty]

/-- **The Linial–Mansour–Nisan theorem (circuit form).** Let `G` be a list of gates closed
under inputs (a circuit; shared gates are counted once) and let `C ∈ G` have depth at most
`d`. If `68 * s * (16 * s + 1) ^ (d - 1) ≤ t + 1`, then the Fourier weight of the function
computed by `C` on the sets of more than `t` variables is at most `2 * G.length / 2 ^ s`
of the total weight `4 ^ n`. There is no condition on the number `n` of variables. -/
theorem lmn_circuit {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n} (hC : C ∈ G) {d : ℕ}
    (hd : C.depth ≤ d) (s t : ℕ) (ht : 68 * s * (16 * s + 1) ^ (d - 1) ≤ t + 1) :
    Wgt t C.eval * 2 ^ s ≤ 2 * G.length * 4 ^ n := by
  have hM : 1 ≤ G.length := List.length_pos_of_mem hC
  by_cases hs : 2 ≤ s
  · obtain ⟨X, hX⟩ : ∃ X, X = (16 * s + 1) ^ (d - 1) := ⟨_, rfl⟩
    rw [← hX] at ht
    have hX1 : 1 ≤ X := by
      rw [hX]
      exact Nat.one_le_pow _ _ (by omega)
    by_cases hnX : n < 17 * X
    · have htn : n ≤ t := by nlinarith
      rw [Wgt_eq_zero_of_le htn, zero_mul]
      positivity
    · obtain ⟨m, hm⟩ : ∃ m, m = n / (17 * X) := ⟨_, rfl⟩
      have hm1 : 1 ≤ m := by
        rw [hm]
        exact Nat.div_pos (by omega) (by omega)
      have hlo : 17 * m * X ≤ n := by
        calc 17 * m * X = n / (17 * X) * (17 * X) := by
              rw [hm]
              ring
          _ ≤ n := Nat.div_mul_le_self _ _
      have hhi : n < 17 * X * (m + 1) := by
        rw [hm]
        exact Nat.lt_mul_div_succ n (by omega)
      rw [hX] at hlo
      apply lmn_param hG hC hd hs hm1 hlo
      calc 2 * s * n ≤ 2 * s * (17 * X * (m + 1)) := Nat.mul_le_mul_left _ hhi.le
        _ ≤ 2 * s * (17 * X * (2 * m)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = m * (68 * s * X) := by ring
        _ ≤ m * (t + 1) := Nat.mul_le_mul_left _ ht
  · have h1 : Wgt t C.eval ≤ 4 ^ n := Wgt_le _ _
    have h2 : (2 : ℤ) ^ s ≤ 2 := by
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    have h3 : (1 : ℤ) ≤ G.length := by exact_mod_cast hM
    have h4 : (0 : ℤ) < 4 ^ n := by positivity
    calc Wgt t C.eval * 2 ^ s ≤ 4 ^ n * 2 := mul_le_mul h1 h2 (by positivity) h4.le
      _ ≤ 2 * G.length * 4 ^ n := by nlinarith

/-- **LMN with an explicit exponent.** For a gate `C` of depth at most `d ≥ 1` in a circuit
with `M = G.length` gates and every `s` with `(68 * s) ^ d ≤ t`, the normalized Fourier
weight above level `t` is at most `2 * M / 2 ^ s`: with `s = ⌊t ^ (1 / d) / 68⌋` this is the
bound `2 * M * 2 ^ (- t ^ (1 / d) / 68)`. -/
theorem lmn_circuit_pow {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n} (hC : C ∈ G)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : C.depth ≤ d) {s t : ℕ} (ht : (68 * s) ^ d ≤ t) :
    Wgt t C.eval * 2 ^ s ≤ 2 * G.length * 4 ^ n := by
  apply lmn_circuit hG hC hd s t
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · calc 68 * s * (16 * s + 1) ^ (d - 1) ≤ 68 * s * (68 * s) ^ (d - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (68 * s) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd1]
      _ ≤ t + 1 := by omega

/-- The same bound for normalized weights, as an inequality between rationals. -/
theorem lmn_circuit_normalized {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : C ∈ G) {d : ℕ} (hd1 : 1 ≤ d) (hd : C.depth ≤ d) {s t : ℕ}
    (ht : (68 * s) ^ d ≤ t) : (Wgt t C.eval : ℚ) / 4 ^ n ≤ 2 * G.length / 2 ^ s := by
  have h := lmn_circuit_pow hG hC hd1 hd ht
  have h' : (Wgt t C.eval : ℚ) * 2 ^ s ≤ 2 * G.length * 4 ^ n := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact h'

/-- **LMN in the classical shape.** For a gate `C` of depth at most `d ≥ 1` in a circuit
with `M = G.length` gates and every level `t`, the normalized Fourier weight above level `t`
is at most `4 * M * 2 ^ (- t ^ (1 / d) / 68)`. -/
theorem lmn_circuit_real {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n} (hC : C ∈ G)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : C.depth ≤ d) (t : ℕ) :
    (Wgt t C.eval : ℝ) / 4 ^ n ≤
      4 * G.length * (2 : ℝ) ^ (-((t : ℝ) ^ (1 / (d : ℝ)) / 68)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (t : ℝ) ^ (1 / (d : ℝ)) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact Real.rpow_nonneg (Nat.cast_nonneg t) _
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊r / 68⌋₊ := ⟨_, rfl⟩
  have hs_le : (s : ℝ) ≤ r / 68 := by
    rw [hs]
    exact Nat.floor_le (by positivity)
  have hs_lt : r / 68 < s + 1 := by
    rw [hs]
    exact Nat.lt_floor_add_one _
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    exact this.ne'
  have hrd : r ^ d = t := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t), one_div,
      inv_mul_cancel₀ hd0, Real.rpow_one]
  have hpow : (68 * s) ^ d ≤ t := by
    have h1 : ((68 * s : ℕ) : ℝ) ^ d ≤ r ^ d := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    rw [hrd] at h1
    exact_mod_cast h1
  have h := lmn_circuit_pow hG hC hd1 hd hpow
  have h' : (Wgt t C.eval : ℝ) * 2 ^ s ≤ 2 * G.length * 4 ^ n := by exact_mod_cast h
  have h2s : (2 : ℝ) ^ (-((s : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(r / 68)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e : (2 : ℝ) ^ (-((s : ℝ) + 1)) = 1 / (2 * 2 ^ s) := by
    rw [Real.rpow_neg (by norm_num), ← Nat.cast_add_one, Real.rpow_natCast, pow_succ]
    rw [one_div, mul_comm]
  calc (Wgt t C.eval : ℝ) / 4 ^ n ≤ 2 * G.length / 2 ^ s := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact h'
    _ = 4 * G.length * (1 / (2 * 2 ^ s)) := by
        field_simp
        ring
    _ = 4 * G.length * (2 : ℝ) ^ (-((s : ℝ) + 1)) := by rw [e]
    _ ≤ 4 * G.length * (2 : ℝ) ^ (-(r / 68)) :=
        mul_le_mul_of_nonneg_left h2s (by positivity)

/-- **LMN for formulas.** A formula `C` of depth at most `d` and size `C.size` (its number
of AND/OR gates) has normalized Fourier weight at most `2 * C.size / 2 ^ s` above level `t`
whenever `s ≥ 1` and `68 * s * (16 * s + 1) ^ (d - 1) ≤ t + 1`. (A bare literal has size `0`;
this is why `s ≥ 1` is assumed.) -/
theorem lmn_formula (C : Ckt n) {d : ℕ} (hd : C.depth ≤ d) {s : ℕ} (hs : 1 ≤ s) (t : ℕ)
    (ht : 68 * s * (16 * s + 1) ^ (d - 1) ≤ t + 1) :
    Wgt t C.eval * 2 ^ s ≤ 2 * C.size * 4 ^ n := by
  rcases mem_gates_self_or_lit C with h | ⟨i, b, rfl⟩
  · exact lmn_circuit (subClosed_gates C) h hd s t ht
  · have ht1 : 1 ≤ t := by
      have h1 : 1 ≤ (16 * s + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    obtain ⟨tr, htr, he⟩ := shallow_lit (allStar n) i b
    have h0 : Wgt t (Ckt.lit i b).eval = 0 := by
      unfold Wgt
      apply Finset.sum_eq_zero
      intro S hS
      have hS' := (mem_filter.1 hS).2
      rw [coef_eq_zero_of_dtree (tr := tr) (fun x => he x (agrees_allStar x)) (by omega)]
      rfl
    rw [h0, zero_mul]
    positivity

/-! ## Parity: all the weight on the top level, and correlation bounds -/

/-- In the `±1` encoding, parity is the character of the set of all variables. -/
theorem sgn_parity (x : Fin n → Bool) : sgn (parity x) = chi univ x := by
  unfold chi parity sgn
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  by_cases h : Odd #{i | x i = true}
  · simp [h, Odd.neg_one_pow]
  · simp [h, Even.neg_one_pow (Nat.not_odd_iff_even.1 h)]

/-- Parity has a single nonzero Fourier coefficient, on the set of all variables. -/
theorem coef_parity (S : Finset (Fin n)) :
    coef parity S = if S = univ then 2 ^ n else 0 := by
  unfold coef fc
  simp only [sgn_parity, sum_chi_mul_chi, eq_comm]

theorem two_pow_sq (n : ℕ) : ((2 : ℤ) ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Parity has all of its Fourier weight above every level `t < n`. -/
theorem Wgt_parity {t : ℕ} (ht : t < n) : Wgt t (parity : BoolFn n) = 4 ^ n := by
  unfold Wgt
  rw [Finset.sum_eq_single univ]
  · rw [coef_parity]
    simp only [↓reduceIte]
    exact two_pow_sq n
  · intro S _ hS
    rw [coef_parity]
    simp [hS]
  · intro h
    exfalso
    apply h
    rw [mem_filter]
    exact ⟨mem_univ _, by rw [card_univ, Fintype.card_fin]; exact ht⟩

theorem sq_coef_le (f : BoolFn n) (S : Finset (Fin n)) : coef f S ^ 2 ≤ 4 ^ n := by
  rw [← parseval_coef f]
  exact Finset.single_le_sum (f := fun S => coef f S ^ 2) (fun S _ => sq_nonneg _) (mem_univ S)

/-- The squared top coefficient is part of the weight above every level `t < n`. -/
theorem sq_coef_univ_le_Wgt (f : BoolFn n) {t : ℕ} (ht : t < n) :
    coef f univ ^ 2 ≤ Wgt t f :=
  Finset.single_le_sum (f := fun S => coef f S ^ 2) (fun S _ => sq_nonneg _)
    (mem_filter.2 ⟨mem_univ _, by rw [card_univ, Fintype.card_fin]; exact ht⟩)

/-- The top coefficient measures the correlation with parity: it is the number of inputs
where `f` agrees with parity minus the number of inputs where it disagrees. -/
theorem coef_univ_eq (f : BoolFn n) :
    coef f univ = (#{x | f x = parity x} : ℤ) - #{x | ¬ f x = parity x} := by
  have h : ∀ x, sgn (f x) * chi univ x = if f x = parity x then 1 else -1 := by
    intro x
    rw [← sgn_parity]
    cases f x <;> cases parity x <;> rfl
  unfold coef fc
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  ring

/-- **Small constant-depth circuits do not correlate with parity (Fourier form).** For a
gate `C` of depth at most `d` in a circuit with `G.length` gates, and
`68 * s * (16 * s + 1) ^ (d - 1) ≤ n`, the squared top Fourier coefficient of `C.eval` is at
most `2 * G.length / 2 ^ s` of the total weight `4 ^ n`. -/
theorem sq_coef_univ_circuit_le {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : C ∈ G) {d : ℕ} (hd : C.depth ≤ d) (s : ℕ)
    (hn : 68 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    coef C.eval univ ^ 2 * 2 ^ s ≤ 2 * G.length * 4 ^ n := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h1 := sq_coef_le C.eval univ
    have h3 : (1 : ℤ) ≤ G.length := by exact_mod_cast List.length_pos_of_mem hC
    have h4 : (0 : ℤ) < 4 ^ n := by positivity
    rw [pow_zero, mul_one]
    nlinarith
  · have hn1 : 1 ≤ n := by
      have h1 : 1 ≤ (16 * s + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h := lmn_circuit hG hC hd s (n - 1) (by rw [Nat.sub_add_cancel hn1]; exact hn)
    have h2 := sq_coef_univ_le_Wgt C.eval (by omega : n - 1 < n)
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h

/-- **Small constant-depth circuits do not correlate with parity.** With `a` the number of
inputs on which the gate `C` agrees with parity and `b` the number on which it disagrees,
`(a - b) ^ 2 * 2 ^ s ≤ 2 * G.length * 4 ^ n`: the correlation `(a - b) / 2 ^ n` is at most
`√(2 * G.length / 2 ^ s)` in absolute value. -/
theorem correlation_parity_le {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : C ∈ G) {d : ℕ} (hd : C.depth ≤ d) (s : ℕ)
    (hn : 68 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    ((#{x | C.eval x = parity x} : ℤ) - #{x | ¬ C.eval x = parity x}) ^ 2 * 2 ^ s ≤
      2 * G.length * 4 ^ n := by
  rw [← coef_univ_eq]
  exact sq_coef_univ_circuit_le hG hC hd s hn

/-- **Parity again.** The Fourier bound re-derives that small constant-depth circuits do
not compute parity: a circuit with a gate of depth at most `d` computing parity on
`n ≥ 68 * s * (16 * s + 1) ^ (d - 1)` variables has at least `2 ^ (s - 1)` gates. (The
direct argument in `PvsNP.AC0.parity_circuit_lower_bound` gives better constants.) -/
theorem two_pow_le_of_parity {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n} (hC : C ∈ G)
    {d : ℕ} (hd : C.depth ≤ d) (s : ℕ) (hn : 68 * s * (16 * s + 1) ^ (d - 1) ≤ n)
    (hpar : ∀ x, C.eval x = parity x) : 2 ^ s ≤ 2 * G.length := by
  have h := sq_coef_univ_circuit_le hG hC hd s hn
  have e : C.eval = parity := funext hpar
  rw [e, coef_parity] at h
  simp only [↓reduceIte] at h
  rw [two_pow_sq] at h
  have h4 : (0 : ℤ) < 4 ^ n := by positivity
  have h5 : (2 : ℤ) ^ s ≤ 2 * G.length :=
    le_of_mul_le_mul_left (by linarith) h4
  exact_mod_cast h5

/-- A numeric instance of the theorem: in a depth-2 circuit, every gate has at most a
`2 * (number of gates) / 2 ^ 10` fraction of its Fourier weight above level `109479`
(`68 * 10 * 161 = 109480`). -/
example {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n} (hC : C ∈ G) (hd : C.depth ≤ 2) :
    Wgt 109479 C.eval * 2 ^ 10 ≤ 2 * G.length * 4 ^ n :=
  lmn_circuit hG hC hd 10 109479 (by norm_num)

/-- The hypotheses are satisfiable and the exponential dependence on the size is needed:
the depth-2 formula for parity from `PvsNP.AC0.exists_parity_ckt` has `2 ^ (n - 1) + 1`
gates and all of its Fourier weight on the top level. -/
example (hn : 1 ≤ n) : ∃ C : Ckt n, C.depth ≤ 2 ∧ C.size = 2 ^ (n - 1) + 1 ∧
    Wgt (n - 1) C.eval = 4 ^ n := by
  obtain ⟨C, hd, hsize, hpar⟩ := exists_parity_ckt hn
  refine ⟨C, hd, hsize, ?_⟩
  rw [funext hpar]
  exact Wgt_parity (by omega)

end PvsNP.LMN
