import Mathlib
import PvsNP.BLR

/-!
# A correlation bound for low-degree polynomials over `ZMod 2`

The generalized inner product on `m` blocks of `k` variables,
`GIP x = ∑ b, ∏ i, x (b, i)`, has exponentially small correlation with every polynomial of
degree `< k` over `ZMod 2`. Bounds of this kind go back to Babai, Nisan and Szegedy (for
multiparty protocols, which can evaluate low-degree polynomials); the proof here is the direct
one by iterated derivatives (Gowers uniformity norms), in the style of Viola and Wigderson.
Everything is stated with unnormalised integer sums, so there is no division.

## Definitions

For a finite index type `ι`, `V = ι → ZMod 2`, `N = 2 ^ |ι|` and `f : V → ZMod 2`:
* `bias f = ∑ x, (-1) ^ (f x)` (`sgn` is taken from `PvsNP.BLR`);
* `D y f x = f (x + y) + f x`, the derivative in direction `y`;
* `W k f`, the unnormalised Gowers sum: `W 0 f = bias f`, `W (k + 1) f = ∑ y, W k (D y f)`;
  `W_eq_sum` writes it as `∑ ys : Fin k → V, bias (Dn ys f)` with the closed form
  `Dn ys f x = ∑ ε, f (x + ∑ l, ε l • ys l)` of the iterated derivative;
* `DegLT k p`: every `k`-fold iterated derivative of `p` vanishes (`DegLT 0 p ↔ p = 0`,
  `DegLT (k + 1) p ↔ ∀ y, DegLT k (D y p)`). This is the semantic notion "degree `< k`".

## Results

* Part 1 (Gowers–Cauchy–Schwarz): `bias_sq : bias f ^ 2 = W 1 f`, `W_nonneg`,
  `W_sq_le : W k f ^ 2 ≤ N ^ k * W (k + 1) f`, and
  `gowers_cs' : bias f ^ 2 ^ k ≤ N ^ (2 ^ k - (k + 1)) * W k f` for `k ≥ 1`
  (`gowers_cs` is the same without subtraction in the exponent).
* Part 2 (degree): `degLT_monomial`, `degLT_polynomial` (a sum of monomials `∏ i ∈ S, x i`
  with `#S < k` satisfies `DegLT k`), `degLT_affine`, closure under sums, and
  `W_add_degLT : DegLT k p → W k (f + p) = W k f`.
* Part 3 (the hard function): `sum_prod_eq_det`, the `k`-fold derivative of `x₁ ⋯ x_k` along
  the rows of a matrix `z` is `det z`; hence `Dn_GIP`, the `k`-fold derivative of `GIP` is
  the constant `∑ b, det (blk ys b)`, and `W_GIP_explicit`:
  `W k GIP = N * (2 ^ (k * k) - 2 * glCard k) ^ m`, where
  `glCard k = ∏ i < k, (2 ^ k - 2 ^ i)` is the number of invertible `k × k` matrices over
  `ZMod 2` (`card_GL`, `card_det_ne_zero`, from Mathlib's `Matrix.card_GL_field`).
  `glCard_bounds`: for `k ≥ 1` between a quarter and a half of all matrices are invertible,
  so `0 ≤ detSum k ≤ 2 ^ (k * k) / 2` (`detSum_bounds`), where `detSum k` is the sum of
  `(-1) ^ det z` over all `k × k` matrices `z`.
* Part 4 (the theorem): `gip_correlation`. For `k ≥ 1` and every `p` with `DegLT k p`,
  `bias (GIP + p) ^ 2 ^ k * 2 ^ m ≤ (2 ^ (m * k)) ^ 2 ^ k`,
  i.e. `|bias (GIP + p)| / N ≤ 2 ^ (-m / 2 ^ k)`. `gip_agreement` is the same in terms of the
  number of inputs where `p` agrees with `GIP`; `gip_correlation_polynomial` states it for
  explicit sums of monomials; `gip_correlation_detSum` keeps the exact Gowers sum of `GIP`;
  `ip_correlation_affine` is the classical case `k = 2` (inner product against affine
  functions).
* Part 5 (tightness of the hypothesis): `degLT_GIP : DegLT (k + 1) GIP` and
  `gip_correlation_fails_for_degree_k`: for `p = GIP`, of degree `k`, the conclusion fails
  (`bias_GIP_add_GIP : bias (GIP + GIP) = N`); consequently `not_degLT_GIP`.

## Scope

This is a correlation bound against polynomials of degree `< k` over `ZMod 2` in `m * k`
variables. The bound `2 ^ (-m / 2 ^ k)` is non-trivial (bounded away from `1`) only when
`2 ^ k` is smaller than `m`, that is for `k < log₂ m`: only for degree below the logarithm of
the number of variables. Proving correlation bounds against polynomials of degree `log n` for
an explicit function is a well-known open problem, and nothing here approaches it. The bound
is also not claimed to be optimal (for `k = 2` the true maximal correlation is `2 ^ (-m)`).
The semantic notion `DegLT` is shown to contain all genuine polynomials of degree `< k`; the
converse (every function with vanishing `k`-fold derivatives is such a polynomial) is true
but not proved here, and it is not needed. No circuit or communication lower bound is derived
in this file, and it says nothing about P versus NP.
-/

namespace PvsNP.PolyCorr

open Finset PvsNP.BLR

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Part 1: bias, derivatives and the Gowers–Cauchy–Schwarz inequality -/

/-- The (unnormalised) bias `∑ x, (-1) ^ (f x)` of a Boolean function. -/
def bias (f : (ι → ZMod 2) → ZMod 2) : ℤ := ∑ x, sgn (f x)

/-- The derivative of `f` in direction `y`: `x ↦ f (x + y) + f x`. -/
def D (y : ι → ZMod 2) (f : (ι → ZMod 2) → ZMod 2) : (ι → ZMod 2) → ZMod 2 :=
  fun x => f (x + y) + f x

/-- The unnormalised `k`-th Gowers sum: the sum over all `k`-tuples of directions of the bias
of the iterated derivative. `W 0 f = bias f` and `W (k + 1) f = ∑ y, W k (D y f)`. -/
def W : ℕ → ((ι → ZMod 2) → ZMod 2) → ℤ
  | 0, f => bias f
  | k + 1, f => ∑ y, W k (D y f)

theorem W_zero (f : (ι → ZMod 2) → ZMod 2) : W 0 f = bias f := rfl

theorem W_succ (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) : W (k + 1) f = ∑ y, W k (D y f) := rfl

theorem W_one (f : (ι → ZMod 2) → ZMod 2) : W 1 f = ∑ y, bias (D y f) := rfl

/-- The number of points of `(ZMod 2)^ι`, as an integer. -/
theorem card_points : (Fintype.card (ι → ZMod 2) : ℤ) = 2 ^ Fintype.card ι := by
  simp [ZMod.card]

/-- `(bias f) ^ 2 = W 1 f`: the square of the bias is the sum of the biases of all
derivatives. -/
theorem bias_sq (f : (ι → ZMod 2) → ZMod 2) : bias f ^ 2 = W 1 f := by
  have h : ∀ x : ι → ZMod 2,
      ∑ z, sgn (f x) * sgn (f z) = ∑ y, sgn (f (x + y)) * sgn (f x) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => sgn (f x) * sgn (f z))]
    exact sum_congr rfl fun y _ => mul_comm _ _
  calc bias f ^ 2 = ∑ x, ∑ z, sgn (f x) * sgn (f z) := by rw [sq, bias, sum_mul_sum]
    _ = ∑ x, ∑ y, sgn (f (x + y)) * sgn (f x) := sum_congr rfl fun x _ => h x
    _ = ∑ y, ∑ x, sgn (f (x + y)) * sgn (f x) := sum_comm
    _ = W 1 f := by
        rw [W_one]
        simp only [bias, D, sgn_add]

/-- The Gowers sums of order at least one are nonnegative. -/
theorem W_nonneg (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) : 0 ≤ W (k + 1) f := by
  induction k generalizing f with
  | zero => rw [zero_add, ← bias_sq]; exact sq_nonneg _
  | succ k ih => rw [W_succ]; exact sum_nonneg fun y _ => ih (D y f)

/-- Cauchy–Schwarz over the outermost direction: `(W k f) ^ 2 ≤ N ^ k * W (k + 1) f` where
`N = 2 ^ |ι|` is the number of points. -/
theorem W_sq_le (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    W k f ^ 2 ≤ (2 ^ Fintype.card ι) ^ k * W (k + 1) f := by
  induction k generalizing f with
  | zero => rw [W_zero, bias_sq, pow_zero, one_mul, zero_add]
  | succ k ih =>
    have hcs : (∑ y, W k (D y f)) ^ 2
        ≤ (2 ^ Fintype.card ι : ℤ) * ∑ y, W k (D y f) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ι → ZMod 2)))
        (f := fun y => W k (D y f))
      rwa [card_univ, card_points] at h
    calc W (k + 1) f ^ 2 = (∑ y, W k (D y f)) ^ 2 := by rw [W_succ]
      _ ≤ (2 ^ Fintype.card ι : ℤ) * ∑ y, W k (D y f) ^ 2 := hcs
      _ ≤ (2 ^ Fintype.card ι : ℤ)
            * ∑ y, (2 ^ Fintype.card ι) ^ k * W (k + 1) (D y f) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ih (D y f)) (by positivity)
      _ = (2 ^ Fintype.card ι) ^ (k + 1) * W (k + 1 + 1) f := by
          rw [W_succ (k + 1), ← mul_sum, pow_succ]
          ring

/-- **Gowers–Cauchy–Schwarz**, subtraction-free form:
`N ^ (k + 2) * (bias f) ^ (2 ^ (k + 1)) ≤ N ^ (2 ^ (k + 1)) * W (k + 1) f` with `N = 2 ^ |ι|`.
In normalised form: `|bias| ≤ ‖f‖_{U^{k+1}}`. -/
theorem gowers_cs (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    (2 ^ Fintype.card ι) ^ (k + 2) * bias f ^ 2 ^ (k + 1)
      ≤ (2 ^ Fintype.card ι) ^ 2 ^ (k + 1) * W (k + 1) f := by
  obtain ⟨N, hN, hNpos⟩ : ∃ N : ℤ, N = 2 ^ Fintype.card ι ∧ 0 < N := ⟨_, rfl, by positivity⟩
  rw [← hN]
  have hW := fun j => W_sq_le j f
  simp only [← hN] at hW
  induction k with
  | zero =>
    rw [zero_add, pow_one, bias_sq]
  | succ k ih =>
    obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = bias f ^ 2 ^ (k + 1) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℤ, M = N ^ 2 ^ (k + 1) := ⟨_, rfl⟩
    have hβ2 : bias f ^ 2 ^ (k + 1 + 1) = β ^ 2 := by rw [hβ, pow_succ 2 (k + 1), pow_mul]
    have hM2 : N ^ 2 ^ (k + 1 + 1) = M ^ 2 := by rw [hM, pow_succ 2 (k + 1), pow_mul]
    have hβ0 : 0 ≤ β := by
      rw [hβ, pow_succ 2 k, pow_mul]
      exact sq_nonneg _
    rw [← hβ, ← hM] at ih
    rw [hβ2, hM2]
    have hcs := hW (k + 1)
    have hC : (0 : ℤ) < N ^ (k + 1) := by positivity
    have h1 : (N ^ (k + 2) * β) ^ 2 ≤ (M * W (k + 1) f) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    refine le_of_mul_le_mul_left ?_ hC
    calc N ^ (k + 1) * (N ^ (k + 1 + 2) * β ^ 2) = (N ^ (k + 2) * β) ^ 2 := by ring
      _ ≤ (M * W (k + 1) f) ^ 2 := h1
      _ = M ^ 2 * W (k + 1) f ^ 2 := by ring
      _ ≤ M ^ 2 * (N ^ (k + 1) * W (k + 1 + 1) f) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = N ^ (k + 1) * (M ^ 2 * W (k + 1 + 1) f) := by ring

/-- **Gowers–Cauchy–Schwarz**: `(bias f) ^ (2 ^ k) ≤ N ^ (2 ^ k - (k + 1)) * W k f` for
`k ≥ 1`, with `N = 2 ^ |ι|`. -/
theorem gowers_cs' (k : ℕ) (hk : 1 ≤ k) (f : (ι → ZMod 2) → ZMod 2) :
    bias f ^ 2 ^ k ≤ (2 ^ Fintype.card ι) ^ (2 ^ k - (k + 1)) * W k f := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := gowers_cs j f
  have hle : j + 1 + 1 ≤ 2 ^ (j + 1) := Nat.lt_two_pow_self
  have hsplit : ((2 : ℤ) ^ Fintype.card ι) ^ 2 ^ (j + 1)
      = (2 ^ Fintype.card ι) ^ (j + 2)
        * (2 ^ Fintype.card ι) ^ (2 ^ (j + 1) - (j + 1 + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-! ## Part 2: degree, defined by vanishing derivatives -/

/-- `DegLT k p`: every `k`-fold iterated derivative of `p` vanishes identically. For `k = 0`
this says `p = 0`. This is the semantic way to say "`p` is a polynomial of degree `< k`". -/
def DegLT : ℕ → ((ι → ZMod 2) → ZMod 2) → Prop
  | 0, p => p = 0
  | k + 1, p => ∀ y, DegLT k (D y p)

theorem degLT_zero_iff (p : (ι → ZMod 2) → ZMod 2) : DegLT 0 p ↔ p = 0 := Iff.rfl

theorem degLT_succ_iff (k : ℕ) (p : (ι → ZMod 2) → ZMod 2) :
    DegLT (k + 1) p ↔ ∀ y, DegLT k (D y p) := Iff.rfl

theorem D_add (y : ι → ZMod 2) (f g : (ι → ZMod 2) → ZMod 2) :
    D y (f + g) = D y f + D y g := by
  funext x
  simp only [D, Pi.add_apply]
  exact add_add_add_comm _ _ _ _

theorem D_zero (y : ι → ZMod 2) : D y (0 : (ι → ZMod 2) → ZMod 2) = 0 := by
  funext x
  simp [D]

theorem D_const (y : ι → ZMod 2) (c : ZMod 2) : D y (fun _ : ι → ZMod 2 => c) = 0 := by
  funext x
  exact CharTwo.add_self_eq_zero c

/-- The zero function has degree `< k` for every `k`. -/
theorem degLT_zero (k : ℕ) : DegLT k (0 : (ι → ZMod 2) → ZMod 2) := by
  induction k with
  | zero => rfl
  | succ k ih => intro y; rw [D_zero]; exact ih

/-- Degree bounds add. -/
theorem DegLT.add {k : ℕ} {p q : (ι → ZMod 2) → ZMod 2} (hp : DegLT k p) (hq : DegLT k q) :
    DegLT k (p + q) := by
  induction k generalizing p q with
  | zero =>
    rw [degLT_zero_iff] at hp hq ⊢
    rw [hp, hq, add_zero]
  | succ k ih =>
    intro y
    rw [D_add]
    exact ih (hp y) (hq y)

/-- A degree bound can be weakened by one. -/
theorem DegLT.succ {k : ℕ} {p : (ι → ZMod 2) → ZMod 2} (hp : DegLT k p) : DegLT (k + 1) p := by
  induction k generalizing p with
  | zero =>
    rw [degLT_zero_iff] at hp
    rw [hp]
    exact degLT_zero 1
  | succ k ih => exact fun y => ih (hp y)

/-- A degree bound can be weakened. -/
theorem DegLT.mono {j k : ℕ} (hjk : j ≤ k) {p : (ι → ZMod 2) → ZMod 2} (hp : DegLT j p) :
    DegLT k p := by
  induction k, hjk using Nat.le_induction with
  | base => exact hp
  | succ k _ ih => exact ih.succ

/-- Constants have degree `< 1`. -/
theorem degLT_const (c : ZMod 2) : DegLT 1 (fun _ : ι → ZMod 2 => c) := by
  intro y
  rw [D_const]
  rfl

/-- Multiplying by a constant keeps a degree bound. -/
theorem DegLT.const_mul {k : ℕ} {p : (ι → ZMod 2) → ZMod 2} (hp : DegLT k p) (c : ZMod 2) :
    DegLT k (fun x => c * p x) := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · have h : (fun x : ι → ZMod 2 => (0 : ZMod 2) * p x) = 0 := by
      funext x
      exact zero_mul _
    rw [h]
    exact degLT_zero k
  · have h : (fun x : ι → ZMod 2 => (1 : ZMod 2) * p x) = p := by
      funext x
      exact one_mul _
    rw [h]
    exact hp

/-- The product rule for a coordinate function times `q`. -/
theorem D_coord_mul (y : ι → ZMod 2) (i : ι) (q : (ι → ZMod 2) → ZMod 2) :
    D y (fun x => x i * q x)
      = (fun x => x i * D y q x) + (fun x => y i * (D y q x + q x)) := by
  funext x
  simp only [D, Pi.add_apply]
  linear_combination (-(y i)) * CharTwo.add_self_eq_zero (q x)

/-- Multiplying by a coordinate function raises the degree bound by at most one. -/
theorem DegLT.coord_mul {k : ℕ} {q : (ι → ZMod 2) → ZMod 2} (hq : DegLT k q) (i : ι) :
    DegLT (k + 1) (fun x => x i * q x) := by
  induction k generalizing q with
  | zero =>
    rw [degLT_zero_iff] at hq
    have h : (fun x : ι → ZMod 2 => x i * q x) = 0 := by
      funext x
      rw [hq]
      exact mul_zero _
    rw [h]
    exact degLT_zero 1
  | succ k ih =>
    intro y
    rw [D_coord_mul]
    refine DegLT.add (ih (hq y)) (DegLT.const_mul (DegLT.add (hq y).succ hq) (y i))

/-- A product of `#T` coordinate functions has degree `< #T + 1`. -/
theorem degLT_prod_coord {κ : Type*} [DecidableEq κ] (T : Finset κ) (c : κ → ι) :
    DegLT (#T + 1) (fun x : ι → ZMod 2 => ∏ a ∈ T, x (c a)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, zero_add]
    exact degLT_const 1
  | insert a T ha ih =>
    have h : (fun x : ι → ZMod 2 => ∏ b ∈ insert a T, x (c b))
        = fun x => x (c a) * ∏ b ∈ T, x (c b) := by
      funext x
      rw [prod_insert ha]
    rw [h, card_insert_of_notMem ha]
    exact ih.coord_mul (c a)

/-- A monomial `∏ i ∈ S, x i` with `#S < k` has degree `< k`. -/
theorem degLT_monomial (S : Finset ι) (k : ℕ) (hS : #S < k) :
    DegLT k (fun x : ι → ZMod 2 => ∏ i ∈ S, x i) :=
  (degLT_prod_coord S id).mono hS

/-- A finite sum of functions of degree `< k` has degree `< k`. -/
theorem degLT_sum {κ : Type*} [DecidableEq κ] (s : Finset κ) (k : ℕ)
    (g : κ → (ι → ZMod 2) → ZMod 2) (hg : ∀ a ∈ s, DegLT k (g a)) :
    DegLT k (fun x => ∑ a ∈ s, g a x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact degLT_zero k
  | insert a s ha ih =>
    have h : (fun x : ι → ZMod 2 => ∑ b ∈ insert a s, g b x)
        = g a + fun x => ∑ b ∈ s, g b x := by
      funext x
      rw [sum_insert ha]
      rfl
    rw [h]
    exact DegLT.add (hg a (mem_insert_self a s))
      (ih fun b hb => hg b (mem_insert_of_mem hb))

/-- **Genuine polynomials have the right degree**: a sum of monomials `∏ i ∈ S, x i`, each
with fewer than `k` variables, has degree `< k` in the sense of `DegLT`. -/
theorem degLT_polynomial (P : Finset (Finset ι)) (k : ℕ) (hP : ∀ S ∈ P, #S < k) :
    DegLT k (fun x : ι → ZMod 2 => ∑ S ∈ P, ∏ i ∈ S, x i) :=
  degLT_sum P k (fun S x => ∏ i ∈ S, x i) fun S hS => degLT_monomial S k (hP S hS)

/-- Adding a function of degree `< k` does not change the `k`-th Gowers sum. -/
theorem W_add_degLT (k : ℕ) (f p : (ι → ZMod 2) → ZMod 2) (hp : DegLT k p) :
    W k (f + p) = W k f := by
  induction k generalizing f p with
  | zero =>
    rw [degLT_zero_iff] at hp
    rw [hp, add_zero]
  | succ k ih =>
    rw [W_succ, W_succ]
    refine sum_congr rfl fun y _ => ?_
    rw [D_add]
    exact ih (D y f) (D y p) (hp y)

/-! ## Part 3: iterated derivatives along a tuple of directions -/

/-- A sum over `ZMod 2` has two terms. -/
theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) : ∑ c, g c = g 0 + g 1 :=
  Fin.sum_univ_two g

/-- The iterated derivative of `f` along the directions `ys 0, …, ys (j - 1)`, in closed form:
the sum of `f` over the `2 ^ j` vertices `x + ∑ l, ε l • ys l` of a parallelepiped. -/
def Dn {j : ℕ} (ys : Fin j → ι → ZMod 2) (f : (ι → ZMod 2) → ZMod 2) :
    (ι → ZMod 2) → ZMod 2 :=
  fun x => ∑ ε : Fin j → ZMod 2, f (x + ∑ l, ε l • ys l)

theorem Dn_zero (ys : Fin 0 → ι → ZMod 2) (f : (ι → ZMod 2) → ZMod 2) : Dn ys f = f := by
  funext x
  simp [Dn]

/-- `Dn` really is the iterated derivative: peeling off the first direction. -/
theorem Dn_cons {j : ℕ} (y : ι → ZMod 2) (ys : Fin j → ι → ZMod 2)
    (f : (ι → ZMod 2) → ZMod 2) :
    Dn (Fin.cons y ys : Fin (j + 1) → ι → ZMod 2) f = Dn ys (D y f) := by
  funext x
  have h1 : ∀ (c : ZMod 2) (ε : Fin j → ZMod 2),
      ∑ l, (Fin.cons c ε : Fin (j + 1) → ZMod 2) l
          • (Fin.cons y ys : Fin (j + 1) → ι → ZMod 2) l
        = c • y + ∑ l, ε l • ys l := by
    intro c ε
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  calc Dn (Fin.cons y ys : Fin (j + 1) → ι → ZMod 2) f x
      = ∑ p : ZMod 2 × (Fin j → ZMod 2),
          f (x + ∑ l, (Fin.cons p.1 p.2 : Fin (j + 1) → ZMod 2) l
            • (Fin.cons y ys : Fin (j + 1) → ι → ZMod 2) l) :=
        (Equiv.sum_comp (Fin.consEquiv fun _ => ZMod 2)
          (fun ε : Fin (j + 1) → ZMod 2 =>
            f (x + ∑ l, ε l • (Fin.cons y ys : Fin (j + 1) → ι → ZMod 2) l))).symm
    _ = ∑ c : ZMod 2, ∑ ε : Fin j → ZMod 2, f (x + (c • y + ∑ l, ε l • ys l)) := by
        rw [Fintype.sum_prod_type]
        simp only [h1]
    _ = Dn ys (D y f) x := by
        rw [sum_zmod_two]
        simp only [Dn, D, zero_smul, one_smul, zero_add, sum_add_distrib]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun ε _ => ?_
        rw [add_comm y, add_assoc]

/-- The Gowers sum as a sum over all `k`-tuples of directions. -/
theorem W_eq_sum (j : ℕ) (f : (ι → ZMod 2) → ZMod 2) :
    W j f = ∑ ys : Fin j → ι → ZMod 2, bias (Dn ys f) := by
  induction j generalizing f with
  | zero =>
    rw [W_zero, Fintype.sum_unique, Dn_zero]
  | succ j ih =>
    calc W (j + 1) f = ∑ y, ∑ ys : Fin j → ι → ZMod 2, bias (Dn ys (D y f)) := by
          rw [W_succ]
          exact sum_congr rfl fun y _ => ih (D y f)
      _ = ∑ p : (ι → ZMod 2) × (Fin j → ι → ZMod 2),
            bias (Dn (Fin.cons p.1 p.2 : Fin (j + 1) → ι → ZMod 2) f) := by
          rw [Fintype.sum_prod_type]
          simp only [Dn_cons]
      _ = ∑ ys : Fin (j + 1) → ι → ZMod 2, bias (Dn ys f) :=
          Equiv.sum_comp (Fin.consEquiv fun _ => ι → ZMod 2)
            (fun ys : Fin (j + 1) → ι → ZMod 2 => bias (Dn ys f))

/-- `j` derivatives lower a degree bound by `j`. -/
theorem DegLT.Dn {j r : ℕ} {f : (ι → ZMod 2) → ZMod 2} (hf : DegLT (j + r) f)
    (ys : Fin j → ι → ZMod 2) : DegLT r (Dn ys f) := by
  induction j generalizing f with
  | zero =>
    rw [Dn_zero]
    rwa [zero_add] at hf
  | succ j ih =>
    rw [← Fin.cons_self_tail ys, Dn_cons]
    have e : j + 1 + r = j + r + 1 := by omega
    rw [e] at hf
    exact ih (hf (ys 0)) (Fin.tail ys)

/-- A function of degree `< 1` is constant. -/
theorem DegLT.eq_const {g : (ι → ZMod 2) → ZMod 2} (hg : DegLT 1 g) (x : ι → ZMod 2) :
    g x = g 0 := by
  have h : D x g = 0 := hg x
  have h0 : g (0 + x) + g 0 = 0 := congrFun h 0
  rw [zero_add] at h0
  exact CharTwo.add_eq_zero.mp h0

/-- The bias of a constant function. -/
theorem bias_const (g : (ι → ZMod 2) → ZMod 2) (hg : ∀ x, g x = g 0) :
    bias g = 2 ^ Fintype.card ι * sgn (g 0) := by
  unfold bias
  rw [sum_congr rfl fun x _ => by rw [hg x], sum_const, card_univ, nsmul_eq_mul, card_points]

/-- For a function of degree `< k + 1` the `k`-fold derivatives are constants, so the Gowers
sum is `N` times a sum of signs over the `k`-tuples of directions. -/
theorem W_eq_of_degLT (k : ℕ) (f : (ι → ZMod 2) → ZMod 2) (hf : DegLT (k + 1) f) :
    W k f = 2 ^ Fintype.card ι * ∑ ys : Fin k → ι → ZMod 2, sgn (Dn ys f 0) := by
  rw [W_eq_sum, mul_sum]
  refine sum_congr rfl fun ys _ => ?_
  exact bias_const _ fun x => (hf.Dn ys).eq_const x

/-! ## Part 3, continued: the `k`-fold derivative of a product of `k` variables -/

/-- The parity of the number of `0/1` vectors that are `1` on the range of `g` is odd exactly
when `g` is a bijection. -/
theorem sum_prod_comp {k : ℕ} (g : Fin k → Fin k) :
    ∑ ε : Fin k → ZMod 2, ∏ i, ε (g i) = if Function.Bijective g then 1 else 0 := by
  split_ifs with hg
  · rw [sum_congr rfl fun ε _ => hg.prod_comp (fun l => ε l),
      sum_eq_single (fun _ => (1 : ZMod 2))]
    · exact prod_const_one
    · intro ε _ hε
      obtain ⟨l, hl⟩ : ∃ l, ε l ≠ 1 := by
        by_contra hc
        exact hε (funext fun l => by_contra fun h => hc ⟨l, h⟩)
      have h0 : ε l = 0 := by
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (ε l) with h | h
        · exact h
        · exact absurd h hl
      exact prod_eq_zero (mem_univ l) h0
    · intro h
      exact absurd (mem_univ _) h
  · have hsurj : ¬Function.Surjective g := fun hs =>
      hg ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, ∀ i, g i ≠ l₀ := by
      by_contra hc
      exact hsurj fun l => by_contra fun h => hc ⟨l, fun i hi => h ⟨i, hi⟩⟩
    have hδ : (Pi.single l₀ 1 : Fin k → ZMod 2) + Pi.single l₀ 1 = 0 :=
      (add_eq_zero_iff_eq _ _).mpr rfl
    refine sum_involution (fun ε _ => ε + Pi.single l₀ 1) ?_ ?_ ?_ ?_
    · intro ε _
      have h : ∏ i, (ε + Pi.single l₀ 1 : Fin k → ZMod 2) (g i) = ∏ i, ε (g i) := by
        refine prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Pi.single_eq_of_ne (hl₀ i), add_zero]
      rw [h]
      exact CharTwo.add_self_eq_zero _
    · intro ε _ _ h
      have h1 := congrFun h l₀
      rw [Pi.add_apply, Pi.single_eq_same] at h1
      exact one_ne_zero (add_left_cancel (h1.trans (add_zero _).symm))
    · intro ε _
      exact mem_univ _
    · intro ε _
      rw [add_assoc, hδ, add_zero]

/-- **The `k`-fold derivative of `x₁ ⋯ x_k` is the determinant of the directions.** Written
out: the alternating sum over the vertices of the parallelepiped spanned by the rows of `z` of
the product of the coordinates equals `det z` (over `ZMod 2`, where it is also the
permanent). -/
theorem sum_prod_eq_det {k : ℕ} (z : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∑ ε : Fin k → ZMod 2, ∏ i, ∑ l, ε l * z l i = z.det := by
  have h1 : ∀ ε : Fin k → ZMod 2, ∏ i, ∑ l, ε l * z l i
      = ∑ g : Fin k → Fin k, (∏ i, ε (g i)) * ∏ i, z (g i) i := by
    intro ε
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun g _ => prod_mul_distrib
  calc ∑ ε : Fin k → ZMod 2, ∏ i, ∑ l, ε l * z l i
      = ∑ g : Fin k → Fin k,
          (∑ ε : Fin k → ZMod 2, ∏ i, ε (g i)) * ∏ i, z (g i) i := by
        simp only [h1]
        rw [sum_comm]
        simp only [sum_mul]
    _ = ∑ g : Fin k → Fin k, if Function.Bijective g then ∏ i, z (g i) i else 0 := by
        refine sum_congr rfl fun g _ => ?_
        rw [sum_prod_comp]
        split_ifs
        · rw [one_mul]
        · rw [zero_mul]
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i, z (σ i) i := by
        rw [← sum_filter]
        symm
        refine sum_bij (fun σ _ => (σ : Fin k → Fin k)) ?_ ?_ ?_ ?_
        · intro σ _
          exact mem_filter.mpr ⟨mem_univ _, σ.bijective⟩
        · intro σ _ τ _ h
          exact DFunLike.coe_injective h
        · intro g hg
          exact ⟨Equiv.ofBijective g (mem_filter.mp hg).2, mem_univ _, rfl⟩
        · intro σ _
          rfl
    _ = z.det := by
        rw [Matrix.det_apply]
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul]
        · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]

/-! ## Part 3, continued: the generalized inner product -/

variable {m k : ℕ}

/-- The generalized inner product on `m` blocks of `k` variables:
`GIP x = ∑ b, ∏ i, x (b, i)`. -/
def GIP (x : Fin m × Fin k → ZMod 2) : ZMod 2 := ∑ b, ∏ i, x (b, i)

/-- `GIP` is a polynomial of degree at most `k`. -/
theorem degLT_GIP : DegLT (k + 1) (GIP (m := m) (k := k)) :=
  degLT_sum (univ : Finset (Fin m)) (k + 1)
    (fun b (x : Fin m × Fin k → ZMod 2) => ∏ i, x (b, i)) fun b _ => by
      have h := degLT_prod_coord (ι := Fin m × Fin k) (univ : Finset (Fin k)) (fun i => (b, i))
      rwa [card_univ, Fintype.card_fin] at h

/-- The `k × k` matrix of block `b` of a `k`-tuple of directions: row `l` is the `l`-th
direction restricted to block `b`. -/
def blk (ys : Fin k → Fin m × Fin k → ZMod 2) (b : Fin m) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun l i => ys l (b, i)

/-- The `k`-fold derivative of `GIP`, evaluated at `0`, is the sum over the blocks of the
determinants of the direction matrices. See `Dn_GIP` for an arbitrary point. -/
theorem Dn_GIP_zero (ys : Fin k → Fin m × Fin k → ZMod 2) :
    Dn ys GIP 0 = ∑ b, (blk ys b).det := by
  have h : ∀ ε : Fin k → ZMod 2,
      GIP (0 + ∑ l, ε l • ys l) = ∑ b, ∏ i, ∑ l, ε l * blk ys b l i := by
    intro ε
    simp only [GIP, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blk,
      Matrix.of_apply]
  simp only [Dn, h]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_prod_eq_det (blk ys b)

/-- The `k`-fold derivative of `GIP` is constant: at every point it is the sum over the blocks
of the determinants of the direction matrices. -/
theorem Dn_GIP (ys : Fin k → Fin m × Fin k → ZMod 2) (x : Fin m × Fin k → ZMod 2) :
    Dn ys GIP x = ∑ b, (blk ys b).det := by
  rw [← Dn_GIP_zero]
  exact (DegLT.Dn (j := k) (r := 1) degLT_GIP ys).eq_const x

/-- The sign of a sum is the product of the signs. -/
theorem sgn_sum {κ : Type*} (s : Finset κ) (c : κ → ZMod 2) :
    sgn (∑ b ∈ s, c b) = ∏ b ∈ s, sgn (c b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

/-- A `k`-tuple of directions is the same thing as one `k × k` matrix for each block. -/
def blkEquiv (m k : ℕ) :
    (Fin k → Fin m × Fin k → ZMod 2) ≃ (Fin m → Matrix (Fin k) (Fin k) (ZMod 2)) where
  toFun ys := blk ys
  invFun Z := fun l p => Z p.1 l p.2
  left_inv ys := by
    funext l p
    rfl
  right_inv Z := by
    funext b
    rfl

/-- The sum of `(-1) ^ det z` over all `k × k` matrices over `ZMod 2`. -/
def detSum (k : ℕ) : ℤ := ∑ z : Matrix (Fin k) (Fin k) (ZMod 2), sgn z.det

/-- The `k`-th Gowers sum of `GIP` factors over the blocks. -/
theorem W_GIP : W k (GIP (m := m) (k := k)) = 2 ^ (m * k) * detSum k ^ m := by
  rw [W_eq_of_degLT k GIP degLT_GIP]
  have hcard : Fintype.card (Fin m × Fin k) = m * k := by simp
  rw [hcard]
  congr 1
  calc ∑ ys : Fin k → Fin m × Fin k → ZMod 2, sgn (Dn ys GIP 0)
      = ∑ ys : Fin k → Fin m × Fin k → ZMod 2, ∏ b, sgn (blk ys b).det := by
        refine sum_congr rfl fun ys _ => ?_
        rw [Dn_GIP_zero, sgn_sum]
    _ = ∑ Z : Fin m → Matrix (Fin k) (Fin k) (ZMod 2), ∏ b, sgn (Z b).det :=
        Equiv.sum_comp (blkEquiv m k) (fun Z => ∏ b, sgn (Z b).det)
    _ = ∏ _b : Fin m, ∑ z : Matrix (Fin k) (Fin k) (ZMod 2), sgn z.det :=
        (Fintype.prod_sum
          (fun (_ : Fin m) (z : Matrix (Fin k) (Fin k) (ZMod 2)) => sgn z.det)).symm
    _ = detSum k ^ m := by
        rw [prod_const, card_univ, Fintype.card_fin]
        rfl

/-! ## Part 3, continued: counting invertible matrices over `ZMod 2` -/

/-- `glCard k = ∏ i < k, (2 ^ k - 2 ^ i)`, the number of invertible `k × k` matrices over
`ZMod 2` (see `card_det_ne_zero`). -/
def glCard (k : ℕ) : ℕ := ∏ i ∈ range k, (2 ^ k - 2 ^ i)

/-- Mathlib's formula for the order of the general linear group over a finite field, for
`ZMod 2`. -/
theorem card_GL (k : ℕ) : Nat.card (Matrix.GeneralLinearGroup (Fin k) (ZMod 2)) = glCard k := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_eq_prod_range (fun i => 2 ^ k - 2 ^ i) k]
  rfl

/-- The number of `k × k` matrices over `ZMod 2` with nonzero determinant is the order of
`GL_k(ZMod 2)`. -/
theorem card_det_ne_zero (k : ℕ) :
    #{z : Matrix (Fin k) (Fin k) (ZMod 2) | ¬z.det = 0} = glCard k := by
  rw [← card_GL, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun u : Matrix.GeneralLinearGroup (Fin k) (ZMod 2) =>
      (⟨u.val, ?_⟩ : {z : Matrix (Fin k) (Fin k) (ZMod 2) // ¬z.det = 0})) ⟨?_, ?_⟩)).symm
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).ne_zero
  · intro u v h
    exact Units.ext (congrArg Subtype.val h)
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det z).mpr (isUnit_iff_ne_zero.mpr hz)
    exact ⟨u, Subtype.ext hu⟩

theorem card_mat (k : ℕ) : Fintype.card (Matrix (Fin k) (Fin k) (ZMod 2)) = 2 ^ (k * k) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
  simp

/-- `detSum k = 2 ^ (k * k) - 2 * #GL_k(ZMod 2)`. -/
theorem detSum_eq (k : ℕ) : detSum k = 2 ^ (k * k) - 2 * (glCard k : ℤ) := by
  have h := sum_ite_one_neg_one (fun z : Matrix (Fin k) (Fin k) (ZMod 2) => z.det = 0)
  rw [card_det_ne_zero, card_mat] at h
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow]
  exact h

theorem glCard_succ (k : ℕ) : glCard (k + 1) = (2 ^ (k + 1) - 1) * (2 ^ k * glCard k) := by
  unfold glCard
  have h : ∀ i ∈ range k, 2 ^ (k + 1) - 2 ^ (i + 1) = 2 * (2 ^ k - 2 ^ i) := by
    intro i _
    rw [Nat.mul_sub, ← pow_succ', ← pow_succ']
  rw [prod_range_succ', pow_zero, mul_comm, prod_congr rfl h, prod_mul_distrib, prod_const,
    card_range]

/-- For `k = j + 1 ≥ 1`, between a quarter and a half of all `k × k` matrices over `ZMod 2`
are invertible. The first inequality is the stronger statement needed for the induction. -/
theorem glCard_bounds (j : ℕ) :
    (2 ^ j + 1) * 2 ^ ((j + 1) * (j + 1)) ≤ 2 ^ (j + 2) * glCard (j + 1) ∧
      2 * glCard (j + 1) ≤ 2 ^ ((j + 1) * (j + 1)) := by
  induction j with
  | zero => simp [glCard]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [glCard_succ (j + 1)]
    have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have e2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
    have e3 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by ring
    have e4 : 2 ^ (j + 1 + 2) = 8 * 2 ^ j := by ring
    have e5 : 2 ^ ((j + 1 + 1) * (j + 1 + 1))
        = 8 * (2 ^ j) ^ 2 * 2 ^ ((j + 1) * (j + 1)) := by ring
    rw [e2] at ih1
    rw [e1, e3, e4, e5]
    obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ j := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ ((j + 1) * (j + 1)) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = glCard (j + 1) := ⟨_, rfl⟩
    have hu1 : 1 ≤ u := hu ▸ Nat.one_le_two_pow
    rw [← hu, ← hE, ← hq] at ih1 ⊢
    rw [← hE, ← hq] at ih2
    obtain ⟨w, hw⟩ : ∃ w, w + 1 = 4 * u := ⟨4 * u - 1, by omega⟩
    have hw' : 4 * u - 1 = w := by omega
    rw [hw']
    constructor
    · have h3 : (w + 1) * (u + 1) = 4 * u * (u + 1) := by rw [hw]
      have h2 : 2 * u * (2 * u + 1) ≤ w * (u + 1) := by nlinarith
      calc (2 * u + 1) * (8 * u ^ 2 * E) = 4 * u * (2 * u * (2 * u + 1)) * E := by ring
        _ ≤ 4 * u * (w * (u + 1)) * E :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = 4 * u * w * ((u + 1) * E) := by ring
        _ ≤ 4 * u * w * (4 * u * q) := Nat.mul_le_mul_left _ ih1
        _ = 8 * u * (w * (2 * u * q)) := by ring
    · have hw4 : w ≤ 4 * u := by omega
      calc 2 * (w * (2 * u * q)) = 2 * u * w * (2 * q) := by ring
        _ ≤ 2 * u * w * E := Nat.mul_le_mul_left _ ih2
        _ ≤ 2 * u * (4 * u) * E :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw4)
        _ = 8 * u ^ 2 * E := by ring

/-- For `k = j + 1 ≥ 1` the average of `(-1) ^ det` over all matrices lies in `[0, 1/2]`. -/
theorem detSum_bounds (j : ℕ) :
    0 ≤ detSum (j + 1) ∧ 2 * detSum (j + 1) ≤ 2 ^ ((j + 1) * (j + 1)) := by
  obtain ⟨h1, h2⟩ := glCard_bounds j
  have h3 : 2 ^ ((j + 1) * (j + 1)) ≤ 4 * glCard (j + 1) := by
    have h4 : 2 ^ j * 2 ^ ((j + 1) * (j + 1)) ≤ 2 ^ j * (4 * glCard (j + 1)) := by
      calc 2 ^ j * 2 ^ ((j + 1) * (j + 1)) ≤ (2 ^ j + 1) * 2 ^ ((j + 1) * (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ 2 ^ (j + 2) * glCard (j + 1) := h1
        _ = 2 ^ j * (4 * glCard (j + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  have h2' : (2 : ℤ) * (glCard (j + 1) : ℤ) ≤ 2 ^ ((j + 1) * (j + 1)) := by exact_mod_cast h2
  have h3' : (2 : ℤ) ^ ((j + 1) * (j + 1)) ≤ 4 * (glCard (j + 1) : ℤ) := by exact_mod_cast h3
  rw [detSum_eq]
  constructor <;> linarith

/-- The `k`-th Gowers sum of `GIP` is at most `N ^ (k + 1) / 2 ^ m`, for `k ≥ 1`. -/
theorem W_GIP_le (j : ℕ) :
    W (j + 1) (GIP (m := m) (k := j + 1)) * 2 ^ m ≤ (2 ^ (m * (j + 1))) ^ (j + 1 + 1) := by
  obtain ⟨hS0, hS2⟩ := detSum_bounds j
  have hpow : (2 * detSum (j + 1)) ^ m ≤ ((2 : ℤ) ^ ((j + 1) * (j + 1))) ^ m :=
    pow_le_pow_left₀ (by linarith) hS2 m
  have hNk : ((2 : ℤ) ^ ((j + 1) * (j + 1))) ^ m = (2 ^ (m * (j + 1))) ^ (j + 1) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [W_GIP]
  calc (2 : ℤ) ^ (m * (j + 1)) * detSum (j + 1) ^ m * 2 ^ m
      = 2 ^ (m * (j + 1)) * (2 * detSum (j + 1)) ^ m := by rw [mul_pow]; ring
    _ ≤ 2 ^ (m * (j + 1)) * (2 ^ (m * (j + 1))) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (hpow.trans_eq hNk) (by positivity)
    _ = (2 ^ (m * (j + 1))) ^ (j + 1 + 1) := by ring

/-- The `k`-th Gowers sum of `GIP` in closed form:
`W k GIP = N * (2 ^ (k * k) - 2 * #GL_k(ZMod 2)) ^ m` with `N = 2 ^ (m * k)`. -/
theorem W_GIP_explicit :
    W k (GIP (m := m) (k := k)) = 2 ^ (m * k) * (2 ^ (k * k) - 2 * (glCard k : ℤ)) ^ m := by
  rw [W_GIP, detSum_eq]

/-! ## Part 4: the correlation bound -/

/-- **Correlation bound, with the exact Gowers sum of `GIP`.** For `k ≥ 1` and `p` of degree
`< k`, with `N = 2 ^ (m * k)`:
`(bias (GIP + p)) ^ (2 ^ k) * N ^ k ≤ N ^ (2 ^ k) * detSum k ^ m`. Since
`N ^ k = (2 ^ (k * k)) ^ m`, this says that the normalised correlation to the power `2 ^ k` is
at most `(detSum k / 2 ^ (k * k)) ^ m`, the `m`-th power of the average of `(-1) ^ det` over
all `k × k` matrices (which is `1/4` for `k = 2`). This is what the derivative method gives; it
is not claimed to be the true value of the maximal correlation. -/
theorem gip_correlation_detSum (hk : 1 ≤ k) (p : (Fin m × Fin k → ZMod 2) → ZMod 2)
    (hp : DegLT k p) :
    bias (GIP + p) ^ 2 ^ k * (2 ^ (m * k)) ^ k ≤ (2 ^ (m * k)) ^ 2 ^ k * detSum k ^ m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := gowers_cs j (GIP (m := m) (k := j + 1) + p)
  rw [W_add_degLT _ _ _ hp, W_GIP] at h
  have hcard : Fintype.card (Fin m × Fin (j + 1)) = m * (j + 1) := by simp
  rw [hcard] at h
  obtain ⟨N, hN, hNpos⟩ : ∃ N : ℤ, N = 2 ^ (m * (j + 1)) ∧ 0 < N := ⟨_, rfl, by positivity⟩
  rw [← hN] at h ⊢
  refine le_of_mul_le_mul_left ?_ hNpos
  calc N * (bias (GIP + p) ^ 2 ^ (j + 1) * N ^ (j + 1))
      = N ^ (j + 2) * bias (GIP + p) ^ 2 ^ (j + 1) := by ring
    _ ≤ N ^ 2 ^ (j + 1) * (N * detSum (j + 1) ^ m) := h
    _ = N * (N ^ 2 ^ (j + 1) * detSum (j + 1) ^ m) := by ring

/-- **Correlation bound for the generalized inner product.** Let `k ≥ 1` and let `p` be any
function of degree `< k` on the `m * k` variables. Then, with `N = 2 ^ (m * k)`,
`(bias (GIP + p)) ^ (2 ^ k) * 2 ^ m ≤ N ^ (2 ^ k)`. In normalised form: the correlation of
`GIP` with `p` is at most `2 ^ (-m / 2 ^ k)` in absolute value. -/
theorem gip_correlation (hk : 1 ≤ k) (p : (Fin m × Fin k → ZMod 2) → ZMod 2)
    (hp : DegLT k p) :
    bias (GIP + p) ^ 2 ^ k * 2 ^ m ≤ (2 ^ (m * k)) ^ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := gowers_cs j (GIP (m := m) (k := j + 1) + p)
  rw [W_add_degLT _ _ _ hp] at h
  have hcard : Fintype.card (Fin m × Fin (j + 1)) = m * (j + 1) := by simp
  rw [hcard] at h
  have hW := W_GIP_le (m := m) j
  obtain ⟨N, hN, hNpos⟩ : ∃ N : ℤ, N = 2 ^ (m * (j + 1)) ∧ 0 < N := ⟨_, rfl, by positivity⟩
  rw [← hN] at h hW ⊢
  refine le_of_mul_le_mul_left ?_ (pow_pos hNpos (j + 2))
  calc N ^ (j + 2) * (bias (GIP + p) ^ 2 ^ (j + 1) * 2 ^ m)
      = N ^ (j + 2) * bias (GIP + p) ^ 2 ^ (j + 1) * 2 ^ m := by ring
    _ ≤ N ^ 2 ^ (j + 1) * W (j + 1) GIP * 2 ^ m :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = N ^ 2 ^ (j + 1) * (W (j + 1) GIP * 2 ^ m) := by ring
    _ ≤ N ^ 2 ^ (j + 1) * N ^ (j + 1 + 1) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = N ^ (j + 2) * N ^ 2 ^ (j + 1) := by ring

/-- The bias of `f + p` counts agreements of `p` with `f`. -/
theorem bias_add_eq (f p : (ι → ZMod 2) → ZMod 2) :
    bias (f + p) = 2 * (#{x | p x = f x} : ℤ) - 2 ^ Fintype.card ι := by
  have h1 := sum_ite_one_neg_one (fun x : ι → ZMod 2 => p x = f x)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (ι → ZMod 2)))
    (fun x => p x = f x)
  have h2' : (#{x | p x = f x} : ℤ) + (#{x | ¬p x = f x} : ℤ) = 2 ^ Fintype.card ι := by
    rw [← card_points, ← card_univ]
    exact_mod_cast h2
  rw [card_points] at h1
  have h3 : bias (f + p) = ∑ x, (if p x = f x then (1 : ℤ) else -1) := by
    unfold bias
    refine sum_congr rfl fun x _ => ?_
    have e : f x + p x = 0 ↔ p x = f x := CharTwo.add_eq_zero.trans eq_comm
    simp only [Pi.add_apply, sgn, e]
  rw [h3, h1]
  linarith

/-- **Correlation bound, agreement form.** For `k ≥ 1` and `p` of degree `< k`, the number
`A` of inputs where `p` agrees with `GIP` satisfies `(2 * A - N) ^ (2 ^ k) * 2 ^ m ≤ N ^ (2 ^ k)`
with `N = 2 ^ (m * k)`: `A` deviates from `N / 2` by at most `(N / 2) * 2 ^ (-m / 2 ^ k)`. -/
theorem gip_agreement (hk : 1 ≤ k) (p : (Fin m × Fin k → ZMod 2) → ZMod 2) (hp : DegLT k p) :
    (2 * (#{x | p x = GIP x} : ℤ) - 2 ^ (m * k)) ^ 2 ^ k * 2 ^ m ≤ (2 ^ (m * k)) ^ 2 ^ k := by
  have h := gip_correlation hk p hp
  rw [bias_add_eq] at h
  have hcard : Fintype.card (Fin m × Fin k) = m * k := by simp
  rwa [hcard] at h

/-- The bound applies to every genuine polynomial of degree `< k`: a sum of monomials with
fewer than `k` variables each. -/
theorem gip_correlation_polynomial (hk : 1 ≤ k) (P : Finset (Finset (Fin m × Fin k)))
    (hP : ∀ S ∈ P, #S < k) :
    bias (GIP + fun x : Fin m × Fin k → ZMod 2 => ∑ S ∈ P, ∏ i ∈ S, x i) ^ 2 ^ k * 2 ^ m
      ≤ (2 ^ (m * k)) ^ 2 ^ k :=
  gip_correlation hk _ (degLT_polynomial P k hP)

/-! ## Sanity checks: the case `k = 2` (inner product against affine functions) -/

/-- A coordinate function has degree `< 2`. -/
theorem degLT_coord (i : ι) : DegLT 2 (fun x : ι → ZMod 2 => x i) := by
  have h := (degLT_const (ι := ι) 1).coord_mul i
  simpa using h

/-- Affine functions have degree `< 2`. -/
theorem degLT_affine (a : ι → ZMod 2) (c : ZMod 2) :
    DegLT 2 (fun x : ι → ZMod 2 => c + ∑ i, a i * x i) :=
  DegLT.add ((degLT_const c).mono (by norm_num))
    (degLT_sum univ 2 (fun i x => a i * x i) fun i _ => (degLT_coord i).const_mul (a i))

/-- The classical case `k = 2`: the inner product function `∑ b, x (b, 0) * x (b, 1)` on
`2 * m` variables has correlation at most `2 ^ (-m / 4)` with every affine function. -/
theorem ip_correlation_affine (a : Fin m × Fin 2 → ZMod 2) (c : ZMod 2) :
    bias (GIP (m := m) (k := 2) + fun x => c + ∑ i, a i * x i) ^ 4 * 2 ^ m
      ≤ (2 ^ (m * 2)) ^ 4 :=
  gip_correlation (k := 2) (by norm_num) _ (degLT_affine a c)

/-- There are `6` invertible `2 × 2` matrices over `ZMod 2`, and `168` invertible `3 × 3`
ones. -/
example : glCard 2 = 6 ∧ glCard 3 = 168 := by decide

/-- For `k = 2` the average of `(-1) ^ det` is `4 / 16 = 1/4`. -/
example : detSum 2 = 4 := by rw [detSum_eq]; decide

/-- Direct computation for one block of two variables: `x₀ * x₁` vanishes at three of the
four points, so its bias is `3 - 1 = 2`; the bound `gip_correlation` (with `p = 0`) says
`2 ^ 4 * 2 ≤ 4 ^ 4`, which is consistent. -/
example : bias (GIP (m := 1) (k := 2)) = 2 ∧ (2 : ℤ) ^ 2 ^ 2 * 2 ^ 1 ≤ (2 ^ (1 * 2)) ^ 2 ^ 2 := by
  decide

/-- Exhaustive check for one block of two variables: each of the `8` affine functions has
bias `± 2` against `x₀ * x₁` (normalised correlation exactly `1/2`), which is consistent with
the bound `2 ^ (-1 / 4)` of `ip_correlation_affine` for `m = 1`. -/
example : ∀ (a : Fin 1 × Fin 2 → ZMod 2) (c : ZMod 2),
    bias (GIP (m := 1) (k := 2) + fun x => c + ∑ i, a i * x i) ^ 2 = 4 := by
  decide

/-! ## Part 5: the degree hypothesis cannot be relaxed -/

/-- `GIP` has perfect correlation with itself. -/
theorem bias_GIP_add_GIP : bias (GIP (m := m) (k := k) + GIP) = 2 ^ (m * k) := by
  have h : (GIP (m := m) (k := k) + GIP) = fun _ => 0 := by
    funext x
    exact CharTwo.add_self_eq_zero _
  have hcard : Fintype.card (Fin m × Fin k) = m * k := by simp
  rw [h, bias_const _ (fun _ => rfl), hcard]
  simp [sgn]

/-- Tightness of the hypothesis: `GIP` itself has degree `< k + 1` (`degLT_GIP`), but the
conclusion of `gip_correlation` fails for `p = GIP` as soon as there is at least one block. -/
theorem gip_correlation_fails_for_degree_k (hm : 1 ≤ m) :
    ¬bias (GIP (m := m) (k := k) + GIP) ^ 2 ^ k * 2 ^ m ≤ (2 ^ (m * k)) ^ 2 ^ k := by
  rw [bias_GIP_add_GIP, not_le]
  have h1 : (0 : ℤ) < (2 ^ (m * k)) ^ 2 ^ k := by positivity
  have h2 : (2 : ℤ) ≤ 2 ^ m := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  nlinarith

/-- For `k ≥ 1` and at least one block, `GIP` does not have degree `< k`; with `degLT_GIP`,
its degree is exactly `k`. -/
theorem not_degLT_GIP (hk : 1 ≤ k) (hm : 1 ≤ m) : ¬DegLT k (GIP (m := m) (k := k)) :=
  fun h => gip_correlation_fails_for_degree_k hm (gip_correlation hk GIP h)

end PvsNP.PolyCorr
