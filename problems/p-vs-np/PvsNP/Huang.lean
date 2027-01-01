import Mathlib
import PvsNP.Sensitivity

/-!
# The sensitivity theorem: `deg f ≤ s(f)²`

This file proves that the degree of a Boolean function `f : (Fin n → Bool) → Bool` is at most
the square of its sensitivity,

  `deg_le_sMax_sq : deg f ≤ sMax f ^ 2`,

with `deg`, `s` and `sMax` as defined in `PvsNP/Sensitivity.lean`. This is a statement about
complexity measures in the decision tree (query) model. By itself it says nothing about P
versus NP.

## Contents

* **Huang's theorem** (namespace `PvsNP.Sens.Archive`): in the cube of dimension `n ≥ 1`, any
  set of more than half of the vertices contains a vertex with at least `√n` neighbours in the
  set. This part is not new work. It is adapted from Mathlib's `Archive/Sensitivity.lean`, by
  Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis and Patrick
  Massot (Apache 2.0 license), following Knuth's account of Huang's proof. The proof text is
  theirs; it is copied here because the Archive is not a build target of this project. The
  only changes are the enclosing namespace, the removal of the module-system keywords, and
  two attributes made local (`@[ext]` on `Q.ext` and the instance `Unique (Q 0)`), so that
  importing this file does not change `ext` or instance resolution for `Fin n → Bool`.
* **Part 1**, `huang_adjacent` and `huang_flip`: Huang's theorem restated for a
  `Finset (Fin n → Bool)` and natural numbers: if `2 ^ (n - 1) < #H` then some `q ∈ H` has
  `n ≤ #{p ∈ H | Adjacent q p} ^ 2`, equivalently `n ≤ #{i | flip q {i} ∈ H} ^ 2`.
* **Part 2**, `exists_le_s_sq_of_sum_sign_ne_zero` (the Gotsman–Linial reduction, full-degree
  case): if the signed sum `∑ x, sign x * (if f x then 1 else 0)` is not zero, then
  `n ≤ (s f q) ^ 2` for some input `q`. Let `twist f x = ± sign x`, with the minus sign where
  `f x` is true; up to the constant `(-1) ^ n` this is the `±1` encoding of `f xor parity`
  (`twist_eq_xor_parity`). The signed sum being nonzero says that the two level sets of
  `twist f` have different sizes, so one of them has more than half of the cube. Huang's
  theorem gives a point `q` of it with at least `√n` neighbours in it. The sign changes along
  every edge of the cube, so `f` changes along each of those edges: they are sensitive
  coordinates of `f` at `q`. For `n ≥ 1` the hypothesis is equivalent to `deg f = n`
  (`sum_sign_ne_zero_iff_deg_eq`).
* **Part 3**, `exists_deg_le_s_sq` (the general case): take a monomial `e₀` of top degree `d`
  in the multilinear representation `Q` of `f`, and restrict `f` to the subcube in which the
  variables of `e₀` are free and all others are `false` (`pad`). The signed sum of the
  restriction over the `d`-cube is the coefficient of `e₀` in `Q` (`sum_sign_pad_eq_coeff`),
  which is not zero, so Part 2 applies to the restriction; and the restriction is no more
  sensitive than `f` (`s_comp_pad_le`).
* **Part 4**, `deg_le_sMax_sq`, and with `sMax ≤ bsMax ≤ CMax` from `Sensitivity.lean` also
  `deg_le_bsMax_sq` and `deg_le_CMax_sq`; summary in `deg_s_bs_C_D_chain`.

## What is not proved

* No bound of block sensitivity (or of `C`, `D`) by a polynomial in sensitivity. Deriving
  `bs ≤ poly(s)` from `deg ≤ s²` also needs the Nisan–Szegedy bound `bs ≤ 2 · deg²`, which is
  not proved in this project. So the "sensitivity conjecture" in its usual form (`bs(f)` is
  at most a polynomial in `s(f)`) is NOT established here; only `deg(f) ≤ s(f)²` is.
* Nothing here concerns Turing machines or circuits.
-/

/-
The namespace `PvsNP.Sens.Archive` below is adapted from Mathlib's `Archive/Sensitivity.lean`,
whose header reads:

Copyright (c) 2019 Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis,
Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis,
  Patrick Massot
-/

namespace PvsNP.Sens

namespace Archive

/-! The next two lines assert we do not want to give a constructive proof,
but rather use classical logic. -/
noncomputable section

local notation "√" => Real.sqrt

open Bool Finset Fintype Function LinearMap Module Module.DualBases

/-!
## The hypercube

Notations:

- `ℕ` denotes natural numbers (including zero).
- `Fin n` = {0, ⋯ , n - 1}.
- `Bool` = {`true`, `false`}.
-/

/-- The hypercube in dimension `n`. -/
abbrev Q (n : ℕ) :=
  Fin n → Bool

/-- The projection from `Q n.succ` to `Q n` forgetting the first value
(i.e. the image of zero). -/
def π {n : ℕ} : Q n.succ → Q n := fun p => p ∘ Fin.succ

namespace Q

@[local ext]
theorem ext {n} {f g : Q n} (h : ∀ x, f x = g x) : f = g := funext h

/-! `n` will always denote a natural number. -/

variable (n : ℕ)

/-- `Q 0` has a unique element. -/
local instance : Unique (Q 0) :=
  ⟨⟨fun _ => true⟩, by intro; ext x; fin_cases x⟩

/-- `Q n` has 2^n elements. -/
theorem card : card (Q n) = 2 ^ n := by simp

/-! Until the end of this namespace, `n` will be an implicit argument (still
a natural number). -/

variable {n}

theorem succ_n_eq (p q : Q n.succ) : p = q ↔ p 0 = q 0 ∧ π p = π q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h⟩
    ext x
    by_cases hx : x = 0
    · rwa [hx]
    · rw [← Fin.succ_pred x hx]
      convert! congr($h (Fin.pred x hx))

/-- The adjacency relation defining the graph structure on `Q n`:
`p.adjacent q` if there is an edge from `p` to `q` in `Q n`. -/
def adjacent {n : ℕ} (p : Q n) : Set (Q n) := { q | ∃! i, p i ≠ q i }

/-- In `Q 0`, no two vertices are adjacent. -/
theorem not_adjacent_zero (p q : Q 0) : q ∉ p.adjacent := by rintro ⟨v, _⟩; apply finZeroElim v

/-- If `p` and `q` in `Q n.succ` have different values at zero then they are adjacent
iff their projections to `Q n` are equal. -/
theorem adj_iff_proj_eq {p q : Q n.succ} (h₀ : p 0 ≠ q 0) : q ∈ p.adjacent ↔ π p = π q := by
  constructor
  · rintro ⟨i, _, h_uni⟩
    ext x; by_contra hx
    apply Fin.succ_ne_zero x
    rw [h_uni _ hx, h_uni _ h₀]
  · intro heq
    use 0, h₀
    intro y hy
    contrapose! hy
    rw [← Fin.succ_pred _ hy]
    apply congr_fun heq

/-- If `p` and `q` in `Q n.succ` have the same value at zero then they are adjacent
iff their projections to `Q n` are adjacent. -/
theorem adj_iff_proj_adj {p q : Q n.succ} (h₀ : p 0 = q 0) :
    q ∈ p.adjacent ↔ π q ∈ (π p).adjacent := by
  constructor
  · rintro ⟨i, h_eq, h_uni⟩
    have h_i : i ≠ 0 := fun h_i => absurd h₀ (by rwa [h_i] at h_eq)
    use i.pred h_i,
      show p (Fin.succ (Fin.pred i _)) ≠ q (Fin.succ (Fin.pred i _)) by rwa [Fin.succ_pred]
    intro y hy
    simp [Eq.symm (h_uni _ hy)]
  · rintro ⟨i, h_eq, h_uni⟩
    use i.succ, h_eq
    intro y hy
    rw [← Fin.pred_inj (ha := (?ha : y ≠ 0)) (hb := (?hb : i.succ ≠ 0)),
      Fin.pred_succ]
    case ha =>
      contrapose hy
      rw [hy, h₀]
    case hb =>
      apply Fin.succ_ne_zero
    apply h_uni
    simp [π, hy]

@[symm]
theorem adjacent.symm {p q : Q n} : q ∈ p.adjacent ↔ p ∈ q.adjacent := by
  simp only [adjacent, ne_comm, Set.mem_ofPred_eq]

end Q

/-! ## The vector space -/

/-- The free vector space on vertices of a hypercube, defined inductively. -/
def V : ℕ → Type
  | 0 => ℝ
  | n + 1 => V n × V n

@[simp]
theorem V_zero : V 0 = ℝ := rfl

@[simp]
theorem V_succ {n : ℕ} : V (n + 1) = (V n × V n) := rfl

namespace V

@[ext]
theorem ext {n : ℕ} {p q : V n.succ} (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := Prod.ext h₁ h₂

variable (n : ℕ)

/-! `V n` is a real vector space whose equality relation is computable. -/

instance : DecidableEq (V n) := by
  induction n
  all_goals dsimp only [V]; infer_instance

instance : AddCommGroup (V n) := by
  induction n
  all_goals dsimp only [V]; infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : Module ℝ (V n) := by
  induction n
  all_goals dsimp only [V]; infer_instance

end V

/-- The basis of `V` indexed by the hypercube, defined inductively. -/
noncomputable def e : ∀ {n}, Q n → V n
  | 0 => fun _ => (1 : ℝ)
  | Nat.succ _ => fun x => cond (x 0) (e (π x), 0) (0, e (π x))

@[simp]
theorem e_zero_apply (x : Q 0) : e x = (1 : ℝ) :=
  rfl

/-- The dual basis to `e`, defined inductively. -/
noncomputable def ε : ∀ {n : ℕ}, Q n → V n →ₗ[ℝ] ℝ
  | 0, _ => LinearMap.id
  | Nat.succ _, p =>
    cond (p 0) ((ε <| π p).comp <| LinearMap.fst _ _ _) ((ε <| π p).comp <| LinearMap.snd _ _ _)

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem duality (p q : Q n) : ε p (e q) = if p = q then 1 else 0 := by
  induction n with
  | zero => simp [Subsingleton.elim (α := Q 0) p q, ε, e]
  | succ n IH =>
    dsimp [ε, e]
    cases hp : p 0 <;> cases hq : q 0
    all_goals
      simp only [Bool.cond_true, Bool.cond_false, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.comp_apply, IH]
      congr 1; simp [Q.succ_n_eq, hp, hq]

/-- Any vector in `V n` annihilated by all `ε p`'s is zero. -/
theorem epsilon_total {v : V n} (h : ∀ p : Q n, (ε p) v = 0) : v = 0 := by
  induction n with
  | zero => dsimp [ε] at h; exact h fun _ => true
  | succ n ih =>
    obtain ⟨v₁, v₂⟩ := v
    ext <;> change _ = (0 : V n) <;> simp only <;> apply ih <;> intro p <;>
      [let q : Q n.succ := fun i => if h : i = 0 then true else p (i.pred h);
      let q : Q n.succ := fun i => if h : i = 0 then false else p (i.pred h)]
    all_goals
      specialize h q
      first
      | rw [ε, show q 0 = true from rfl, Bool.cond_true] at h
      | rw [ε, show q 0 = false from rfl, Bool.cond_false] at h
      rwa [show p = π q by ext; simp [q, Fin.succ_ne_zero, π]]

open Module

/-- `e` and `ε` are dual families of vectors. It implies that `e` is indeed a basis
and `ε` computes coefficients of decompositions of vectors on that basis. -/
theorem dualBases_e_ε (n : ℕ) : DualBases (@e n) (@ε n) where
  eval_same := by simp [duality]
  eval_of_ne _ _ h := by simp [duality, h]
  total h := sub_eq_zero.mp <| epsilon_total fun i ↦ by
    simpa only [map_sub, sub_eq_zero] using h i

/-! We will now derive the dimension of `V`, first as a cardinal in `dim_V` and,
since this cardinal is finite, as a natural number in `finrank_V` -/

theorem dim_V : Module.rank ℝ (V n) = 2 ^ n := by
  have : Module.rank ℝ (V n) = (2 ^ n : ℕ) := by
    rw [rank_eq_card_basis (dualBases_e_ε _).basis, Q.card]
  assumption_mod_cast

instance : FiniteDimensional ℝ (V n) :=
  (dualBases_e_ε _).basis.finiteDimensional_of_finite

theorem finrank_V : finrank ℝ (V n) = 2 ^ n := by
  have := @dim_V n
  rw [← finrank_eq_rank] at this; assumption_mod_cast

/-! ## The linear map -/

/-- The linear operator $f_n$ corresponding to Huang's matrix $A_n$,
defined inductively as a ℝ-linear map from `V n` to `V n`. -/
noncomputable def f : ∀ n, V n →ₗ[ℝ] V n
  | 0 => 0
  | n + 1 =>
    LinearMap.prod (LinearMap.coprod (f n) LinearMap.id) (LinearMap.coprod LinearMap.id (-f n))

/-! The preceding definition uses linear map constructions to automatically
get that `f` is linear, but its values are somewhat buried as a side-effect.
The next two lemmas unbury them. -/

@[simp]
theorem f_zero : f 0 = 0 :=
  rfl

theorem f_succ_apply (v : V n.succ) : f n.succ v = (f n v.1 + v.2, v.1 - f n v.2) := by
  cases v
  rw [f]
  simp only [sub_eq_add_neg]
  exact rfl

/-! In the next statement, the explicit conversion `(n : ℝ)` of `n` to a real number
is necessary since otherwise `n • v` refers to the multiplication defined
using only the addition of `V`. -/

set_option backward.isDefEq.respectTransparency false in
theorem f_squared (v : V n) : (f n) (f n v) = (n : ℝ) • v := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_smul, f_zero, LinearMap.zero_apply]
  | succ n IH =>
    cases v; rw [f_succ_apply, f_succ_apply]; simp [IH, add_smul (n : ℝ) 1, add_assoc]; abel

/-! We now compute the matrix of `f` in the `e` basis (`p` is the line index,
`q` the column index). -/

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem f_matrix (p q : Q n) : |ε q (f n (e p))| = if p ∈ q.adjacent then 1 else 0 := by
  induction n with
  | zero =>
    dsimp [f]
    simp [Q.not_adjacent_zero]
    rfl
  | succ n IH =>
    have ite_nonneg : ite (π q = π p) (1 : ℝ) 0 ≥ 0 := by split_ifs <;> norm_num
    dsimp only [e, ε, f, V]; rw [LinearMap.prod_apply]; dsimp; cases hp : p 0 <;> cases hq : q 0
    all_goals
      repeat rw [Bool.cond_true]
      repeat rw [Bool.cond_false]
      simp [hp, hq, IH, duality, abs_of_nonneg ite_nonneg, Q.adj_iff_proj_eq,
        Q.adj_iff_proj_adj]

/-- The linear operator $g_m$ corresponding to Knuth's matrix $B_m$. -/
noncomputable def g (m : ℕ) : V m →ₗ[ℝ] V m.succ :=
  LinearMap.prod (f m + √(m + 1) • LinearMap.id) LinearMap.id

/-! In the following lemmas, `m` will denote a natural number. -/

variable {m : ℕ}

/-! Again we unpack what are the values of `g`. -/

set_option backward.isDefEq.respectTransparency false in
theorem g_apply : ∀ v, g m v = (f m v + √(m + 1) • v, v) := by
  delta g; intro v; simp

set_option backward.isDefEq.respectTransparency false in
theorem g_injective : Injective (g m) := by
  rw [g]
  intro x₁ x₂ h
  simp only [V, LinearMap.prod_apply, LinearMap.id_apply, Prod.mk_inj, Function.prod_apply] at h
  exact h.right

set_option backward.isDefEq.respectTransparency false in
theorem f_image_g (w : V m.succ) (hv : ∃ v, g m v = w) : f m.succ w = √(m + 1) • w := by
  rcases hv with ⟨v, rfl⟩
  have : √(m + 1) * √(m + 1) = m + 1 := Real.mul_self_sqrt (mod_cast zero_le)
  rw [f_succ_apply, g_apply]
  simp [this, f_squared, smul_add, add_smul, smul_smul]
  abel

/-!
## The main proof

In this section, in order to enforce that `n` is positive, we write it as
`m + 1` for some natural number `m`. -/

/-! `dim X` will denote the dimension of a subspace `X` as a cardinal. -/

local notation "dim " X:70 => Module.rank ℝ { x // x ∈ X }

/-! `fdim X` will denote the (finite) dimension of a subspace `X` as a natural number. -/

local notation "fdim" => finrank ℝ

/-! `Span S` will denote the ℝ-subspace spanned by `S`. -/

local notation "Span" => Submodule.span ℝ

/-! `Card X` will denote the cardinal of a subset of a finite type, as a
natural number. -/

local notation "Card " X:70 => #(Set.toFinset X)

/-! In the following, `⊓` and `⊔` will denote intersection and sums of ℝ-subspaces,
equipped with their subspace structures. The notations come from the general
theory of lattices, with inf and sup (also known as meet and join). -/

open scoped Classical in
/-- If a subset `H` of `Q (m+1)` has cardinal at least `2^m + 1` then the
subspace of `V (m+1)` spanned by the corresponding basis vectors non-trivially
intersects the range of `g m`. -/
theorem exists_eigenvalue (H : Set (Q m.succ)) (hH : Card H ≥ 2 ^ m + 1) :
    ∃ y ∈ Span (e '' H) ⊓ range (g m), y ≠ 0 := by
  let W := Span (e '' H)
  let img := range (g m)
  suffices 0 < dim (W ⊓ img) by
    exact mod_cast exists_mem_ne_zero_of_rank_pos this
  have dim_le : dim (W ⊔ img) ≤ 2 ^ (m + 1 : Cardinal) := by
    convert! ← Submodule.rank_le (W ⊔ img)
    rw [← Nat.cast_succ]
    apply dim_V
  have dim_add : dim (W ⊔ img) + dim (W ⊓ img) = dim W + 2 ^ m := by
    convert! ← Submodule.rank_sup_add_rank_inf_eq W img
    rw [rank_range_of_injective (g m) g_injective]
    apply dim_V
  have dimW : dim W = card H := by
    have li : LinearIndependent ℝ (H.domRestrict e) := by
      convert! (dualBases_e_ε m.succ).basis.linearIndependent.comp _ Subtype.val_injective
      rw [(dualBases_e_ε _).coe_basis]
      rfl
    have hdW := rank_span li
    rw [Set.range_domRestrict] at hdW
    convert! hdW
    rw [← (dualBases_e_ε _).coe_basis, Cardinal.mk_image_eq (dualBases_e_ε _).basis.injective,
      Cardinal.mk_fintype]
  rw [← finrank_eq_rank ℝ] at dim_le dim_add dimW ⊢
  rw [← finrank_eq_rank ℝ, ← finrank_eq_rank ℝ] at dim_add
  norm_cast at dim_le dim_add dimW ⊢
  rw [pow_succ'] at dim_le
  rw [Set.toFinset_card] at hH
  linarith

open scoped Classical in
/-- **Huang sensitivity theorem** also known as the **Huang degree theorem** -/
theorem huang_degree_theorem (H : Set (Q m.succ)) (hH : Card H ≥ 2 ^ m + 1) :
    ∃ q, q ∈ H ∧ √(m + 1) ≤ Card H ∩ q.adjacent := by
  rcases exists_eigenvalue H hH with ⟨y, ⟨⟨y_mem_H, y_mem_g⟩, y_ne⟩⟩
  have coeffs_support : ((dualBases_e_ε m.succ).coeffs y).support ⊆ H.toFinset := by
    intro p p_in
    rw [Finsupp.mem_support_iff] at p_in
    rw [Set.mem_toFinset]
    exact (dualBases_e_ε _).mem_of_mem_span y_mem_H p p_in
  obtain ⟨q, H_max⟩ : ∃ q : Q m.succ, ∀ q' : Q m.succ, |(ε q' :) y| ≤ |ε q y| :=
    Finite.exists_max _
  have H_q_pos : 0 < |ε q y| := by
    contrapose! y_ne
    exact epsilon_total fun p => abs_nonpos_iff.mp (le_trans (H_max p) y_ne)
  refine ⟨q, (dualBases_e_ε _).mem_of_mem_span y_mem_H q (abs_pos.mp H_q_pos), ?_⟩
  let s := √(m + 1)
  suffices s * |ε q y| ≤ _ * |ε q y| from (mul_le_mul_iff_left₀ H_q_pos).mp ‹_›
  let coeffs := (dualBases_e_ε m.succ).coeffs
  calc
    s * |ε q y| = |ε q (s • y)| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = |ε q (f m.succ y)| := by rw [← f_image_g y (by simpa using! y_mem_g)]
    _ = |ε q (f m.succ (lc _ (coeffs y)))| := by rw [(dualBases_e_ε _).lc_coeffs y]
    _ =
        |(coeffs y).sum fun (i : Q m.succ) (a : ℝ) =>
            a • (ε q ∘ f m.succ ∘ fun i : Q m.succ => e i) i| := by
      rw [lc_def, (f m.succ).map_finsupp_linearCombination, (ε q).map_finsupp_linearCombination,
           Finsupp.linearCombination_apply]
    _ ≤ ∑ p ∈ (coeffs y).support, |coeffs y p * (ε q <| f m.succ <| e p)| :=
      (norm_sum_le _ fun p => coeffs y p * _)
    _ = ∑ p ∈ (coeffs y).support, |coeffs y p| * ite (p ∈ q.adjacent) 1 0 := by
      simp only [abs_mul, f_matrix]
    _ = ∑ p ∈ (coeffs y).support with p ∈ q.adjacent, |coeffs y p| := by
      simp [sum_filter]
    _ ≤ ∑ p ∈ (coeffs y).support with p ∈ q.adjacent, |coeffs y q| := sum_le_sum fun p _ ↦ H_max p
    _ = #{p ∈ (coeffs y).support | p ∈ q.adjacent} * |coeffs y q| := by
      rw [sum_const, nsmul_eq_mul]
    _ = #((coeffs y).support ∩ q.adjacent.toFinset) * |coeffs y q| := by
      congr with x; simp
    _ ≤ #(H ∩ q.adjacent).toFinset * |ε q y| := by
      refine (mul_le_mul_iff_left₀ H_q_pos).2 ?_
      norm_cast
      apply card_le_card
      rw [Set.toFinset_inter]
      convert! inter_subset_inter_right coeffs_support

end

end Archive

open Finset

variable {n : ℕ}

/-! ## Part 1: Huang's theorem for finite sets of the cube -/

/-- `p` and `q` are neighbours in the cube: they differ in exactly one coordinate. -/
def Adjacent (p q : Fin n → Bool) : Prop := #{i | p i ≠ q i} = 1

instance (p q : Fin n → Bool) : Decidable (Adjacent p q) :=
  inferInstanceAs (Decidable (#{i | p i ≠ q i} = 1))

/-- `Adjacent` is the adjacency relation of the ported proof (`Archive.Q.adjacent`). -/
theorem adjacent_iff_existsUnique (p q : Fin n → Bool) : Adjacent p q ↔ ∃! i, p i ≠ q i := by
  unfold Adjacent
  rw [card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : ∀ j, p j ≠ q j ↔ j = i := fun j => by
      have h := Finset.ext_iff.mp hi j
      simpa using h
    exact ⟨i, (hmem i).mpr rfl, fun j hj => (hmem j).mp hj⟩
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj => huniq j hj, fun hj => hj ▸ hi⟩

/-- The neighbours of `q` are the points `flip q {i}`. -/
theorem adjacent_iff_eq_flip (q p : Fin n → Bool) : Adjacent q p ↔ ∃ i, p = flip q {i} := by
  rw [adjacent_iff_existsUnique]
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [flip_of_mem (mem_singleton_self j)]
      cases hq : q j <;> cases hp : p j <;> simp_all
    · rw [flip_of_notMem (by simpa using hj)]
      by_contra hne
      exact hj (huniq j fun h => hne h.symm)
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · show q i ≠ flip q {i} i
      rw [flip_of_mem (mem_singleton_self i)]
      cases q i <;> simp
    · by_contra hji
      exact hj (flip_of_notMem (by simpa using hji)).symm

/-- Membership in `Set.toFinset`, whatever `Fintype` instance was used to build it. -/
theorem mem_of_mem_toFinset {α : Type*} {S : Set α} {inst : Fintype S} {p : α}
    (hp : p ∈ @Set.toFinset α S inst) : p ∈ S :=
  (@Set.mem_toFinset α S inst p).mp hp

/-- The cardinality of `Set.toFinset` of a coerced finite set, whatever `Fintype` instance was
used to build it. -/
theorem card_toFinset_coe {α : Type*} (H : Finset α) {inst : Fintype (H : Set α)} :
    #(@Set.toFinset α (H : Set α) inst) = #H := by
  rw [@Finset.toFinset_coe α H inst]

/-- **Huang's theorem**, for finite sets and natural numbers. In the cube of dimension
`n ≥ 1`, a set `H` of more than half of the vertices contains a vertex `q` with at least `√n`
neighbours in `H`: `n ≤ (number of neighbours of q in H) ^ 2`. -/
theorem huang_adjacent (hn : 1 ≤ n) (H : Finset (Fin n → Bool)) (hH : 2 ^ (n - 1) < #H) :
    ∃ q ∈ H, n ≤ #{p ∈ H | Adjacent q p} ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hH' : 2 ^ m < #H := by simpa using hH
  obtain ⟨q, hqH, hle⟩ := Archive.huang_degree_theorem (H : Set (Archive.Q m.succ))
    (by rw [card_toFinset_coe]; exact Nat.succ_le_of_lt hH')
  refine ⟨q, Finset.mem_coe.mp hqH, ?_⟩
  have h1 : Real.sqrt ((m : ℝ) + 1) ≤ (#{p ∈ H | Adjacent q p} : ℝ) := by
    refine hle.trans (Nat.cast_le.mpr (card_le_card fun p hp => ?_))
    have hp' := mem_of_mem_toFinset hp
    exact mem_filter.mpr ⟨Finset.mem_coe.mp hp'.1, (adjacent_iff_existsUnique q p).mpr hp'.2⟩
  have h2 : (m : ℝ) + 1 ≤ (#{p ∈ H | Adjacent q p} : ℝ) ^ 2 :=
    (Real.sqrt_le_left (Nat.cast_nonneg _)).mp h1
  exact_mod_cast h2

/-- **Huang's theorem**, in terms of flips: a set `H` of more than half of the vertices of the
`n`-cube contains a vertex `q` such that `flip q {i} ∈ H` for at least `√n` coordinates `i`. -/
theorem huang_flip (hn : 1 ≤ n) (H : Finset (Fin n → Bool)) (hH : 2 ^ (n - 1) < #H) :
    ∃ q ∈ H, n ≤ #{i | flip q {i} ∈ H} ^ 2 := by
  obtain ⟨q, hq, hle⟩ := huang_adjacent hn H hH
  refine ⟨q, hq, hle.trans (Nat.pow_le_pow_left ?_ 2)⟩
  refine (card_le_card (t := ({i | flip q {i} ∈ H} : Finset (Fin n)).image fun i => flip q {i})
    fun p hp => ?_).trans card_image_le
  obtain ⟨hpH, hadj⟩ := mem_filter.mp hp
  obtain ⟨i, rfl⟩ := (adjacent_iff_eq_flip q p).mp hadj
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hpH⟩, rfl⟩

/-- The hypothesis of Huang's theorem is satisfiable: the whole cube is more than half of
itself, and the theorem then says (weakly) that a vertex has at least `√n` neighbours. -/
example (hn : 1 ≤ n) : ∃ q : Fin n → Bool, n ≤ #{p : Fin n → Bool | Adjacent q p} ^ 2 := by
  obtain ⟨q, -, hq⟩ := huang_adjacent hn univ (by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  exact ⟨q, hq⟩

/-! ## Part 2: Gotsman–Linial, the full-degree case -/

variable {f : (Fin n → Bool) → Bool}

/-- Flipping one coordinate changes the sign. -/
theorem sign_flip_singleton (x : Fin n → Bool) (i : Fin n) : sign (flip x {i}) = -sign x := by
  have h : ∀ j, (if flip x {i} j then (1 : ℚ) else -1) =
      (if x j then (1 : ℚ) else -1) * (if j = i then -1 else 1) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [flip_of_mem (mem_singleton_self j)]
      cases x j <;> simp
    · rw [flip_of_notMem (by simpa using hj)]
      simp [hj]
  simp only [sign, h]
  rw [prod_mul_distrib]
  simp

/-- The sign is `1` or `-1`. -/
theorem sign_eq_one_or (x : Fin n → Bool) : sign x = 1 ∨ sign x = -1 := by
  unfold sign
  refine prod_induction _ (fun a : ℚ => a = 1 ∨ a = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _
    cases x i <;> simp

/-- The sign of `x`, negated where `f x` is `true`. Up to the constant `(-1) ^ n` this is the
`±1` encoding of the function `f xor parity` of Gotsman and Linial (`twist_eq_xor_parity`). -/
def twist (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℚ :=
  sign x * (if f x then -1 else 1)

/-- The twisted sign is `1` or `-1`. -/
theorem twist_eq_one_or (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    twist f x = 1 ∨ twist f x = -1 := by
  unfold twist
  rcases sign_eq_one_or x with h | h <;> rw [h] <;> cases f x <;> simp

/-- The sign is, up to the constant `(-1) ^ n`, the `±1` encoding of the parity. -/
theorem sign_eq_parity (x : Fin n → Bool) :
    sign x = (-1) ^ n * (if parityFn n x then -1 else 1) := by
  have hprod : ∏ i, (if x i then (-1 : ℚ) else 1) = if parityFn n x then -1 else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    by_cases hodd : Odd #{i | x i = true}
    · simp [parityFn, hodd, hodd.neg_one_pow]
    · simp [parityFn, hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]
  have hfac : ∀ i ∈ (univ : Finset (Fin n)),
      (if x i then (1 : ℚ) else -1) * (if x i then (-1 : ℚ) else 1) = -1 := by
    intro i _
    cases x i <;> simp
  have h2 : sign x * (if parityFn n x then (-1 : ℚ) else 1) = (-1) ^ n := by
    rw [← hprod, sign, ← prod_mul_distrib, prod_congr rfl hfac, prod_const, card_univ,
      Fintype.card_fin]
  have hsq : (if parityFn n x then (-1 : ℚ) else 1) * (if parityFn n x then (-1 : ℚ) else 1)
      = 1 := by
    cases parityFn n x <;> simp
  calc sign x = sign x * ((if parityFn n x then (-1 : ℚ) else 1) *
        (if parityFn n x then (-1 : ℚ) else 1)) := by rw [hsq, mul_one]
    _ = sign x * (if parityFn n x then (-1 : ℚ) else 1) *
        (if parityFn n x then (-1 : ℚ) else 1) := by ring
    _ = (-1) ^ n * (if parityFn n x then -1 else 1) := by rw [h2]

/-- `twist f` is, up to the constant `(-1) ^ n`, the `±1` encoding of `f xor parity`. -/
theorem twist_eq_xor_parity (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    twist f x = (-1) ^ n * (if xor (f x) (parityFn n x) then -1 else 1) := by
  unfold twist
  rw [sign_eq_parity]
  cases f x <;> cases parityFn n x <;> simp

/-- A neighbour has the same twisted sign exactly when `f` is sensitive there. -/
theorem twist_flip_eq_iff {x : Fin n → Bool} {i : Fin n} :
    twist f (flip x {i}) = twist f x ↔ Sensitive f x {i} := by
  unfold twist Sensitive
  rw [sign_flip_singleton]
  rcases sign_eq_one_or x with h | h <;> rw [h] <;> cases f (flip x {i}) <;> cases f x <;>
    norm_num

/-- If one level set of the twisted sign has more than half of the cube, Huang's theorem
gives a point of sensitivity at least `√n`. -/
theorem exists_le_s_sq_of_card_lt (f : (Fin n → Bool) → Bool) (c : ℚ) (hn : 1 ≤ n)
    (hH : 2 ^ (n - 1) < #{x : Fin n → Bool | twist f x = c}) : ∃ q, n ≤ s f q ^ 2 := by
  obtain ⟨q, hq, hle⟩ := huang_flip hn _ hH
  refine ⟨q, hle.trans (Nat.pow_le_pow_left (card_le_card fun i hi => ?_) 2)⟩
  simp only [mem_filter, mem_univ, true_and] at hi hq ⊢
  exact twist_flip_eq_iff.mp (hi.trans hq.symm)

/-- For `n ≥ 1` the twisted signs sum to `-2` times the signed sum of `f`. -/
theorem sum_twist (f : (Fin n → Bool) → Bool) (hn : 0 < n) :
    ∑ x : Fin n → Bool, twist f x =
      -2 * ∑ x : Fin n → Bool, sign x * (if f x then (1 : ℚ) else 0) := by
  have h : ∀ x : Fin n → Bool,
      twist f x = sign x - 2 * (sign x * (if f x then (1 : ℚ) else 0)) := by
    intro x
    unfold twist
    cases f x <;> simp
    ring
  simp only [h]
  rw [sum_sub_distrib, sum_sign_eq_zero hn, ← mul_sum]
  ring

/-- The twisted signs sum to the difference of the sizes of the two level sets. -/
theorem sum_twist_eq_card_sub (f : (Fin n → Bool) → Bool) :
    ∑ x : Fin n → Bool, twist f x =
      (#{x : Fin n → Bool | twist f x = 1} : ℚ) - #{x : Fin n → Bool | twist f x = -1} := by
  have h : ∀ x : Fin n → Bool, twist f x =
      (if twist f x = 1 then (1 : ℚ) else 0) - (if twist f x = -1 then (1 : ℚ) else 0) := by
    intro x
    rcases twist_eq_one_or f x with h | h <;> rw [h] <;> norm_num
  calc ∑ x : Fin n → Bool, twist f x
      = ∑ x : Fin n → Bool,
          ((if twist f x = 1 then (1 : ℚ) else 0) - (if twist f x = -1 then (1 : ℚ) else 0)) :=
        sum_congr rfl fun x _ => h x
    _ = _ := by rw [sum_sub_distrib, sum_boole, sum_boole]

/-- The two level sets of the twisted sign partition the cube. -/
theorem card_twist_add (f : (Fin n → Bool) → Bool) :
    #{x : Fin n → Bool | twist f x = 1} + #{x : Fin n → Bool | twist f x = -1} = 2 ^ n := by
  have hneg : ({x | twist f x = -1} : Finset (Fin n → Bool)) =
      ({x | ¬ twist f x = 1} : Finset (Fin n → Bool)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rcases twist_eq_one_or f x with h | h <;> rw [h] <;> norm_num
  rw [hneg, card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- **Gotsman–Linial reduction plus Huang, full-degree case.** If the signed sum of `f` over
the cube is not zero (for `n ≥ 1`: if `f` has degree `n`, see `sum_sign_ne_zero_iff_deg_eq`),
then `f` has sensitivity at least `√n` at some input: `n ≤ (s f q) ^ 2`. -/
theorem exists_le_s_sq_of_sum_sign_ne_zero
    (hf : ∑ x : Fin n → Bool, sign x * (if f x then (1 : ℚ) else 0) ≠ 0) :
    ∃ q, n ≤ s f q ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => false, Nat.zero_le _⟩
  have hne : #{x : Fin n → Bool | twist f x = 1} ≠ #{x : Fin n → Bool | twist f x = -1} := by
    intro heq
    have h1 := sum_twist_eq_card_sub f
    have h2 := sum_twist f hn
    have h3 : (#{x : Fin n → Bool | twist f x = 1} : ℚ) =
        #{x : Fin n → Bool | twist f x = -1} := by exact_mod_cast heq
    apply hf
    linarith
  have hadd := card_twist_add f
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  have hbig : 2 ^ (n - 1) < #{x : Fin n → Bool | twist f x = 1} ∨
      2 ^ (n - 1) < #{x : Fin n → Bool | twist f x = -1} := by
    rw [hpow] at hadd
    generalize 2 ^ (n - 1) = P at hadd ⊢
    omega
  rcases hbig with h | h
  · exact exists_le_s_sq_of_card_lt f 1 hn h
  · exact exists_le_s_sq_of_card_lt f (-1) hn h

/-- The full-degree case for the global measure: `n ≤ s(f)²`. -/
theorem le_sMax_sq_of_sum_sign_ne_zero
    (hf : ∑ x : Fin n → Bool, sign x * (if f x then (1 : ℚ) else 0) ≠ 0) :
    n ≤ sMax f ^ 2 := by
  obtain ⟨q, hq⟩ := exists_le_s_sq_of_sum_sign_ne_zero hf
  exact hq.trans (Nat.pow_le_pow_left (s_le_sMax f q) 2)

/-- The hypothesis of the full-degree case is satisfiable: AND has a nonzero signed sum. -/
example (n : ℕ) : n ≤ sMax (andFn n) ^ 2 :=
  le_sMax_sq_of_sum_sign_ne_zero (by rw [sum_sign_and]; exact one_ne_zero)

/-! ## Part 3: the general case, by restriction to a subcube -/

variable {d : ℕ}

/-- Extend a point `y` of the `d`-cube to a point of the `n`-cube along `ι`: coordinate `ι k`
gets the value `y k`, and coordinates outside the image of `ι` are `false`. -/
noncomputable def pad (ι : Fin d → Fin n) (y : Fin d → Bool) : Fin n → Bool :=
  Function.extend ι y fun _ => false

/-- A padded point has the original values on the image of `ι`. -/
theorem pad_apply {ι : Fin d → Fin n} (hι : Function.Injective ι) (y : Fin d → Bool)
    (k : Fin d) : pad ι y (ι k) = y k :=
  hι.extend_apply y _ k

/-- A padded point is `false` outside the image of `ι`. -/
theorem pad_of_forall_ne {ι : Fin d → Fin n} (y : Fin d → Bool) {j : Fin n}
    (hj : ∀ k, ι k ≠ j) : pad ι y j = false :=
  Function.extend_apply' _ _ _ (by
    rintro ⟨k, hk⟩
    exact hj k hk)

/-- Padding along the identity does nothing. -/
theorem pad_id (y : Fin n → Bool) : pad id y = y :=
  funext fun j => pad_apply Function.injective_id y j

/-- Flipping coordinate `k` before padding is flipping coordinate `ι k` after padding. -/
theorem pad_flip {ι : Fin d → Fin n} (hι : Function.Injective ι) (y : Fin d → Bool)
    (k : Fin d) : pad ι (flip y {k}) = flip (pad ι y) {ι k} := by
  funext j
  by_cases hj : ∃ k', ι k' = j
  · obtain ⟨k', rfl⟩ := hj
    rw [pad_apply hι]
    by_cases hkk : k' = k
    · subst hkk
      rw [flip_of_mem (mem_singleton_self _), flip_of_mem (mem_singleton_self _), pad_apply hι]
    · rw [flip_of_notMem (by simpa using hkk),
        flip_of_notMem (by simpa using fun h => hkk (hι h)), pad_apply hι]
  · push Not at hj
    rw [pad_of_forall_ne _ hj, flip_of_notMem (by simpa using (hj k).symm),
      pad_of_forall_ne _ hj]

/-- The restriction of `f` to a subcube is no more sensitive than `f`. -/
theorem s_comp_pad_le {ι : Fin d → Fin n} (hι : Function.Injective ι)
    (f : (Fin n → Bool) → Bool) (y : Fin d → Bool) :
    s (fun y => f (pad ι y)) y ≤ s f (pad ι y) := by
  refine card_le_card_of_injOn ι (fun k hk => ?_) fun a _ b _ h => hι h
  have hk' : f (pad ι (flip y {k})) ≠ f (pad ι y) := (mem_filter.mp (mem_coe.mp hk)).2
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  show f (flip (pad ι y) {ι k}) ≠ f (pad ι y)
  rw [← pad_flip hι]
  exact hk'

/-- The signed sum of a monomial over the cube is `1` if every variable occurs in it and `0`
otherwise. -/
theorem sum_sign_mul_prod_pow (a : Fin d → ℕ) :
    ∑ y : Fin d → Bool, sign y * ∏ k, (if y k then (1 : ℚ) else 0) ^ a k =
      ∏ k, if a k = 0 then (0 : ℚ) else 1 := by
  have key : ∀ y : Fin d → Bool, sign y * ∏ k, (if y k then (1 : ℚ) else 0) ^ a k =
      ∏ k, ((if y k then (1 : ℚ) else -1) * (if y k then (1 : ℚ) else 0) ^ a k) := by
    intro y
    rw [sign, prod_mul_distrib]
  simp only [key]
  rw [← Fintype.prod_sum
    (fun k (b : Bool) => (if b then (1 : ℚ) else -1) * (if b then (1 : ℚ) else 0) ^ a k)]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : a k = 0 <;> simp [hk]

/-- The value of a monomial at a padded point: it vanishes unless the monomial only uses
variables in the image of `ι`, and then it is the corresponding monomial in the small cube. -/
theorem prod_pow_pad {ι : Fin d → Fin n} (hι : Function.Injective ι) (y : Fin d → Bool)
    (e : Fin n →₀ ℕ) :
    ∏ j, (if pad ι y j then (1 : ℚ) else 0) ^ e j =
      (∏ j ∈ (univ.image ι)ᶜ, if e j = 0 then (1 : ℚ) else 0) *
        ∏ k, (if y k then (1 : ℚ) else 0) ^ e (ι k) := by
  rw [← prod_mul_prod_compl (univ.image ι), prod_image fun a _ b _ h => hι h, mul_comm]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hj' : ∀ k, ι k ≠ j := fun k hk =>
      mem_compl.mp hj (mem_image.mpr ⟨k, mem_univ k, hk⟩)
    rw [pad_of_forall_ne y hj']
    by_cases hej : e j = 0 <;> simp [hej]
  · exact prod_congr rfl fun k _ => by rw [pad_apply hι]

/-- The signed sum, over a subcube, of a function represented by `Q`, in terms of the
coefficients of `Q`: a monomial contributes its coefficient if its variables are exactly the
free coordinates of the subcube (both products below are then `1`), and nothing otherwise. -/
theorem sum_sign_pad {ι : Fin d → Fin n} (hι : Function.Injective ι)
    {Q : MvPolynomial (Fin n) ℚ} (hQ : Represents Q f) :
    ∑ y : Fin d → Bool, sign y * (if f (pad ι y) then (1 : ℚ) else 0) =
      ∑ e ∈ Q.support, Q.coeff e *
        ((∏ j ∈ (univ.image ι)ᶜ, if e j = 0 then (1 : ℚ) else 0) *
          ∏ k, if e (ι k) = 0 then (0 : ℚ) else 1) := by
  calc ∑ y : Fin d → Bool, sign y * (if f (pad ι y) then (1 : ℚ) else 0)
      = ∑ y : Fin d → Bool, sign y * ∑ e ∈ Q.support, Q.coeff e *
          ((∏ j ∈ (univ.image ι)ᶜ, if e j = 0 then (1 : ℚ) else 0) *
            ∏ k, (if y k then (1 : ℚ) else 0) ^ e (ι k)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [← hQ (pad ι y), MvPolynomial.eval_eq']
        congr 1
        exact sum_congr rfl fun e _ => by rw [prod_pow_pad hι]
    _ = ∑ e ∈ Q.support, ∑ y : Fin d → Bool, sign y * (Q.coeff e *
          ((∏ j ∈ (univ.image ι)ᶜ, if e j = 0 then (1 : ℚ) else 0) *
            ∏ k, (if y k then (1 : ℚ) else 0) ^ e (ι k))) := by
        simp only [mul_sum]
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_sign_mul_prod_pow fun k => e (ι k), mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring

/-- **Restriction keeps the top coefficient.** Let `Q` be the multilinear representation of
`f` and `e₀` one of its monomials. On the subcube whose free coordinates are the variables of
`e₀` (the others set to `false`), the signed sum of `f` is the coefficient of `e₀`. -/
theorem sum_sign_pad_eq_coeff {ι : Fin d → Fin n} (hι : Function.Injective ι)
    {Q : MvPolynomial (Fin n) ℚ} (hQm : Multilinear Q) (hQf : Represents Q f)
    {e₀ : Fin n →₀ ℕ} (he₀ : e₀ ∈ Q.support) (himg : univ.image ι = e₀.support) :
    ∑ y : Fin d → Bool, sign y * (if f (pad ι y) then (1 : ℚ) else 0) = Q.coeff e₀ := by
  have hmem : ∀ k, e₀ (ι k) ≠ 0 := fun k =>
    Finsupp.mem_support_iff.mp (himg ▸ mem_image.mpr ⟨k, mem_univ k, rfl⟩)
  have hout : ∀ j ∈ (univ.image ι)ᶜ, e₀ j = 0 := fun j hj =>
    Finsupp.notMem_support_iff.mp (himg ▸ mem_compl.mp hj)
  rw [sum_sign_pad hι hQf, sum_eq_single e₀]
  · have h1 : (∏ j ∈ (univ.image ι)ᶜ, if e₀ j = 0 then (1 : ℚ) else 0) = 1 :=
      prod_eq_one fun j hj => by simp [hout j hj]
    have h2 : (∏ k, if e₀ (ι k) = 0 then (0 : ℚ) else 1) = 1 :=
      prod_eq_one fun k _ => by simp [hmem k]
    rw [h1, h2, mul_one, mul_one]
  · intro e he hne
    obtain ⟨j, hj⟩ : ∃ j, e j ≠ e₀ j := by
      by_contra hcon
      push Not at hcon
      exact hne (Finsupp.ext hcon)
    by_cases hjι : j ∈ univ.image ι
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hjι
      have hb := hmem k
      have hc := hQm.le_one he (ι k)
      have hd := hQm.le_one he₀ (ι k)
      have hek : e (ι k) = 0 := by omega
      rw [prod_eq_zero (mem_univ k) (by simp [hek]), mul_zero, mul_zero]
    · have hej : e j ≠ 0 := by
        rw [hout j (mem_compl.mpr hjι)] at hj
        exact hj
      rw [prod_eq_zero (mem_compl.mpr hjι) (by simp [hej]), zero_mul, mul_zero]
  · intro hnot
    exact absurd he₀ hnot

/-- For `n ≥ 1`, the signed sum of `f` is nonzero exactly when `f` has full degree `n`. (The
signed sum is the coefficient of the monomial `∏ i, X i` in the multilinear representation.) -/
theorem sum_sign_ne_zero_iff_deg_eq (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    ∑ x : Fin n → Bool, sign x * (if f x then (1 : ℚ) else 0) ≠ 0 ↔ deg f = n := by
  constructor
  · intro hf
    refine le_antisymm ((deg_le_D f).trans (D_le_n f)) ?_
    obtain ⟨P, hd, hP⟩ := deg_le_iff.mp (le_refl (deg f))
    exact (le_totalDegree_of_sum_sign_ne_zero hP hf).trans hd
  · intro hdeg
    obtain ⟨Q, ⟨hQm, hQf⟩, -⟩ := existsUnique_multilinear_represents f
    have htd : Q.totalDegree = n := by rw [totalDegree_eq_deg_of_multilinear hQm hQf, hdeg]
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.totalDegree_zero] at htd
      omega
    obtain ⟨e₀, he₀, hsup⟩ := Q.support.exists_mem_eq_sup
      (MvPolynomial.support_nonempty.mpr hQ0) fun e => e.sum fun _ k => k
    have hsum : ∑ j, e₀ j = n := by
      have h : Q.totalDegree = e₀.sum fun _ k => k := hsup
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      rw [← h, htd]
    have hall : ∀ j, e₀ j = 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨j₀, hj₀⟩ := hcon
      have hlt : ∑ j, e₀ j < ∑ _j : Fin n, 1 :=
        sum_lt_sum (fun j _ => hQm.le_one he₀ j)
          ⟨j₀, mem_univ j₀, lt_of_le_of_ne (hQm.le_one he₀ j₀) hj₀⟩
      simp at hlt
      omega
    have himg : univ.image (id : Fin n → Fin n) = e₀.support := by
      ext j
      simp [hall j]
    have h := sum_sign_pad_eq_coeff Function.injective_id hQm hQf he₀ himg
    simp only [pad_id] at h
    rw [h]
    exact MvPolynomial.mem_support_iff.mp he₀

/-- **The sensitivity theorem, pointwise form.** Every Boolean function has an input at which
its sensitivity is at least the square root of its degree: `deg f ≤ (s f x) ^ 2`. -/
theorem exists_deg_le_s_sq (f : (Fin n → Bool) → Bool) : ∃ x, deg f ≤ s f x ^ 2 := by
  obtain ⟨Q, ⟨hQm, hQf⟩, -⟩ := existsUnique_multilinear_represents f
  rw [← totalDegree_eq_deg_of_multilinear hQm hQf]
  by_cases hQ0 : Q = 0
  · exact ⟨fun _ => false, by simp [hQ0]⟩
  -- a monomial `e₀` of top degree, on the variables `e₀.support`
  obtain ⟨e₀, he₀, hsup⟩ := Q.support.exists_mem_eq_sup
    (MvPolynomial.support_nonempty.mpr hQ0) fun e => e.sum fun _ k => k
  have hcard : Q.totalDegree = #e₀.support := by
    have h : Q.totalDegree = e₀.sum fun _ k => k := hsup
    rw [h, Finsupp.sum, card_eq_sum_ones]
    refine sum_congr rfl fun j hj => ?_
    have h1 := hQm.le_one he₀ j
    have h2 := Finsupp.mem_support_iff.mp hj
    omega
  -- restrict to the subcube on those variables and apply the full-degree case
  have hinj : Function.Injective (e₀.support.orderEmbOfFin rfl) :=
    (e₀.support.orderEmbOfFin rfl).injective
  have hsum : ∑ y : Fin #e₀.support → Bool,
      sign y * (if f (pad (e₀.support.orderEmbOfFin rfl) y) then (1 : ℚ) else 0) ≠ 0 := by
    rw [sum_sign_pad_eq_coeff hinj hQm hQf he₀ (image_orderEmbOfFin_univ _ _)]
    exact MvPolynomial.mem_support_iff.mp he₀
  obtain ⟨q, hq⟩ := exists_le_s_sq_of_sum_sign_ne_zero
    (f := fun y => f (pad (e₀.support.orderEmbOfFin rfl) y)) hsum
  refine ⟨pad (e₀.support.orderEmbOfFin rfl) q, ?_⟩
  rw [hcard]
  exact hq.trans (Nat.pow_le_pow_left (s_comp_pad_le hinj f q) 2)

/-! ## Part 4: the sensitivity theorem and what follows from it -/

/-- **The sensitivity theorem (Huang, via Gotsman–Linial): `deg(f) ≤ s(f)²`.** -/
theorem deg_le_sMax_sq (f : (Fin n → Bool) → Bool) : deg f ≤ sMax f ^ 2 := by
  obtain ⟨x, hx⟩ := exists_deg_le_s_sq f
  exact hx.trans (Nat.pow_le_pow_left (s_le_sMax f x) 2)

/-- **`deg(f) ≤ bs(f)²`.** -/
theorem deg_le_bsMax_sq (f : (Fin n → Bool) → Bool) : deg f ≤ bsMax f ^ 2 :=
  (deg_le_sMax_sq f).trans (Nat.pow_le_pow_left (sMax_le_bsMax f) 2)

/-- **`deg(f) ≤ C(f)²`.** -/
theorem deg_le_CMax_sq (f : (Fin n → Bool) → Bool) : deg f ≤ CMax f ^ 2 :=
  (deg_le_bsMax_sq f).trans (Nat.pow_le_pow_left (bsMax_le_CMax f) 2)

/-- Summary: the degree is at most the square of the sensitivity, which is the smallest
measure of the chain `s ≤ bs ≤ C ≤ D`; and the degree is itself at most `D`. -/
theorem deg_s_bs_C_D_chain (f : (Fin n → Bool) → Bool) :
    deg f ≤ sMax f ^ 2 ∧ sMax f ≤ bsMax f ∧ bsMax f ≤ CMax f ∧ CMax f ≤ D f ∧ deg f ≤ D f :=
  ⟨deg_le_sMax_sq f, sMax_le_bsMax f, bsMax_le_CMax f, CMax_le_D f, deg_le_D f⟩

end PvsNP.Sens
