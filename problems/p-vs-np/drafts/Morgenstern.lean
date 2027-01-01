import Mathlib

/-! # Morgenstern's theorem

(header to be completed)
-/

namespace PvsNP.Morgenstern

open Finset Matrix

/-! ## The model: linear straight-line programs with bounded coefficients -/

section Model

variable {K : Type*} [NormedField K] {ι : Type*} [DecidableEq ι]

/-- `BCProg c s L`: the list `L` of linear forms (coefficient vectors `ι → K`) is produced by a
linear straight-line program with `s` gates whose coefficients have norm at most `c`. Input
forms `x i` (the unit vectors) are free; a gate adds `a • u + b • v` for two forms `u`, `v`
already present, with `‖a‖ ≤ c` and `‖b‖ ≤ c`, and costs `1`. -/
inductive BCProg (c : ℝ) : ℕ → List (ι → K) → Prop
  | nil : BCProg c 0 []
  | input {s : ℕ} {L : List (ι → K)} (i : ι) (h : BCProg c s L) :
      BCProg c s (Pi.single i 1 :: L)
  | gate {s : ℕ} {L : List (ι → K)} (a b : K) (u v : ι → K) (h : BCProg c s L)
      (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (hu : u ∈ L) (hv : v ∈ L) :
      BCProg c (s + 1) ((a • u + b • v) :: L)

/-- The list of forms `L` computes the matrix `A`: every row of `A` is one of the forms. -/
def Computes {o : Type*} (L : List (ι → K)) (A : Matrix o ι K) : Prop := ∀ i, A i ∈ L

/-! ## Part 1: the determinant potential -/

/-- A square matrix whose rows are unit vectors has determinant of norm at most `1`. -/
theorem norm_det_le_one_of_rows_single [Fintype ι] (M : Matrix ι ι K)
    (h : ∀ i, ∃ j, M i = Pi.single j 1) : ‖M.det‖ ≤ 1 := by
  choose σ hσ using h
  by_cases hinj : Function.Injective σ
  · have hbij : Function.Bijective σ := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
    obtain ⟨e, he⟩ : ∃ e : Equiv.Perm ι, ∀ i, e i = σ i :=
      ⟨Equiv.ofBijective σ hbij, fun _ => rfl⟩
    have hM : M = Equiv.Perm.permMatrix K e := by
      ext i j
      rw [hσ i, ← he i]
      simp [PEquiv.toMatrix_apply, Pi.single_apply, eq_comm]
    rw [hM, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h1 | h1 <;> simp [h1]
  · obtain ⟨i, i', hii, hne⟩ : ∃ i i', σ i = σ i' ∧ i ≠ i' := by
      simpa [Function.Injective] using hinj
    rw [Matrix.det_zero_of_row_eq hne (by rw [hσ i, hσ i', hii])]
    simp

/-- **The determinant potential.** After `s` gates with coefficients bounded by `c`, every
square matrix whose rows are computed forms or unit vectors has determinant of norm at most
`max 1 (2 * c) ^ s`: a gate multiplies the largest such determinant by at most `2 * c`. -/
theorem BCProg.norm_det_le [Fintype ι] {c : ℝ} {s : ℕ} {L : List (ι → K)} (h : BCProg c s L)
    (M : Matrix ι ι K) (hM : ∀ i, M i ∈ L ∨ ∃ j, M i = Pi.single j 1) :
    ‖M.det‖ ≤ max 1 (2 * c) ^ s := by
  induction h generalizing M with
  | nil =>
    simpa using norm_det_le_one_of_rows_single M (fun i => (hM i).resolve_left (by simp))
  | input i h ih =>
    apply ih
    intro i'
    rcases hM i' with h1 | h1
    · rcases List.mem_cons.1 h1 with h2 | h2
      · exact Or.inr ⟨i, h2⟩
      · exact Or.inl h2
    · exact Or.inr h1
  | @gate s L a b u v h ha hb hu hv ih =>
    have hc : 0 ≤ c := (norm_nonneg a).trans ha
    have hm1 : 1 ≤ max 1 (2 * c) := le_max_left _ _
    have hm2 : 2 * c ≤ max 1 (2 * c) := le_max_right _ _
    have hm0 : 0 ≤ max 1 (2 * c) ^ s := by positivity
    have hrow : ∀ i, M i = a • u + b • v ∨ (M i ∈ L ∨ ∃ j, M i = Pi.single j 1) := by
      intro i
      rcases hM i with h1 | h1
      · rcases List.mem_cons.1 h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h1)
    by_cases hall : ∀ i, M i ∈ L ∨ ∃ j, M i = Pi.single j 1
    · calc ‖M.det‖ ≤ max 1 (2 * c) ^ s := ih M hall
        _ ≤ max 1 (2 * c) ^ (s + 1) := pow_le_pow_right₀ hm1 (Nat.le_succ s)
    · obtain ⟨i0, hi0⟩ := not_forall.1 hall
      have hi0' : M i0 = a • u + b • v := (hrow i0).resolve_right hi0
      by_cases hother : ∀ i, i ≠ i0 → (M i ∈ L ∨ ∃ j, M i = Pi.single j 1)
      · have hrows : ∀ w, w ∈ L → ∀ i,
            (M.updateRow i0 w) i ∈ L ∨ ∃ j, (M.updateRow i0 w) i = Pi.single j 1 := by
          intro w hw i
          by_cases hi : i = i0
          · subst hi
            rw [Matrix.updateRow_self]
            exact Or.inl hw
          · rw [Matrix.updateRow_ne hi]
            exact hother i hi
        have hdet : M.det = a * (M.updateRow i0 u).det + b * (M.updateRow i0 v).det := by
          conv_lhs => rw [← Matrix.updateRow_eq_self M i0, hi0']
          rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
        rw [hdet]
        calc ‖a * (M.updateRow i0 u).det + b * (M.updateRow i0 v).det‖
            ≤ ‖a‖ * ‖(M.updateRow i0 u).det‖ + ‖b‖ * ‖(M.updateRow i0 v).det‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
          _ ≤ c * max 1 (2 * c) ^ s + c * max 1 (2 * c) ^ s :=
              add_le_add (mul_le_mul ha (ih _ (hrows u hu)) (norm_nonneg _) hc)
                (mul_le_mul hb (ih _ (hrows v hv)) (norm_nonneg _) hc)
          _ = 2 * c * max 1 (2 * c) ^ s := by ring
          _ ≤ max 1 (2 * c) * max 1 (2 * c) ^ s := mul_le_mul_of_nonneg_right hm2 hm0
          _ = max 1 (2 * c) ^ (s + 1) := (pow_succ' _ s).symm
      · obtain ⟨i1, hi1⟩ := not_forall.1 hother
        obtain ⟨hne, hi1'⟩ := Classical.not_imp.1 hi1
        have hi1'' : M i1 = a • u + b • v := (hrow i1).resolve_right hi1'
        rw [Matrix.det_zero_of_row_eq hne (hi1''.trans hi0'.symm), norm_zero]
        positivity

/-- **Morgenstern's theorem.** If a linear program with `s` gates and coefficients of norm at
most `c`, where `2 * c ≥ 1`, computes the square matrix `A`, then `‖det A‖ ≤ (2 * c) ^ s`. -/
theorem morgenstern [Fintype ι] {c : ℝ} (hc : 1 ≤ 2 * c) {s : ℕ} {L : List (ι → K)}
    (h : BCProg c s L) {A : Matrix ι ι K} (hA : Computes L A) : ‖A.det‖ ≤ (2 * c) ^ s := by
  have := h.norm_det_le A (fun i => Or.inl (hA i))
  rwa [max_eq_right hc] at this

/-- Morgenstern's theorem for a square submatrix (in particular after reindexing the rows):
any `n` rows of a computed matrix, in any order, have determinant at most `(2 * c) ^ s`. -/
theorem morgenstern_submatrix [Fintype ι] {o : Type*} {c : ℝ} (hc : 1 ≤ 2 * c) {s : ℕ}
    {L : List (ι → K)} (h : BCProg c s L) {A : Matrix o ι K} (hA : Computes L A) (f : ι → o) :
    ‖(A.submatrix f id).det‖ ≤ (2 * c) ^ s :=
  morgenstern hc h (A := A.submatrix f id) (fun i => hA (f i))

end Model

section Real

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Morgenstern's theorem over `ℝ`, coefficients bounded by `1`.** A program with `s` gates
computing `A` has `|det A| ≤ 2 ^ s`. -/
theorem morgenstern_real {s : ℕ} {L : List (ι → ℝ)} (h : BCProg 1 s L) {A : Matrix ι ι ℝ}
    (hA : Computes L A) : |A.det| ≤ 2 ^ s := by
  have := morgenstern (c := 1) (by norm_num) h hA
  rwa [Real.norm_eq_abs, mul_one] at this

/-- **Morgenstern's theorem, logarithmic form.** A program with coefficients bounded by `1`
computing the real matrix `A` has at least `log₂ |det A|` gates. -/
theorem morgenstern_real_logb {s : ℕ} {L : List (ι → ℝ)} (h : BCProg 1 s L) {A : Matrix ι ι ℝ}
    (hA : Computes L A) : Real.logb 2 |A.det| ≤ s := by
  have h1 := morgenstern_real h hA
  rcases eq_or_ne A.det 0 with h0 | h0
  · simp [h0]
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (abs_pos.2 h0), Real.rpow_natCast]
    exact h1

end Real

/-! ## Part 2: the Walsh–Hadamard matrix -/

section Hadamard

variable (K : Type*) [CommRing K]

/-- The Sylvester–Hadamard matrix of order `2 ^ k`, indexed by bit vectors:
`H x y = (-1) ^ (x · y)`, written as the product of the signs `(-1) ^ (x i * y i)`. -/
def hadamard (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) K :=
  Matrix.of fun x y => ∏ i, if x i && y i then -1 else 1

/-- The entries of the Hadamard matrix are `(-1) ^ (x · y)`. -/
theorem hadamard_apply (k : ℕ) (x y : Fin k → Bool) :
    hadamard K k x y = (-1) ^ #{i | x i && y i} := by
  simp [hadamard, Finset.prod_ite]

/-- The rows of the Hadamard matrix are orthogonal: `H * Hᵀ = 2 ^ k • 1`. -/
theorem hadamard_mul_transpose (k : ℕ) :
    hadamard K k * (hadamard K k)ᵀ = ((2 : K) ^ k) • (1 : Matrix (Fin k → Bool) _ K) := by
  ext x z
  have h2 : ∀ i : Fin k, ∑ b : Bool, (if x i && b then (-1 : K) else 1) *
      (if z i && b then (-1 : K) else 1) = if x i = z i then 2 else 0 := by
    intro i
    cases x i <;> cases z i <;> norm_num
  calc (hadamard K k * (hadamard K k)ᵀ) x z
      = ∑ y : Fin k → Bool, ∏ i, (if x i && y i then (-1 : K) else 1) *
          (if z i && y i then (-1 : K) else 1) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hadamard, Matrix.of_apply,
          Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, (if x i && b then (-1 : K) else 1) *
          (if z i && b then (-1 : K) else 1) :=
        (Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
          (if x i && b then (-1 : K) else 1) * (if z i && b then (-1 : K) else 1))).symm
    _ = if x = z then 2 ^ k else 0 := by
        simp_rw [h2]
        rw [Fintype.prod_ite_zero]
        simp [funext_iff]
    _ = (((2 : K) ^ k) • (1 : Matrix (Fin k → Bool) _ K)) x z := by
        simp [Matrix.one_apply]

end Hadamard

/-- `det H ^ 2 = 2 ^ (k * 2 ^ k)`, i.e. `N ^ N` for `N = 2 ^ k`. -/
theorem det_hadamard_sq (K : Type*) [CommRing K] (k : ℕ) :
    (hadamard K k).det ^ 2 = 2 ^ (k * 2 ^ k) := by
  have h := congrArg Matrix.det (hadamard_mul_transpose K k)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one] at h
  rw [sq, h, ← pow_mul]
  simp

/-- `|det H| = 2 ^ (k * 2 ^ (k - 1))`, i.e. `N ^ (N / 2)` for `N = 2 ^ k`. -/
theorem abs_det_hadamard (k : ℕ) : |(hadamard ℝ k).det| = 2 ^ (k * 2 ^ (k - 1)) := by
  have h := det_hadamard_sq ℝ k
  have h2 : k * 2 ^ k = (k * 2 ^ (k - 1)) * 2 := by
    rcases k with _ | k
    · simp
    · simp [pow_succ, mul_assoc]
  rw [← sq_abs, h2, pow_mul] at h
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 h

/-- **Lower bound for the Walsh–Hadamard transform.** Every linear program with real
coefficients bounded by `1` that computes the Hadamard matrix of order `N = 2 ^ k` has at least
`k * 2 ^ (k - 1) = (N / 2) * log₂ N` gates. -/
theorem hadamard_lower_bound {k s : ℕ} {L : List ((Fin k → Bool) → ℝ)} (h : BCProg 1 s L)
    (hA : Computes L (hadamard ℝ k)) : k * 2 ^ (k - 1) ≤ s := by
  have h1 := morgenstern_real h hA
  rw [abs_det_hadamard] at h1
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1

/-! ## Part 3: the fast Walsh–Hadamard transform -/

section Construction

variable {K : Type*} [NormedField K]

/-- Changing the gate count along an equality. -/
theorem BCProg.cast {ι : Type*} [DecidableEq ι] {c : ℝ} {s t : ℕ} {L : List (ι → K)}
    (h : BCProg c s L) (hs : s = t) : BCProg c t L := hs ▸ h

/-- Transporting a program along a linear map sending unit vectors to unit vectors. -/
theorem BCProg.map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {c : ℝ} {s : ℕ}
    {L : List (ι → K)} (h : BCProg c s L) (f : (ι → K) →ₗ[K] (κ → K)) (g : ι → κ)
    (hf : ∀ i, f (Pi.single i 1) = Pi.single (g i) 1) : BCProg c s (L.map f) := by
  induction h with
  | nil => exact BCProg.nil
  | input i h ih =>
    rw [List.map_cons, hf i]
    exact BCProg.input (g i) ih
  | gate a b u v h ha hb hu hv ih =>
    rw [List.map_cons, map_add, map_smul, map_smul]
    exact BCProg.gate a b (f u) (f v) ih ha hb (List.mem_map.2 ⟨u, hu, rfl⟩)
      (List.mem_map.2 ⟨v, hv, rfl⟩)

/-- Running two programs one after the other: the gate counts add up. -/
theorem BCProg.append {ι : Type*} [DecidableEq ι] {c : ℝ} {s t : ℕ} {L M : List (ι → K)}
    (hL : BCProg c s L) (hM : BCProg c t M) : BCProg c (s + t) (M ++ L) := by
  induction hM with
  | nil => simpa using hL
  | input i h ih => exact BCProg.input i ih
  | gate a b u v h ha hb hu hv ih =>
    exact BCProg.gate a b u v ih ha hb (List.mem_append_left _ hu) (List.mem_append_left _ hv)

/-- Adding one gate `a x • u x + b x • v x` for each `x` in a list `l` costs `l.length`. -/
theorem BCProg.addGates {ι α : Type*} [DecidableEq ι] {c : ℝ} {s : ℕ} {L : List (ι → K)}
    (h : BCProg c s L) (a b : α → K) (u v : α → ι → K) (ha : ∀ x, ‖a x‖ ≤ c)
    (hb : ∀ x, ‖b x‖ ≤ c) (hu : ∀ x, u x ∈ L) (hv : ∀ x, v x ∈ L) (l : List α) :
    BCProg c (s + l.length) (l.map (fun x => a x • u x + b x • v x) ++ L) := by
  induction l with
  | nil => simpa using h
  | cons x l ih =>
    exact BCProg.gate (a x) (b x) (u x) (v x) ih (ha x) (hb x)
      (List.mem_append_right _ (hu x)) (List.mem_append_right _ (hv x))

/-- Embed a form on `k` bits into `k + 1` bits, supported on the inputs whose first bit
is `b`. -/
def embed (k : ℕ) (b : Bool) : ((Fin k → Bool) → K) →ₗ[K] ((Fin (k + 1) → Bool) → K) where
  toFun w y := if y 0 = b then w (Fin.tail y) else 0
  map_add' w w' := by
    ext y
    by_cases h : y 0 = b <;> simp [h]
  map_smul' r w := by
    ext y
    by_cases h : y 0 = b <;> simp [h]

/-- The embedding sends the input `x` to the input `Fin.cons b x`. -/
theorem embed_single (k : ℕ) (b : Bool) (x : Fin k → Bool) :
    embed (K := K) k b (Pi.single x 1) = Pi.single (Fin.cons b x) 1 := by
  ext y
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  by_cases h2 : y = Fin.cons b x
  · subst h2
    simp
  · simp only [h2, ↓reduceIte]
    split_ifs with h3 h4
    · exact absurd (show y = Fin.cons b x by rw [← h3, ← h4, Fin.cons_self_tail]) h2
    all_goals rfl

/-- The butterfly recursion: a row of `H (k + 1)` is the sum or difference of two embedded
rows of `H k`. -/
theorem hadamard_succ_row (k : ℕ) (x : Fin (k + 1) → Bool) :
    hadamard K (k + 1) x = embed k false (hadamard K k (Fin.tail x))
      + (if x 0 then (-1 : K) else 1) • embed k true (hadamard K k (Fin.tail x)) := by
  ext y
  simp only [hadamard, Matrix.of_apply, embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, Fin.prod_univ_succ]
  cases y 0 <;> cases x 0 <;> simp [Fin.tail]

/-- **Fast Walsh–Hadamard transform.** A program with `k * 2 ^ k` gates, all with coefficients
`1` or `-1`, computes the Hadamard matrix of order `N = 2 ^ k` (that is, `N log₂ N` gates). -/
theorem fwht (k : ℕ) : ∃ L : List ((Fin k → Bool) → K), BCProg 1 (k * 2 ^ k) L ∧
    Computes L (hadamard K k) := by
  induction k with
  | zero =>
    refine ⟨[Pi.single (fun i => Fin.elim0 i) 1], ?_, ?_⟩
    · simpa using BCProg.input (c := 1) (fun i => Fin.elim0 i) (BCProg.nil (K := K))
    · intro x
      rw [List.mem_singleton]
      ext y
      rw [Subsingleton.elim y (fun i => Fin.elim0 i)]
      simp [hadamard]
  | succ k ih =>
    obtain ⟨L, hL, hA⟩ := ih
    have h0 := hL.map (embed k false) (fun x => (Fin.cons false x : Fin (k + 1) → Bool))
      (embed_single k false)
    have h1 := hL.map (embed k true) (fun x => (Fin.cons true x : Fin (k + 1) → Bool))
      (embed_single k true)
    have h2 := (h0.append h1).addGates (fun _ => (1 : K)) (fun x => if x 0 then -1 else 1)
      (fun x => embed k false (hadamard K k (Fin.tail x)))
      (fun x => embed k true (hadamard K k (Fin.tail x)))
      (fun _ => by simp) (fun x => by split_ifs <;> simp)
      (fun x => List.mem_append_right _ (List.mem_map.2 ⟨_, hA _, rfl⟩))
      (fun x => List.mem_append_left _ (List.mem_map.2 ⟨_, hA _, rfl⟩))
      (Finset.univ : Finset (Fin (k + 1) → Bool)).toList
    refine ⟨_, h2.cast ?_, ?_⟩
    · simp only [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      ring
    · intro x
      refine List.mem_append_left _ (List.mem_map.2 ⟨x, by simp, ?_⟩)
      simp only [one_smul]
      exact (hadamard_succ_row (K := K) k x).symm

end Construction

/-- **Complexity of the Walsh–Hadamard transform in the bounded-coefficient model.** For
`N = 2 ^ k`, some program with real coefficients bounded by `1` computes `H k` with
`N log₂ N = k * 2 ^ k` gates, and every such program needs at least
`(N / 2) log₂ N = k * 2 ^ (k - 1)` gates. -/
theorem hadamard_complexity (k : ℕ) :
    (∃ L : List ((Fin k → Bool) → ℝ), BCProg 1 (k * 2 ^ k) L ∧ Computes L (hadamard ℝ k)) ∧
    ∀ (s : ℕ) (L : List ((Fin k → Bool) → ℝ)), BCProg 1 s L → Computes L (hadamard ℝ k) →
      k * 2 ^ (k - 1) ≤ s :=
  ⟨fwht k, fun _ _ h hA => hadamard_lower_bound h hA⟩

/-! ## Part 4: the general logarithmic form, and why the coefficient bound is needed -/

section General

variable {K : Type*} [NormedField K] {ι : Type*} [DecidableEq ι]

/-- **Morgenstern's theorem, general logarithmic form.** If `2 * c > 1`, a program with
coefficients of norm at most `c` computing `A` has at least `log_{2c} ‖det A‖` gates. -/
theorem morgenstern_logb [Fintype ι] {c : ℝ} (hc : 1 < 2 * c) {s : ℕ} {L : List (ι → K)}
    (h : BCProg c s L) {A : Matrix ι ι K} (hA : Computes L A) :
    Real.logb (2 * c) ‖A.det‖ ≤ s := by
  have h1 := morgenstern hc.le h hA
  rcases eq_or_ne A.det 0 with h0 | h0
  · simp [h0]
  · rw [Real.logb_le_iff_le_rpow hc (norm_pos_iff.2 h0), Real.rpow_natCast]
    exact h1

/-- With coefficients of norm `‖r‖`, one gate per element of `l` produces the scaled unit
vectors `r • x i` for all `i ∈ l`. -/
theorem scalar_prog (r : K) (l : List ι) :
    ∃ L : List (ι → K), BCProg ‖r‖ l.length L ∧ ∀ i ∈ l, r • Pi.single i 1 ∈ L := by
  induction l with
  | nil => exact ⟨[], BCProg.nil, by simp⟩
  | cons i l ih =>
    obtain ⟨L, hL, hm⟩ := ih
    refine ⟨(r • Pi.single i 1 + (0 : K) • Pi.single i 1) :: Pi.single i 1 :: L,
      BCProg.gate r 0 _ _ (BCProg.input i hL) le_rfl (by simp) (by simp) (by simp), ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hm j hj))

/-- The scalar matrix `r • 1` of size `n` is computed with `n` gates of coefficient norm
`‖r‖`; its determinant is `r ^ n`. -/
theorem scalar_computes [Fintype ι] (r : K) :
    ∃ L : List (ι → K), BCProg ‖r‖ (Fintype.card ι) L ∧ Computes L (r • (1 : Matrix ι ι K)) := by
  obtain ⟨L, hL, hm⟩ := scalar_prog r (Finset.univ : Finset ι).toList
  refine ⟨L, by simpa using hL, fun i => ?_⟩
  have : (r • (1 : Matrix ι ι K)) i = r • Pi.single i 1 := by
    ext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this]
  exact hm i (by simp)

/-- **The coefficient bound is necessary.** Without a bound on the coefficients, `n` gates
compute real `n × n` matrices of arbitrarily large determinant, so no bound of the form
`|det A| ≤ f(s)` holds. -/
theorem unbounded_coefficients {n : ℕ} (hn : n ≠ 0) (B : ℝ) :
    ∃ (c : ℝ) (L : List (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ),
      BCProg c n L ∧ Computes L A ∧ B < |A.det| := by
  obtain ⟨L, hL, hA⟩ := scalar_computes (ι := Fin n) (|B| + 1)
  refine ⟨‖(|B| + 1 : ℝ)‖, L, _, by simpa using hL, hA, ?_⟩
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < |B| + 1)]
  calc B ≤ |B| := le_abs_self B
    _ < |B| + 1 := by linarith
    _ ≤ (|B| + 1) ^ n := le_self_pow₀ (by linarith [abs_nonneg B]) hn

end General

end PvsNP.Morgenstern
