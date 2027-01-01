import Mathlib

/-!
# Noncommutative ABPs (draft header, replaced below)
-/

namespace PvsNP.NcABP

open Finset

/-! ## The model -/

/-- A layered noncommutative algebraic branching program of depth `d` over the variables `X`
with coefficients in `K`. Layer `i` has the finite node type `V i`; the edge from `a` in layer
`i` to `b` in layer `i + 1` carries the linear form `∑ x, E i a b x • x`; `s` is the source in
layer `0` and `t` the sink in layer `d`. Only the layers `0, …, d` matter. -/
structure ABP (X K : Type*) (d : ℕ) where
  /-- The nodes of layer `i`. -/
  V : ℕ → Type
  [fintypeV : ∀ i, Fintype (V i)]
  [decEqV : ∀ i, DecidableEq (V i)]
  /-- `E i a b x` is the coefficient of the variable `x` on the edge from `a` to `b`. -/
  E : ∀ i, V i → V (i + 1) → X → K
  /-- The source. -/
  s : V 0
  /-- The sink. -/
  t : V d

attribute [instance] ABP.fintypeV ABP.decEqV

/-- The word of length `d = k + l` made of the prefix `u` and the suffix `v`. -/
def glue {X : Type*} {k l d : ℕ} (h : k + l = d) (u : Fin k → X) (v : Fin l → X) : Fin d → X :=
  fun i => Fin.append u v (Fin.cast h.symm i)

/-- `Fin.append` by cases on the position. -/
theorem append_apply {X : Type*} {k l : ℕ} (u : Fin k → X) (v : Fin l → X) (i : Fin (k + l)) :
    Fin.append u v i =
      if hi : (i : ℕ) < k then u ⟨i, hi⟩ else v ⟨i - k, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simp
  · rw [Fin.append_right]
    simp

/-- The glued word by cases on the position. -/
theorem glue_apply {X : Type*} {k l d : ℕ} (h : k + l = d) (u : Fin k → X) (v : Fin l → X)
    (i : Fin d) :
    glue h u v i = if hi : (i : ℕ) < k then u ⟨i, hi⟩ else v ⟨i - k, by omega⟩ := by
  unfold glue
  rw [append_apply]
  rfl

namespace ABP

variable {X K : Type*} [Semiring K] {d : ℕ} (A : ABP X K d)

/-- `A.fwd k u a` is the sum, over all paths from the source to the node `a` of layer `k`, of
the product of the coefficients of the letters of `u` along the path (computed layer by
layer). -/
def fwd : ∀ k, (Fin k → X) → A.V k → K
  | 0, _, a => if a = A.s then 1 else 0
  | k + 1, u, b => ∑ a, fwd k (Fin.init u) a * A.E k a b (u (Fin.last k))

/-- `A.bwd k l a v c` is the sum, over all paths from the node `a` of layer `k` to the node
`c` of layer `k + l`, of the product of the coefficients of the letters of `v` along the
path. -/
def bwd (k : ℕ) : ∀ l, A.V k → (Fin l → X) → A.V (k + l) → K
  | 0, a, _, b => if a = b then 1 else 0
  | l + 1, a, v, c => ∑ b, bwd k l a (Fin.init v) b * A.E (k + l) b c (v (Fin.last l))

/-- The coefficient of the word `w` in the polynomial computed by `A`. -/
def eval (w : Fin d → X) : K := A.fwd d w A.t

/-- `A` computes the homogeneous noncommutative polynomial with coefficient function `f`. -/
def Computes (f : (Fin d → X) → K) : Prop := ∀ w, A.eval w = f w

/-- The width of `A` at layer `k`: the number of nodes of that layer. -/
def width (k : ℕ) : ℕ := Fintype.card (A.V k)

/-- The size of `A`: the total number of nodes in the layers `0, …, d`. -/
def size : ℕ := ∑ k ∈ range (d + 1), A.width k

theorem fwd_zero (u : Fin 0 → X) (a : A.V 0) : A.fwd 0 u a = if a = A.s then 1 else 0 := rfl

theorem fwd_succ (k : ℕ) (u : Fin (k + 1) → X) (b : A.V (k + 1)) :
    A.fwd (k + 1) u b = ∑ a, A.fwd k (Fin.init u) a * A.E k a b (u (Fin.last k)) := rfl

/-- **Cutting a program at layer `k`.** The weight of the paths reading `u ++ v` from the
source to `c` is the sum over the middle node `a` of (paths to `a` reading `u`) times (paths
from `a` to `c` reading `v`). -/
theorem fwd_append (k : ℕ) : ∀ (l : ℕ) (u : Fin k → X) (v : Fin l → X) (c : A.V (k + l)),
    A.fwd (k + l) (Fin.append u v) c = ∑ a, A.fwd k u a * A.bwd k l a v c
  | 0, u, v, c => by
    have hu : (Fin.append u v : Fin k → X) = u := by
      funext i
      exact Fin.append_left u v i
    change A.fwd k (Fin.append u v) c = ∑ a, A.fwd k u a * (if a = c then 1 else 0)
    rw [hu]
    simp
  | l + 1, u, v, c => by
    have hv : @Fin.append k (l + 1) X u v =
        Fin.snoc (α := fun _ => X) (Fin.append u (Fin.init v)) (v (Fin.last l)) := by
      rw [← Fin.append_snoc, Fin.snoc_init_self]
    change ∑ b, A.fwd (k + l) (Fin.init (@Fin.append k (l + 1) X u v)) b *
        A.E (k + l) b c (@Fin.append k (l + 1) X u v (Fin.last (k + l))) =
      ∑ a, A.fwd k u a * ∑ b, A.bwd k l a (Fin.init v) b * A.E (k + l) b c (v (Fin.last l))
    rw [hv, Fin.init_snoc, Fin.snoc_last]
    simp_rw [fwd_append k l u (Fin.init v), Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end ABP

/-! ## Part 1: Nisan's rank lower bound -/

section Nisan

variable {X K : Type*} [Fintype X] [Field K] {d : ℕ}

/-- The prefix/suffix coefficient matrix `M_k f` of a homogeneous noncommutative polynomial `f`
of degree `d = k + l`: rows are words `u` of length `k`, columns are words `v` of length `l`,
and the entry is the coefficient of the word `u ++ v`. -/
def partialMatrix {k l : ℕ} (h : k + l = d) (f : (Fin d → X) → K) :
    Matrix (Fin k → X) (Fin l → X) K :=
  Matrix.of fun u v => f (glue h u v)

/-- If an ABP computes `f`, then `M_k f` factors through the nodes of layer `k`. -/
theorem partialMatrix_eq_mul (A : ABP X K d) {f : (Fin d → X) → K} (hA : A.Computes f)
    {k l : ℕ} (h : k + l = d) :
    ∃ (L : Matrix (Fin k → X) (A.V k) K) (R : Matrix (A.V k) (Fin l → X) K),
      partialMatrix h f = L * R := by
  subst h
  refine ⟨Matrix.of fun u a => A.fwd k u a, Matrix.of fun a v => A.bwd k l a v A.t, ?_⟩
  ext u v
  rw [Matrix.mul_apply]
  change f (glue rfl u v) = ∑ a, A.fwd k u a * A.bwd k l a v A.t
  rw [← hA, ← A.fwd_append k l u v A.t]
  rfl

/-- **Nisan's theorem.** If an ABP computes `f`, then its width at layer `k` is at least the
rank of the prefix/suffix coefficient matrix `M_k f`. -/
theorem rank_partialMatrix_le_width (A : ABP X K d) {f : (Fin d → X) → K} (hA : A.Computes f)
    {k l : ℕ} (h : k + l = d) : (partialMatrix h f).rank ≤ A.width k := by
  obtain ⟨L, R, hLR⟩ := partialMatrix_eq_mul A hA h
  rw [hLR]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

/-- The width of a layer `k ≤ d` is at most the size. -/
theorem ABP.width_le_size {X K : Type*} {d : ℕ} (A : ABP X K d) {k : ℕ} (hk : k ≤ d) :
    A.width k ≤ A.size :=
  Finset.single_le_sum (f := fun k => A.width k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- **Nisan's theorem, size form.** If an ABP computes `f`, then its number of nodes is at
least the sum over `k = 0, …, d` of the ranks of the matrices `M_k f`. -/
theorem sum_rank_partialMatrix_le_size (A : ABP X K d) {f : (Fin d → X) → K}
    (hA : A.Computes f) :
    ∑ k : Fin (d + 1), (partialMatrix (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)) f).rank ≤
      A.size := by
  rw [ABP.size, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun k _ => rank_partialMatrix_le_width A hA _

/-- A matrix with a diagonal submatrix (rows and columns chosen by `r` and `c`) whose diagonal
entries are all nonzero has rank at least the size of that submatrix. -/
theorem card_le_rank_of_submatrix_eq_diagonal {m n ι : Type*} [Finite n] [Fintype ι]
    [DecidableEq ι] (M : Matrix m n K) (r : ι → m) (c : ι → n) (w : ι → K)
    (hw : ∀ i, w i ≠ 0) (h : M.submatrix r c = Matrix.diagonal w) :
    Fintype.card ι ≤ M.rank := by
  classical
  calc Fintype.card ι = Fintype.card {i // w i ≠ 0} :=
        (Fintype.card_congr (Equiv.subtypeUnivEquiv hw)).symm
    _ = (Matrix.diagonal w).rank := (Matrix.rank_diagonal w).symm
    _ = (M.submatrix r c).rank := by rw [h]
    _ ≤ M.rank := Matrix.rank_submatrix_le M r c

end Nisan

/-! ## Part 2: the palindrome polynomial -/

section Palindrome

variable {X K : Type*}

theorem glue_left {k l d : ℕ} (h : k + l = d) (u : Fin k → X) (v : Fin l → X) (i : Fin d)
    (hi : (i : ℕ) < k) : glue h u v i = u ⟨i, hi⟩ := by
  rw [glue_apply]
  simp [hi]

theorem glue_right {k l d : ℕ} (h : k + l = d) (u : Fin k → X) (v : Fin l → X) (i : Fin d)
    (hi : k ≤ (i : ℕ)) : glue h u v i = v ⟨i - k, by omega⟩ := by
  rw [glue_apply]
  simp [Nat.not_lt.mpr hi]

/-- The palindrome polynomial of degree `2 * d`: the sum of all words `w` that read the same
backwards, i.e. coefficient `1` if `w (2 * d - 1 - i) = w i` for all `i`, and `0` otherwise. -/
def pal (X K : Type*) [DecidableEq X] [Zero K] [One K] (d : ℕ) : (Fin (2 * d) → X) → K :=
  fun w => if ∀ i, w (Fin.rev i) = w i then 1 else 0

/-- Reversing a word, as a bijection of the words of length `d`. -/
def revWord (X : Type*) (d : ℕ) : (Fin d → X) ≃ (Fin d → X) where
  toFun u := u ∘ Fin.rev
  invFun u := u ∘ Fin.rev
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

/-- The word `u ++ v` with `|u| = |v| = d` is a palindrome exactly when `v` is `u` reversed. -/
theorem glue_palindrome_iff (d : ℕ) (u v : Fin d → X) :
    (∀ i, glue (two_mul d).symm u v (Fin.rev i) = glue (two_mul d).symm u v i) ↔
      revWord X d u = v := by
  constructor
  · intro hp
    funext j
    have h1 := hp ⟨d + j, by omega⟩
    rw [glue_left _ _ _ _ (by simp [Fin.val_rev]; omega), glue_right _ _ _ _ (by simp)] at h1
    change u (Fin.rev j) = v j
    convert h1 using 2 <;> exact Fin.ext (by simp [Fin.val_rev]; omega)
  · rintro rfl i
    by_cases hi : (i : ℕ) < d
    · rw [glue_right _ _ _ _ (by simp [Fin.val_rev]; omega), glue_left _ _ _ _ hi]
      change u (Fin.rev _) = u _
      congr 1
      exact Fin.ext (by simp [Fin.val_rev]; omega)
    · rw [glue_left _ _ _ _ (by simp [Fin.val_rev]; omega), glue_right _ _ _ _ (by omega)]
      change u _ = u (Fin.rev _)
      congr 1
      exact Fin.ext (by simp [Fin.val_rev]; omega)

variable [Fintype X] [DecidableEq X] [Field K]

/-- The middle coefficient matrix of the palindrome polynomial is a permutation matrix. -/
theorem partialMatrix_pal (d : ℕ) :
    partialMatrix (two_mul d).symm (pal X K d) =
      (1 : Matrix (Fin d → X) (Fin d → X) K).submatrix (revWord X d) (Equiv.refl _) := by
  ext u v
  simp only [partialMatrix, pal, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.refl_apply, glue_palindrome_iff]

/-- The middle coefficient matrix of the palindrome polynomial has full rank `|X| ^ d`. -/
theorem rank_partialMatrix_pal (d : ℕ) :
    (partialMatrix (two_mul d).symm (pal X K d)).rank = Fintype.card X ^ d := by
  rw [partialMatrix_pal, Matrix.rank_submatrix, Matrix.rank_one]
  simp

/-- **Palindromes need exponential width.** Every ABP computing the palindrome polynomial of
degree `2 * d` over the variables `X` has at least `|X| ^ d` nodes in the middle layer `d`. -/
theorem pal_width (d : ℕ) (A : ABP X K (2 * d)) (hA : A.Computes (pal X K d)) :
    Fintype.card X ^ d ≤ A.width d := by
  rw [← rank_partialMatrix_pal (K := K) d]
  exact rank_partialMatrix_le_width A hA _

/-- Every ABP computing the palindrome polynomial has at least `|X| ^ d` nodes. -/
theorem pal_size (d : ℕ) (A : ABP X K (2 * d)) (hA : A.Computes (pal X K d)) :
    Fintype.card X ^ d ≤ A.size :=
  (pal_width d A hA).trans (A.width_le_size (by omega))

/-- Two variables: every ABP for the palindrome polynomial of degree `2 * d` over `{0, 1}` has
at least `2 ^ d` nodes in the middle layer. -/
theorem pal_width_two (d : ℕ) (A : ABP (Fin 2) K (2 * d)) (hA : A.Computes (pal (Fin 2) K d)) :
    2 ^ d ≤ A.width d := by
  simpa using pal_width d A hA

end Palindrome

/-! ## Part 5: a sanity check, the polynomial `(∑ x, x) ^ d` -/

section Ones

variable {X K : Type*}

/-- The ABP with one node per layer and every edge labelled `∑ x, x`. -/
def onesABP (X K : Type*) [One K] (d : ℕ) : ABP X K d where
  V := fun _ => Unit
  E := fun _ _ _ _ => 1
  s := ()
  t := ()

theorem onesABP_fwd [Semiring K] (d : ℕ) :
    ∀ (k : ℕ) (u : Fin k → X) (a : Unit), (onesABP X K d).fwd k u a = 1
  | 0, _, _ => rfl
  | k + 1, u, a => by
    change ∑ b : Unit, (onesABP X K d).fwd k (Fin.init u) b * 1 = 1
    simp [onesABP_fwd d k]

/-- The one-node-per-layer program computes `(∑ x, x) ^ d`, all of whose coefficients are `1`. -/
theorem onesABP_computes [Semiring K] (d : ℕ) : (onesABP X K d).Computes fun _ => 1 :=
  fun w => onesABP_fwd d d w ()

theorem onesABP_width [One K] (d k : ℕ) : (onesABP X K d).width k = 1 := rfl

theorem onesABP_size [One K] (d : ℕ) : (onesABP X K d).size = d + 1 := by
  simp [ABP.size, onesABP_width]

/-- All prefix/suffix matrices of `(∑ x, x) ^ d` have rank exactly `1`, so Nisan's bound is
attained by `onesABP`. -/
theorem rank_partialMatrix_ones [Fintype X] [Nonempty X] [Field K] {d k l : ℕ}
    (h : k + l = d) : (partialMatrix h fun _ : Fin d → X => (1 : K)).rank = 1 := by
  apply le_antisymm
  · exact rank_partialMatrix_le_width (onesABP X K d) (onesABP_computes d) h
  · have := card_le_rank_of_submatrix_eq_diagonal
      (partialMatrix h fun _ : Fin d → X => (1 : K))
      (fun _ : Unit => fun _ => Classical.arbitrary X)
      (fun _ : Unit => fun _ => Classical.arbitrary X) (fun _ => 1) (fun _ => one_ne_zero)
      (by ext i j; simp [partialMatrix])
    simpa using this

end Ones

end PvsNP.NcABP
