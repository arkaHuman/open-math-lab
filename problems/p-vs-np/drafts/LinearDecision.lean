import Mathlib

/-!
# Linear decision trees and element distinctness (Dobkin–Lipton)

A *linear decision tree* on inputs `x : Fin n → ℚ` asks, at each inner node, whether
`∑ i, c i * x i ≤ b` for a rational vector `c` and a rational threshold `b`, and branches on
the answer; leaves carry a Boolean answer.  This is a restricted, real-number-style model of
computation.

## Main results

* `LTree.path_segment` (convexity of leaf sets): if `x` and `y` follow the same root-to-leaf
  path, so does every point `(1 - t) • x + t • y` with `0 ≤ t ≤ 1`.
* `LTree.card_le_leaves_of_separated`: if `N` accepted points are pairwise *separated*
  (some point of the segment between any two of them is rejected), then the tree has at
  least `N` leaves, hence `N ≤ 2 ^ depth`.
* `LTree.factorial_le_leaves_of_decides`: any problem containing the `n!` points
  `i ↦ σ i` (for permutations `σ`) and containing no point with two equal coordinates needs
  `n!` leaves.
* `LTree.distinctness_factorial_le_leaves`, `LTree.distinctness_lower_bound`,
  `LTree.distinctness_lower_bound_clog`, `LTree.distinctness_lower_bound_log`: a linear
  decision tree deciding element distinctness has `n! ≤ leaves ≤ 2 ^ depth`, so
  `⌈log₂ n!⌉ ≤ depth` and `(n / 2) * ⌊log₂ (n / 2)⌋ ≤ depth`.
* `LTree.gap_lower_bound`: the same bound for the problem "all pairwise gaps are `≥ 1`".
* `exists_distinctness_tree`: an explicit tree of depth at most `n * (n - 1)` decides element
  distinctness (so the hypotheses of the lower bound are satisfiable).

## Idea

Along a segment every linear test is monotone, so two inputs that reach the same leaf keep
all points of the segment between them in that leaf (and the leaf's answer is constant).
For permutations `σ ≠ τ` there are `i, j` with `σ i < σ j` but `τ i > τ j`; by the
intermediate value property of the affine function `t ↦ z_t i - z_t j` there is a rational
`t ∈ [0, 1]` where coordinates `i` and `j` of `z_t = (1 - t) • σ + t • τ` coincide, so `z_t`
is rejected.  Hence the `n!` permutation points reach pairwise different leaves.

## What is NOT proved

Only linear tests over `ℚ` are treated.  Ben-Or's bound for algebraic decision trees
(polynomial tests, via Milnor–Thom) is not proved, nor is any `O(n log n)` upper bound by
sorting.  Nothing here concerns Turing machines, uniform computation, or P versus NP.
-/

namespace PvsNP.LinDT

open Finset Function

variable {n : ℕ}

/-- The value `∑ i, c i * x i` of the linear form `c` at the point `x`. -/
def lin (c x : Fin n → ℚ) : ℚ := ∑ i, c i * x i

/-- A linear form is affine along segments. -/
theorem lin_segment (c x y : Fin n → ℚ) (t : ℚ) :
    lin c ((1 - t) • x + t • y) = (1 - t) * lin c x + t * lin c y := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Linear decision trees on `n` rational inputs: a node tests `∑ i, c i * x i ≤ b`, going to
`yes` if the test holds and to `no` otherwise. -/
inductive LTree (n : ℕ) : Type
  | leaf (b : Bool)
  | node (c : Fin n → ℚ) (b : ℚ) (yes no : LTree n)

namespace LTree

/-- The answer of the tree on input `x`. -/
def eval : LTree n → (Fin n → ℚ) → Bool
  | leaf b, _ => b
  | node c b yes no, x => if lin c x ≤ b then yes.eval x else no.eval x

/-- The depth: the largest number of tests on a root-to-leaf path. -/
def depth : LTree n → ℕ
  | leaf _ => 0
  | node _ _ yes no => max yes.depth no.depth + 1

/-- The number of leaves. -/
def leaves : LTree n → ℕ
  | leaf _ => 1
  | node _ _ yes no => yes.leaves + no.leaves

/-- The sequence of test outcomes along the computation on `x` (it names the leaf reached). -/
def path : LTree n → (Fin n → ℚ) → List Bool
  | leaf _, _ => []
  | node c b yes no, x => if lin c x ≤ b then true :: yes.path x else false :: no.path x

/-- The set of all root-to-leaf paths. -/
def paths : LTree n → Finset (List Bool)
  | leaf _ => {[]}
  | node _ _ yes no => yes.paths.image (List.cons true) ∪ no.paths.image (List.cons false)

/-- A binary tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_le_two_pow_depth (T : LTree n) : T.leaves ≤ 2 ^ T.depth := by
  induction T with
  | leaf => simp [leaves, depth]
  | node c b yes no ihy ihn =>
    simp only [leaves, depth, pow_succ]
    have h1 : 2 ^ yes.depth ≤ 2 ^ max yes.depth no.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ no.depth ≤ 2 ^ max yes.depth no.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- There are at most as many paths as leaves. -/
theorem card_paths_le (T : LTree n) : #T.paths ≤ T.leaves := by
  induction T with
  | leaf => simp [paths, leaves]
  | node c b yes no ihy ihn =>
    simp only [paths, leaves]
    exact (card_union_le _ _).trans (add_le_add (card_image_le.trans ihy)
      (card_image_le.trans ihn))

/-- The path of every input is one of the paths of the tree. -/
theorem path_mem_paths (T : LTree n) (x : Fin n → ℚ) : T.path x ∈ T.paths := by
  induction T with
  | leaf => simp [path, paths]
  | node c b yes no ihy ihn =>
    simp only [path, paths]
    split_ifs
    · exact mem_union_left _ (mem_image_of_mem _ ihy)
    · exact mem_union_right _ (mem_image_of_mem _ ihn)

/-- Inputs with the same path get the same answer. -/
theorem eval_eq_of_path_eq (T : LTree n) {x y : Fin n → ℚ} (h : T.path x = T.path y) :
    T.eval x = T.eval y := by
  induction T with
  | leaf => rfl
  | node c b yes no ihy ihn =>
    simp only [path, eval] at h ⊢
    split_ifs at h ⊢ with hx hy hy
    · exact ihy (List.cons.inj h).2
    · simp at h
    · simp at h
    · exact ihn (List.cons.inj h).2

/-- **Leaf sets are convex.**  If `x` and `y` follow the same path, then so does every point
of the segment between them. -/
theorem path_segment (T : LTree n) {x y : Fin n → ℚ} (h : T.path x = T.path y) {t : ℚ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : T.path ((1 - t) • x + t • y) = T.path x := by
  induction T with
  | leaf => rfl
  | node c b yes no ihy ihn =>
    simp only [path] at h ⊢
    rw [lin_segment]
    by_cases hx : lin c x ≤ b <;> by_cases hy : lin c y ≤ b <;>
      simp only [hx, hy, ↓reduceIte, List.cons.injEq, true_and, reduceCtorEq,
        false_and] at h ⊢
    · have hz : (1 - t) * lin c x + t * lin c y ≤ b := by
        nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1),
          mul_le_mul_of_nonneg_left hy h0]
      simp only [hz, ↓reduceIte, List.cons.injEq, true_and]
      exact ihy h
    · have hz : ¬ (1 - t) * lin c x + t * lin c y ≤ b := by
        rw [not_le] at hx hy
        rcases h1.lt_or_eq with h1 | h1
        · nlinarith [mul_lt_mul_of_pos_left hx (sub_pos.2 h1),
            mul_le_mul_of_nonneg_left hy.le h0]
        · subst h1; simpa using hy
      simp only [hz, ↓reduceIte, List.cons.injEq, true_and]
      exact ihn h

/-- Along a segment between two inputs with the same path the answer is constant. -/
theorem eval_segment (T : LTree n) {x y : Fin n → ℚ} (h : T.path x = T.path y) {t : ℚ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : T.eval ((1 - t) • x + t • y) = T.eval x :=
  T.eval_eq_of_path_eq (T.path_segment h h0 h1)

/-- **Separated accepted points need many leaves.**  If the points `P i` are accepted and for
`i ≠ j` some point of the segment from `P i` to `P j` is rejected, then the tree has at least
`card ι` leaves. -/
theorem card_le_leaves_of_separated {ι : Type*} [Fintype ι] (T : LTree n)
    (P : ι → Fin n → ℚ) (hacc : ∀ i, T.eval (P i) = true)
    (hsep : ∀ i j, i ≠ j → ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ T.eval ((1 - t) • P i + t • P j) = false) :
    Fintype.card ι ≤ T.leaves := by
  classical
  refine le_trans ?_ T.card_paths_le
  rw [← card_univ]
  refine card_le_card_of_injOn (fun i => T.path (P i)) (fun i _ => T.path_mem_paths _) ?_
  intro i _ j _ hij
  by_contra hne
  obtain ⟨t, h0, h1, ht⟩ := hsep i j hne
  rw [T.eval_segment hij h0 h1, hacc i] at ht
  exact Bool.noConfusion ht

/-- The separation bound in terms of depth: `card ι ≤ 2 ^ depth`. -/
theorem card_le_two_pow_depth_of_separated {ι : Type*} [Fintype ι] (T : LTree n)
    (P : ι → Fin n → ℚ) (hacc : ∀ i, T.eval (P i) = true)
    (hsep : ∀ i j, i ≠ j → ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ T.eval ((1 - t) • P i + t • P j) = false) :
    Fintype.card ι ≤ 2 ^ T.depth :=
  (T.card_le_leaves_of_separated P hacc hsep).trans T.leaves_le_two_pow_depth

end LTree

/-! ### Permutation points -/

/-- The point `i ↦ σ i` of `ℚⁿ` attached to a permutation `σ`. -/
def permPt (σ : Equiv.Perm (Fin n)) : Fin n → ℚ := fun i => ((σ i : ℕ) : ℚ)

/-- Permutation points have pairwise distinct coordinates. -/
theorem permPt_injective (σ : Equiv.Perm (Fin n)) : Injective (permPt σ) := by
  intro i j h
  have h' : ((σ i : ℕ) : ℚ) = ((σ j : ℕ) : ℚ) := h
  exact σ.injective (Fin.val_injective (by exact_mod_cast h'))

/-- A strictly monotone map from `Fin n` to itself is the identity. -/
theorem strictMono_fin_eq_self {f : Fin n → Fin n} (hf : StrictMono f) (k : Fin n) : f k = k :=
  le_antisymm hf.apply_le hf.le_apply

/-- Two different permutations order some pair of positions oppositely. -/
theorem exists_inversion {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    ∃ i j, σ i < σ j ∧ τ j < τ i := by
  by_contra hno
  push Not at hno
  apply h
  have hmono : StrictMono (fun k => τ (σ.symm k)) := by
    intro a b hab
    have h1 := hno (σ.symm a) (σ.symm b) (by simpa using hab)
    have h2 : τ (σ.symm a) ≠ τ (σ.symm b) := by
      intro he
      have := σ.symm.injective (τ.injective he)
      subst this
      exact lt_irrefl _ hab
    exact lt_of_le_of_ne h1 h2
  ext k
  have := strictMono_fin_eq_self hmono (σ k)
  simp only [Equiv.symm_apply_apply] at this
  rw [this]

/-- Between two different permutation points there is a point with two equal coordinates. -/
theorem exists_collision {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ¬ Injective ((1 - t) • permPt σ + t • permPt τ) := by
  obtain ⟨i, j, hσ, hτ⟩ := exists_inversion h
  set a : ℚ := permPt σ i - permPt σ j with ha
  set b : ℚ := permPt τ i - permPt τ j with hb
  have ha' : a < 0 := by
    have : ((σ i : ℕ) : ℚ) < ((σ j : ℕ) : ℚ) := by exact_mod_cast hσ
    simp only [ha, permPt]; linarith
  have hb' : 0 < b := by
    have : ((τ j : ℕ) : ℚ) < ((τ i : ℕ) : ℚ) := by exact_mod_cast hτ
    simp only [hb, permPt]; linarith
  have hab : a - b < 0 := by linarith
  refine ⟨a / (a - b), div_nonneg_of_nonpos ha'.le hab.le, (div_le_one_of_neg hab).2 (by linarith),
    fun hinj => ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hσ
  apply hij
  apply hinj
  have ht : a / (a - b) * (a - b) = a := div_mul_cancel₀ a hab.ne
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-1 : ℚ) * ht + ha - (a / (a - b)) * ha + (a / (a - b)) * hb

namespace LTree

/-- **The general `n!` bound.**  If a tree decides a set `S` of inputs that contains all
permutation points and no input with two equal coordinates, then it has at least `n!`
leaves. -/
theorem factorial_le_leaves_of_decides (T : LTree n) (S : Set (Fin n → ℚ))
    (hT : ∀ x, T.eval x = true ↔ x ∈ S) (hperm : ∀ σ, permPt σ ∈ S)
    (hcoll : ∀ x, ¬ Injective x → x ∉ S) : n.factorial ≤ T.leaves := by
  have h := T.card_le_leaves_of_separated permPt (fun σ => (hT _).2 (hperm σ)) ?_
  · rwa [Fintype.card_perm, Fintype.card_fin] at h
  intro σ τ hne
  obtain ⟨t, h0, h1, ht⟩ := exists_collision hne
  refine ⟨t, h0, h1, ?_⟩
  rw [← Bool.not_eq_true, hT]
  exact hcoll _ ht

/-- **Element distinctness needs `n!` leaves** (Dobkin–Lipton). -/
theorem distinctness_factorial_le_leaves (T : LTree n)
    (hT : ∀ x, T.eval x = true ↔ Injective x) : n.factorial ≤ T.leaves :=
  T.factorial_le_leaves_of_decides {x | Injective x} hT permPt_injective fun _ h => h

/-- **Element distinctness lower bound**: `n! ≤ 2 ^ depth`. -/
theorem distinctness_lower_bound (T : LTree n)
    (hT : ∀ x, T.eval x = true ↔ Injective x) : n.factorial ≤ 2 ^ T.depth :=
  (T.distinctness_factorial_le_leaves hT).trans T.leaves_le_two_pow_depth

/-- The same with the rounded-up logarithm: `⌈log₂ n!⌉ ≤ depth`. -/
theorem distinctness_lower_bound_clog (T : LTree n)
    (hT : ∀ x, T.eval x = true ↔ Injective x) : Nat.clog 2 n.factorial ≤ T.depth :=
  Nat.clog_le_of_le_pow (T.distinctness_lower_bound hT)

end LTree

/-- `(n / 2) ^ (n / 2) ≤ n!`. -/
theorem half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ n.factorial := by
  rcases Nat.eq_zero_or_pos (n / 2) with h | h
  · rw [h, pow_zero]
    exact Nat.factorial_pos n
  · calc (n / 2) ^ (n / 2) ≤ (n / 2) ^ (n - n / 2) := Nat.pow_le_pow_right h (by omega)
      _ ≤ (n / 2).factorial * (n / 2) ^ (n - n / 2) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self n 2)

/-- From `n! ≤ 2 ^ d` follows `(n / 2) * ⌊log₂ (n / 2)⌋ ≤ d`. -/
theorem half_log_le_of_factorial_le {d : ℕ} (h : n.factorial ≤ 2 ^ d) :
    n / 2 * Nat.log 2 (n / 2) ≤ d := by
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
  · simp [h0]
  · have h₁ : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 h0.ne'
    have h₂ : 2 ^ (n / 2 * Nat.log 2 (n / 2)) ≤ 2 ^ d := by
      rw [mul_comm, pow_mul]
      exact (Nat.pow_le_pow_left h₁ _).trans ((half_pow_half_le_factorial n).trans h)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h₂

namespace LTree

/-- **Element distinctness needs depth `(n / 2) * ⌊log₂ (n / 2)⌋`**, i.e. `Ω(n log n)`. -/
theorem distinctness_lower_bound_log (T : LTree n)
    (hT : ∀ x, T.eval x = true ↔ Injective x) : n / 2 * Nat.log 2 (n / 2) ≤ T.depth :=
  half_log_le_of_factorial_le (T.distinctness_lower_bound hT)

end LTree

/-! ### All gaps at least one -/

/-- The inputs whose coordinates are pairwise at distance at least `1`. -/
def GapSet (n : ℕ) : Set (Fin n → ℚ) := {x | ∀ i j, i ≠ j → 1 ≤ |x i - x j|}

theorem permPt_mem_gapSet (σ : Equiv.Perm (Fin n)) : permPt σ ∈ GapSet n := by
  intro i j hij
  have hne : (σ i : ℕ) ≠ (σ j : ℕ) := fun h => hij (σ.injective (Fin.val_injective h))
  simp only [permPt]
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((σ i : ℕ) : ℚ) + 1 ≤ ((σ j : ℕ) : ℚ) := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : ((σ j : ℕ) : ℚ) + 1 ≤ ((σ i : ℕ) : ℚ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem not_mem_gapSet_of_not_injective {x : Fin n → ℚ} (hx : ¬ Injective x) :
    x ∉ GapSet n := by
  intro hg
  apply hx
  intro i j hij
  by_contra hne
  have := hg i j hne
  rw [hij, sub_self, abs_zero] at this
  norm_num at this

namespace LTree

/-- **The gap problem needs `n!` leaves and depth `⌈log₂ n!⌉`.**  A tree accepting exactly the
inputs with all pairwise gaps `≥ 1` satisfies `n! ≤ leaves ≤ 2 ^ depth`. -/
theorem gap_lower_bound (T : LTree n) (hT : ∀ x, T.eval x = true ↔ x ∈ GapSet n) :
    n.factorial ≤ T.leaves ∧ n.factorial ≤ 2 ^ T.depth := by
  have h := T.factorial_le_leaves_of_decides (GapSet n) hT permPt_mem_gapSet
    fun _ hx => not_mem_gapSet_of_not_injective hx
  exact ⟨h, h.trans T.leaves_le_two_pow_depth⟩

end LTree

/-! ### An explicit quadratic tree for element distinctness -/

/-- The linear form `x ↦ x i - x j`. -/
def diff (i j : Fin n) : Fin n → ℚ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

theorem lin_diff (i j : Fin n) (x : Fin n → ℚ) : lin (diff i j) x = x i - x j := by
  simp [lin, diff, sub_mul, sum_sub_distrib]

/-- For every pair `(i, j)` in the list, test `x i - x j ≤ 0` and `x j - x i ≤ 0`; reject as
soon as both hold. -/
def pairTree : List (Fin n × Fin n) → LTree n
  | [] => .leaf true
  | p :: ps => .node (diff p.1 p.2) 0 (.node (diff p.2 p.1) 0 (.leaf false) (pairTree ps))
      (pairTree ps)

theorem eval_pairTree (ps : List (Fin n × Fin n)) (x : Fin n → ℚ) :
    (pairTree ps).eval x = true ↔ ∀ p ∈ ps, x p.1 ≠ x p.2 := by
  induction ps with
  | nil => simp [pairTree, LTree.eval]
  | cons p ps ih =>
    simp only [pairTree, LTree.eval, lin_diff, List.mem_cons, forall_eq_or_imp]
    split_ifs with h1 h2
    · simp only [false_iff, not_and]
      intro hne
      exact absurd (by linarith) hne
    · rw [ih]; exact ⟨fun h => ⟨fun he => h2 (by linarith), h⟩, fun h => h.2⟩
    · rw [ih]; exact ⟨fun h => ⟨fun he => h1 (by linarith), h⟩, fun h => h.2⟩

theorem depth_pairTree (ps : List (Fin n × Fin n)) : (pairTree ps).depth ≤ 2 * ps.length := by
  induction ps with
  | nil => simp [pairTree, LTree.depth]
  | cons p ps ih =>
    simp only [pairTree, LTree.depth, List.length_cons]
    omega

/-- The ordered pairs `(i, j)` with `i < j`. -/
def ltPairs (n : ℕ) : Finset (Fin n × Fin n) := {p ∈ univ ×ˢ univ | p.1 < p.2}

/-- The quadratic tree deciding element distinctness. -/
noncomputable def distinctTree (n : ℕ) : LTree n := pairTree (ltPairs n).toList

theorem eval_distinctTree (x : Fin n → ℚ) :
    (distinctTree n).eval x = true ↔ Injective x := by
  rw [distinctTree, eval_pairTree]
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact h (i, j) (by simp [ltPairs, hl]) hij
    · exact h (j, i) (by simp [ltPairs, hl]) hij.symm
  · intro hinj p hp he
    have hp' : p.1 < p.2 := by simpa [ltPairs] using hp
    exact hp'.ne (hinj he)

theorem depth_distinctTree : (distinctTree n).depth ≤ n * (n - 1) := by
  have h := depth_pairTree (ltPairs n).toList
  rw [length_toList, ltPairs, card_product_filter_lt, card_univ, Fintype.card_fin,
    Nat.two_mul_choose_two] at h
  exact h

/-- **An explicit upper bound**: some linear decision tree of depth at most `n * (n - 1)`
decides element distinctness. -/
theorem exists_distinctness_tree :
    ∃ T : LTree n, (∀ x, T.eval x = true ↔ Injective x) ∧ T.depth ≤ n * (n - 1) :=
  ⟨distinctTree n, eval_distinctTree, depth_distinctTree⟩

end PvsNP.LinDT
