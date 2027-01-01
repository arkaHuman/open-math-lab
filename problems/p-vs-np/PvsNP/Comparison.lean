import Mathlib

/-!
# Tight bounds in the comparison model: sorting, maximum, minimum and maximum, second largest

A *comparison tree* `CTree n α` reads its `n` input values only through comparisons
`a i < a j` and outputs an element of `α`.  Inputs are injective sequences `a : Fin n → ℕ`
(pairwise different values; every linear order on `Fin n` arises in this way).
`CTree.eval t a` is the output on `a`, `CTree.depth t` is the worst-case number of
comparisons, `CTree.leaves t` is the number of leaves.  A problem is a predicate on trees that
constrains the output on every injective input: `Sorts`, `FindsMax`, `FindsMinMax`,
`FindsSecond`.

Each lower bound below holds for every comparison tree that solves the problem (redundant
comparisons and comparisons of an element with itself are allowed), not only for a particular
algorithm.  Each upper bound is an explicit tree.

## Main results

* **Sorting.**  `factorial_le_leaves_of_sorts`: a tree that sorts has at least `n!` leaves.
  `sorting_lower_bound`: `n ! ≤ 2 ^ depth`.  `sorting_lower_bound_clog`: `⌈log₂ n!⌉ ≤ depth`.
  `sorting_lower_bound_pow`, `sorting_lower_bound_log`: `(n / 2) ^ (n / 2) ≤ 2 ^ depth` and
  `(n / 2) * ⌊log₂ (n / 2)⌋ ≤ depth`.  `sorting_lower_bound_perm`: the same for trees whose
  output is an `Equiv.Perm (Fin n)`.  `sorting_upper_bound`: merge sort is a sorting tree with
  `depth ≤ n * ⌈log₂ n⌉`.
* **Maximum.**  `max_lower_bound`: `n - 1 ≤ depth`.  `max_upper_bound`: for `n ≥ 1` some tree
  has `depth = n - 1`.
* **Minimum and maximum** (Pohl).  `minMax_lower_bound`: `3 * n ≤ 2 * depth + 4`, and
  `minMax_lower_bound_ceil`: `⌈3n/2⌉ - 2 ≤ depth`.  `minMax_upper_bound`: for `n ≥ 1` some tree
  has `depth = ⌈3n/2⌉ - 2`.
* **Second largest** (Kislitsyn).  `second_lower_bound`: `n + ⌈log₂ n⌉ ≤ depth + 2`.
  `second_upper_bound`: for `n ≥ 2` the knockout tournament has
  `depth = n + ⌈log₂ n⌉ - 2`.

## Ideas of the proofs

* *Counting leaves.*  The output only depends on the leaf that is reached
  (`CTree.eval_mem_outs`), a tree of depth `d` has at most `2 ^ d` leaves
  (`CTree.leaves_le_two_pow_depth`), and on the input `σ⁻¹` a sorting tree must output `σ`
  (`Sorts.eval_symm`), so all `n!` permutations occur as outputs.
* *Path stability.*  `CTree.path t a` lists the comparisons made on the input `a` as pairs
  (smaller, larger).  An input that satisfies the same strict inequalities follows the same
  path (`CTree.path_eval_eq_of_preserve`).  So an element that never lost can be raised above
  all others (`eval_raise`) and an element that never won can be lowered below all others
  (`eval_lower`) without changing the output.
* *Maximum.*  Every element except the output must have lost a comparison (otherwise raise
  it), and a comparison has only one loser.
* *The adversary* (`adversary_choice`).  Before a comparison between `i` and `j` is answered,
  the adversary may raise one of them above everything, provided it never lost; all earlier
  answers stay valid.  So it can choose the winner freely if neither lost before.
* *Minimum and maximum* (`adversary`).  Let `W`, `L` be the sets of elements that have won resp.
  lost so far and `info W L = |W| + |L| + |W ∩ L|`; this is `3n - 2Φ` for Pohl's potential
  `Φ = (3/2)|untouched| + |only won| + |only lost|` (`info_add_potential`).  The adversary
  keeps the growth of `info` at most `2` per comparison (`info_insert_le`), and a correct tree
  must end with `|W| ≥ n - 1`, `|L| ≥ n - 1`, `|W ∩ L| ≥ n - 2`.
* *Second largest* (`adversary_second`).  The potential `pot`, the sum of
  `2 ^ (number of elements beaten by x)` over the elements `x` that never lost, does not
  decrease if the adversary lets the element win that has beaten more.  It starts at `n`, and
  at the end only the maximum `m` never lost, so `m` has beaten at least `log₂ n` elements.
  Every element other than `m` and the output must also lose against an element other than `m`
  (`FindsSecond.exists_path`), which gives `n - 2` further comparisons.

## What is not proved

These are tight bounds in the comparison (decision tree) model, a restricted model where
lower bounds are easy to prove.  They do not bound Turing machines or circuits, and they say
nothing about P versus NP.  Also not in this file: the exact worst-case complexity of sorting
(the bounds `⌈log₂ n!⌉` and `n * ⌈log₂ n⌉` differ), average-case or randomized comparison
trees, and selection of the median or of the `k`-th largest element for `k ≥ 3`.
-/

namespace PvsNP.Comparison

open Finset
open Function (Injective)

/-- A comparison tree on `n` input values with outputs in `α`.  An inner node `node i j lt ge`
compares the inputs number `i` and `j` and continues in `lt` if `a i < a j` and in `ge`
otherwise. -/
inductive CTree (n : ℕ) (α : Type) where
  | leaf (out : α) : CTree n α
  | node (i j : Fin n) (lt ge : CTree n α) : CTree n α

namespace CTree

variable {n : ℕ} {α β : Type}

/-! ## The model -/

/-- The output of the tree on the input `a`. -/
def eval : CTree n α → (Fin n → ℕ) → α
  | leaf out, _ => out
  | node i j lt ge, a => if a i < a j then lt.eval a else ge.eval a

/-- The worst-case number of comparisons. -/
def depth : CTree n α → ℕ
  | leaf _ => 0
  | node _ _ lt ge => max lt.depth ge.depth + 1

/-- The number of leaves. -/
def leaves : CTree n α → ℕ
  | leaf _ => 1
  | node _ _ lt ge => lt.leaves + ge.leaves

/-- The list of the outputs at the leaves, from left to right. -/
def outs : CTree n α → List α
  | leaf out => [out]
  | node _ _ lt ge => lt.outs ++ ge.outs

/-- Apply a function to every output. -/
def map (f : α → β) : CTree n α → CTree n β
  | leaf out => leaf (f out)
  | node i j lt ge => node i j (lt.map f) (ge.map f)

/-- Run a tree and then, depending on its output, a second tree. -/
def bind : CTree n α → (α → CTree n β) → CTree n β
  | leaf out, f => f out
  | node i j lt ge, f => node i j (lt.bind f) (ge.bind f)

/-- The strict comparisons made on the input `a`, each recorded as `(loser, winner)`, that is
`(smaller, larger)`.  A comparison of two equal values (for injective `a`: of an element with
itself) is not recorded. -/
def path : CTree n α → (Fin n → ℕ) → List (Fin n × Fin n)
  | leaf _, _ => []
  | node i j lt ge, a =>
      if a i < a j then (i, j) :: lt.path a
      else if a j < a i then (j, i) :: ge.path a
      else ge.path a

/-- The elements that were the smaller one in some comparison made on the input `a`. -/
def losers (t : CTree n α) (a : Fin n → ℕ) : Finset (Fin n) :=
  ((t.path a).map Prod.fst).toFinset

/-- The elements that were the larger one in some comparison made on the input `a`. -/
def winners (t : CTree n α) (a : Fin n → ℕ) : Finset (Fin n) :=
  ((t.path a).map Prod.snd).toFinset

@[simp] theorem eval_map (f : α → β) (t : CTree n α) (a : Fin n → ℕ) :
    (t.map f).eval a = f (t.eval a) := by
  induction t with
  | leaf out => rfl
  | node i j lt ge ih₁ ih₂ => simp only [map, eval, ih₁, ih₂]; split_ifs <;> rfl

@[simp] theorem depth_map (f : α → β) (t : CTree n α) : (t.map f).depth = t.depth := by
  induction t with
  | leaf out => rfl
  | node i j lt ge ih₁ ih₂ => simp only [map, depth, ih₁, ih₂]

@[simp] theorem leaves_map (f : α → β) (t : CTree n α) : (t.map f).leaves = t.leaves := by
  induction t with
  | leaf out => rfl
  | node i j lt ge ih₁ ih₂ => simp only [map, leaves, ih₁, ih₂]

@[simp] theorem eval_bind (t : CTree n α) (f : α → CTree n β) (a : Fin n → ℕ) :
    (t.bind f).eval a = (f (t.eval a)).eval a := by
  induction t with
  | leaf out => rfl
  | node i j lt ge ih₁ ih₂ => simp only [bind, eval, ih₁, ih₂]; split_ifs <;> rfl

/-- The depth of `t.bind f` is at most the depth of `t` plus a bound for all the `f o`. -/
theorem depth_bind_le (t : CTree n α) (f : α → CTree n β) (d : ℕ) (hd : ∀ o, (f o).depth ≤ d) :
    (t.bind f).depth ≤ t.depth + d := by
  induction t with
  | leaf out => simpa [bind, depth] using hd out
  | node i j lt ge ih₁ ih₂ => simp only [bind, depth]; omega

/-- A binary tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_le_two_pow_depth (t : CTree n α) : t.leaves ≤ 2 ^ t.depth := by
  induction t with
  | leaf out => simp [leaves, depth]
  | node i j lt ge ih₁ ih₂ =>
    simp only [leaves, depth]
    have h₁ : 2 ^ lt.depth ≤ 2 ^ max lt.depth ge.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h₂ : 2 ^ ge.depth ≤ 2 ^ max lt.depth ge.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega

theorem length_outs (t : CTree n α) : t.outs.length = t.leaves := by
  induction t with
  | leaf out => rfl
  | node i j lt ge ih₁ ih₂ => simp [outs, leaves, ih₁, ih₂]

/-- The output is the label of one of the leaves. -/
theorem eval_mem_outs (t : CTree n α) (a : Fin n → ℕ) : t.eval a ∈ t.outs := by
  induction t with
  | leaf out => simp [eval, outs]
  | node i j lt ge ih₁ ih₂ =>
    simp only [eval, outs, List.mem_append]
    split_ifs
    · exact Or.inl ih₁
    · exact Or.inr ih₂

/-- A tree has at least as many leaves as it has different outputs. -/
theorem card_le_leaves [DecidableEq α] (t : CTree n α) (s : Finset α)
    (hs : ∀ o ∈ s, ∃ a, t.eval a = o) : #s ≤ t.leaves := by
  have hsub : s ⊆ t.outs.toFinset := by
    intro o ho
    obtain ⟨a, rfl⟩ := hs o ho
    exact List.mem_toFinset.mpr (t.eval_mem_outs a)
  calc #s ≤ #t.outs.toFinset := card_le_card hsub
    _ ≤ t.outs.length := List.toFinset_card_le _
    _ = t.leaves := t.length_outs

/-- **Information-theoretic bound.**  A tree that produces `k` different outputs has depth at
least `⌈log₂ k⌉`. -/
theorem clog_card_le_depth [DecidableEq α] (t : CTree n α) (s : Finset α)
    (hs : ∀ o ∈ s, ∃ a, t.eval a = o) : Nat.clog 2 #s ≤ t.depth :=
  Nat.clog_le_of_le_pow ((t.card_le_leaves s hs).trans t.leaves_le_two_pow_depth)

/-! ## The comparisons made on one input -/

theorem length_path_le (t : CTree n α) (a : Fin n → ℕ) : (t.path a).length ≤ t.depth := by
  induction t with
  | leaf out => simp [path, depth]
  | node i j lt ge ih₁ ih₂ =>
    simp only [path, depth]
    split_ifs <;> first | (simp only [List.length_cons]; omega) | omega

/-- Every recorded comparison `(l, w)` satisfies `a l < a w`. -/
theorem path_lt (t : CTree n α) (a : Fin n → ℕ) : ∀ p ∈ t.path a, a p.1 < a p.2 := by
  induction t with
  | leaf out => simp [path]
  | node i j lt ge ih₁ ih₂ =>
    intro p hp
    simp only [path] at hp
    split_ifs at hp with h₁ h₂
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h₁
      · exact ih₁ p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h₂
      · exact ih₂ p hp
    · exact ih₂ p hp

/-- **Path stability.**  If `a` is injective and `a'` satisfies all strict inequalities that
were recorded on the path of `a`, then `a'` follows the same path and gets the same output. -/
theorem path_eval_eq_of_preserve (t : CTree n α) {a a' : Fin n → ℕ} (ha : Injective a)
    (h : ∀ p ∈ t.path a, a' p.1 < a' p.2) : t.path a' = t.path a ∧ t.eval a' = t.eval a := by
  induction t with
  | leaf out => simp [path, eval]
  | node i j lt ge ih₁ ih₂ =>
    by_cases h₁ : a i < a j
    · have hp : (node i j lt ge).path a = (i, j) :: lt.path a := by simp [path, h₁]
      rw [hp] at h
      have h' : a' i < a' j := h (i, j) (by simp)
      obtain ⟨e₁, e₂⟩ := ih₁ (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp [path, eval, h₁, h', e₁, e₂]
    · by_cases h₂ : a j < a i
      · have hp : (node i j lt ge).path a = (j, i) :: ge.path a := by simp [path, h₁, h₂]
        rw [hp] at h
        have h' : a' j < a' i := h (j, i) (by simp)
        have h'' : ¬ a' i < a' j := by omega
        obtain ⟨e₁, e₂⟩ := ih₂ (fun p hp => h p (List.mem_cons_of_mem _ hp))
        simp [path, eval, h₁, h₂, h', h'', e₁, e₂]
      · have hij : i = j := ha (by omega)
        subst hij
        have hp : (node i i lt ge).path a = ge.path a := by simp [path]
        rw [hp] at h
        obtain ⟨e₁, e₂⟩ := ih₂ h
        simp [path, eval, e₁, e₂]

theorem mem_losers {t : CTree n α} {a : Fin n → ℕ} {x : Fin n} :
    x ∈ t.losers a ↔ ∃ w, (x, w) ∈ t.path a := by
  simp [losers]

theorem mem_winners {t : CTree n α} {a : Fin n → ℕ} {x : Fin n} :
    x ∈ t.winners a ↔ ∃ l, (l, x) ∈ t.path a := by
  simp [winners]

theorem card_losers_le (t : CTree n α) (a : Fin n → ℕ) : #(t.losers a) ≤ t.depth :=
  (List.toFinset_card_le _).trans (by simpa using t.length_path_le a)

theorem card_winners_le (t : CTree n α) (a : Fin n → ℕ) : #(t.winners a) ≤ t.depth :=
  (List.toFinset_card_le _).trans (by simpa using t.length_path_le a)

end CTree

open CTree

variable {n : ℕ} {α : Type}

/-! ## Changing one value of an input -/

/-- Make the value at `x` larger than all values of `a`, and keep the other values. -/
def raise (a : Fin n → ℕ) (x : Fin n) : Fin n → ℕ :=
  fun y => if y = x then (∑ z, a z) + 1 else a y

/-- Make the value at `x` smaller than all other values, and keep the order of the others. -/
def lower (a : Fin n → ℕ) (x : Fin n) : Fin n → ℕ :=
  fun y => if y = x then 0 else a y + 1

theorem raise_of_ne (a : Fin n → ℕ) {x y : Fin n} (h : y ≠ x) : raise a x y = a y := by
  simp [raise, h]

theorem lt_raise_self (a : Fin n → ℕ) (x y : Fin n) : a y < raise a x x := by
  have : a y ≤ ∑ z, a z := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)
  simp only [raise, ite_true]
  omega

theorem le_raise (a : Fin n → ℕ) (x y : Fin n) : a y ≤ raise a x y := by
  by_cases h : y = x
  · subst h; exact (lt_raise_self a y y).le
  · rw [raise_of_ne a h]

theorem raise_injective {a : Fin n → ℕ} (ha : Injective a) (x : Fin n) :
    Injective (raise a x) := by
  intro y z h
  by_cases hy : y = x <;> by_cases hz : z = x
  · rw [hy, hz]
  · rw [hy, raise_of_ne a hz] at h
    exact absurd h (lt_raise_self a x z).ne'
  · rw [hz, raise_of_ne a hy] at h
    exact absurd h (lt_raise_self a x y).ne
  · rw [raise_of_ne a hy, raise_of_ne a hz] at h
    exact ha h

theorem lower_self (a : Fin n → ℕ) (x : Fin n) : lower a x x = 0 := by
  simp [lower]

theorem lower_of_ne (a : Fin n → ℕ) {x y : Fin n} (h : y ≠ x) : lower a x y = a y + 1 := by
  simp [lower, h]

theorem lower_le (a : Fin n → ℕ) (x y : Fin n) : lower a x y ≤ a y + 1 := by
  by_cases h : y = x
  · subst h; simp [lower_self]
  · rw [lower_of_ne a h]

theorem lower_injective {a : Fin n → ℕ} (ha : Injective a) (x : Fin n) :
    Injective (lower a x) := by
  intro y z h
  by_cases hy : y = x <;> by_cases hz : z = x
  · rw [hy, hz]
  · rw [hy, lower_self, lower_of_ne a hz] at h
    omega
  · rw [hz, lower_self, lower_of_ne a hy] at h
    omega
  · rw [lower_of_ne a hy, lower_of_ne a hz] at h
    exact ha (by omega)

theorem raise_le_top (a : Fin n → ℕ) (x y : Fin n) : raise a x y ≤ raise a x x := by
  by_cases h : y = x
  · rw [h]
  · rw [raise_of_ne a h]
    exact (lt_raise_self a x y).le

/-- Raising an element that lost no comparison changes neither the path nor the output. -/
theorem eval_raise (t : CTree n α) {a : Fin n → ℕ} (ha : Injective a) {x : Fin n}
    (hx : x ∉ t.losers a) : t.eval (raise a x) = t.eval a := by
  refine (t.path_eval_eq_of_preserve ha fun p hp => ?_).2
  have hp1 : p.1 ≠ x := by
    rintro rfl
    exact hx (mem_losers.mpr ⟨p.2, hp⟩)
  rw [raise_of_ne a hp1]
  exact (t.path_lt a p hp).trans_le (le_raise a x p.2)

/-- Lowering an element that won no comparison changes neither the path nor the output. -/
theorem eval_lower (t : CTree n α) {a : Fin n → ℕ} (ha : Injective a) {x : Fin n}
    (hx : x ∉ t.winners a) : t.eval (lower a x) = t.eval a := by
  refine (t.path_eval_eq_of_preserve ha fun p hp => ?_).2
  have hp2 : p.2 ≠ x := by
    rintro rfl
    exact hx (mem_winners.mpr ⟨p.1, hp⟩)
  rw [lower_of_ne a hp2]
  have := t.path_lt a p hp
  have := lower_le a x p.1
  omega

/-- **The adversary may choose.**  Given the current input `a`, the set `L` of elements that
have lost so far, a comparison between `i ≠ j` and any proposition `P`, the adversary changes
the input (by raising an element that never lost) so that all inequalities `a l < a w` with
`l ∈ L` survive and: either `i` loses and (`i` lost before, or `j` never lost and `P`), or `j`
loses and (`j` lost before, or `i` never lost and `¬ P`). -/
theorem adversary_choice (L : Finset (Fin n)) {a : Fin n → ℕ} (ha : Injective a)
    {i j : Fin n} (hij : i ≠ j) (P : Prop) :
    ∃ a₁ : Fin n → ℕ, Injective a₁ ∧ (∀ l ∈ L, ∀ w, a l < a w → a₁ l < a₁ w) ∧
      ((a₁ i < a₁ j ∧ (i ∈ L ∨ (j ∉ L ∧ P))) ∨ (a₁ j < a₁ i ∧ (j ∈ L ∨ (i ∉ L ∧ ¬ P)))) := by
  have hraise : ∀ x, x ∉ L → ∀ l ∈ L, ∀ w, a l < a w → raise a x l < raise a x w := by
    intro x hx l hl w hlw
    have hne : l ≠ x := fun h => hx (h ▸ hl)
    rw [raise_of_ne a hne]
    exact hlw.trans_le (le_raise a x w)
  have htop : ∀ x y : Fin n, y ≠ x → raise a x y < raise a x x := by
    intro x y hxy
    rw [raise_of_ne a hxy]
    exact lt_raise_self a x y
  by_cases hi : i ∈ L
  · by_cases hj : j ∈ L
    · refine ⟨a, ha, fun _ _ _ h => h, ?_⟩
      rcases lt_or_gt_of_ne (ha.ne hij) with h | h
      · exact Or.inl ⟨h, Or.inl hi⟩
      · exact Or.inr ⟨h, Or.inl hj⟩
    · exact ⟨raise a j, raise_injective ha j, hraise j hj, Or.inl ⟨htop j i hij, Or.inl hi⟩⟩
  · by_cases hj : j ∈ L
    · exact ⟨raise a i, raise_injective ha i, hraise i hi,
        Or.inr ⟨htop i j hij.symm, Or.inl hj⟩⟩
    · by_cases hP : P
      · exact ⟨raise a j, raise_injective ha j, hraise j hj,
          Or.inl ⟨htop j i hij, Or.inr ⟨hj, hP⟩⟩⟩
      · exact ⟨raise a i, raise_injective ha i, hraise i hi,
          Or.inr ⟨htop i j hij.symm, Or.inr ⟨hi, hP⟩⟩⟩

/-! ## Part 1: sorting -/

/-- The tree sorts: on every injective input `a` the output `out : Fin n → Fin n` lists the
indices in increasing order of their values, that is `a (out 0) < a (out 1) < ...`. -/
def Sorts (t : CTree n (Fin n → Fin n)) : Prop :=
  ∀ a : Fin n → ℕ, Injective a → StrictMono (a ∘ t.eval a)

/-- A strictly monotone map from `Fin n` to itself is the identity. -/
theorem strictMono_fin_eq_self {f : Fin n → Fin n} (hf : StrictMono f) (k : Fin n) : f k = k :=
  le_antisymm hf.apply_le hf.le_apply

/-- A sorting tree outputs every permutation: on the input `σ⁻¹` the output is `σ`. -/
theorem Sorts.eval_symm {t : CTree n (Fin n → Fin n)} (ht : Sorts t) (σ : Equiv.Perm (Fin n)) :
    t.eval (fun i => ((σ.symm i : Fin n) : ℕ)) = σ := by
  set a : Fin n → ℕ := fun i => ((σ.symm i : Fin n) : ℕ) with ha
  have hinj : Injective a := fun x y h => σ.symm.injective (Fin.val_injective h)
  have hmono : StrictMono (fun k => σ.symm (t.eval a k)) := fun x y hxy => ht a hinj hxy
  funext k
  exact σ.symm_apply_eq.mp (strictMono_fin_eq_self hmono k)

/-- **Sorting needs `n!` leaves.**  A comparison tree that sorts `n` values has at least `n!`
leaves. -/
theorem factorial_le_leaves_of_sorts {t : CTree n (Fin n → Fin n)} (ht : Sorts t) :
    n.factorial ≤ t.leaves := by
  classical
  have hcard : #((univ : Finset (Equiv.Perm (Fin n))).image
      (fun σ : Equiv.Perm (Fin n) => (⇑σ : Fin n → Fin n))) = n.factorial := by
    rw [card_image_of_injective _ DFunLike.coe_injective, card_univ, Fintype.card_perm,
      Fintype.card_fin]
  rw [← hcard]
  refine t.card_le_leaves _ fun o ho => ?_
  obtain ⟨σ, -, rfl⟩ := mem_image.mp ho
  exact ⟨_, ht.eval_symm σ⟩

/-- **Lower bound for sorting.**  A comparison tree that sorts `n` values makes at least
`log₂ (n!)` comparisons in the worst case: `n! ≤ 2 ^ depth`. -/
theorem sorting_lower_bound {t : CTree n (Fin n → Fin n)} (ht : Sorts t) :
    n.factorial ≤ 2 ^ t.depth :=
  (factorial_le_leaves_of_sorts ht).trans t.leaves_le_two_pow_depth

/-- The same bound with the rounded-up logarithm: `⌈log₂ (n!)⌉ ≤ depth`. -/
theorem sorting_lower_bound_clog {t : CTree n (Fin n → Fin n)} (ht : Sorts t) :
    Nat.clog 2 n.factorial ≤ t.depth :=
  Nat.clog_le_of_le_pow (sorting_lower_bound ht)

/-- `(n / 2) ^ (n / 2) ≤ n!`. -/
theorem half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ n.factorial := by
  rcases Nat.eq_zero_or_pos (n / 2) with h | h
  · rw [h, pow_zero]
    exact Nat.factorial_pos n
  · calc (n / 2) ^ (n / 2) ≤ (n / 2) ^ (n - n / 2) := Nat.pow_le_pow_right h (by omega)
      _ ≤ (n / 2).factorial * (n / 2) ^ (n - n / 2) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self n 2)

/-- An explicit form of the sorting bound without factorials:
`(n / 2) ^ (n / 2) ≤ 2 ^ depth`. -/
theorem sorting_lower_bound_pow {t : CTree n (Fin n → Fin n)} (ht : Sorts t) :
    (n / 2) ^ (n / 2) ≤ 2 ^ t.depth :=
  (half_pow_half_le_factorial n).trans (sorting_lower_bound ht)

/-- An explicit form of the sorting bound: `(n / 2) * ⌊log₂ (n / 2)⌋ ≤ depth`. -/
theorem sorting_lower_bound_log {t : CTree n (Fin n → Fin n)} (ht : Sorts t) :
    n / 2 * Nat.log 2 (n / 2) ≤ t.depth := by
  rcases Nat.eq_zero_or_pos (n / 2) with h | h
  · simp [h]
  · have h₁ : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 h.ne'
    have h₂ : 2 ^ (n / 2 * Nat.log 2 (n / 2)) ≤ 2 ^ t.depth := by
      rw [mul_comm, pow_mul]
      exact (Nat.pow_le_pow_left h₁ _).trans (sorting_lower_bound_pow ht)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h₂

/-- The version for trees whose output is a permutation `out : Equiv.Perm (Fin n)` with
`a ∘ out` strictly increasing. -/
theorem sorting_lower_bound_perm (t : CTree n (Equiv.Perm (Fin n)))
    (ht : ∀ a : Fin n → ℕ, Injective a → StrictMono (a ∘ t.eval a)) :
    n.factorial ≤ 2 ^ t.depth := by
  have h : Sorts (t.map fun σ : Equiv.Perm (Fin n) => (⇑σ : Fin n → Fin n)) := by
    intro a ha
    rw [eval_map]
    exact ht a ha
  simpa using sorting_lower_bound h

/-! ## Part 1, upper bound: merge sort -/

/-- The list is sorted by the values of `a` (weakly increasing). -/
def SortedBy (a : Fin n → ℕ) (l : List (Fin n)) : Prop :=
  l.Pairwise fun i j => a i ≤ a j

/-- Merge two lists that are sorted by value, with at most `f` comparisons.  The result is
sorted if `f` is at least the total length. -/
def mergeTree : ℕ → List (Fin n) → List (Fin n) → CTree n (List (Fin n))
  | 0, l₁, l₂ => leaf (l₁ ++ l₂)
  | _ + 1, [], l₂ => leaf l₂
  | _ + 1, x :: l₁, [] => leaf (x :: l₁)
  | f + 1, x :: l₁, y :: l₂ =>
      node y x ((mergeTree f (x :: l₁) l₂).map (y :: ·))
        ((mergeTree f l₁ (y :: l₂)).map (x :: ·))

theorem depth_mergeTree_le : ∀ (f : ℕ) (l₁ l₂ : List (Fin n)), (mergeTree f l₁ l₂).depth ≤ f
  | 0, l₁, l₂ => by simp [mergeTree, depth]
  | f + 1, [], l₂ => by simp [mergeTree, depth]
  | f + 1, x :: l₁, [] => by simp [mergeTree, depth]
  | f + 1, x :: l₁, y :: l₂ => by
      have h₁ := depth_mergeTree_le f (x :: l₁) l₂
      have h₂ := depth_mergeTree_le f l₁ (y :: l₂)
      simp only [mergeTree, depth, depth_map]
      omega

theorem mergeTree_perm (a : Fin n → ℕ) : ∀ (f : ℕ) (l₁ l₂ : List (Fin n)),
    ((mergeTree f l₁ l₂).eval a).Perm (l₁ ++ l₂)
  | 0, l₁, l₂ => by simp [mergeTree, CTree.eval]
  | f + 1, [], l₂ => by simp [mergeTree, CTree.eval]
  | f + 1, x :: l₁, [] => by simp [mergeTree, CTree.eval]
  | f + 1, x :: l₁, y :: l₂ => by
      simp only [mergeTree, CTree.eval, eval_map]
      split_ifs
      · exact ((mergeTree_perm a f (x :: l₁) l₂).cons y).trans List.perm_middle.symm
      · exact (mergeTree_perm a f l₁ (y :: l₂)).cons x

theorem mergeTree_sorted (a : Fin n → ℕ) : ∀ (f : ℕ) (l₁ l₂ : List (Fin n)),
    l₁.length + l₂.length ≤ f → SortedBy a l₁ → SortedBy a l₂ →
    SortedBy a ((mergeTree f l₁ l₂).eval a)
  | 0, l₁, l₂, h, _, _ => by
      have e₁ : l₁ = [] := List.length_eq_zero_iff.mp (by omega)
      have e₂ : l₂ = [] := List.length_eq_zero_iff.mp (by omega)
      subst e₁ e₂
      simp [mergeTree, CTree.eval, SortedBy]
  | f + 1, [], l₂, _, _, h₂ => by simpa [mergeTree, CTree.eval] using h₂
  | f + 1, x :: l₁, [], _, h₁, _ => by simpa [mergeTree, CTree.eval] using h₁
  | f + 1, x :: l₁, y :: l₂, h, h₁, h₂ => by
      simp only [List.length_cons] at h
      simp only [mergeTree, CTree.eval, eval_map]
      split_ifs with hyx
      · have hr := mergeTree_sorted a f (x :: l₁) l₂ (by simp only [List.length_cons]; omega)
          h₁ h₂.of_cons
        have hp := mergeTree_perm a f (x :: l₁) l₂
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hr⟩
        rcases List.mem_append.mp (hp.mem_iff.mp hz) with hz | hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact hyx.le
          · exact hyx.le.trans ((List.pairwise_cons.mp h₁).1 z hz)
        · exact (List.pairwise_cons.mp h₂).1 z hz
      · have hr := mergeTree_sorted a f l₁ (y :: l₂) (by simp only [List.length_cons]; omega)
          h₁.of_cons h₂
        have hp := mergeTree_perm a f l₁ (y :: l₂)
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hr⟩
        rcases List.mem_append.mp (hp.mem_iff.mp hz) with hz | hz
        · exact (List.pairwise_cons.mp h₁).1 z hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact not_lt.mp hyx
          · exact (not_lt.mp hyx).trans ((List.pairwise_cons.mp h₂).1 z hz)

/-- Merge sort with `F` levels of halving: sort both halves, then merge. -/
def sortTree : ℕ → List (Fin n) → CTree n (List (Fin n))
  | 0, l => leaf l
  | F + 1, l =>
      (sortTree F (l.take (l.length / 2))).bind fun r₁ =>
        (sortTree F (l.drop (l.length / 2))).bind fun r₂ => mergeTree l.length r₁ r₂

theorem depth_sortTree_le : ∀ (F : ℕ) (l : List (Fin n)), (sortTree F l).depth ≤ F * l.length
  | 0, l => by simp [sortTree, depth]
  | F + 1, l => by
      have h₁ := depth_sortTree_le F (l.take (l.length / 2))
      have h₂ := depth_sortTree_le F (l.drop (l.length / 2))
      have hlen : (l.take (l.length / 2)).length + (l.drop (l.length / 2)).length = l.length := by
        rw [← List.length_append, List.take_append_drop]
      have h₃ := depth_bind_le (sortTree F (l.take (l.length / 2)))
        (fun r₁ => (sortTree F (l.drop (l.length / 2))).bind fun r₂ => mergeTree l.length r₁ r₂)
        (F * (l.drop (l.length / 2)).length + l.length)
        (fun r₁ => (depth_bind_le _ _ _ fun r₂ => depth_mergeTree_le _ _ _).trans
          (Nat.add_le_add_right h₂ _))
      calc (sortTree (F + 1) l).depth
          ≤ (sortTree F (l.take (l.length / 2))).depth
            + (F * (l.drop (l.length / 2)).length + l.length) := h₃
        _ ≤ F * (l.take (l.length / 2)).length
            + (F * (l.drop (l.length / 2)).length + l.length) := Nat.add_le_add_right h₁ _
        _ = F * ((l.take (l.length / 2)).length + (l.drop (l.length / 2)).length)
            + l.length := by ring
        _ = (F + 1) * l.length := by rw [hlen]; ring

theorem sortTree_perm (a : Fin n → ℕ) : ∀ (F : ℕ) (l : List (Fin n)),
    ((sortTree F l).eval a).Perm l
  | 0, l => by simp [sortTree, CTree.eval]
  | F + 1, l => by
      simp only [sortTree, eval_bind]
      refine (mergeTree_perm a _ _ _).trans ?_
      have := (sortTree_perm a F (l.take (l.length / 2))).append
        (sortTree_perm a F (l.drop (l.length / 2)))
      rwa [List.take_append_drop] at this

theorem sortTree_sorted (a : Fin n → ℕ) : ∀ (F : ℕ) (l : List (Fin n)), l.length ≤ 2 ^ F →
    SortedBy a ((sortTree F l).eval a)
  | 0, [], _ => by simp [sortTree, CTree.eval, SortedBy]
  | 0, [x], _ => by simp [sortTree, CTree.eval, SortedBy]
  | 0, x :: y :: l, h => by simp at h
  | F + 1, l, h => by
      simp only [sortTree, eval_bind]
      have h₁ := sortTree_perm a F (l.take (l.length / 2))
      have h₂ := sortTree_perm a F (l.drop (l.length / 2))
      rw [pow_succ] at h
      refine mergeTree_sorted a _ _ _ ?_ (sortTree_sorted a F _ ?_) (sortTree_sorted a F _ ?_)
      · rw [h₁.length_eq, h₂.length_eq, ← List.length_append, List.take_append_drop]
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega

/-- The merge sort tree on `n` values; the output `out k` is the index of the `k`-th smallest
value. -/
def mergeSortTree (n : ℕ) : CTree n (Fin n → Fin n) :=
  (sortTree (Nat.clog 2 n) (List.finRange n)).map fun l k => l.getD k k

theorem sorts_mergeSortTree (n : ℕ) : Sorts (mergeSortTree n) := by
  intro a ha
  have hperm := sortTree_perm a (Nat.clog 2 n) (List.finRange n)
  have hsorted : SortedBy a ((sortTree (Nat.clog 2 n) (List.finRange n)).eval a) :=
    sortTree_sorted a _ _ (by rw [List.length_finRange]; exact Nat.le_pow_clog (by norm_num) n)
  have hnodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hlen := hperm.length_eq
  rw [List.length_finRange] at hlen
  simp only [mergeSortTree, eval_map]
  generalize (sortTree (Nat.clog 2 n) (List.finRange n)).eval a = r at hsorted hnodup hlen
  intro k k' hkk'
  have hk : (k : ℕ) < r.length := by rw [hlen]; exact k.isLt
  have hk' : (k' : ℕ) < r.length := by rw [hlen]; exact k'.isLt
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
  have hle : a r[(k : ℕ)] ≤ a r[(k' : ℕ)] := List.pairwise_iff_getElem.mp hsorted _ _ hk hk' hkk'
  refine lt_of_le_of_ne hle fun h => ?_
  have := hnodup.getElem_inj_iff.mp (ha h)
  exact absurd (Fin.ext this) hkk'.ne

theorem depth_mergeSortTree_le (n : ℕ) : (mergeSortTree n).depth ≤ n * Nat.clog 2 n := by
  have := depth_sortTree_le (Nat.clog 2 n) (List.finRange n)
  rw [List.length_finRange] at this
  rw [mergeSortTree, depth_map, mul_comm]
  exact this

/-- **Upper bound for sorting.**  Merge sort is a comparison tree that sorts `n` values with
at most `n * ⌈log₂ n⌉` comparisons. -/
theorem sorting_upper_bound (n : ℕ) :
    ∃ t : CTree n (Fin n → Fin n), Sorts t ∧ t.depth ≤ n * Nat.clog 2 n :=
  ⟨mergeSortTree n, sorts_mergeSortTree n, depth_mergeSortTree_le n⟩

/-! ## Part 2: the maximum -/

/-- The tree finds the maximum: on every injective input the output is the index of the
largest value. -/
def FindsMax (t : CTree n (Fin n)) : Prop :=
  ∀ a : Fin n → ℕ, Injective a → ∀ i, a i ≤ a (t.eval a)

/-- If a tree finds the maximum, every element except the output lost a comparison. -/
theorem FindsMax.mem_losers {t : CTree n (Fin n)} (ht : FindsMax t) {a : Fin n → ℕ}
    (ha : Injective a) {x : Fin n} (hx : x ≠ t.eval a) : x ∈ t.losers a := by
  by_contra hx'
  have h := ht (raise a x) (raise_injective ha x) x
  rw [eval_raise t ha hx', raise_of_ne a (Ne.symm hx)] at h
  exact absurd (lt_raise_self a x (t.eval a)) (not_lt.mpr h)

/-- **Lower bound for the maximum.**  A comparison tree that finds the maximum of `n` values
makes at least `n - 1` comparisons in the worst case. -/
theorem max_lower_bound {t : CTree n (Fin n)} (ht : FindsMax t) : n - 1 ≤ t.depth := by
  have ha : Injective (fun i : Fin n => (i : ℕ)) := Fin.val_injective
  have hsub : univ.erase (t.eval fun i : Fin n => (i : ℕ)) ⊆ t.losers fun i : Fin n => (i : ℕ) :=
    fun x hx => ht.mem_losers ha (ne_of_mem_erase hx)
  calc n - 1 = #(univ.erase (t.eval fun i : Fin n => (i : ℕ))) := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    _ ≤ #(t.losers fun i : Fin n => (i : ℕ)) := card_le_card hsub
    _ ≤ t.depth := t.card_losers_le _

/-- Scan the list `xs`, keeping the index of the largest value seen so far, starting with
`c`.  One comparison per element of `xs`. -/
def maxList : Fin n → List (Fin n) → CTree n (Fin n)
  | c, [] => leaf c
  | c, x :: xs => node c x (maxList x xs) (maxList c xs)

theorem depth_maxList (xs : List (Fin n)) : ∀ c, (maxList c xs).depth = xs.length := by
  induction xs with
  | nil => intro c; rfl
  | cons x xs ih => intro c; simp [maxList, depth, ih]

theorem maxList_spec (a : Fin n → ℕ) (xs : List (Fin n)) : ∀ c,
    a c ≤ a ((maxList c xs).eval a) ∧ ∀ x ∈ xs, a x ≤ a ((maxList c xs).eval a) := by
  induction xs with
  | nil => intro c; simp [maxList, eval]
  | cons x xs ih =>
    intro c
    simp only [maxList, eval]
    split_ifs with h
    · obtain ⟨h₁, h₂⟩ := ih x
      refine ⟨by omega, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h₁
      · exact h₂ y hy
    · obtain ⟨h₁, h₂⟩ := ih c
      refine ⟨h₁, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact h₂ y hy

/-- The obvious tree for the maximum of `n + 1` values, with `n` comparisons. -/
def maxTree (n : ℕ) : CTree (n + 1) (Fin (n + 1)) :=
  maxList 0 ((List.finRange n).map Fin.succ)

theorem findsMax_maxTree (n : ℕ) : FindsMax (maxTree n) := by
  intro a _ i
  obtain ⟨h₁, h₂⟩ := maxList_spec a ((List.finRange n).map Fin.succ) 0
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact h₁
  · exact h₂ _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

theorem depth_maxTree (n : ℕ) : (maxTree n).depth = n := by
  simp [maxTree, depth_maxList]

/-- **Upper bound for the maximum.**  For `n ≥ 1` there is a comparison tree that finds the
maximum of `n` values with exactly `n - 1` comparisons, so `max_lower_bound` is tight. -/
theorem max_upper_bound (hn : 0 < n) : ∃ t : CTree n (Fin n), FindsMax t ∧ t.depth = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨maxTree m, findsMax_maxTree m, depth_maxTree m⟩

/-! ## Part 3: minimum and maximum together -/

/-- The tree finds the minimum and the maximum: on every injective input the output is the
pair (index of the smallest value, index of the largest value). -/
def FindsMinMax (t : CTree n (Fin n × Fin n)) : Prop :=
  ∀ a : Fin n → ℕ, Injective a → ∀ i, a (t.eval a).1 ≤ a i ∧ a i ≤ a (t.eval a).2

/-- If a tree finds minimum and maximum, every element except the maximum lost a comparison. -/
theorem FindsMinMax.mem_losers {t : CTree n (Fin n × Fin n)} (ht : FindsMinMax t)
    {a : Fin n → ℕ} (ha : Injective a) {x : Fin n} (hx : x ≠ (t.eval a).2) :
    x ∈ t.losers a := by
  by_contra hx'
  have h := (ht (raise a x) (raise_injective ha x) x).2
  rw [eval_raise t ha hx', raise_of_ne a (Ne.symm hx)] at h
  exact absurd (lt_raise_self a x (t.eval a).2) (not_lt.mpr h)

/-- If a tree finds minimum and maximum, every element except the minimum won a comparison. -/
theorem FindsMinMax.mem_winners {t : CTree n (Fin n × Fin n)} (ht : FindsMinMax t)
    {a : Fin n → ℕ} (ha : Injective a) {x : Fin n} (hx : x ≠ (t.eval a).1) :
    x ∈ t.winners a := by
  by_contra hx'
  have h := (ht (lower a x) (lower_injective ha x) x).1
  rw [eval_lower t ha hx', lower_self, lower_of_ne a (Ne.symm hx)] at h
  omega

/-- The information collected when the elements of `W` have won and those of `L` have lost
some comparison: `|W| + |L| + |W ∩ L|`.  It is `0` at the start and must reach `3n - 4`. -/
def info (W L : Finset (Fin n)) : ℕ := #W + #L + #(W ∩ L)

/-- The relation with Pohl's potential `Φ = (3/2)|U| + |W \ L| + |L \ W|`, where `U` is the
set of untouched elements: `info W L = 3n - 2Φ`. -/
theorem info_add_potential (W L : Finset (Fin n)) :
    info W L + (3 * #(W ∪ L)ᶜ + 2 * #(W \ L) + 2 * #(L \ W)) = 3 * n := by
  have h₁ := card_union_add_card_inter W L
  have h₂ := card_sdiff_add_card_inter W L
  have h₃ := card_sdiff_add_card_inter L W
  have h₄ := card_add_card_compl (W ∪ L)
  rw [inter_comm L W] at h₃
  rw [Fintype.card_fin] at h₄
  unfold info
  omega

/-- The outcome "`w` wins against `l`" is cheap in the state `(W, L)`: it adds at most `2` to
`info`. -/
def Cheap (W L : Finset (Fin n)) (w l : Fin n) : Prop :=
  w ∈ W ∨ l ∈ L ∨ (w ∉ L ∧ l ∉ W)

theorem info_insert_le {W L : Finset (Fin n)} {w l : Fin n} (hwl : w ≠ l)
    (h : Cheap W L w l) : info (insert w W) (insert l L) ≤ info W L + 2 := by
  unfold info
  rcases h with h | h | ⟨h₁, h₂⟩
  · rw [insert_eq_of_mem h]
    have c₁ : #(insert l L) ≤ #L + 1 := card_insert_le _ _
    have c₂ : #(W ∩ insert l L) ≤ #(W ∩ L) + 1 :=
      calc #(W ∩ insert l L) ≤ #(insert l (W ∩ L)) := card_le_card (by
            intro x hx; simp only [mem_inter, mem_insert] at hx ⊢; tauto)
        _ ≤ #(W ∩ L) + 1 := card_insert_le _ _
    omega
  · rw [insert_eq_of_mem h]
    have c₁ : #(insert w W) ≤ #W + 1 := card_insert_le _ _
    have c₂ : #(insert w W ∩ L) ≤ #(W ∩ L) + 1 :=
      calc #(insert w W ∩ L) ≤ #(insert w (W ∩ L)) := card_le_card (by
            intro x hx; simp only [mem_inter, mem_insert] at hx ⊢; tauto)
        _ ≤ #(W ∩ L) + 1 := card_insert_le _ _
    omega
  · have hsub : insert w W ∩ insert l L ⊆ W ∩ L := by
      intro x hx
      simp only [mem_inter, mem_insert] at hx ⊢
      rcases hx with ⟨e₁ | hxW, e₂ | hxL⟩
      · exact absurd (e₁.symm.trans e₂) hwl
      · exact absurd (e₁ ▸ hxL) h₁
      · exact absurd (e₂ ▸ hxW) h₂
      · exact ⟨hxW, hxL⟩
    have c₁ := card_le_card hsub
    have c₂ : #(insert w W) ≤ #W + 1 := card_insert_le _ _
    have c₃ : #(insert l L) ≤ #L + 1 := card_insert_le _ _
    omega

/-- **The adversary.**  For every tree, every state `(W, L)` and every injective input `a`
there is an injective input `a'` that keeps all inequalities `a l < a w` with `l ∈ L`, and on
whose path the information grows by at most `2` per level of the tree. -/
theorem adversary (t : CTree n α) : ∀ (W L : Finset (Fin n)) (a : Fin n → ℕ), Injective a →
    ∃ a' : Fin n → ℕ, Injective a' ∧ (∀ l ∈ L, ∀ w, a l < a w → a' l < a' w) ∧
      info (W ∪ t.winners a') (L ∪ t.losers a') ≤ info W L + 2 * t.depth := by
  induction t with
  | leaf out =>
    intro W L a ha
    exact ⟨a, ha, fun _ _ _ h => h, by simp [winners, losers, path, depth]⟩
  | node i j lt ge ih₁ ih₂ =>
    intro W L a ha
    by_cases hij : i = j
    · subst hij
      obtain ⟨a', ha', hinv, hinfo⟩ := ih₂ W L a ha
      refine ⟨a', ha', hinv, ?_⟩
      have hw : (node i i lt ge).winners a' = ge.winners a' := by simp [winners, path]
      have hl : (node i i lt ge).losers a' = ge.losers a' := by simp [losers, path]
      rw [hw, hl]
      simp only [depth]
      have := le_max_right lt.depth ge.depth
      omega
    · obtain ⟨a₁, ha₁, hinv₁, ⟨hlt, hc⟩ | ⟨hlt, hc⟩⟩ := adversary_choice L ha hij (j ∈ W)
      · have hcheap : Cheap W L j i := by
          rcases hc with h | ⟨-, h⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        obtain ⟨a₂, ha₂, hinv₂, hinfo⟩ := ih₁ (insert j W) (insert i L) a₁ ha₁
        have hlt₂ : a₂ i < a₂ j := hinv₂ i (mem_insert_self _ _) j hlt
        refine ⟨a₂, ha₂, fun l hl w h => hinv₂ l (mem_insert_of_mem hl) w (hinv₁ l hl w h), ?_⟩
        have hw : W ∪ (node i j lt ge).winners a₂ = insert j W ∪ lt.winners a₂ := by
          simp [winners, path, hlt₂]
        have hl : L ∪ (node i j lt ge).losers a₂ = insert i L ∪ lt.losers a₂ := by
          simp [losers, path, hlt₂]
        rw [hw, hl]
        have := info_insert_le (Ne.symm hij) hcheap
        simp only [depth]
        have := le_max_left lt.depth ge.depth
        omega
      · have hcheap : Cheap W L i j := by
          rcases hc with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        obtain ⟨a₂, ha₂, hinv₂, hinfo⟩ := ih₂ (insert i W) (insert j L) a₁ ha₁
        have hlt₂ : a₂ j < a₂ i := hinv₂ j (mem_insert_self _ _) i hlt
        have hnlt₂ : ¬ a₂ i < a₂ j := by omega
        refine ⟨a₂, ha₂, fun l hl w h => hinv₂ l (mem_insert_of_mem hl) w (hinv₁ l hl w h), ?_⟩
        have hw : W ∪ (node i j lt ge).winners a₂ = insert i W ∪ ge.winners a₂ := by
          simp [winners, path, hlt₂, hnlt₂]
        have hl : L ∪ (node i j lt ge).losers a₂ = insert j L ∪ ge.losers a₂ := by
          simp [losers, path, hlt₂, hnlt₂]
        rw [hw, hl]
        have := info_insert_le hij hcheap
        simp only [depth]
        have := le_max_right lt.depth ge.depth
        omega

/-- **Lower bound for minimum and maximum (Pohl).**  A comparison tree that finds both the
minimum and the maximum of `n` values makes at least `3n/2 - 2` comparisons in the worst
case: `3 * n ≤ 2 * depth + 4`. -/
theorem minMax_lower_bound {t : CTree n (Fin n × Fin n)} (ht : FindsMinMax t) :
    3 * n ≤ 2 * t.depth + 4 := by
  obtain ⟨a, ha, -, hinfo⟩ := adversary t ∅ ∅ (fun i : Fin n => (i : ℕ)) Fin.val_injective
  simp only [empty_union, info, card_empty, inter_self] at hinfo
  have h₁ : univ.erase (t.eval a).2 ⊆ t.losers a :=
    fun x hx => ht.mem_losers ha (ne_of_mem_erase hx)
  have h₂ : univ.erase (t.eval a).1 ⊆ t.winners a :=
    fun x hx => ht.mem_winners ha (ne_of_mem_erase hx)
  have h₃ : (univ.erase (t.eval a).2).erase (t.eval a).1 ⊆ t.winners a ∩ t.losers a := by
    intro x hx
    rw [mem_erase, mem_erase] at hx
    exact mem_inter.mpr ⟨ht.mem_winners ha hx.1, ht.mem_losers ha hx.2.1⟩
  have c₁ := card_le_card h₁
  have c₂ := card_le_card h₂
  have c₃ := card_le_card h₃
  have c₄ := pred_card_le_card_erase (s := univ.erase (t.eval a).2) (a := (t.eval a).1)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at c₁ c₂ c₄
  omega

/-- The same bound in the usual form `⌈3n/2⌉ - 2 ≤ depth`. -/
theorem minMax_lower_bound_ceil {t : CTree n (Fin n × Fin n)} (ht : FindsMinMax t) :
    (3 * n + 1) / 2 - 2 ≤ t.depth := by
  have := minMax_lower_bound ht
  omega

/-- Process a list of pairs, keeping the indices `lo`, `hi` of the smallest and the largest
value seen so far.  Each pair costs three comparisons: one inside the pair, then the smaller
one against `lo` and the larger one against `hi`. -/
def minMaxPairs : Fin n → Fin n → List (Fin n × Fin n) → CTree n (Fin n × Fin n)
  | lo, hi, [] => leaf (lo, hi)
  | lo, hi, (x, y) :: ps =>
      node x y
        (node x lo
          (node hi y (minMaxPairs x y ps) (minMaxPairs x hi ps))
          (node hi y (minMaxPairs lo y ps) (minMaxPairs lo hi ps)))
        (node y lo
          (node hi x (minMaxPairs y x ps) (minMaxPairs y hi ps))
          (node hi x (minMaxPairs lo x ps) (minMaxPairs lo hi ps)))

theorem depth_minMaxPairs (ps : List (Fin n × Fin n)) :
    ∀ lo hi, (minMaxPairs lo hi ps).depth = 3 * ps.length := by
  induction ps with
  | nil => intro lo hi; rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    intro lo hi
    simp only [minMaxPairs, depth, ih, List.length_cons]
    omega

/-- `r.1` is below and `r.2` is above `lo`, `hi` and all members of the pairs in `ps`. -/
def Bounds (a : Fin n → ℕ) (r : Fin n × Fin n) (lo hi : Fin n) (ps : List (Fin n × Fin n)) :
    Prop :=
  a r.1 ≤ a lo ∧ a hi ≤ a r.2 ∧
    ∀ p ∈ ps, a r.1 ≤ a p.1 ∧ a r.1 ≤ a p.2 ∧ a p.1 ≤ a r.2 ∧ a p.2 ≤ a r.2

theorem Bounds.step {a : Fin n → ℕ} {r : Fin n × Fin n} {lo hi lo' hi' x y : Fin n}
    {ps : List (Fin n × Fin n)} (h : Bounds a r lo' hi' ps) (h₁ : a lo' ≤ a lo)
    (h₂ : a lo' ≤ a x) (h₃ : a lo' ≤ a y) (h₄ : a hi ≤ a hi') (h₅ : a x ≤ a hi')
    (h₆ : a y ≤ a hi') : Bounds a r lo hi ((x, y) :: ps) := by
  obtain ⟨e₁, e₂, e₃⟩ := h
  refine ⟨by omega, by omega, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · show a r.1 ≤ a x ∧ a r.1 ≤ a y ∧ a x ≤ a r.2 ∧ a y ≤ a r.2
    exact ⟨by omega, by omega, by omega, by omega⟩
  · exact e₃ p hp

theorem minMaxPairs_spec (a : Fin n → ℕ) (ps : List (Fin n × Fin n)) :
    ∀ lo hi, Bounds a ((minMaxPairs lo hi ps).eval a) lo hi ps := by
  induction ps with
  | nil => intro lo hi; simp [minMaxPairs, eval, Bounds]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    intro lo hi
    simp only [minMaxPairs, eval]
    split_ifs <;>
      exact (ih _ _).step (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- If `lo`, `hi` and the pairs cover all indices and `a lo ≤ a hi`, bounds are extremes. -/
theorem Bounds.extremes {a : Fin n → ℕ} {r : Fin n × Fin n} {lo hi : Fin n}
    {ps : List (Fin n × Fin n)} (h : Bounds a r lo hi ps) (hlh : a lo ≤ a hi)
    (hcover : ∀ z, z = lo ∨ z = hi ∨ ∃ p ∈ ps, z = p.1 ∨ z = p.2) (z : Fin n) :
    a r.1 ≤ a z ∧ a z ≤ a r.2 := by
  obtain ⟨e₁, e₂, e₃⟩ := h
  rcases hcover z with rfl | rfl | ⟨p, hp, rfl | rfl⟩
  · exact ⟨e₁, by omega⟩
  · exact ⟨by omega, e₂⟩
  · exact ⟨(e₃ p hp).1, (e₃ p hp).2.2.1⟩
  · exact ⟨(e₃ p hp).2.1, (e₃ p hp).2.2.2⟩

/-- The pairs `(2m+1, 2m+2)` for `m < k`, as indices below `2k+1`. -/
def oddPairs (k : ℕ) : List (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
  (List.finRange k).map fun m : Fin k =>
    (⟨2 * m.val + 1, by have := m.isLt; omega⟩, ⟨2 * m.val + 2, by have := m.isLt; omega⟩)

/-- The pairs `(2m+2, 2m+3)` for `m < k`, as indices below `2k+2`. -/
def evenPairs (k : ℕ) : List (Fin (2 * k + 2) × Fin (2 * k + 2)) :=
  (List.finRange k).map fun m : Fin k =>
    (⟨2 * m.val + 2, by have := m.isLt; omega⟩, ⟨2 * m.val + 3, by have := m.isLt; omega⟩)

/-- The tree for minimum and maximum of `2k+1` values, with `3k` comparisons. -/
def minMaxOdd (k : ℕ) : CTree (2 * k + 1) (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
  minMaxPairs ⟨0, by omega⟩ ⟨0, by omega⟩ (oddPairs k)

/-- The tree for minimum and maximum of `2k+2` values, with `3k+1` comparisons. -/
def minMaxEven (k : ℕ) : CTree (2 * k + 2) (Fin (2 * k + 2) × Fin (2 * k + 2)) :=
  node ⟨0, by omega⟩ ⟨1, by omega⟩
    (minMaxPairs ⟨0, by omega⟩ ⟨1, by omega⟩ (evenPairs k))
    (minMaxPairs ⟨1, by omega⟩ ⟨0, by omega⟩ (evenPairs k))

theorem oddPairs_cover (k : ℕ) (z : Fin (2 * k + 1)) :
    z = ⟨0, by omega⟩ ∨ z = ⟨0, by omega⟩ ∨ ∃ p ∈ oddPairs k, z = p.1 ∨ z = p.2 := by
  by_cases hz : z.val = 0
  · exact Or.inl (Fin.ext hz)
  · refine Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨(⟨(z.val - 1) / 2, by omega⟩ : Fin k),
      List.mem_finRange _, rfl⟩, ?_⟩)
    rcases Nat.even_or_odd' (z.val - 1) with ⟨m, hm | hm⟩
    · exact Or.inl (Fin.ext (by simp only; omega))
    · exact Or.inr (Fin.ext (by simp only; omega))

theorem evenPairs_cover (k : ℕ) (z : Fin (2 * k + 2)) :
    z = ⟨0, by omega⟩ ∨ z = ⟨1, by omega⟩ ∨ ∃ p ∈ evenPairs k, z = p.1 ∨ z = p.2 := by
  by_cases hz : z.val = 0
  · exact Or.inl (Fin.ext hz)
  by_cases hz' : z.val = 1
  · exact Or.inr (Or.inl (Fin.ext hz'))
  · refine Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨(⟨(z.val - 2) / 2, by omega⟩ : Fin k),
      List.mem_finRange _, rfl⟩, ?_⟩)
    rcases Nat.even_or_odd' (z.val - 2) with ⟨m, hm | hm⟩
    · exact Or.inl (Fin.ext (by simp only; omega))
    · exact Or.inr (Fin.ext (by simp only; omega))

theorem findsMinMax_minMaxOdd (k : ℕ) : FindsMinMax (minMaxOdd k) := fun a _ z =>
  (minMaxPairs_spec a (oddPairs k) _ _).extremes le_rfl (oddPairs_cover k) z

theorem findsMinMax_minMaxEven (k : ℕ) : FindsMinMax (minMaxEven k) := by
  intro a _ z
  simp only [minMaxEven, eval]
  split_ifs with h
  · exact (minMaxPairs_spec a (evenPairs k) _ _).extremes h.le (evenPairs_cover k) z
  · refine (minMaxPairs_spec a (evenPairs k) _ _).extremes (not_lt.mp h) (fun z => ?_) z
    rcases evenPairs_cover k z with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem depth_minMaxOdd (k : ℕ) : (minMaxOdd k).depth = 3 * k := by
  simp [minMaxOdd, depth_minMaxPairs, oddPairs]

theorem depth_minMaxEven (k : ℕ) : (minMaxEven k).depth = 3 * k + 1 := by
  simp [minMaxEven, depth, depth_minMaxPairs, evenPairs]

/-- **Upper bound for minimum and maximum.**  For `n ≥ 1` there is a comparison tree that
finds minimum and maximum of `n` values with exactly `⌈3n/2⌉ - 2` comparisons, so
`minMax_lower_bound_ceil` is tight. -/
theorem minMax_upper_bound (hn : 0 < n) :
    ∃ t : CTree n (Fin n × Fin n), FindsMinMax t ∧ t.depth = (3 * n + 1) / 2 - 2 := by
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨m - 1, by omega⟩
    exact ⟨minMaxEven k, findsMinMax_minMaxEven k, by rw [depth_minMaxEven]; omega⟩
  · subst hm
    exact ⟨minMaxOdd m, findsMinMax_minMaxOdd m, by rw [depth_minMaxOdd]; omega⟩

/-! ## Part 4: the second largest -/

/-- The tree finds the second largest: on every injective input exactly one value is larger
than the value at the output. -/
def FindsSecond (t : CTree n (Fin n)) : Prop :=
  ∀ a : Fin n → ℕ, Injective a → ∃ m, a (t.eval a) < a m ∧ ∀ x, x ≠ m → a x ≤ a (t.eval a)

/-- The elements that lost a comparison directly against `x` on the input `a`. -/
def CTree.beaten (t : CTree n α) (a : Fin n → ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun l => (l, x) ∈ t.path a

theorem mem_beaten {t : CTree n α} {a : Fin n → ℕ} {x l : Fin n} :
    l ∈ t.beaten a x ↔ (l, x) ∈ t.path a := by
  simp [CTree.beaten]

/-- Kislitsyn's potential: the sum of `2 ^ (number of elements beaten by x)` over the
elements `x` that have not lost yet. -/
def pot (L : Finset (Fin n)) (D : Fin n → Finset (Fin n)) : ℕ :=
  ∑ x ∈ Lᶜ, 2 ^ #(D x)

/-- If the loser `l` has lost before, or neither has lost before and the winner `w` has beaten
at least as many elements as `l`, then the potential does not decrease. -/
theorem pot_step {L : Finset (Fin n)} {D : Fin n → Finset (Fin n)} {w l : Fin n}
    (hD : D w ⊆ L) (hwl : w ≠ l) (h : l ∈ L ∨ (w ∉ L ∧ #(D l) ≤ #(D w))) :
    pot L D ≤ pot (insert l L) (Function.update D w (insert l (D w))) := by
  unfold pot
  by_cases hl : l ∈ L
  · rw [insert_eq_of_mem hl]
    refine sum_le_sum fun x _ => Nat.pow_le_pow_right (by norm_num) (card_le_card ?_)
    by_cases hx : x = w
    · subst hx
      rw [Function.update_self]
      exact subset_insert _ _
    · rw [Function.update_of_ne hx]
  · obtain ⟨hw, hcard⟩ := h.resolve_left hl
    have hcompl : (insert l L)ᶜ = Lᶜ.erase l := by
      ext x
      simp only [mem_compl, mem_insert, mem_erase, not_or]
    have hl' : l ∈ Lᶜ := mem_compl.mpr hl
    have hw' : w ∈ Lᶜ.erase l := mem_erase.mpr ⟨hwl, mem_compl.mpr hw⟩
    have e₁ : ∑ x ∈ Lᶜ, 2 ^ #(D x)
        = 2 ^ #(D l) + (2 ^ #(D w) + ∑ x ∈ (Lᶜ.erase l).erase w, 2 ^ #(D x)) := by
      rw [add_sum_erase (Lᶜ.erase l) (fun x => 2 ^ #(D x)) hw',
        add_sum_erase Lᶜ (fun x => 2 ^ #(D x)) hl']
    have e₂ : ∑ x ∈ Lᶜ.erase l, 2 ^ #(Function.update D w (insert l (D w)) x)
        = 2 ^ (#(D w) + 1) + ∑ x ∈ (Lᶜ.erase l).erase w, 2 ^ #(D x) := by
      rw [← add_sum_erase (Lᶜ.erase l) _ hw', Function.update_self,
        card_insert_of_notMem (fun h => hl (hD h))]
      congr 1
      exact sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
    rw [hcompl, e₁, e₂, pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hcard
    omega

/-- Bookkeeping for one more comparison `(l, w)` at the start of the path. -/
theorem pot_path_cons {t s : CTree n α} {a' : Fin n → ℕ}
    {l w : Fin n} (hpath : t.path a' = (l, w) :: s.path a')
    (L : Finset (Fin n)) (D : Fin n → Finset (Fin n)) :
    pot (L ∪ t.losers a') (fun x => D x ∪ t.beaten a' x) =
      pot (insert l L ∪ s.losers a')
        (fun x => Function.update D w (insert l (D w)) x ∪ s.beaten a' x) := by
  have h₁ : L ∪ t.losers a' = insert l L ∪ s.losers a' := by simp [losers, hpath]
  have h₂ : (fun x => D x ∪ t.beaten a' x) =
      fun x => Function.update D w (insert l (D w)) x ∪ s.beaten a' x := by
    funext x
    ext y
    by_cases hx : x = w
    · subst hx
      simp only [mem_union, mem_beaten, hpath, List.mem_cons, Prod.mk.injEq, Function.update_self,
        mem_insert]
      tauto
    · simp only [mem_union, mem_beaten, hpath, List.mem_cons, Prod.mk.injEq,
        Function.update_of_ne hx, hx, and_false, false_or]
  rw [h₁, h₂]

/-- **The adversary for the second largest.**  For every tree, every state `(L, D)` with
`D x ⊆ L` and every injective input `a` there is an injective input `a'` that keeps all
inequalities `a l < a w` with `l ∈ L`, and on whose path the potential does not decrease. -/
theorem adversary_second (t : CTree n α) : ∀ (L : Finset (Fin n))
    (D : Fin n → Finset (Fin n)) (a : Fin n → ℕ), Injective a → (∀ x, D x ⊆ L) →
    ∃ a' : Fin n → ℕ, Injective a' ∧ (∀ l ∈ L, ∀ w, a l < a w → a' l < a' w) ∧
      pot L D ≤ pot (L ∪ t.losers a') (fun x => D x ∪ t.beaten a' x) := by
  induction t with
  | leaf out =>
    intro L D a ha _
    exact ⟨a, ha, fun _ _ _ h => h, by simp [losers, CTree.beaten, path]⟩
  | node i j lt ge ih₁ ih₂ =>
    intro L D a ha hD
    have hD' : ∀ w l x, Function.update D w (insert l (D w)) x ⊆ insert l L := by
      intro w l x
      by_cases hx : x = w
      · subst hx
        rw [Function.update_self]
        exact insert_subset_insert _ (hD x)
      · rw [Function.update_of_ne hx]
        exact (hD x).trans (subset_insert _ _)
    by_cases hij : i = j
    · subst hij
      obtain ⟨a', ha', hinv, hpot⟩ := ih₂ L D a ha hD
      refine ⟨a', ha', hinv, ?_⟩
      have hl : (node i i lt ge).losers a' = ge.losers a' := by simp [losers, path]
      have hb : (node i i lt ge).beaten a' = ge.beaten a' := by
        funext x
        simp [CTree.beaten, path]
      rw [hl, hb]
      exact hpot
    · obtain ⟨a₁, ha₁, hinv₁, ⟨hlt, hgood⟩ | ⟨hlt, hgood⟩⟩ :=
        adversary_choice L ha hij (#(D i) ≤ #(D j))
      · obtain ⟨a₂, ha₂, hinv₂, hpot⟩ := ih₁ (insert i L)
          (Function.update D j (insert i (D j))) a₁ ha₁ (hD' j i)
        have hlt₂ : a₂ i < a₂ j := hinv₂ i (mem_insert_self _ _) j hlt
        refine ⟨a₂, ha₂, fun l hl w h => hinv₂ l (mem_insert_of_mem hl) w (hinv₁ l hl w h), ?_⟩
        have hpath : (node i j lt ge).path a₂ = (i, j) :: lt.path a₂ := by simp [path, hlt₂]
        rw [pot_path_cons hpath]
        exact (pot_step (hD j) (Ne.symm hij) hgood).trans hpot
      · obtain ⟨a₂, ha₂, hinv₂, hpot⟩ := ih₂ (insert j L)
          (Function.update D i (insert j (D i))) a₁ ha₁ (hD' i j)
        have hlt₂ : a₂ j < a₂ i := hinv₂ j (mem_insert_self _ _) i hlt
        have hnlt₂ : ¬ a₂ i < a₂ j := by omega
        refine ⟨a₂, ha₂, fun l hl w h => hinv₂ l (mem_insert_of_mem hl) w (hinv₁ l hl w h), ?_⟩
        have hpath : (node i j lt ge).path a₂ = (j, i) :: ge.path a₂ := by
          simp [path, hlt₂, hnlt₂]
        rw [pot_path_cons hpath]
        refine (pot_step (hD i) hij ?_).trans hpot
        rcases hgood with h | ⟨h₁, h₂⟩
        · exact Or.inl h
        · exact Or.inr ⟨h₁, by omega⟩

/-- If a tree finds the second largest, every element except the maximum lost a comparison. -/
theorem FindsSecond.mem_losers {t : CTree n (Fin n)} (ht : FindsSecond t) {a : Fin n → ℕ}
    (ha : Injective a) {m : Fin n} (hsm : a (t.eval a) < a m) {x : Fin n} (hxm : x ≠ m) :
    x ∈ t.losers a := by
  by_contra hx
  obtain ⟨m', h₁, h₂⟩ := ht (raise a x) (raise_injective ha x)
  rw [eval_raise t ha hx] at h₁ h₂
  by_cases hxs : x = t.eval a
  · rw [← hxs] at h₁
    exact absurd h₁ (not_lt.mpr (raise_le_top a x m'))
  · rw [raise_of_ne a (Ne.symm hxs)] at h₁ h₂
    have hm' : x = m' := by
      by_contra hne
      exact absurd (lt_raise_self a x (t.eval a)) (not_lt.mpr (h₂ x hne))
    subst hm'
    have := h₂ m (Ne.symm hxm)
    rw [raise_of_ne a (Ne.symm hxm)] at this
    omega

/-- If a tree finds the second largest, every element except the maximum `m` and the output
lost a comparison against an element other than `m`.  (Otherwise it could be moved to the
second place without changing the path.) -/
theorem FindsSecond.exists_path {t : CTree n (Fin n)} (ht : FindsSecond t) {a : Fin n → ℕ}
    (ha : Injective a) {m : Fin n} (hsm : a (t.eval a) < a m)
    (hmax : ∀ x, x ≠ m → a x ≤ a (t.eval a)) {x : Fin n} (hxm : x ≠ m)
    (hxs : x ≠ t.eval a) : ∃ w, w ≠ m ∧ (x, w) ∈ t.path a := by
  by_contra hcon
  have hcon' : ∀ w, (x, w) ∈ t.path a → w = m := fun w hw => by
    by_contra h
    exact hcon ⟨w, h, hw⟩
  have hsm' : t.eval a ≠ m := fun h => by
    rw [h] at hsm
    exact lt_irrefl _ hsm
  have hev : t.eval (raise (raise a x) m) = t.eval a := by
    refine (t.path_eval_eq_of_preserve ha fun p hp => ?_).2
    have hlt := t.path_lt a p hp
    have hp1m : p.1 ≠ m := by
      intro h
      have hp2 : p.2 ≠ m := fun h' => by
        rw [h, h'] at hlt
        exact lt_irrefl _ hlt
      have := hmax p.2 hp2
      rw [h] at hlt
      omega
    by_cases hp1x : p.1 = x
    · have hp2 : p.2 = m := hcon' p.2 (by rw [← hp1x]; exact hp)
      rw [hp2, hp1x, raise_of_ne _ hxm]
      exact lt_raise_self (raise a x) m x
    · rw [raise_of_ne _ hp1m, raise_of_ne _ hp1x]
      exact hlt.trans_le ((le_raise a x p.2).trans (le_raise _ m p.2))
  obtain ⟨m', h₁, h₂⟩ := ht _ (raise_injective (raise_injective ha x) m)
  rw [hev, raise_of_ne _ hsm', raise_of_ne _ (Ne.symm hxs)] at h₁ h₂
  have hx_big : a (t.eval a) < raise (raise a x) m x :=
    (lt_raise_self a x (t.eval a)).trans_le (le_raise _ m x)
  have hm_big : a (t.eval a) < raise (raise a x) m m :=
    (le_raise a x (t.eval a)).trans_lt (lt_raise_self (raise a x) m (t.eval a))
  have e₁ : x = m' := by
    by_contra h
    exact absurd hx_big (not_lt.mpr (h₂ x h))
  have e₂ : m = m' := by
    by_contra h
    exact absurd hm_big (not_lt.mpr (h₂ m h))
  exact hxm (e₁.trans e₂.symm)

/-- **Lower bound for the second largest (Kislitsyn).**  A comparison tree that finds the
second largest of `n` values makes at least `n + ⌈log₂ n⌉ - 2` comparisons in the worst
case. -/
theorem second_lower_bound {t : CTree n (Fin n)} (ht : FindsSecond t) :
    n + Nat.clog 2 n ≤ t.depth + 2 := by
  obtain ⟨a, ha, -, hpot⟩ := adversary_second t ∅ (fun _ => ∅) (fun i : Fin n => (i : ℕ))
    Fin.val_injective (fun _ => Subset.rfl)
  obtain ⟨m, hsm, hmax⟩ := ht a ha
  have hn : n ≤ 2 ^ #(t.beaten a m) := by
    have h0 : pot (∅ : Finset (Fin n)) (fun _ => ∅) = n := by simp [pot]
    have hsub : (∅ ∪ t.losers a)ᶜ ⊆ {m} := by
      intro x hx
      rw [empty_union, mem_compl] at hx
      by_contra hxm
      exact hx (ht.mem_losers ha hsm (by simpa using hxm))
    have h1 : pot (∅ ∪ t.losers a) (fun x => ∅ ∪ t.beaten a x) ≤ 2 ^ #(t.beaten a m) := by
      unfold pot
      calc ∑ x ∈ (∅ ∪ t.losers a)ᶜ, 2 ^ #(∅ ∪ t.beaten a x)
          ≤ ∑ x ∈ {m}, 2 ^ #(∅ ∪ t.beaten a x) := sum_le_sum_of_subset hsub
        _ = 2 ^ #(t.beaten a m) := by simp
    omega
  have hK : Nat.clog 2 n ≤ #(t.beaten a m) := Nat.clog_le_of_le_pow hn
  have hP : #(t.path a).toFinset ≤ t.depth :=
    (List.toFinset_card_le _).trans (t.length_path_le a)
  have h1 : t.beaten a m ⊆ ((t.path a).toFinset.filter fun p => p.2 = m).image Prod.fst := by
    intro l hl
    exact mem_image.mpr ⟨(l, m),
      mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_beaten.mp hl), rfl⟩, rfl⟩
  have h2 : (univ.erase m).erase (t.eval a) ⊆
      ((t.path a).toFinset.filter fun p => ¬ p.2 = m).image Prod.fst := by
    intro x hx
    rw [mem_erase, mem_erase] at hx
    obtain ⟨w, hw, hxw⟩ := ht.exists_path ha hsm hmax hx.2.1 hx.1
    exact mem_image.mpr ⟨(x, w), mem_filter.mpr ⟨List.mem_toFinset.mpr hxw, hw⟩, rfl⟩
  have c1 := (card_le_card h1).trans card_image_le
  have c2 := (card_le_card h2).trans card_image_le
  have c3 := card_filter_add_card_filter_not (s := (t.path a).toFinset) (fun p => p.2 = m)
  have c4 := pred_card_le_card_erase (s := univ.erase m) (a := t.eval a)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at c4
  omega

/-- The same bound in the usual form `n + ⌈log₂ n⌉ - 2 ≤ depth`. -/
theorem second_lower_bound_sub {t : CTree n (Fin n)} (ht : FindsSecond t) :
    n + Nat.clog 2 n - 2 ≤ t.depth := by
  have := second_lower_bound ht
  omega

/-! ## Part 4, upper bound: the knockout tournament -/

theorem maxList_mem (a : Fin n → ℕ) (xs : List (Fin n)) :
    ∀ c, (maxList c xs).eval a ∈ c :: xs := by
  induction xs with
  | nil => intro c; simp [maxList, CTree.eval]
  | cons x xs ih =>
    intro c
    simp only [maxList, CTree.eval]
    split_ifs
    · exact List.mem_cons_of_mem _ (ih x)
    · rcases List.mem_cons.mp (ih c) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The final between the winners of two cups.  The result of a cup is a list: first the
winner, then the elements that lost directly against the winner. -/
def playTree : List (Fin n) → List (Fin n) → CTree n (List (Fin n))
  | [], r => leaf r
  | p :: bp, [] => leaf (p :: bp)
  | p :: bp, q :: bq => node p q (leaf (q :: p :: bq)) (leaf (p :: q :: bp))

theorem depth_playTree_le : ∀ r₁ r₂ : List (Fin n), (playTree r₁ r₂).depth ≤ 1
  | [], r => by simp [playTree, depth]
  | p :: bp, [] => by simp [playTree, depth]
  | p :: bp, q :: bq => by simp [playTree, depth]

/-- A knockout tournament with `F` rounds among the players in `l`: split `l` in two halves,
play both cups, then the final. -/
def cupTree : ℕ → List (Fin n) → CTree n (List (Fin n))
  | 0, l => leaf l
  | F + 1, l =>
      if l.length ≤ 1 then leaf l
      else (cupTree F (l.take (l.length / 2))).bind fun r₁ =>
        (cupTree F (l.drop (l.length / 2))).bind fun r₂ => playTree r₁ r₂

/-- A tournament among `k ≥ 1` players takes at most `k - 1` comparisons. -/
theorem depth_cupTree_le : ∀ (F : ℕ) (l : List (Fin n)), (cupTree F l).depth ≤ l.length - 1
  | 0, l => by simp [cupTree, depth]
  | F + 1, l => by
      simp only [cupTree]
      split_ifs with hlen
      · simp [depth]
      · have h₁ := depth_cupTree_le F (l.take (l.length / 2))
        have h₂ := depth_cupTree_le F (l.drop (l.length / 2))
        have h₃ := depth_bind_le (cupTree F (l.take (l.length / 2)))
          (fun r₁ => (cupTree F (l.drop (l.length / 2))).bind fun r₂ => playTree r₁ r₂)
          ((l.drop (l.length / 2)).length - 1 + 1)
          (fun r₁ => (depth_bind_le _ _ _ fun r₂ => depth_playTree_le _ _).trans
            (Nat.add_le_add_right h₂ _))
        rw [List.length_take] at h₁
        rw [List.length_drop] at h₂ h₃
        omega

/-- `r` is a correct result of a cup among the players `l` with at most `F` rounds: `r` is
empty if `l` is, and otherwise `r = p :: bp` where `p ∈ l`, the list `bp` has at most `F`
members, all smaller than `p`, and every other player is at most some member of `bp`. -/
def CupResult (a : Fin n → ℕ) (F : ℕ) (l r : List (Fin n)) : Prop :=
  (l = [] → r = []) ∧ (l ≠ [] → ∃ p bp, r = p :: bp ∧ p ∈ l ∧ bp.length ≤ F ∧
    (∀ y ∈ bp, a y < a p) ∧ ∀ x ∈ l, x ≠ p → ∃ y ∈ bp, a x ≤ a y)

theorem CupResult.single (a : Fin n → ℕ) (F : ℕ) {l : List (Fin n)} (hl : l.length ≤ 1) :
    CupResult a F l l := by
  match l, hl with
  | [], _ => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | [p], _ =>
    refine ⟨by simp, fun _ => ⟨p, [], rfl, by simp, by simp, by simp, ?_⟩⟩
    intro x hx hxp
    exact absurd (List.mem_singleton.mp hx) hxp

theorem CupResult.play {a : Fin n → ℕ} (ha : Injective a) {F : ℕ} {l₁ l₂ r₁ r₂ : List (Fin n)}
    (h₁ : CupResult a F l₁ r₁) (h₂ : CupResult a F l₂ r₂) (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) :
    CupResult a (F + 1) (l₁ ++ l₂) ((playTree r₁ r₂).eval a) := by
  obtain ⟨p, bp, rfl, hp, hbp, hlt₁, hkey₁⟩ := h₁.2 hne₁
  obtain ⟨q, bq, rfl, hq, hbq, hlt₂, hkey₂⟩ := h₂.2 hne₂
  have hpq : p ≠ q := hdisj p hp q hq
  have hne : l₁ ++ l₂ ≠ [] := by simp [hne₁]
  have hle₁ : ∀ x ∈ l₁, a x ≤ a p := by
    intro x hx
    by_cases hxp : x = p
    · rw [hxp]
    · obtain ⟨y, hy, hxy⟩ := hkey₁ x hx hxp
      exact hxy.trans (hlt₁ y hy).le
  have hle₂ : ∀ x ∈ l₂, a x ≤ a q := by
    intro x hx
    by_cases hxq : x = q
    · rw [hxq]
    · obtain ⟨y, hy, hxy⟩ := hkey₂ x hx hxq
      exact hxy.trans (hlt₂ y hy).le
  refine ⟨fun h => absurd h hne, fun _ => ?_⟩
  simp only [playTree, CTree.eval]
  split_ifs with hc
  · refine ⟨q, p :: bq, rfl, List.mem_append_right _ hq, by simp only [List.length_cons]; omega,
      ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hc
      · exact hlt₂ y hy
    · intro x hx hxq
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨p, List.mem_cons_self, hle₁ x hx⟩
      · obtain ⟨y, hy, hxy⟩ := hkey₂ x hx hxq
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
  · have hc' : a q < a p := lt_of_le_of_ne (not_lt.mp hc) fun h => hpq (ha h).symm
    refine ⟨p, q :: bp, rfl, List.mem_append_left _ hp, by simp only [List.length_cons]; omega,
      ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hc'
      · exact hlt₁ y hy
    · intro x hx hxp
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, hxy⟩ := hkey₁ x hx hxp
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
      · exact ⟨q, List.mem_cons_self, hle₂ x hx⟩

theorem CupResult.mono {a : Fin n → ℕ} {F : ℕ} {l r : List (Fin n)} (h : CupResult a F l r) :
    CupResult a (F + 1) l r := by
  refine ⟨h.1, fun hl => ?_⟩
  obtain ⟨p, bp, e, hp, hbp, h₁, h₂⟩ := h.2 hl
  exact ⟨p, bp, e, hp, by omega, h₁, h₂⟩

theorem cupTree_spec {a : Fin n → ℕ} (ha : Injective a) : ∀ (F : ℕ) (l : List (Fin n)),
    l.Nodup → l.length ≤ 2 ^ F → CupResult a F l ((cupTree F l).eval a)
  | 0, l, _, h => by
      simp only [cupTree, CTree.eval]
      exact CupResult.single a 0 (by simpa using h)
  | F + 1, l, hnd, h => by
      simp only [cupTree]
      split_ifs with hlen
      · exact CupResult.single a _ hlen
      · simp only [eval_bind]
        rw [pow_succ] at h
        have hl : l.take (l.length / 2) ++ l.drop (l.length / 2) = l := List.take_append_drop _ _
        have hnd' := hnd
        rw [← hl] at hnd'
        obtain ⟨hnd₁, hnd₂, hdisj⟩ := List.nodup_append.mp hnd'
        have h₁ := cupTree_spec ha F (l.take (l.length / 2)) hnd₁
          (by rw [List.length_take]; omega)
        have h₂ := cupTree_spec ha F (l.drop (l.length / 2)) hnd₂
          (by rw [List.length_drop]; omega)
        have hne₁ : l.take (l.length / 2) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [List.length_take] at this
          simp only [List.length_nil] at this
          omega
        have hne₂ : l.drop (l.length / 2) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [List.length_drop] at this
          simp only [List.length_nil] at this
          omega
        have := CupResult.play ha h₁ h₂ hne₁ hne₂ hdisj
        rwa [hl] at this

/-- From a cup result `p :: b :: bs` take the largest of `b :: bs`, with at most `F - 1`
comparisons; `d` is a default output that is not used on real cup results. -/
def runnerUp (F : ℕ) (d : Fin n) : List (Fin n) → CTree n (Fin n)
  | _ :: b :: bs => maxList b (bs.take (F - 1))
  | _ => leaf d

theorem depth_runnerUp_le (F : ℕ) (d : Fin n) : ∀ r : List (Fin n),
    (runnerUp F d r).depth ≤ F - 1
  | [] => by simp [runnerUp, depth]
  | [_] => by simp [runnerUp, depth]
  | _ :: b :: bs => by
      simp only [runnerUp, depth_maxList, List.length_take]
      omega

/-- The tournament tree for the second largest of `n + 2` values. -/
def secondTree (n : ℕ) : CTree (n + 2) (Fin (n + 2)) :=
  (cupTree (Nat.clog 2 (n + 2)) (List.finRange (n + 2))).bind
    (runnerUp (Nat.clog 2 (n + 2)) 0)

theorem depth_secondTree_le (n : ℕ) :
    (secondTree n).depth ≤ (n + 2) + Nat.clog 2 (n + 2) - 2 := by
  have h₁ := depth_cupTree_le (Nat.clog 2 (n + 2)) (List.finRange (n + 2))
  have h₂ := depth_bind_le (cupTree (Nat.clog 2 (n + 2)) (List.finRange (n + 2)))
    (runnerUp (Nat.clog 2 (n + 2)) 0) _ (depth_runnerUp_le _ _)
  have h₃ : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  rw [List.length_finRange] at h₁
  unfold secondTree
  omega

theorem findsSecond_secondTree (n : ℕ) : FindsSecond (secondTree n) := by
  intro a ha
  have hspec := cupTree_spec ha (Nat.clog 2 (n + 2)) (List.finRange (n + 2))
    (List.nodup_finRange _) (by rw [List.length_finRange]; exact Nat.le_pow_clog (by norm_num) _)
  simp only [secondTree, eval_bind]
  generalize (cupTree (Nat.clog 2 (n + 2)) (List.finRange (n + 2))).eval a = r at hspec
  obtain ⟨p, bp, rfl, -, hbp, hlt, hkey⟩ := hspec.2 (by simp)
  obtain ⟨x, hxp⟩ : ∃ x : Fin (n + 2), x ≠ p := exists_ne p
  obtain ⟨y, hy, -⟩ := hkey x (List.mem_finRange x) hxp
  match bp, hy, hbp, hlt, hkey with
  | b :: bs, _, hbp, hlt, hkey =>
    simp only [List.length_cons] at hbp
    have htake : bs.take (Nat.clog 2 (n + 2) - 1) = bs := List.take_of_length_le (by omega)
    simp only [runnerUp, htake]
    refine ⟨p, hlt _ (maxList_mem a bs b), fun x hxp => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hkey x (List.mem_finRange x) hxp
    refine hxy.trans ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (maxList_spec a bs y).1
    · exact (maxList_spec a bs b).2 y hy

/-- **Upper bound for the second largest.**  For `n ≥ 2` the knockout tournament finds the
second largest of `n` values with exactly `n + ⌈log₂ n⌉ - 2` comparisons in the worst case, so
`second_lower_bound` is tight. -/
theorem second_upper_bound (hn : 2 ≤ n) :
    ∃ t : CTree n (Fin n), FindsSecond t ∧ t.depth = n + Nat.clog 2 n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨secondTree m, findsSecond_secondTree m,
    le_antisymm (depth_secondTree_le m) (second_lower_bound_sub (findsSecond_secondTree m))⟩

end PvsNP.Comparison
