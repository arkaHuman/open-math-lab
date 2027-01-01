import Mathlib

/-!
# Reachability in `2 ^ k` steps as a short quantified Boolean formula

This file formalizes the formula construction of Stockmeyer and Meyer, which is the
combinatorial core of "TQBF is PSPACE-hard" and of Savitch's theorem.

Configurations are bit vectors `Fin N → Bool`. Variables are pairs `(x, i) : ℕ × Fin N` of a
vector name `x` and a position `i`, so that the vector named `x` holds one configuration.
A step relation `R` on configurations is given by a formula `step` whose truth depends on the
vectors named `0` (source) and `1` (target). From it we build `reach step k`, again with source
vector `0` and target vector `1`, by

* `reach 0      := (X = Y) ∨ step(X, Y)`,
* `reach (k+1)  := ∃ M, ∀ U, ∀ W, ((U = X ∧ W = M) ∨ (U = M ∧ W = Y)) → reach k (U, W)`,

where the vectors `M`, `U`, `W` get fresh names at every level (`reachAt`, with the names
`3 * k + 2`, `3 * k + 3`, `3 * k + 4` at level `k + 1`). There is exactly one recursive
occurrence, so the size grows linearly in `k`, although the formula talks about paths of
length `2 ^ k`.

## Main results

* `QF`, `QF.eval`, `QF.size`: quantified Boolean formulas, their truth, their number of nodes;
  with helpers `QF.imp`, `QF.iff`, `QF.bigAnd`, `QF.bigOr`, block quantifiers `QF.exs`,
  `QF.alls`, and renaming `QF.rename`, with their semantic lemmas and sizes; on vectors,
  `eqVec`, `constVec`, `exVec`, `allVec` (`eval_eqVec`, `eval_exVec`, `eval_allVec`).
* `eval_reachAt`, `eval_reach`: `reach step k` is true under an assignment iff the target
  configuration is reachable from the source configuration in at most `2 ^ k` steps of `R`
  (`ReachIn R (2 ^ k)`).
* `size_reach`: `(reach step k).size = step.size + 10 * N + 2 + k * (43 * N + 9)`;
  `size_reach_le`: `(reach step k).size ≤ step.size + 43 * (k + 1) * (N + 1)`;
  `size_reach_le_of_pos`: `(reach step k).size ≤ step.size + 52 * (k + 1) * N` if `0 < N`.
* `eval_reachNaive`, `size_reachNaive`, `two_pow_le_size_reachNaive`: the naive formula
  `∃ M, reachNaive k (X, M) ∧ reachNaive k (M, Y)` expresses the same thing, but has size at
  least `2 ^ k`.
* `reflTransGen_iff_reachIn_card`: on a finite type, reachability in any number of steps is
  reachability in at most `Fintype.card` steps.
* `eval_reach_iff_reflTransGen`, `eval_reach_of_encoding`, `size_reach_self_le`: so
  `reach step N`, of size at most `step.size + 43 * (N + 1) ^ 2`, expresses reachability in
  any number of steps, also for a set of configurations encoded injectively by bit vectors.
* `eval_reachClosed`, `eval_reachClosed_iff_reflTransGen`, `size_reachClosed_le`: the closed
  formula (source and target written in as constants) is true, under every assignment, iff
  the target is reachable from the source.
* `exists_step`: every relation on configurations is expressed by some formula, so the
  hypothesis on `step` in the results above can always be met; `exists_reach_formula` and
  `exists_reach_formula_of_encoding` restate the main results without that hypothesis.

The size of a formula is its number of nodes. A variable occurrence counts as one node; the
bit length of variable names (vector names up to `3 * k + 4`, positions below `N`) is not
counted.

## Idea of the proof

Reachability in at most `m + n` steps is reachability in at most `m` steps to some midpoint
followed by at most `n` steps (`reachIn_add`; "at most" allows staying put). The universally
quantified pair `(U, W)` in `reach (k + 1)` ranges over all pairs of configurations, and the
premise selects exactly the two pairs `(X, M)` and `(M, Y)`; so the body says
`reach k (X, M) ∧ reach k (M, Y)` while containing `reach k` once. The size bound is a
computation. For the last part, the sets of configurations reachable in at most `m` steps grow
strictly until they stop growing for good, which must happen within `Fintype.card` steps.

## What is not proved here

This is the formula construction only. Turing machine configurations, the class PSPACE, and
the computability of `reach step k` by a machine in polynomial time or logarithmic space are
not formalized here, so this file does not state that TQBF is PSPACE-hard. Nothing here says
anything about P versus NP by itself.
-/

namespace PvsNP.QBF

/-- Quantified Boolean formulas over variables of type `V`. -/
inductive QF (V : Type) : Type
  | var (v : V) : QF V
  | tt : QF V
  | ff : QF V
  | neg (a : QF V) : QF V
  | and (a b : QF V) : QF V
  | or (a b : QF V) : QF V
  | ex (v : V) (a : QF V) : QF V
  | all (v : V) (a : QF V) : QF V

namespace QF

variable {V W : Type}

/-- Truth of a formula under an assignment; `ex v a` and `all v a` quantify over the value
of the variable `v`. -/
def eval [DecidableEq V] : QF V → (V → Bool) → Prop
  | var v, σ => σ v = true
  | tt, _ => True
  | ff, _ => False
  | neg a, σ => ¬ a.eval σ
  | and a b, σ => a.eval σ ∧ b.eval σ
  | or a b, σ => a.eval σ ∨ b.eval σ
  | ex v a, σ => ∃ b : Bool, a.eval (Function.update σ v b)
  | all v a, σ => ∀ b : Bool, a.eval (Function.update σ v b)

/-- The number of nodes of a formula. -/
def size : QF V → ℕ
  | var _ => 1
  | tt => 1
  | ff => 1
  | neg a => a.size + 1
  | and a b => a.size + b.size + 1
  | or a b => a.size + b.size + 1
  | ex _ a => a.size + 1
  | all _ a => a.size + 1

/-! ### Implication and equivalence -/

/-- Implication `a → b`, written as `¬ a ∨ b`. -/
def imp (a b : QF V) : QF V := or (neg a) b

/-- Semantics of `imp`. -/
theorem eval_imp [DecidableEq V] (a b : QF V) (σ : V → Bool) :
    (imp a b).eval σ ↔ (a.eval σ → b.eval σ) := by
  simp only [imp, eval]
  tauto

/-- Size of `imp`. -/
theorem size_imp (a b : QF V) : (imp a b).size = a.size + b.size + 2 := by
  simp only [imp, size]
  omega

/-- Equivalence `a ↔ b`, written as `(a → b) ∧ (b → a)`. -/
def iff (a b : QF V) : QF V := and (imp a b) (imp b a)

/-- Semantics of `iff`. -/
theorem eval_iff [DecidableEq V] (a b : QF V) (σ : V → Bool) :
    (iff a b).eval σ ↔ (a.eval σ ↔ b.eval σ) := by
  simp only [iff, eval, eval_imp]
  tauto

/-- Size of `iff`. -/
theorem size_iff (a b : QF V) : (iff a b).size = 2 * a.size + 2 * b.size + 5 := by
  simp only [iff, size, size_imp]
  omega

/-! ### Conjunction and disjunction of a list -/

/-- The conjunction of a list of formulas. -/
def bigAnd : List (QF V) → QF V
  | [] => tt
  | a :: l => and a (bigAnd l)

/-- A conjunction of a list holds iff every member holds. -/
theorem eval_bigAnd [DecidableEq V] (l : List (QF V)) (σ : V → Bool) :
    (bigAnd l).eval σ ↔ ∀ a ∈ l, a.eval σ := by
  induction l with
  | nil => simp [bigAnd, eval]
  | cons a l ih => simp [bigAnd, eval, ih]

/-- A conjunction of `n` formulas of size `s` has size `n * (s + 1) + 1`. -/
theorem size_bigAnd (l : List (QF V)) (s : ℕ) (h : ∀ a ∈ l, a.size = s) :
    (bigAnd l).size = l.length * (s + 1) + 1 := by
  induction l with
  | nil => simp [bigAnd, size]
  | cons a l ih =>
    have h1 : a.size = s := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [bigAnd, size, h1, h2, List.length_cons]
    ring

/-- A conjunction of `n` formulas of size at most `s` has size at most `n * (s + 1) + 1`. -/
theorem size_bigAnd_le (l : List (QF V)) (s : ℕ) (h : ∀ a ∈ l, a.size ≤ s) :
    (bigAnd l).size ≤ l.length * (s + 1) + 1 := by
  induction l with
  | nil => simp [bigAnd, size]
  | cons a l ih =>
    have h1 : a.size ≤ s := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [bigAnd, size, List.length_cons]
    have h3 : (l.length + 1) * (s + 1) + 1 = l.length * (s + 1) + 1 + (s + 1) := by ring
    omega

/-- The disjunction of a list of formulas. -/
def bigOr : List (QF V) → QF V
  | [] => ff
  | a :: l => or a (bigOr l)

/-- A disjunction of a list holds iff some member holds. -/
theorem eval_bigOr [DecidableEq V] (l : List (QF V)) (σ : V → Bool) :
    (bigOr l).eval σ ↔ ∃ a ∈ l, a.eval σ := by
  induction l with
  | nil => simp [bigOr, eval]
  | cons a l ih => simp [bigOr, eval, ih]

/-! ### Block quantifiers -/

/-- Existential quantification over a list of variables. -/
def exs : List V → QF V → QF V
  | [], a => a
  | v :: l, a => ex v (exs l a)

/-- Universal quantification over a list of variables. -/
def alls : List V → QF V → QF V
  | [], a => a
  | v :: l, a => all v (alls l a)

/-- `exs l a` holds under `σ` iff `a` holds under some assignment that agrees with `σ`
outside the variables in `l`. -/
theorem eval_exs [DecidableEq V] (l : List V) (a : QF V) (σ : V → Bool) :
    (exs l a).eval σ ↔ ∃ τ : V → Bool, (∀ v, v ∉ l → τ v = σ v) ∧ a.eval τ := by
  induction l generalizing σ with
  | nil =>
    constructor
    · intro h
      exact ⟨σ, fun _ _ => rfl, h⟩
    · rintro ⟨τ, hτ, h⟩
      have : τ = σ := funext fun v => hτ v (by simp)
      rw [← this]
      exact h
  | cons w l ih =>
    simp only [exs, eval, ih]
    constructor
    · rintro ⟨b, τ, hτ, h⟩
      refine ⟨τ, fun v hv => ?_, h⟩
      rw [hτ v fun hvl => hv (List.mem_cons_of_mem _ hvl)]
      exact Function.update_of_ne (fun hvw => hv (by simp [hvw])) _ _
    · rintro ⟨τ, hτ, h⟩
      refine ⟨τ w, τ, fun v hv => ?_, h⟩
      by_cases hvw : v = w
      · rw [hvw, Function.update_self]
      · rw [Function.update_of_ne hvw]
        exact hτ v (by simp [hvw, hv])

/-- `alls l a` holds under `σ` iff `a` holds under every assignment that agrees with `σ`
outside the variables in `l`. -/
theorem eval_alls [DecidableEq V] (l : List V) (a : QF V) (σ : V → Bool) :
    (alls l a).eval σ ↔ ∀ τ : V → Bool, (∀ v, v ∉ l → τ v = σ v) → a.eval τ := by
  induction l generalizing σ with
  | nil =>
    constructor
    · intro h τ hτ
      have : τ = σ := funext fun v => hτ v (by simp)
      rw [this]
      exact h
    · intro h
      exact h σ fun _ _ => rfl
  | cons w l ih =>
    simp only [alls, eval, ih]
    constructor
    · intro h τ hτ
      refine h (τ w) τ fun v hv => ?_
      by_cases hvw : v = w
      · rw [hvw, Function.update_self]
      · rw [Function.update_of_ne hvw]
        exact hτ v (by simp [hvw, hv])
    · intro h b τ hτ
      refine h τ fun v hv => ?_
      rw [hτ v fun hvl => hv (List.mem_cons_of_mem _ hvl)]
      exact Function.update_of_ne (fun hvw => hv (by simp [hvw])) _ _

/-- A block of existential quantifiers adds one node per variable. -/
theorem size_exs (l : List V) (a : QF V) : (exs l a).size = a.size + l.length := by
  induction l with
  | nil => simp [exs]
  | cons w l ih =>
    simp only [exs, size, ih, List.length_cons]
    omega

/-- A block of universal quantifiers adds one node per variable. -/
theorem size_alls (l : List V) (a : QF V) : (alls l a).size = a.size + l.length := by
  induction l with
  | nil => simp [alls]
  | cons w l ih =>
    simp only [alls, size, ih, List.length_cons]
    omega

/-! ### Renaming variables -/

/-- Rename every variable, free or bound, along `f`. -/
def rename (f : V → W) : QF V → QF W
  | var v => var (f v)
  | tt => tt
  | ff => ff
  | neg a => neg (a.rename f)
  | and a b => and (a.rename f) (b.rename f)
  | or a b => or (a.rename f) (b.rename f)
  | ex v a => ex (f v) (a.rename f)
  | all v a => all (f v) (a.rename f)

/-- Renaming along an injective map: the renamed formula holds under `σ` iff the original
holds under `σ ∘ f`. -/
theorem eval_rename [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (a : QF V) (σ : W → Bool) : (a.rename f).eval σ ↔ a.eval (σ ∘ f) := by
  induction a generalizing σ with
  | var v => simp [rename, eval]
  | tt => simp [rename, eval]
  | ff => simp [rename, eval]
  | neg a ih => simp only [rename, eval, ih]
  | and a b iha ihb => simp only [rename, eval, iha, ihb]
  | or a b iha ihb => simp only [rename, eval, iha, ihb]
  | ex v a ih => simp only [rename, eval, ih, Function.update_comp_eq_of_injective _ hf]
  | all v a ih => simp only [rename, eval, ih, Function.update_comp_eq_of_injective _ hf]

/-- Renaming does not change the size. -/
theorem size_rename (f : V → W) (a : QF V) : (a.rename f).size = a.size := by
  induction a with
  | var v => rfl
  | tt => rfl
  | ff => rfl
  | neg a ih => simp only [rename, size, ih]
  | and a b iha ihb => simp only [rename, size, iha, ihb]
  | or a b iha ihb => simp only [rename, size, iha, ihb]
  | ex v a ih => simp only [rename, size, ih]
  | all v a ih => simp only [rename, size, ih]

end QF

open QF

/-! ### Vectors of variables -/

/-- Variables for formulas about configurations of `N` bits: `(x, i)` is position `i` of the
vector named `x`. -/
abbrev Var (N : ℕ) : Type := ℕ × Fin N

variable {N : ℕ}

/-- The configuration held by the vector named `x` under the assignment `σ`. -/
def vec (σ : Var N → Bool) (x : ℕ) : Fin N → Bool := fun i => σ (x, i)

/-- Overwrite the vector named `x` with the configuration `d`. -/
def setVec (σ : Var N → Bool) (x : ℕ) (d : Fin N → Bool) : Var N → Bool :=
  fun v => if v.1 = x then d v.2 else σ v

/-- Reading the vector that was just overwritten. -/
@[simp]
theorem vec_setVec_same (σ : Var N → Bool) (x : ℕ) (d : Fin N → Bool) :
    vec (setVec σ x d) x = d := by
  funext i
  simp [vec, setVec]

/-- Reading a vector other than the one that was overwritten. -/
theorem vec_setVec_ne (σ : Var N → Bool) {x y : ℕ} (d : Fin N → Bool) (h : y ≠ x) :
    vec (setVec σ x d) y = vec σ y := by
  funext i
  simp [vec, setVec, h]

/-- The list of variables of the vector named `x`. -/
def varsOf (N : ℕ) (x : ℕ) : List (Var N) := List.ofFn fun i : Fin N => (x, i)

/-- A variable belongs to the vector `x` iff its name is `x`. -/
theorem mem_varsOf (x : ℕ) (v : Var N) : v ∈ varsOf N x ↔ v.1 = x := by
  simp only [varsOf, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro h
    exact ⟨v.2, by rw [← h]⟩

/-- A vector has `N` variables. -/
theorem length_varsOf (x : ℕ) : (varsOf N x).length = N := by
  simp [varsOf]

/-- An assignment agrees with `σ` outside the vector `x` iff it is `σ` with that vector
overwritten. -/
theorem agree_iff_setVec (σ τ : Var N → Bool) (x : ℕ) :
    (∀ v, v ∉ varsOf N x → τ v = σ v) ↔ τ = setVec σ x (vec τ x) := by
  constructor
  · intro h
    funext v
    by_cases hv : v.1 = x
    · simp only [setVec, hv, ↓reduceIte, vec]
      rw [← hv]
    · simp only [setVec, hv, ↓reduceIte]
      exact h v (by rwa [mem_varsOf])
  · intro h v hv
    rw [mem_varsOf] at hv
    rw [h]
    simp [setVec, hv]

/-- The formula `x = y` for two vectors: `⋀ i, (x i ↔ y i)`. -/
def eqVec (x y : ℕ) : QF (Var N) :=
  bigAnd (List.ofFn fun i : Fin N => iff (var (x, i)) (var (y, i)))

/-- `eqVec x y` holds iff the vectors `x` and `y` hold the same configuration. -/
theorem eval_eqVec (x y : ℕ) (σ : Var N → Bool) :
    (eqVec x y).eval σ ↔ vec σ x = vec σ y := by
  simp only [eqVec, eval_bigAnd, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    eval_iff, eval, funext_iff, vec]
  refine forall_congr' fun i => ?_
  cases σ (x, i) <;> cases σ (y, i) <;> simp

/-- `eqVec x y` has `10 * N + 1` nodes. -/
theorem size_eqVec (x y : ℕ) : (eqVec x y : QF (Var N)).size = 10 * N + 1 := by
  rw [eqVec, size_bigAnd _ 9, List.length_ofFn]
  · omega
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simp [size_iff, size]

/-- The formula saying that the vector `x` holds the constant configuration `c`. -/
def constVec (x : ℕ) (c : Fin N → Bool) : QF (Var N) :=
  bigAnd (List.ofFn fun i : Fin N => if c i then var (x, i) else neg (var (x, i)))

/-- `constVec x c` holds iff the vector `x` holds the configuration `c`. -/
theorem eval_constVec (x : ℕ) (c : Fin N → Bool) (σ : Var N → Bool) :
    (constVec x c).eval σ ↔ vec σ x = c := by
  simp only [constVec, eval_bigAnd, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, funext_iff, vec]
  refine forall_congr' fun i => ?_
  cases h : c i <;> simp [eval]

/-- `constVec x c` has at most `3 * N + 1` nodes. -/
theorem size_constVec_le (x : ℕ) (c : Fin N → Bool) : (constVec x c).size ≤ 3 * N + 1 := by
  refine (size_bigAnd_le _ 2 ?_).trans ?_
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    split_ifs <;> simp [size]
  · rw [List.length_ofFn]
    omega

/-- Existential quantification over the vector named `x`. -/
def exVec (x : ℕ) (a : QF (Var N)) : QF (Var N) := exs (varsOf N x) a

/-- Universal quantification over the vector named `x`. -/
def allVec (x : ℕ) (a : QF (Var N)) : QF (Var N) := alls (varsOf N x) a

/-- `∃ x, a` holds iff `a` holds after overwriting the vector `x` with some configuration. -/
theorem eval_exVec (x : ℕ) (a : QF (Var N)) (σ : Var N → Bool) :
    (exVec x a).eval σ ↔ ∃ d : Fin N → Bool, a.eval (setVec σ x d) := by
  rw [exVec, eval_exs]
  constructor
  · rintro ⟨τ, hτ, h⟩
    rw [agree_iff_setVec] at hτ
    exact ⟨vec τ x, by rwa [← hτ]⟩
  · rintro ⟨d, h⟩
    refine ⟨setVec σ x d, ?_, h⟩
    rw [agree_iff_setVec, vec_setVec_same]

/-- `∀ x, a` holds iff `a` holds after overwriting the vector `x` with any configuration. -/
theorem eval_allVec (x : ℕ) (a : QF (Var N)) (σ : Var N → Bool) :
    (allVec x a).eval σ ↔ ∀ d : Fin N → Bool, a.eval (setVec σ x d) := by
  rw [allVec, eval_alls]
  constructor
  · intro h d
    refine h (setVec σ x d) ?_
    rw [agree_iff_setVec, vec_setVec_same]
  · intro h τ hτ
    rw [agree_iff_setVec] at hτ
    rw [hτ]
    exact h _

/-- Quantifying a vector existentially adds `N` nodes. -/
theorem size_exVec (x : ℕ) (a : QF (Var N)) : (exVec x a).size = a.size + N := by
  rw [exVec, size_exs, length_varsOf]

/-- Quantifying a vector universally adds `N` nodes. -/
theorem size_allVec (x : ℕ) (a : QF (Var N)) : (allVec x a).size = a.size + N := by
  rw [allVec, size_alls, length_varsOf]

/-! ### Reachability in a bounded number of steps -/

section Reach

variable {α : Type}

/-- `Steps R n a b`: there is a path of exactly `n` steps of `R` from `a` to `b`. -/
def Steps (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ z, R a z ∧ Steps R n z b

/-- `ReachIn R m a b`: `b` is reachable from `a` in at most `m` steps of `R`. -/
def ReachIn (R : α → α → Prop) (m : ℕ) (a b : α) : Prop := ∃ n, n ≤ m ∧ Steps R n a b

/-- A path of `m + n` steps is a path of `m` steps followed by a path of `n` steps. -/
theorem steps_add (R : α → α → Prop) (m n : ℕ) (a b : α) :
    Steps R (m + n) a b ↔ ∃ z, Steps R m a z ∧ Steps R n z b := by
  induction m generalizing a with
  | zero => simp [Steps]
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [Steps, ih]
    constructor
    · rintro ⟨z, hz, w, h1, h2⟩
      exact ⟨w, ⟨z, hz, h1⟩, h2⟩
    · rintro ⟨w, ⟨z, hz, h1⟩, h2⟩
      exact ⟨z, hz, w, h1, h2⟩

/-- Every point is reachable from itself, in zero steps. -/
theorem reachIn_refl (R : α → α → Prop) (m : ℕ) (a : α) : ReachIn R m a a :=
  ⟨0, Nat.zero_le _, rfl⟩

/-- Allowing more steps keeps reachability. -/
theorem reachIn_mono (R : α → α → Prop) {m m' : ℕ} (h : m ≤ m') {a b : α}
    (hab : ReachIn R m a b) : ReachIn R m' a b := by
  obtain ⟨n, hn, hs⟩ := hab
  exact ⟨n, hn.trans h, hs⟩

/-- Reachability in at most one step. -/
theorem reachIn_one (R : α → α → Prop) (a b : α) : ReachIn R 1 a b ↔ a = b ∨ R a b := by
  constructor
  · rintro ⟨n, hn, hs⟩
    interval_cases n
    · exact Or.inl hs
    · obtain ⟨z, hz, rfl⟩ := hs
      exact Or.inr hz
  · rintro (rfl | h)
    · exact reachIn_refl R 1 a
    · exact ⟨1, le_rfl, b, h, rfl⟩

/-- Reachability in at most `m + n` steps goes through a midpoint: at most `m` steps to it
and at most `n` steps from it. -/
theorem reachIn_add (R : α → α → Prop) (m n : ℕ) (a b : α) :
    ReachIn R (m + n) a b ↔ ∃ z, ReachIn R m a z ∧ ReachIn R n z b := by
  constructor
  · rintro ⟨j, hj, hs⟩
    have hsplit : j = min j m + (j - min j m) := by omega
    rw [hsplit, steps_add] at hs
    obtain ⟨z, h1, h2⟩ := hs
    exact ⟨z, ⟨_, Nat.min_le_right _ _, h1⟩, ⟨_, by omega, h2⟩⟩
  · rintro ⟨z, ⟨n1, hn1, h1⟩, ⟨n2, hn2, h2⟩⟩
    exact ⟨n1 + n2, Nat.add_le_add hn1 hn2, (steps_add R n1 n2 a b).mpr ⟨z, h1, h2⟩⟩

/-- A path of one more step, with the extra step at the end. -/
theorem reachIn_succ_of_tail (R : α → α → Prop) {m : ℕ} {a b z : α} (h : ReachIn R m a b)
    (hbz : R b z) : ReachIn R (m + 1) a z :=
  (reachIn_add R m 1 a z).mpr ⟨b, h, (reachIn_one R b z).mpr (Or.inr hbz)⟩

/-- Reachable in at most `m` steps implies reachable. -/
theorem ReachIn.reflTransGen {R : α → α → Prop} {m : ℕ} {a b : α} (h : ReachIn R m a b) :
    Relation.ReflTransGen R a b := by
  obtain ⟨n, -, hs⟩ := h
  induction n generalizing a with
  | zero =>
    rw [show a = b from hs]
  | succ n ih =>
    obtain ⟨z, hz, hs'⟩ := hs
    exact Relation.ReflTransGen.head hz (ih hs')

/-- Reachability in any number of steps is reachability in at most `m` steps for some `m`. -/
theorem reflTransGen_iff_exists_reachIn (R : α → α → Prop) (a b : α) :
    Relation.ReflTransGen R a b ↔ ∃ m, ReachIn R m a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, reachIn_refl R 0 a⟩
    | tail _ hbc ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, reachIn_succ_of_tail R hm hbc⟩
  · rintro ⟨m, hm⟩
    exact hm.reflTransGen

end Reach

/-! ### The reachability formula -/

/-- The family `step` of formulas expresses the relation `R` on configurations: for distinct
vector names `x` and `y`, `step x y` is true exactly when the configurations held by `x` and
`y` are related by `R` (so its truth does not depend on any other variable). -/
def Expresses (step : ℕ → ℕ → QF (Var N)) (R : (Fin N → Bool) → (Fin N → Bool) → Prop) :
    Prop :=
  ∀ x y, x ≠ y → ∀ σ : Var N → Bool, (step x y).eval σ ↔ R (vec σ x) (vec σ y)

/-- The Stockmeyer–Meyer formula for "the configuration in vector `y` is reachable from the
one in vector `x` in at most `2 ^ k` steps". Level `k + 1` binds the fresh vectors
`3 * k + 2` (midpoint), `3 * k + 3` and `3 * k + 4` (a universally quantified pair), and
contains the level `k` formula once, with that pair as its source and target. -/
def reachAt (step : ℕ → ℕ → QF (Var N)) : ℕ → ℕ → ℕ → QF (Var N)
  | 0, x, y => or (eqVec x y) (step x y)
  | k + 1, x, y =>
    exVec (3 * k + 2) (allVec (3 * k + 3) (allVec (3 * k + 4)
      (imp
        (or (and (eqVec (3 * k + 3) x) (eqVec (3 * k + 4) (3 * k + 2)))
          (and (eqVec (3 * k + 3) (3 * k + 2)) (eqVec (3 * k + 4) y)))
        (reachAt step k (3 * k + 3) (3 * k + 4)))))

/-- The vector name `x` is not one of the names `2, …, 3 * k + 1`, which are the names bound
by the quantifiers that `reachAt` introduces up to level `k`. -/
def Fresh (k x : ℕ) : Prop := x < 2 ∨ 3 * k + 2 ≤ x

/-- **Correctness of the Stockmeyer–Meyer formula.** If `step` expresses `R`, and `x ≠ y` are
vector names not bound inside the formula, then `reachAt step k x y` is true under `σ` iff
the configuration in `y` is reachable from the one in `x` in at most `2 ^ k` steps of `R`. -/
theorem eval_reachAt {step : ℕ → ℕ → QF (Var N)}
    {R : (Fin N → Bool) → (Fin N → Bool) → Prop} (hstep : Expresses step R) :
    ∀ (k x y : ℕ), x ≠ y → Fresh k x → Fresh k y → ∀ σ : Var N → Bool,
      (reachAt step k x y).eval σ ↔ ReachIn R (2 ^ k) (vec σ x) (vec σ y)
  | 0, x, y, hxy, _, _, σ => by
    simp only [reachAt, eval, eval_eqVec, hstep x y hxy σ, pow_zero, reachIn_one]
  | k + 1, x, y, _, hx, hy, σ => by
    have ih := eval_reachAt hstep k (3 * k + 3) (3 * k + 4) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))
    have hx2 : x ≠ 3 * k + 2 := by unfold Fresh at hx; omega
    have hx3 : x ≠ 3 * k + 3 := by unfold Fresh at hx; omega
    have hx4 : x ≠ 3 * k + 4 := by unfold Fresh at hx; omega
    have hy2 : y ≠ 3 * k + 2 := by unfold Fresh at hy; omega
    have hy3 : y ≠ 3 * k + 3 := by unfold Fresh at hy; omega
    have hy4 : y ≠ 3 * k + 4 := by unfold Fresh at hy; omega
    have h23 : 3 * k + 2 ≠ 3 * k + 3 := by omega
    have h24 : 3 * k + 2 ≠ 3 * k + 4 := by omega
    have h34 : 3 * k + 3 ≠ 3 * k + 4 := by omega
    simp only [reachAt, eval_exVec, eval_allVec, eval_imp, eval, eval_eqVec, ih,
      vec_setVec_same, vec_setVec_ne _ _ hx2, vec_setVec_ne _ _ hx3, vec_setVec_ne _ _ hx4,
      vec_setVec_ne _ _ hy2, vec_setVec_ne _ _ hy3, vec_setVec_ne _ _ hy4,
      vec_setVec_ne _ _ h23, vec_setVec_ne _ _ h24, vec_setVec_ne _ _ h34]
    rw [pow_succ, Nat.mul_two, reachIn_add]
    constructor
    · rintro ⟨dm, h⟩
      exact ⟨dm, h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨dm, h1, h2⟩
      refine ⟨dm, ?_⟩
      rintro du dw (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h1
      · exact h2

/-- **Size of the Stockmeyer–Meyer formula**: linear in `k`. Each level adds three block
quantifiers and four vector equalities around a single copy of the previous level. -/
theorem size_reachAt {step : ℕ → ℕ → QF (Var N)} {s : ℕ} (hs : ∀ x y, (step x y).size = s) :
    ∀ k x y : ℕ, (reachAt step k x y).size = s + 10 * N + 2 + k * (43 * N + 9)
  | 0, x, y => by
    simp only [reachAt, size, size_eqVec, hs]
    omega
  | k + 1, x, y => by
    simp only [reachAt, size_exVec, size_allVec, size_imp, size, size_eqVec,
      size_reachAt hs k]
    ring

/-- A size bound of the shape `step size + constant * (k + 1) * (N + 1)`. -/
theorem size_reachAt_le {step : ℕ → ℕ → QF (Var N)} {s : ℕ} (hs : ∀ x y, (step x y).size = s)
    (k x y : ℕ) : (reachAt step k x y).size ≤ s + 43 * (k + 1) * (N + 1) := by
  rw [size_reachAt hs]
  have h1 : 43 * (k + 1) * (N + 1) = 43 * (k * N) + 43 * k + 43 * N + 43 := by ring
  have h2 : k * (43 * N + 9) = 43 * (k * N) + 9 * k := by ring
  omega

/-! ### A single step formula: renaming its two vectors -/

/-- A permutation of the vector names that sends `0` to `x` and `1` to `y` (when `x ≠ y`). -/
def nameSwap (x y : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap 0 x).trans (Equiv.swap (Equiv.swap 0 x 1) y)

/-- `nameSwap x y` sends the name `0` to `x`. -/
theorem nameSwap_zero {x y : ℕ} (h : x ≠ y) : nameSwap x y 0 = x := by
  simp only [nameSwap, Equiv.trans_apply, Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun hx => ?_) h
  have h01 : (Equiv.swap 0 x) x = (Equiv.swap 0 x) (Equiv.swap 0 x 1) := congrArg _ hx
  simp at h01

/-- `nameSwap x y` sends the name `1` to `y`. -/
theorem nameSwap_one (x y : ℕ) : nameSwap x y 1 = y := by
  simp [nameSwap]

/-- The formula `step`, which talks about the vectors `0` (source) and `1` (target), with
these two vectors renamed to `x` and `y`. All other vector names are permuted as well. -/
def stepAt (step : QF (Var N)) (x y : ℕ) : QF (Var N) :=
  step.rename (Prod.map (nameSwap x y) id)

/-- If the single formula `step` expresses `R` on the vectors `0` and `1`, then its renamings
express `R` on every pair of distinct vectors. -/
theorem expresses_stepAt {step : QF (Var N)} {R : (Fin N → Bool) → (Fin N → Bool) → Prop}
    (hstep : ∀ σ : Var N → Bool, step.eval σ ↔ R (vec σ 0) (vec σ 1)) :
    Expresses (stepAt step) R := by
  intro x y hxy σ
  have hinj : Function.Injective (Prod.map (nameSwap x y) (id : Fin N → Fin N)) :=
    Function.Injective.prodMap (nameSwap x y).injective Function.injective_id
  have h0 : vec (σ ∘ Prod.map (nameSwap x y) id) 0 = vec σ x := by
    funext i
    simp [vec, nameSwap_zero hxy]
  have h1 : vec (σ ∘ Prod.map (nameSwap x y) id) 1 = vec σ y := by
    funext i
    simp [vec, nameSwap_one]
  rw [stepAt, eval_rename hinj, hstep, h0, h1]

/-- **The Stockmeyer–Meyer formula** built from one step formula. Its source is the vector
`0` and its target is the vector `1`, as for `step`. -/
def reach (step : QF (Var N)) (k : ℕ) : QF (Var N) := reachAt (stepAt step) k 0 1

/-- **Correctness.** If `step` is true exactly when the vectors `0` and `1` hold
configurations related by `R`, then `reach step k` is true exactly when the configuration in
vector `1` is reachable from the one in vector `0` in at most `2 ^ k` steps of `R`. -/
theorem eval_reach {step : QF (Var N)} {R : (Fin N → Bool) → (Fin N → Bool) → Prop}
    (hstep : ∀ σ : Var N → Bool, step.eval σ ↔ R (vec σ 0) (vec σ 1)) (k : ℕ)
    (σ : Var N → Bool) :
    (reach step k).eval σ ↔ ReachIn R (2 ^ k) (vec σ 0) (vec σ 1) :=
  eval_reachAt (expresses_stepAt hstep) k 0 1 (by omega) (Or.inl (by omega))
    (Or.inl (by omega)) σ

/-- **Size, exactly.** `reach step k` has `step.size + 10 * N + 2 + k * (43 * N + 9)` nodes:
linear in `k`, for paths of length up to `2 ^ k`. -/
theorem size_reach (step : QF (Var N)) (k : ℕ) :
    (reach step k).size = step.size + 10 * N + 2 + k * (43 * N + 9) :=
  size_reachAt (fun _ _ => size_rename _ _) k 0 1

/-- **Size bound.** `(reach step k).size ≤ step.size + 43 * (k + 1) * (N + 1)`. -/
theorem size_reach_le (step : QF (Var N)) (k : ℕ) :
    (reach step k).size ≤ step.size + 43 * (k + 1) * (N + 1) :=
  size_reachAt_le (fun _ _ => size_rename _ _) k 0 1

/-- **Size bound** for at least one bit: `(reach step k).size ≤ step.size + 52 * (k + 1) * N`. -/
theorem size_reach_le_of_pos (step : QF (Var N)) (k : ℕ) (hN : 0 < N) :
    (reach step k).size ≤ step.size + 52 * (k + 1) * N := by
  rw [size_reach]
  have h1 : 52 * (k + 1) * N = 52 * (k * N) + 52 * N := by ring
  have h2 : k * (43 * N + 9) = 43 * (k * N) + 9 * k := by ring
  have h3 : k ≤ k * N := Nat.le_mul_of_pos_right k hN
  omega

/-! ### Contrast: the naive formula has exponential size -/

/-- The naive formula for reachability in at most `2 ^ k` steps:
`reachNaive (k + 1) (X, Y) := ∃ M, reachNaive k (X, M) ∧ reachNaive k (M, Y)`, with two copies
of the previous level. Level `k + 1` binds the vector `k + 2`. -/
def reachNaive (step : ℕ → ℕ → QF (Var N)) : ℕ → ℕ → ℕ → QF (Var N)
  | 0, x, y => or (eqVec x y) (step x y)
  | k + 1, x, y =>
    exVec (k + 2) (and (reachNaive step k x (k + 2)) (reachNaive step k (k + 2) y))

/-- The vector name `x` is not one of the names `2, …, k + 1`, which are the names bound by
the quantifiers that `reachNaive` introduces up to level `k`. -/
def FreshNaive (k x : ℕ) : Prop := x < 2 ∨ k + 2 ≤ x

/-- The naive formula is also correct. -/
theorem eval_reachNaive {step : ℕ → ℕ → QF (Var N)}
    {R : (Fin N → Bool) → (Fin N → Bool) → Prop} (hstep : Expresses step R) :
    ∀ (k x y : ℕ), x ≠ y → FreshNaive k x → FreshNaive k y → ∀ σ : Var N → Bool,
      (reachNaive step k x y).eval σ ↔ ReachIn R (2 ^ k) (vec σ x) (vec σ y)
  | 0, x, y, hxy, _, _, σ => by
    simp only [reachNaive, eval, eval_eqVec, hstep x y hxy σ, pow_zero, reachIn_one]
  | k + 1, x, y, _, hx, hy, σ => by
    have hx2 : x ≠ k + 2 := by unfold FreshNaive at hx; omega
    have hy2 : y ≠ k + 2 := by unfold FreshNaive at hy; omega
    have ih1 := eval_reachNaive hstep k x (k + 2) hx2 (by unfold FreshNaive at hx ⊢; omega)
      (Or.inr (by omega))
    have ih2 := eval_reachNaive hstep k (k + 2) y hy2.symm (Or.inr (by omega))
      (by unfold FreshNaive at hy ⊢; omega)
    simp only [reachNaive, eval_exVec, eval, ih1, ih2, vec_setVec_same,
      vec_setVec_ne _ _ hx2, vec_setVec_ne _ _ hy2]
    rw [pow_succ, Nat.mul_two, reachIn_add]

/-- The size of the naive formula, exactly: it doubles at every level. -/
theorem size_reachNaive {step : ℕ → ℕ → QF (Var N)} {s : ℕ}
    (hs : ∀ x y, (step x y).size = s) :
    ∀ k x y : ℕ, (reachNaive step k x y).size + (N + 1) = 2 ^ k * (s + 11 * N + 3)
  | 0, x, y => by
    simp only [reachNaive, size, size_eqVec, hs]
    omega
  | k + 1, x, y => by
    have h1 := size_reachNaive hs k x (k + 2)
    have h2 := size_reachNaive hs k (k + 2) y
    have h3 : 2 ^ (k + 1) * (s + 11 * N + 3) =
        2 ^ k * (s + 11 * N + 3) + 2 ^ k * (s + 11 * N + 3) := by ring
    simp only [reachNaive, size_exVec, size]
    omega

/-- **The naive formula is exponentially long**: at least `2 ^ k` nodes, whatever `step` is. -/
theorem two_pow_le_size_reachNaive (step : ℕ → ℕ → QF (Var N)) :
    ∀ k x y : ℕ, 2 ^ k ≤ (reachNaive step k x y).size
  | 0, x, y => by
    simp only [reachNaive, size]
    omega
  | k + 1, x, y => by
    have h1 := two_pow_le_size_reachNaive step k x (k + 2)
    have h2 := two_pow_le_size_reachNaive step k (k + 2) y
    simp only [reachNaive, size_exVec, size]
    rw [pow_succ]
    omega

/-! ### Reachability in any number of steps -/

section Pigeonhole

variable {α : Type}

/-- If the set of points reachable from `a` in at most `m` steps is closed under `R`, it
contains everything reachable from `a`. -/
theorem reachIn_of_closed {R : α → α → Prop} {m : ℕ} {a : α}
    (hcl : ∀ b z, ReachIn R m a b → R b z → ReachIn R m a z) {b : α}
    (h : Relation.ReflTransGen R a b) : ReachIn R m a b := by
  induction h with
  | refl => exact reachIn_refl R m a
  | tail _ hbc ih => exact hcl _ _ ih hbc

/-- The sets of points reachable in at most `m` steps grow strictly until one of them is
closed under `R`: either more than `m` points are reachable in at most `m` steps, or some
earlier set is closed. -/
theorem card_reachIn_or_closed [Finite α] (R : α → α → Prop) (a : α) (m : ℕ) :
    m + 1 ≤ {b | ReachIn R m a b}.ncard ∨
      ∃ m', m' ≤ m ∧ ∀ b z, ReachIn R m' a b → R b z → ReachIn R m' a z := by
  induction m with
  | zero =>
    left
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨a, reachIn_refl R 0 a⟩)
  | succ m ih =>
    rcases ih with h | ⟨m', hm', hcl⟩
    · by_cases hcl : ∀ b z, ReachIn R m a b → R b z → ReachIn R m a z
      · exact Or.inr ⟨m, Nat.le_succ m, hcl⟩
      · left
        simp only [not_forall] at hcl
        obtain ⟨b, z, hb, hbz, hz⟩ := hcl
        have hss : {b | ReachIn R m a b} ⊂ {b | ReachIn R (m + 1) a b} := by
          refine ⟨fun c hc => reachIn_mono R (Nat.le_succ m) hc, fun hsub => hz (hsub ?_)⟩
          exact reachIn_succ_of_tail R hb hbz
        have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
        omega
    · exact Or.inr ⟨m', hm'.trans (Nat.le_succ m), hcl⟩

/-- **Pigeonhole for paths.** On a finite type, whatever is reachable is reachable in at most
`Fintype.card` steps. -/
theorem reflTransGen_iff_reachIn_card [Fintype α] (R : α → α → Prop) (a b : α) :
    Relation.ReflTransGen R a b ↔ ReachIn R (Fintype.card α) a b := by
  refine ⟨fun h => ?_, fun h => h.reflTransGen⟩
  rcases card_reachIn_or_closed R a (Fintype.card α) with hbig | ⟨m', hm', hcl⟩
  · have hle := Set.ncard_le_card {b | ReachIn R (Fintype.card α) a b}
    rw [Nat.card_eq_fintype_card] at hle
    omega
  · exact reachIn_mono R hm' (reachIn_of_closed hcl h)

/-- Reachability is preserved and reflected by an injective encoding, when the relation on
codes is the image of the relation on the encoded objects. -/
theorem reflTransGen_encode {β : Type} {enc : α → β} (henc : Function.Injective enc)
    (S : α → α → Prop) (a b : α) :
    Relation.ReflTransGen (fun u v => ∃ a' b', enc a' = u ∧ enc b' = v ∧ S a' b')
      (enc a) (enc b) ↔ Relation.ReflTransGen S a b := by
  constructor
  · intro h
    have key : ∀ v, Relation.ReflTransGen
        (fun u v => ∃ a' b', enc a' = u ∧ enc b' = v ∧ S a' b') (enc a) v →
        ∃ b', enc b' = v ∧ Relation.ReflTransGen S a b' := by
      intro v hv
      induction hv with
      | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hstep ih =>
        obtain ⟨b', hb', hab'⟩ := ih
        obtain ⟨a'', b'', ha'', hb'', hS⟩ := hstep
        have : a'' = b' := henc (ha''.trans hb'.symm)
        subst this
        exact ⟨b'', hb'', hab'.tail hS⟩
    obtain ⟨b', hb', hab'⟩ := key _ h
    rw [← henc hb']
    exact hab'
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hS ih => exact ih.tail ⟨_, _, rfl, rfl, hS⟩

end Pigeonhole

/-- On configurations of `N` bits, reachable means reachable in at most `2 ^ N` steps. -/
theorem reflTransGen_iff_reachIn_two_pow (R : (Fin N → Bool) → (Fin N → Bool) → Prop)
    (a b : Fin N → Bool) : Relation.ReflTransGen R a b ↔ ReachIn R (2 ^ N) a b := by
  rw [reflTransGen_iff_reachIn_card]
  simp

/-- **Reachability in any number of steps is a short formula.** If `step` expresses `R`, then
`reach step N` is true exactly when the configuration in vector `1` is reachable from the one
in vector `0` by any number of steps of `R`. -/
theorem eval_reach_iff_reflTransGen {step : QF (Var N)}
    {R : (Fin N → Bool) → (Fin N → Bool) → Prop}
    (hstep : ∀ σ : Var N → Bool, step.eval σ ↔ R (vec σ 0) (vec σ 1)) (σ : Var N → Bool) :
    (reach step N).eval σ ↔ Relation.ReflTransGen R (vec σ 0) (vec σ 1) := by
  rw [eval_reach hstep, reflTransGen_iff_reachIn_two_pow]

/-- The formula `reach step N` has size at most `step.size + 43 * (N + 1) ^ 2`. -/
theorem size_reach_self_le (step : QF (Var N)) :
    (reach step N).size ≤ step.size + 43 * (N + 1) ^ 2 := by
  have h := size_reach_le step N
  have h2 : 43 * (N + 1) * (N + 1) = 43 * (N + 1) ^ 2 := by ring
  omega

/-- **Encoded configurations.** Let `enc` encode a type `C` of configurations injectively by
`N` bits, and let `step` be true exactly when the vectors `0` and `1` hold the codes of two
configurations related by `S`. Then `reach step N` is true under an assignment giving the
codes of `a` and `b` exactly when `b` is reachable from `a` by any number of steps of `S`. -/
theorem eval_reach_of_encoding {C : Type} {enc : C → Fin N → Bool}
    (henc : Function.Injective enc) {S : C → C → Prop} {step : QF (Var N)}
    (hstep : ∀ σ : Var N → Bool,
      step.eval σ ↔ ∃ a b, enc a = vec σ 0 ∧ enc b = vec σ 1 ∧ S a b)
    (σ : Var N → Bool) (a b : C) (ha : vec σ 0 = enc a) (hb : vec σ 1 = enc b) :
    (reach step N).eval σ ↔ Relation.ReflTransGen S a b := by
  rw [eval_reach_iff_reflTransGen
    (R := fun u v => ∃ a' b', enc a' = u ∧ enc b' = v ∧ S a' b') hstep, ha, hb,
    reflTransGen_encode henc]

/-! ### The closed formula -/

/-- The closed quantified Boolean formula "`c'` is reachable from `c` in at most `2 ^ k`
steps": the source and the target are quantified and fixed to the constants `c` and `c'`. -/
def reachClosed (step : QF (Var N)) (k : ℕ) (c c' : Fin N → Bool) : QF (Var N) :=
  exVec 0 (exVec 1 (and (and (constVec 0 c) (constVec 1 c')) (reach step k)))

/-- The closed formula is true, under any assignment, exactly when `c'` is reachable from `c`
in at most `2 ^ k` steps. -/
theorem eval_reachClosed {step : QF (Var N)} {R : (Fin N → Bool) → (Fin N → Bool) → Prop}
    (hstep : ∀ σ : Var N → Bool, step.eval σ ↔ R (vec σ 0) (vec σ 1)) (k : ℕ)
    (c c' : Fin N → Bool) (σ : Var N → Bool) :
    (reachClosed step k c c').eval σ ↔ ReachIn R (2 ^ k) c c' := by
  have h01 : (0 : ℕ) ≠ 1 := by omega
  simp only [reachClosed, eval_exVec, eval, eval_constVec, eval_reach hstep, vec_setVec_same,
    vec_setVec_ne _ _ h01]
  constructor
  · rintro ⟨d, d', ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨c, c', ⟨rfl, rfl⟩, h⟩

/-- The closed formula `reachClosed step N c c'` is true exactly when `c'` is reachable from
`c` by any number of steps. -/
theorem eval_reachClosed_iff_reflTransGen {step : QF (Var N)}
    {R : (Fin N → Bool) → (Fin N → Bool) → Prop}
    (hstep : ∀ σ : Var N → Bool, step.eval σ ↔ R (vec σ 0) (vec σ 1))
    (c c' : Fin N → Bool) (σ : Var N → Bool) :
    (reachClosed step N c c').eval σ ↔ Relation.ReflTransGen R c c' := by
  rw [eval_reachClosed hstep, reflTransGen_iff_reachIn_two_pow]

/-- The closed formula is still short. -/
theorem size_reachClosed_le (step : QF (Var N)) (k : ℕ) (c c' : Fin N → Bool) :
    (reachClosed step k c c').size ≤ step.size + 43 * (k + 1) * (N + 1) + 8 * N + 4 := by
  have h := size_reach_le step k
  have h0 := size_constVec_le 0 c
  have h1 := size_constVec_le 1 c'
  simp only [reachClosed, size_exVec, size]
  omega

/-! ### The hypothesis on `step` can always be met -/

/-- Every relation on configurations is expressed by some formula over the vectors `0` and
`1` (a disjunction over all related pairs; it may be exponentially long). -/
theorem exists_step (R : (Fin N → Bool) → (Fin N → Bool) → Prop) :
    ∃ step : QF (Var N), ∀ σ : Var N → Bool, step.eval σ ↔ R (vec σ 0) (vec σ 1) := by
  classical
  refine ⟨bigOr (((Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool))).filter
    fun p => R p.1 p.2).toList.map fun p => and (constVec 0 p.1) (constVec 1 p.2)),
    fun σ => ?_⟩
  simp only [eval_bigOr, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    simp only [eval, eval_constVec] at h
    rw [h.1, h.2]
    exact hp
  · intro h
    exact ⟨_, ⟨(vec σ 0, vec σ 1), h, rfl⟩, by simp [eval, eval_constVec]⟩

/-- **Summary, without hypotheses.** For every relation `R` on configurations of `N` bits
there is a number `s` such that, for every `k`, reachability in at most `2 ^ k` steps of `R`
is expressed by a formula of size at most `s + 43 * (k + 1) * (N + 1)`. -/
theorem exists_reach_formula (R : (Fin N → Bool) → (Fin N → Bool) → Prop) :
    ∃ s : ℕ, ∀ k : ℕ, ∃ φ : QF (Var N), φ.size ≤ s + 43 * (k + 1) * (N + 1) ∧
      ∀ σ : Var N → Bool, φ.eval σ ↔ ReachIn R (2 ^ k) (vec σ 0) (vec σ 1) := by
  obtain ⟨step, hstep⟩ := exists_step R
  exact ⟨step.size, fun k => ⟨reach step k, size_reach_le step k, eval_reach hstep k⟩⟩

/-- **Summary for encoded configurations, without hypotheses on a formula.** For every
relation `S` on a type `C` encoded injectively by `N` bits there is a step formula such that
`reach step N`, of size at most `step.size + 43 * (N + 1) ^ 2`, is true under an assignment
giving the codes of `a` and `b` exactly when `b` is reachable from `a` by steps of `S`. -/
theorem exists_reach_formula_of_encoding {C : Type} {enc : C → Fin N → Bool}
    (henc : Function.Injective enc) (S : C → C → Prop) :
    ∃ step : QF (Var N), (reach step N).size ≤ step.size + 43 * (N + 1) ^ 2 ∧
      ∀ (σ : Var N → Bool) (a b : C), vec σ 0 = enc a → vec σ 1 = enc b →
        ((reach step N).eval σ ↔ Relation.ReflTransGen S a b) := by
  obtain ⟨step, hstep⟩ := exists_step fun u v => ∃ a b, enc a = u ∧ enc b = v ∧ S a b
  exact ⟨step, size_reach_self_le step, fun σ a b ha hb =>
    eval_reach_of_encoding henc hstep σ a b ha hb⟩

end PvsNP.QBF
