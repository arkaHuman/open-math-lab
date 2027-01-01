import Mathlib
import PvsNP.Khrapchenko

/-!
# Shrinkage of De Morgan formulas under restrictions (Subbotovskaya, Andreev)

A second lower bound technique for De Morgan formulas (trees of AND and OR gates over
literals), different from Khrapchenko's measure in `Khrapchenko.lean`: fixing variables
shrinks a formula by more than the number of variables fixed would suggest.

`L f` is the formula complexity of `f : (Fin n → Bool) → Bool`: the least number of literal
leaves of a formula computing `f`. Constants cost nothing, so `L` of a constant function is
`0` (`L_const`) and `L` of a literal is `1` (`L_lit`). Every function has a formula
(`exists_formula`), so the minimum is attained (`exists_optimal`, `L_le`). A restriction
`ρ : Fin n → Option Bool` fixes the variables with `ρ i = some b`; the restricted function
`restrictFn ρ f` is still a function of `n` variables that ignores the fixed ones, and it is
never harder than `f` (`L_restrictFn_le`).

## Main results

* `shrink_one` (Subbotovskaya 1961). For `n ≥ 1` some variable `i` and bit `b` give
  `2 * n * L (f|_{x_i = b}) ≤ (2 * n - 3) * L f`, that is `L' ≤ (1 - 3 / (2 n)) * L`.
  The trivial bound would have `1` in place of `3 / 2`. `shrink_one_on` is the same for a
  function that depends only on a set `S` of variables, with `|S|` in place of `n`.
* `iterated_shrinkage`. For `1 ≤ k ≤ n` some restriction with exactly `k` free variables has
  `L (f|_ρ) ^ 2 * n ^ 3 ≤ L f ^ 2 * k ^ 3`, that is `L (f|_ρ) ≤ (k / n) ^ (3 / 2) * L f`.
* `parity_L_lower_bound`, `parity_formula_shrinkage_bound`. `n ^ 3 ≤ L parity ^ 2`: parity
  needs `n ^ (3 / 2)` leaves. This is weaker than the `n ^ 2` of `Khrapchenko.lean`; the
  point is the method, which also applies to Andreev's function below.
* `shrink_avg_on`, `expected_shrinkage`. The same on average, as needed for random
  restrictions: the average of `L (f|_ρ)` over all restrictions with `k` free variables is at
  most `(k / n) ^ (3 / 2) * L f + 1 / 3`.
* `shrinkage_blocks`. If `∑ₜ (1 - |B t| / n) ^ k ≤ 1 / 2` for blocks `B t` of variables, and
  every restriction with `k` free variables, at least one in each block, leaves a function
  of complexity at least `M`, then `(3 M - 2) ^ 2 * n ^ 3 ≤ 36 * L f ^ 2 * k ^ 3`.
* `shrinkage_compose_parity`, `shrinkage_rows'`. For `h` on `r` bits, the function
  `h (parities of r disjoint blocks)` satisfies the hypothesis with `M = L h`. For `r` rows
  of width `w` and `2 r ≤ 2 ^ m ≤ 2 ^ w`: `(3 L h - 2) ^ 2 * w ^ 3 ≤ 36 * L ^ 2 * m ^ 3`.
* `exists_hard`. Counting: some `h` on `r` bits has `L h > s` when
  `(2 r + 5) ^ (2 s + 1) < 2 ^ 2 ^ r`.
* `andreev_lower_bound`, `andreev_closed_form`, `andreev_variables_bound`. Andreev's function
  `andreev r w` on `2 ^ r + r * w` variables (a truth table of `2 ^ r` bits, evaluated at the
  parities of the rows of an `r × w` matrix) has
  `(3 s + 1) ^ 2 * w ^ 3 ≤ 36 * L ^ 2 * m ^ 3` whenever `2 r ≤ 2 ^ m`, `m ≤ w` and
  `(r + 2) (2 s + 1) < 2 ^ r`. With `w = 2 ^ r` and `N = (r + 1) 2 ^ r` variables this gives
  `N ^ 5 ≤ 36 (r + 2) ^ 2 r ^ 3 (r + 1) ^ 5 * L ^ 2` for `r ≥ 6`: formula complexity at least
  `N ^ (5 / 2)` divided by a polynomial in `log N`.

## Idea of the proofs

Take an optimal formula, propagate constants (`subst`), and let `x_i` label `t` leaves. In
an optimal formula the sibling `G` of a leaf `x_i` in `x_i ∧ G` or `x_i ∨ G` contains no leaf
labelled `x_i`: otherwise substitute in `G` the value of `x_i` for which the gate does not
collapse and get a smaller formula (`nice_or_improve`). So setting `x_i` to either value
removes the `t` leaves, and for each of them one of the two values also removes the sibling,
which has a leaf (`nice_count`): the two restricted formulas have together at most
`2 L - 3 t` leaves, unless the formula is the single leaf `x_i`. The most frequent variable
has `t ≥ L / n` (`shrink_one_on`); summing over all variables gives the averaged form
(`shrink_avg_on`). Iteration uses `(2 j - 3) ^ 2 * j ≤ 4 (j - 1) ^ 3`. For the average over
all restrictions with `k` free variables, a double count relates those with `k + 1` and
with `k` free variables (`sum_restrictions_succ`); the same double count bounds the fraction
of restrictions that fix a whole block (`card_fixingAll_le`). Markov's inequality then gives
`shrinkage_of_half`. A restriction that leaves a free variable in every block still
contains `h` (`L_le_restrict_compose`), and a prefix code for formulas gives a hard `h`.

## What is not proved

Only the exponent `3 / 2` of Subbotovskaya is proved, not Håstad's exponent `2` (which gives
`n ^ (3 - o(1))` for Andreev's function). The factors polynomial in `log N` are not
optimized. These are lower bounds for formulas (trees) only: they say nothing about circuits,
where no superlinear bound is known for an explicit function, and nothing about `P` versus
`NP`.
-/

namespace PvsNP.Shrinkage

open Formula Finset

variable {n : ℕ}

/-! ## Formula complexity -/

/-- `Computes F f`: the formula `F` computes the Boolean function `f`. -/
def Computes (F : Formula n) (f : Pt n → Bool) : Prop := ∀ x, F.eval x = f x

/-- `f` depends only on the variables in `S`. -/
def DependsOnly (f : Pt n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

theorem dependsOnly_univ (f : Pt n → Bool) : DependsOnly f Finset.univ := by
  intro x y h
  have : x = y := funext fun j => h j (Finset.mem_univ j)
  rw [this]

/-- Shannon expansion: a function depending only on the variables in `S` has a formula. -/
theorem exists_formula_of_dependsOnly (S : Finset (Fin n)) :
    ∀ f : Pt n → Bool, DependsOnly f S → ∃ F : Formula n, Computes F f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro f hf
    exact ⟨Formula.const (f fun _ => false), fun x => hf _ _ (by simp)⟩
  | insert i S hi ih =>
    intro f hf
    have hdep : ∀ b, DependsOnly (fun x => f (Function.update x i b)) S := by
      intro b x y hxy
      apply hf
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst h
        simp
      · have hji : j ≠ i := fun h' : j = i => hi (h' ▸ h)
        simp [Function.update_of_ne hji, hxy j h]
    obtain ⟨F0, h0⟩ := ih _ (hdep false)
    obtain ⟨F1, h1⟩ := ih _ (hdep true)
    refine ⟨Formula.or (Formula.and (Formula.lit i true) F1)
      (Formula.and (Formula.lit i false) F0), fun x => ?_⟩
    simp only [Formula.eval, h0 x, h1 x]
    cases hx : x i
    · have e : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
      simp [e]
    · have e : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
      simp [e]

/-- Every Boolean function is computed by some De Morgan formula. -/
theorem exists_formula (f : Pt n → Bool) : ∃ F : Formula n, Computes F f :=
  exists_formula_of_dependsOnly Finset.univ f (dependsOnly_univ f)

/-- Formula complexity: the least number of literal leaves of a De Morgan formula computing
`f`. Constants are free, so constant functions have complexity `0`. -/
noncomputable def L (f : Pt n → Bool) : ℕ :=
  sInf {m | ∃ F : Formula n, Computes F f ∧ F.leaves = m}

/-- The minimum in the definition of `L` is attained. -/
theorem exists_optimal (f : Pt n → Bool) : ∃ F : Formula n, Computes F f ∧ F.leaves = L f := by
  have hne : {m | ∃ F : Formula n, Computes F f ∧ F.leaves = m}.Nonempty := by
    obtain ⟨F, hF⟩ := exists_formula f
    exact ⟨F.leaves, F, hF, rfl⟩
  exact Nat.sInf_mem hne

/-- Every formula computing `f` has at least `L f` leaves. -/
theorem L_le {F : Formula n} {f : Pt n → Bool} (hF : Computes F f) : L f ≤ F.leaves :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- A formula without literal leaves computes a constant function. -/
theorem eval_eq_of_leaves_eq_zero {F : Formula n} (h : F.leaves = 0) (x y : Pt n) :
    F.eval x = F.eval y := by
  induction F with
  | const c => rfl
  | lit i c => simp [Formula.leaves] at h
  | and F G ihF ihG =>
    simp only [Formula.leaves, Nat.add_eq_zero_iff] at h
    simp only [Formula.eval, ihF h.1, ihG h.2]
  | or F G ihF ihG =>
    simp only [Formula.leaves, Nat.add_eq_zero_iff] at h
    simp only [Formula.eval, ihF h.1, ihG h.2]

/-- A non-constant function has formula complexity at least `1`. -/
theorem L_pos_of_ne {f : Pt n → Bool} {x y : Pt n} (h : f x ≠ f y) : 1 ≤ L f := by
  obtain ⟨F, hF, hL⟩ := exists_optimal f
  by_contra h0
  have h0' : F.leaves = 0 := by omega
  exact h (by rw [← hF x, ← hF y]; exact eval_eq_of_leaves_eq_zero h0' x y)

/-- Constant functions have formula complexity `0`. -/
theorem L_const (c : Bool) : L (fun _ : Pt n => c) = 0 :=
  Nat.le_zero.mp (L_le (F := Formula.const c) (fun _ => rfl))

/-- A literal has formula complexity `1`. -/
theorem L_lit (i : Fin n) (c : Bool) : L (fun x : Pt n => x i == c) = 1 := by
  have h1 : L (fun x : Pt n => x i == c) ≤ 1 := L_le (F := Formula.lit i c) (fun _ => rfl)
  have h2 : 1 ≤ L (fun x : Pt n => x i == c) := by
    apply L_pos_of_ne (x := fun _ => c) (y := fun _ => !c)
    cases c <;> simp
  omega

/-! ## Constant propagation -/

/-- Conjunction with constant propagation. -/
def mkAnd (F G : Formula n) : Formula n :=
  match F, G with
  | Formula.const b, G => if b then G else Formula.const false
  | F, Formula.const b => if b then F else Formula.const false
  | F, G => Formula.and F G

/-- Disjunction with constant propagation. -/
def mkOr (F G : Formula n) : Formula n :=
  match F, G with
  | Formula.const b, G => if b then Formula.const true else G
  | F, Formula.const b => if b then Formula.const true else F
  | F, G => Formula.or F G

theorem mkAnd_cases (F G : Formula n) :
    (F = Formula.const false ∧ mkAnd F G = Formula.const false) ∨
    (F = Formula.const true ∧ mkAnd F G = G) ∨
    (G = Formula.const false ∧ mkAnd F G = Formula.const false) ∨
    (G = Formula.const true ∧ mkAnd F G = F) ∨
    ((∀ c, F ≠ Formula.const c) ∧ (∀ c, G ≠ Formula.const c) ∧
      mkAnd F G = Formula.and F G) := by
  cases F <;> cases G <;> simp [mkAnd]
  rename_i a b
  cases a <;> cases b <;> simp

theorem mkOr_cases (F G : Formula n) :
    (F = Formula.const true ∧ mkOr F G = Formula.const true) ∨
    (F = Formula.const false ∧ mkOr F G = G) ∨
    (G = Formula.const true ∧ mkOr F G = Formula.const true) ∨
    (G = Formula.const false ∧ mkOr F G = F) ∨
    ((∀ c, F ≠ Formula.const c) ∧ (∀ c, G ≠ Formula.const c) ∧
      mkOr F G = Formula.or F G) := by
  cases F <;> cases G <;> simp [mkOr]
  rename_i a b
  cases a <;> cases b <;> simp

theorem eval_mkAnd (F G : Formula n) (x : Pt n) :
    (mkAnd F G).eval x = (F.eval x && G.eval x) := by
  rcases mkAnd_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> simp [Formula.eval]

theorem eval_mkOr (F G : Formula n) (x : Pt n) :
    (mkOr F G).eval x = (F.eval x || G.eval x) := by
  rcases mkOr_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> simp [Formula.eval]

theorem leaves_mkAnd_le (F G : Formula n) : (mkAnd F G).leaves ≤ F.leaves + G.leaves := by
  rcases mkAnd_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> simp [Formula.leaves]

theorem leaves_mkOr_le (F G : Formula n) : (mkOr F G).leaves ≤ F.leaves + G.leaves := by
  rcases mkOr_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> simp [Formula.leaves]

/-- The number of leaves of `F` labelled by the variable `i` (with either sign). -/
def cnt (i : Fin n) : Formula n → ℕ
  | Formula.const _ => 0
  | Formula.lit j _ => if j = i then 1 else 0
  | Formula.and F G => cnt i F + cnt i G
  | Formula.or F G => cnt i F + cnt i G

/-- Counting the leaves variable by variable gives all leaves. -/
theorem sum_cnt (F : Formula n) : ∑ i, cnt i F = F.leaves := by
  induction F with
  | const c => simp [cnt, Formula.leaves]
  | lit j c => simp [cnt, Formula.leaves]
  | and F G ihF ihG => simp only [cnt, Formula.leaves, Finset.sum_add_distrib, ihF, ihG]
  | or F G ihF ihG => simp only [cnt, Formula.leaves, Finset.sum_add_distrib, ihF, ihG]

theorem cnt_mkAnd_le (i : Fin n) (F G : Formula n) :
    cnt i (mkAnd F G) ≤ cnt i F + cnt i G := by
  rcases mkAnd_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> simp [cnt]

theorem cnt_mkOr_le (i : Fin n) (F G : Formula n) :
    cnt i (mkOr F G) ≤ cnt i F + cnt i G := by
  rcases mkOr_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> simp [cnt]

/-- A formula in which no constant occurs. -/
def NoConst : Formula n → Prop
  | Formula.const _ => False
  | Formula.lit _ _ => True
  | Formula.and F G => NoConst F ∧ NoConst G
  | Formula.or F G => NoConst F ∧ NoConst G

/-- A formula is simplified when it is a constant or contains no constant at all. -/
def Simplified (F : Formula n) : Prop := (∃ c, F = Formula.const c) ∨ NoConst F

theorem simplified_mkAnd {F G : Formula n} (hF : Simplified F) (hG : Simplified G) :
    Simplified (mkAnd F G) := by
  rcases mkAnd_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h1, h2, e⟩ <;>
    rw [e]
  · exact Or.inl ⟨_, rfl⟩
  · exact hG
  · exact Or.inl ⟨_, rfl⟩
  · exact hF
  · rcases hF with ⟨c, rfl⟩ | hF
    · exact absurd rfl (h1 c)
    rcases hG with ⟨c, rfl⟩ | hG
    · exact absurd rfl (h2 c)
    exact Or.inr ⟨hF, hG⟩

theorem simplified_mkOr {F G : Formula n} (hF : Simplified F) (hG : Simplified G) :
    Simplified (mkOr F G) := by
  rcases mkOr_cases F G with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h1, h2, e⟩ <;>
    rw [e]
  · exact Or.inl ⟨_, rfl⟩
  · exact hG
  · exact Or.inl ⟨_, rfl⟩
  · exact hF
  · rcases hF with ⟨c, rfl⟩ | hF
    · exact absurd rfl (h1 c)
    rcases hG with ⟨c, rfl⟩ | hG
    · exact absurd rfl (h2 c)
    exact Or.inr ⟨hF, hG⟩

/-! ## Restrictions -/

/-- A restriction applied to an input: fixed variables get their fixed value. -/
def applyR (ρ : Fin n → Option Bool) (x : Pt n) : Pt n := fun j => (ρ j).getD (x j)

/-- The free (unfixed) variables of a restriction. -/
def freeVars (ρ : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => ρ j = none

/-- The restriction of a Boolean function: still a function of `n` variables, but it no
longer depends on the fixed ones. -/
def restrictFn (ρ : Fin n → Option Bool) (f : Pt n → Bool) : Pt n → Bool :=
  fun x => f (applyR ρ x)

/-- Substitute the fixed values of a restriction into a formula and propagate constants. -/
def subst (ρ : Fin n → Option Bool) : Formula n → Formula n
  | Formula.const c => Formula.const c
  | Formula.lit j c =>
    match ρ j with
    | some b => Formula.const (b == c)
    | none => Formula.lit j c
  | Formula.and F G => mkAnd (subst ρ F) (subst ρ G)
  | Formula.or F G => mkOr (subst ρ F) (subst ρ G)

theorem eval_subst (ρ : Fin n → Option Bool) (F : Formula n) (x : Pt n) :
    (subst ρ F).eval x = F.eval (applyR ρ x) := by
  induction F with
  | const c => rfl
  | lit j c =>
    cases h : ρ j <;> simp [subst, h, Formula.eval, applyR]
  | and F G ihF ihG => simp only [subst, eval_mkAnd, ihF, ihG, Formula.eval]
  | or F G ihF ihG => simp only [subst, eval_mkOr, ihF, ihG, Formula.eval]

theorem leaves_subst_le (ρ : Fin n → Option Bool) (F : Formula n) :
    (subst ρ F).leaves ≤ F.leaves := by
  induction F with
  | const c => simp [subst]
  | lit j c => cases h : ρ j <;> simp [subst, h, Formula.leaves]
  | and F G ihF ihG =>
    have := leaves_mkAnd_le (subst ρ F) (subst ρ G)
    simp only [subst, Formula.leaves]
    omega
  | or F G ihF ihG =>
    have := leaves_mkOr_le (subst ρ F) (subst ρ G)
    simp only [subst, Formula.leaves]
    omega

/-- Substituting a value for `i` removes at least the leaves labelled `i`. -/
theorem leaves_subst_add_cnt_le (ρ : Fin n → Option Bool) {i : Fin n} (hi : ρ i ≠ none)
    (F : Formula n) : (subst ρ F).leaves + cnt i F ≤ F.leaves := by
  induction F with
  | const c => simp [subst, cnt]
  | lit j c =>
    by_cases hj : j = i
    · subst hj
      cases h : ρ j
      · exact absurd h hi
      · simp [subst, h, Formula.leaves, cnt]
    · cases h : ρ j <;> simp [subst, h, Formula.leaves, cnt, hj]
  | and F G ihF ihG =>
    have := leaves_mkAnd_le (subst ρ F) (subst ρ G)
    simp only [subst, Formula.leaves, cnt]
    omega
  | or F G ihF ihG =>
    have := leaves_mkOr_le (subst ρ F) (subst ρ G)
    simp only [subst, Formula.leaves, cnt]
    omega

/-- A fixed variable does not occur after substitution. -/
theorem cnt_subst_eq_zero (ρ : Fin n → Option Bool) {i : Fin n} (hi : ρ i ≠ none)
    (F : Formula n) : cnt i (subst ρ F) = 0 := by
  induction F with
  | const c => simp [subst, cnt]
  | lit j c =>
    by_cases hj : j = i
    · subst hj
      cases h : ρ j
      · exact absurd h hi
      · simp [subst, h, cnt]
    · cases h : ρ j <;> simp [subst, h, cnt, hj]
  | and F G ihF ihG =>
    have := cnt_mkAnd_le i (subst ρ F) (subst ρ G)
    simp only [subst]
    omega
  | or F G ihF ihG =>
    have := cnt_mkOr_le i (subst ρ F) (subst ρ G)
    simp only [subst]
    omega

/-- The result of a substitution is a constant or contains no constant. -/
theorem simplified_subst (ρ : Fin n → Option Bool) (F : Formula n) :
    Simplified (subst ρ F) := by
  induction F with
  | const c => exact Or.inl ⟨c, rfl⟩
  | lit j c =>
    cases h : ρ j
    · simp only [subst, h]
      exact Or.inr trivial
    · simp only [subst, h]
      exact Or.inl ⟨_, rfl⟩
  | and F G ihF ihG => exact simplified_mkAnd ihF ihG
  | or F G ihF ihG => exact simplified_mkOr ihF ihG

/-- Restricting a function does not increase its formula complexity. -/
theorem L_restrictFn_le (ρ : Fin n → Option Bool) (f : Pt n → Bool) :
    L (restrictFn ρ f) ≤ L f := by
  obtain ⟨F, hF, hL⟩ := exists_optimal f
  have hc : Computes (subst ρ F) (restrictFn ρ f) := fun x => by
    rw [eval_subst, hF]
    rfl
  exact (L_le hc).trans ((leaves_subst_le ρ F).trans hL.le)

/-- The restriction fixing the single variable `i` to `b`. -/
def fixOne (i : Fin n) (b : Bool) : Fin n → Option Bool := fun j => if j = i then some b else none

theorem applyR_fixOne (i : Fin n) (b : Bool) (x : Pt n) :
    applyR (fixOne i b) x = Function.update x i b := by
  funext j
  by_cases h : j = i
  · subst h
    simp [applyR, fixOne]
  · simp [applyR, fixOne, h]

/-- Substitute `x_i := b` in a formula and propagate constants. -/
def restr (i : Fin n) (b : Bool) (F : Formula n) : Formula n := subst (fixOne i b) F

theorem eval_restr (i : Fin n) (b : Bool) (F : Formula n) (x : Pt n) :
    (restr i b F).eval x = F.eval (Function.update x i b) := by
  rw [restr, eval_subst, applyR_fixOne]

theorem leaves_restr_add_cnt_le (i : Fin n) (b : Bool) (F : Formula n) :
    (restr i b F).leaves + cnt i F ≤ F.leaves :=
  leaves_subst_add_cnt_le (fixOne i b) (by simp [fixOne]) F

theorem leaves_restr_le (i : Fin n) (b : Bool) (F : Formula n) :
    (restr i b F).leaves ≤ F.leaves :=
  leaves_subst_le (fixOne i b) F

theorem restr_const (i : Fin n) (b c : Bool) :
    restr i b (Formula.const c) = Formula.const c := rfl

theorem restr_lit_self (i : Fin n) (b c : Bool) :
    restr i b (Formula.lit i c) = Formula.const (b == c) := by
  simp [restr, subst, fixOne]

theorem restr_lit_of_ne {i j : Fin n} (h : j ≠ i) (b c : Bool) :
    restr i b (Formula.lit j c) = Formula.lit j c := by
  simp [restr, subst, fixOne, h]

theorem restr_and (i : Fin n) (b : Bool) (F G : Formula n) :
    restr i b (Formula.and F G) = mkAnd (restr i b F) (restr i b G) := rfl

theorem restr_or (i : Fin n) (b : Bool) (F G : Formula n) :
    restr i b (Formula.or F G) = mkOr (restr i b F) (restr i b G) := rfl

theorem mkAnd_const_left (c : Bool) (G : Formula n) :
    mkAnd (Formula.const c) G = if c then G else Formula.const false := by
  cases c <;> cases G <;> simp [mkAnd]

theorem mkAnd_const_right (F : Formula n) (c : Bool) :
    mkAnd F (Formula.const c) = if c then F else Formula.const false := by
  cases c <;> cases F <;> simp [mkAnd]
  rename_i a
  cases a <;> rfl

theorem mkOr_const_left (c : Bool) (G : Formula n) :
    mkOr (Formula.const c) G = if c then Formula.const true else G := by
  cases c <;> cases G <;> simp [mkOr]

theorem mkOr_const_right (F : Formula n) (c : Bool) :
    mkOr F (Formula.const c) = if c then Formula.const true else F := by
  cases c <;> cases F <;> simp [mkOr]
  rename_i a
  cases a <;> rfl

/-! ## The normal form of an optimal formula -/

/-- `Nice i F`: no constant occurs in `F`, and whenever a leaf labelled `i` is a child of a
gate, the other child of that gate contains no leaf labelled `i`. -/
def Nice (i : Fin n) : Formula n → Prop
  | Formula.const _ => False
  | Formula.lit _ _ => True
  | Formula.and F G => Nice i F ∧ Nice i G ∧ ((∃ c, F = Formula.lit i c) → cnt i G = 0) ∧
      ((∃ c, G = Formula.lit i c) → cnt i F = 0)
  | Formula.or F G => Nice i F ∧ Nice i G ∧ ((∃ c, F = Formula.lit i c) → cnt i G = 0) ∧
      ((∃ c, G = Formula.lit i c) → cnt i F = 0)

theorem leaves_pos_of_noConst {F : Formula n} (h : NoConst F) : 1 ≤ F.leaves := by
  induction F with
  | const c => exact h.elim
  | lit j c => simp [Formula.leaves]
  | and F G ihF ihG =>
    have := ihF h.1
    simp only [Formula.leaves]
    omega
  | or F G ihF ihG =>
    have := ihF h.1
    simp only [Formula.leaves]
    omega

theorem noConst_of_nice {i : Fin n} {F : Formula n} (h : Nice i F) : NoConst F := by
  induction F with
  | const c => exact h.elim
  | lit j c => trivial
  | and F G ihF ihG => exact ⟨ihF h.1, ihG h.2.1⟩
  | or F G ihF ihG => exact ⟨ihF h.1, ihG h.2.1⟩

/-- A formula that is not in normal form with respect to `i` can be made smaller: in
`x_i ∧ G` (resp. `x_i ∨ G`) one may substitute in `G` the value of `x_i` that makes the leaf
true (resp. false). -/
theorem nice_or_improve (i : Fin n) (F : Formula n) (hF : NoConst F) :
    Nice i F ∨ ∃ F' : Formula n, (∀ x, F'.eval x = F.eval x) ∧ F'.leaves < F.leaves := by
  induction F with
  | const c => exact hF.elim
  | lit j c => exact Or.inl trivial
  | and F G ihF ihG =>
    obtain ⟨hF1, hG1⟩ := hF
    rcases ihF hF1 with hFn | ⟨F', hF'e, hF'l⟩
    swap
    · exact Or.inr ⟨Formula.and F' G, fun x => by simp only [Formula.eval, hF'e x],
        by simp only [Formula.leaves]; omega⟩
    rcases ihG hG1 with hGn | ⟨G', hG'e, hG'l⟩
    swap
    · exact Or.inr ⟨Formula.and F G', fun x => by simp only [Formula.eval, hG'e x],
        by simp only [Formula.leaves]; omega⟩
    by_cases h1 : (∃ c, F = Formula.lit i c) ∧ cnt i G ≠ 0
    · obtain ⟨⟨c, rfl⟩, hc⟩ := h1
      refine Or.inr ⟨Formula.and (Formula.lit i c) (restr i c G), fun x => ?_, ?_⟩
      · simp only [Formula.eval, eval_restr]
        by_cases hx : x i = c
        · rw [← hx, Function.update_eq_self]
        · have hb : (x i == c) = false := by simpa using hx
          simp [hb]
      · have := leaves_restr_add_cnt_le i c G
        simp only [Formula.leaves]
        omega
    by_cases h2 : (∃ c, G = Formula.lit i c) ∧ cnt i F ≠ 0
    · obtain ⟨⟨c, rfl⟩, hc⟩ := h2
      refine Or.inr ⟨Formula.and (restr i c F) (Formula.lit i c), fun x => ?_, ?_⟩
      · simp only [Formula.eval, eval_restr]
        by_cases hx : x i = c
        · rw [← hx, Function.update_eq_self]
        · have hb : (x i == c) = false := by simpa using hx
          simp [hb]
      · have := leaves_restr_add_cnt_le i c F
        simp only [Formula.leaves]
        omega
    · left
      refine ⟨hFn, hGn, fun h => ?_, fun h => ?_⟩
      · by_contra hc
        exact h1 ⟨h, hc⟩
      · by_contra hc
        exact h2 ⟨h, hc⟩
  | or F G ihF ihG =>
    obtain ⟨hF1, hG1⟩ := hF
    rcases ihF hF1 with hFn | ⟨F', hF'e, hF'l⟩
    swap
    · exact Or.inr ⟨Formula.or F' G, fun x => by simp only [Formula.eval, hF'e x],
        by simp only [Formula.leaves]; omega⟩
    rcases ihG hG1 with hGn | ⟨G', hG'e, hG'l⟩
    swap
    · exact Or.inr ⟨Formula.or F G', fun x => by simp only [Formula.eval, hG'e x],
        by simp only [Formula.leaves]; omega⟩
    by_cases h1 : (∃ c, F = Formula.lit i c) ∧ cnt i G ≠ 0
    · obtain ⟨⟨c, rfl⟩, hc⟩ := h1
      refine Or.inr ⟨Formula.or (Formula.lit i c) (restr i (!c) G), fun x => ?_, ?_⟩
      · simp only [Formula.eval, eval_restr]
        by_cases hx : x i = c
        · simp [hx]
        · have hx' : x i = !c := by
            cases hxi : x i <;> cases c <;> simp_all
          rw [← hx', Function.update_eq_self]
      · have := leaves_restr_add_cnt_le i (!c) G
        simp only [Formula.leaves]
        omega
    by_cases h2 : (∃ c, G = Formula.lit i c) ∧ cnt i F ≠ 0
    · obtain ⟨⟨c, rfl⟩, hc⟩ := h2
      refine Or.inr ⟨Formula.or (restr i (!c) F) (Formula.lit i c), fun x => ?_, ?_⟩
      · simp only [Formula.eval, eval_restr]
        by_cases hx : x i = c
        · simp [hx]
        · have hx' : x i = !c := by
            cases hxi : x i <;> cases c <;> simp_all
          rw [← hx', Function.update_eq_self]
      · have := leaves_restr_add_cnt_le i (!c) F
        simp only [Formula.leaves]
        omega
    · left
      refine ⟨hFn, hGn, fun h => ?_, fun h => ?_⟩
      · by_contra hc
        exact h1 ⟨h, hc⟩
      · by_contra hc
        exact h2 ⟨h, hc⟩

/-- The counting step. In a formula in normal form with respect to `i` that is not a single
leaf labelled `i`, the two substitutions `x_i := false` and `x_i := true` together remove
at least three leaves per leaf labelled `i`: both remove the leaf itself, and one of them
removes its sibling subformula. -/
theorem nice_count {i : Fin n} {F : Formula n} (hF : Nice i F) :
    (∃ c, F = Formula.lit i c) ∨
      (restr i false F).leaves + (restr i true F).leaves + 3 * cnt i F ≤ 2 * F.leaves := by
  induction F with
  | const c => exact hF.elim
  | lit j c =>
    by_cases h : j = i
    · subst h
      exact Or.inl ⟨c, rfl⟩
    · right
      simp [restr_lit_of_ne h, cnt, h, Formula.leaves]
  | and F G ihF ihG =>
    obtain ⟨hF', hG', h1, h2⟩ := hF
    right
    by_cases hFl : ∃ c, F = Formula.lit i c
    · have hc := h1 hFl
      obtain ⟨c, rfl⟩ := hFl
      have hl := leaves_pos_of_noConst (noConst_of_nice hG')
      have hr := leaves_restr_le i c G
      simp only [restr_and, restr_lit_self, mkAnd_const_left, cnt, Formula.leaves, hc]
      cases c <;> simp [Formula.leaves] <;> omega
    by_cases hGl : ∃ c, G = Formula.lit i c
    · have hc := h2 hGl
      obtain ⟨c, rfl⟩ := hGl
      have hl := leaves_pos_of_noConst (noConst_of_nice hF')
      have hr := leaves_restr_le i c F
      simp only [restr_and, restr_lit_self, mkAnd_const_right, cnt, Formula.leaves, hc]
      cases c <;> simp [Formula.leaves] <;> omega
    · have a := (ihF hF').resolve_left hFl
      have b := (ihG hG').resolve_left hGl
      have := leaves_mkAnd_le (restr i false F) (restr i false G)
      have := leaves_mkAnd_le (restr i true F) (restr i true G)
      simp only [restr_and, cnt, Formula.leaves]
      omega
  | or F G ihF ihG =>
    obtain ⟨hF', hG', h1, h2⟩ := hF
    right
    by_cases hFl : ∃ c, F = Formula.lit i c
    · have hc := h1 hFl
      obtain ⟨c, rfl⟩ := hFl
      have hl := leaves_pos_of_noConst (noConst_of_nice hG')
      have hr0 := leaves_restr_le i false G
      have hr1 := leaves_restr_le i true G
      simp only [restr_or, restr_lit_self, mkOr_const_left, cnt, Formula.leaves, hc]
      cases c <;> simp [Formula.leaves] <;> omega
    by_cases hGl : ∃ c, G = Formula.lit i c
    · have hc := h2 hGl
      obtain ⟨c, rfl⟩ := hGl
      have hl := leaves_pos_of_noConst (noConst_of_nice hF')
      have hr0 := leaves_restr_le i false F
      have hr1 := leaves_restr_le i true F
      simp only [restr_or, restr_lit_self, mkOr_const_right, cnt, Formula.leaves, hc]
      cases c <;> simp [Formula.leaves] <;> omega
    · have a := (ihF hF').resolve_left hFl
      have b := (ihG hG').resolve_left hGl
      have := leaves_mkOr_le (restr i false F) (restr i false G)
      have := leaves_mkOr_le (restr i true F) (restr i true G)
      simp only [restr_or, cnt, Formula.leaves]
      omega

/-- A function depending only on the variables in `S` has an optimal formula that uses only
variables from `S` and is either a constant or in normal form for every variable. -/
theorem exists_good_formula (f : Pt n → Bool) (S : Finset (Fin n)) (hdep : DependsOnly f S) :
    ∃ F : Formula n, Computes F f ∧ F.leaves = L f ∧ (∀ j ∉ S, cnt j F = 0) ∧
      ((∃ c, F = Formula.const c) ∨ ∀ i, Nice i F) := by
  classical
  obtain ⟨F₀, hF₀, hL⟩ := exists_optimal f
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin n → Option Bool, ρ = fun j => if j ∈ S then none else some false :=
    ⟨_, rfl⟩
  have hcomp : Computes (subst ρ F₀) f := fun x => by
    rw [eval_subst, hF₀]
    apply hdep
    intro j hj
    simp [applyR, hρ, hj]
  have hle : (subst ρ F₀).leaves ≤ F₀.leaves := leaves_subst_le ρ F₀
  have hge := L_le hcomp
  refine ⟨subst ρ F₀, hcomp, by omega,
    fun j hj => cnt_subst_eq_zero ρ (by simp [hρ, hj]) F₀, ?_⟩
  rcases simplified_subst ρ F₀ with h | h
  · exact Or.inl h
  · right
    intro i
    rcases nice_or_improve i _ h with h' | ⟨F', hF'e, hF'l⟩
    · exact h'
    · have := L_le (F := F') (f := f) (fun x => by rw [hF'e, hcomp x])
      omega

/-! ## One-variable shrinkage -/

/-- **Subbotovskaya's lemma**, for a function depending only on the variables in a set `S`:
some variable `i ∈ S` and some bit `b` give `L (f|_{x_i = b}) ≤ (1 - 3 / (2 |S|)) * L f`. -/
theorem shrink_one_on (f : Pt n → Bool) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hdep : DependsOnly f S) :
    ∃ i ∈ S, ∃ b : Bool,
      2 * S.card * L (fun x => f (Function.update x i b)) ≤ (2 * S.card - 3) * L f := by
  obtain ⟨F, hF, hL, hout, hnice⟩ := exists_good_formula f S hdep
  have hrestr : ∀ i b, L (fun x => f (Function.update x i b)) ≤ (restr i b F).leaves :=
    fun i b => L_le (fun x => by rw [eval_restr, hF])
  rcases hnice with ⟨c, rfl⟩ | hnice
  · obtain ⟨i, hi⟩ := hS
    refine ⟨i, hi, false, ?_⟩
    have h1 := hrestr i false
    rw [restr_const] at h1
    have h0 : L (fun x => f (Function.update x i false)) = 0 := by
      simpa [Formula.leaves] using h1
    rw [h0]
    simp
  · have hsum : ∑ i ∈ S, cnt i F = F.leaves := by
      rw [← sum_cnt F]
      exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hout j hj)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun i => cnt i F) hS
    have hpig : F.leaves ≤ S.card * cnt i F := by
      rw [← hsum]
      calc ∑ j ∈ S, cnt j F ≤ S.card • cnt i F := Finset.sum_le_card_nsmul _ _ _ hmax
        _ = S.card * cnt i F := by simp
    rcases nice_count (hnice i) with ⟨c, rfl⟩ | hcount
    · refine ⟨i, hi, false, ?_⟩
      have h1 := hrestr i false
      rw [restr_lit_self] at h1
      have h0 : L (fun x => f (Function.update x i false)) = 0 := by
        simpa [Formula.leaves] using h1
      rw [h0]
      simp
    · obtain ⟨b, hb⟩ : ∃ b, 2 * (restr i b F).leaves + 3 * cnt i F ≤ 2 * F.leaves := by
        rcases le_total (restr i false F).leaves (restr i true F).leaves with h | h
        · exact ⟨false, by omega⟩
        · exact ⟨true, by omega⟩
      refine ⟨i, hi, b, ?_⟩
      have h1 := hrestr i b
      rw [← hL, Nat.sub_mul]
      have h2 : S.card * (2 * L (fun x => f (Function.update x i b)) + 3 * cnt i F) ≤
          S.card * (2 * F.leaves) := Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 * S.card * L (fun x => f (Function.update x i b)) + 3 * F.leaves ≤
          2 * S.card * F.leaves := by nlinarith
      omega

/-- **Theorem 1 (one-variable shrinkage, Subbotovskaya 1961).** For every Boolean function
`f` of `n ≥ 1` variables there are a variable `i` and a bit `b` such that fixing `x_i := b`
gives a function of formula complexity at most `(1 - 3 / (2 n)) * L f`. (For `n = 1` the
truncated subtraction makes the right-hand side `0`: the restricted function is constant.) -/
theorem shrink_one (f : Pt n → Bool) (hn : 1 ≤ n) :
    ∃ (i : Fin n) (b : Bool),
      2 * n * L (fun x => f (Function.update x i b)) ≤ (2 * n - 3) * L f := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, b, h⟩ := shrink_one_on f Finset.univ hne (dependsOnly_univ f)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact ⟨i, b, h⟩

/-! ## Iterated shrinkage -/

theorem dependsOnly_restrictFn (ρ : Fin n → Option Bool) (f : Pt n → Bool) :
    DependsOnly (restrictFn ρ f) (freeVars ρ) := by
  intro x y h
  have : applyR ρ x = applyR ρ y := by
    funext j
    cases hj : ρ j
    · have hmem : j ∈ freeVars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      simp [applyR, hj, h j hmem]
    · simp [applyR, hj]
  simp only [restrictFn, this]

theorem restrictFn_update (ρ : Fin n → Option Bool) (f : Pt n → Bool) {i : Fin n}
    (hi : ρ i = none) (b : Bool) :
    restrictFn (Function.update ρ i (some b)) f =
      fun x => restrictFn ρ f (Function.update x i b) := by
  funext x
  have : applyR (Function.update ρ i (some b)) x = applyR ρ (Function.update x i b) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [applyR, hi]
    · simp [applyR, Function.update_of_ne hj]
  simp only [restrictFn, this]

theorem freeVars_update (ρ : Fin n → Option Bool) (i : Fin n) (b : Bool) :
    freeVars (Function.update ρ i (some b)) = (freeVars ρ).erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [freeVars]
  · simp [freeVars, hj]

/-- The arithmetic of one step: `(1 - 3 / (2 (k + 1))) ^ 2 ≤ (k / (k + 1)) ^ 3`. -/
theorem shrink_arith (a l m N k : ℕ) (hk : 1 ≤ k)
    (h1 : 2 * (k + 1) * a ≤ (2 * (k + 1) - 3) * l)
    (h2 : l ^ 2 * N ^ 3 ≤ m ^ 2 * (k + 1) ^ 3) : a ^ 2 * N ^ 3 ≤ m ^ 2 * k ^ 3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hu : 2 * (k' + 1 + 1) - 3 = 2 * k' + 1 := by omega
  rw [hu] at h1
  have h3 : (2 * k' + 1) ^ 2 * (k' + 1 + 1) ≤ 4 * (k' + 1) ^ 3 := by nlinarith
  have h4 : (2 * (k' + 1 + 1) * a) ^ 2 ≤ ((2 * k' + 1) * l) ^ 2 := Nat.pow_le_pow_left h1 2
  have h5 : 4 * (k' + 1 + 1) ^ 2 * (a ^ 2 * N ^ 3) ≤
      4 * (k' + 1 + 1) ^ 2 * (m ^ 2 * (k' + 1) ^ 3) := by
    calc 4 * (k' + 1 + 1) ^ 2 * (a ^ 2 * N ^ 3)
        = (2 * (k' + 1 + 1) * a) ^ 2 * N ^ 3 := by ring
      _ ≤ ((2 * k' + 1) * l) ^ 2 * N ^ 3 := Nat.mul_le_mul_right _ h4
      _ = (2 * k' + 1) ^ 2 * (l ^ 2 * N ^ 3) := by ring
      _ ≤ (2 * k' + 1) ^ 2 * (m ^ 2 * (k' + 1 + 1) ^ 3) := Nat.mul_le_mul_left _ h2
      _ = (2 * k' + 1) ^ 2 * (k' + 1 + 1) * (m ^ 2 * (k' + 1 + 1) ^ 2) := by ring
      _ ≤ 4 * (k' + 1) ^ 3 * (m ^ 2 * (k' + 1 + 1) ^ 2) := Nat.mul_le_mul_right _ h3
      _ = 4 * (k' + 1 + 1) ^ 2 * (m ^ 2 * (k' + 1) ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)

/-- **Theorem 2 (iterated shrinkage).** For every `1 ≤ k ≤ n` some restriction leaving
exactly `k` variables free shrinks the formula complexity by the factor `(k / n) ^ (3 / 2)`:
`L (f|_ρ) ^ 2 * n ^ 3 ≤ L f ^ 2 * k ^ 3`. -/
theorem iterated_shrinkage (f : Pt n → Bool) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ ρ : Fin n → Option Bool, (freeVars ρ).card = k ∧
      L (restrictFn ρ f) ^ 2 * n ^ 3 ≤ L f ^ 2 * k ^ 3 := by
  have key : ∀ d k : ℕ, k + d = n → 1 ≤ k → ∃ ρ : Fin n → Option Bool,
      (freeVars ρ).card = k ∧ L (restrictFn ρ f) ^ 2 * n ^ 3 ≤ L f ^ 2 * k ^ 3 := by
    intro d
    induction d with
    | zero =>
      intro k hkn _
      have hkn' : k = n := by omega
      subst hkn'
      refine ⟨fun _ => none, by simp [freeVars], ?_⟩
      have : restrictFn (fun _ => none) f = f := by
        funext x
        have hx : applyR (fun _ => none) x = x := by
          funext j
          simp [applyR]
        simp only [restrictFn, hx]
      rw [this]
    | succ d ih =>
      intro k hkn hk1
      obtain ⟨ρ, hρ, hLρ⟩ := ih (k + 1) (by omega) (by omega)
      have hne : (freeVars ρ).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi, b, hib⟩ :=
        shrink_one_on (restrictFn ρ f) (freeVars ρ) hne (dependsOnly_restrictFn ρ f)
      have hi' : ρ i = none := (Finset.mem_filter.mp hi).2
      refine ⟨Function.update ρ i (some b), ?_, ?_⟩
      · rw [freeVars_update, Finset.card_erase_of_mem hi, hρ]
        rfl
      · rw [restrictFn_update ρ f hi' b]
        rw [hρ] at hib
        exact shrink_arith _ _ _ _ _ hk1 hib hLρ
  exact key (n - k) k (by omega) hk

/-! ## Application: parity -/

theorem applyR_flipAt (ρ : Fin n → Option Bool) {i : Fin n} (hi : ρ i = none) (x : Pt n) :
    applyR ρ (flipAt x i) = flipAt (applyR ρ x) i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [applyR, hi, flipAt_same]
  · simp [applyR, flipAt_of_ne _ hj]

/-- **Theorem 3.** The formula complexity of parity on `n` bits is at least `n ^ (3 / 2)`.
(Khrapchenko's method gives `n ^ 2` for parity; the point here is the different method.) -/
theorem parity_L_lower_bound (n : ℕ) : n ^ 3 ≤ L (parity : Pt n → Bool) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨ρ, hρ, h⟩ := iterated_shrinkage (parity : Pt n → Bool) 1 le_rfl hn
  obtain ⟨i, hi⟩ : (freeVars ρ).Nonempty := Finset.card_pos.mp (by omega)
  have hi' : ρ i = none := (Finset.mem_filter.mp hi).2
  have hpos : 1 ≤ L (restrictFn ρ (parity : Pt n → Bool)) := by
    apply L_pos_of_ne (x := fun _ => false) (y := flipAt (fun _ => false) i)
    simp only [restrictFn]
    rw [applyR_flipAt ρ hi', parity_flipAt]
    simp
  calc n ^ 3 = 1 ^ 2 * n ^ 3 := by ring
    _ ≤ L (restrictFn ρ (parity : Pt n → Bool)) ^ 2 * n ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpos 2)
    _ ≤ L (parity : Pt n → Bool) ^ 2 * 1 ^ 3 := h
    _ = L (parity : Pt n → Bool) ^ 2 := by ring

/-- Every De Morgan formula computing parity on `n` bits has at least `n ^ (3 / 2)` leaves,
by shrinkage. -/
theorem parity_formula_shrinkage_bound (F : Formula n) (hF : ∀ x, F.eval x = parity x) :
    n ^ 3 ≤ F.leaves ^ 2 :=
  (parity_L_lower_bound n).trans (Nat.pow_le_pow_left (L_le hF) 2)

/-! ## Shrinkage on average (random restrictions) -/

/-- **Averaged one-variable shrinkage.** For a function depending only on the variables in
`S`, summing over all `2 |S|` ways to fix one variable of `S`:
`∑ L (f|_{x_i = b}) ≤ (2 |S| - 3) * L f + 1`. So a uniformly random variable and bit shrink
the complexity by the factor `1 - 3 / (2 |S|)` on average, up to the additive `1 / (2 |S|)`
that is needed when `f` is a single literal. -/
theorem shrink_avg_on (f : Pt n → Bool) (S : Finset (Fin n)) (hdep : DependsOnly f S) :
    ∑ i ∈ S, ∑ b : Bool, L (fun x => f (Function.update x i b)) + 3 * L f ≤
      2 * S.card * L f + 1 := by
  classical
  obtain ⟨F, hF, hL, hout, hnice⟩ := exists_good_formula f S hdep
  have hrestr : ∀ i b, L (fun x => f (Function.update x i b)) ≤ (restr i b F).leaves :=
    fun i b => L_le (fun x => by rw [eval_restr, hF])
  rcases hnice with ⟨c, rfl⟩ | hnice
  · have h0 : ∀ i b, L (fun x => f (Function.update x i b)) = 0 := fun i b => by
      have h1 := hrestr i b
      rw [restr_const] at h1
      simpa [Formula.leaves] using h1
    have hL0 : L f = 0 := by
      rw [← hL]
      rfl
    simp [h0, hL0]
  · have hsum : ∑ i ∈ S, cnt i F = F.leaves := by
      rw [← sum_cnt F]
      exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hout j hj)
    have hone : ∀ i ∈ S, ∑ b : Bool, L (fun x => f (Function.update x i b)) + 3 * cnt i F ≤
        2 * F.leaves + (if ∃ c, F = Formula.lit i c then 1 else 0) := by
      intro i _
      rw [Fintype.sum_bool]
      have h0 := hrestr i false
      have h1 := hrestr i true
      rcases nice_count (hnice i) with ⟨c, rfl⟩ | hcount
      · rw [restr_lit_self] at h0 h1
        have hex : ∃ c', Formula.lit i c = Formula.lit i c' := ⟨c, rfl⟩
        simp only [Formula.leaves, cnt, hex, ↓reduceIte] at h0 h1 ⊢
        omega
      · split_ifs <;> omega
    have hlit : ∑ i ∈ S, (if ∃ c, F = Formula.lit i c then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨c', hc'⟩ := (Finset.mem_filter.mp hb).2
      rw [hc] at hc'
      injection hc'
    have hall := Finset.sum_le_sum hone
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, smul_eq_mul] at hall
    rw [← hL]
    have e : 2 * S.card * F.leaves = S.card * (2 * F.leaves) := by ring
    omega

/-- The averaged one-variable shrinkage, for the restriction of a function: summing over
the ways to fix one more variable. -/
theorem shrink_avg_restriction (f : Pt n → Bool) (ρ : Fin n → Option Bool) :
    ∑ i ∈ freeVars ρ, ∑ b : Bool, L (restrictFn (Function.update ρ i (some b)) f) +
      3 * L (restrictFn ρ f) ≤ 2 * (freeVars ρ).card * L (restrictFn ρ f) + 1 := by
  have h := shrink_avg_on (restrictFn ρ f) (freeVars ρ) (dependsOnly_restrictFn ρ f)
  have e : ∀ i ∈ freeVars ρ, ∑ b : Bool, L (restrictFn (Function.update ρ i (some b)) f) =
      ∑ b : Bool, L (fun x => restrictFn ρ f (Function.update x i b)) := by
    intro i hi
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [restrictFn_update ρ f (Finset.mem_filter.mp hi).2 b]
  rw [Finset.sum_congr rfl e]
  exact h

/-- The restrictions leaving exactly `k` variables free. -/
def restrictions (n k : ℕ) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter fun ρ => (freeVars ρ).card = k

theorem mem_restrictions {k : ℕ} {ρ : Fin n → Option Bool} :
    ρ ∈ restrictions n k ↔ (freeVars ρ).card = k := by
  simp [restrictions]

theorem mem_freeVars {ρ : Fin n → Option Bool} {i : Fin n} : i ∈ freeVars ρ ↔ ρ i = none := by
  simp [freeVars]

theorem freeVars_update_none (ρ : Fin n → Option Bool) (i : Fin n) :
    freeVars (Function.update ρ i none) = insert i (freeVars ρ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [freeVars]
  · simp [freeVars, hj]

/-- Double counting: a restriction with `k` free variables arises from one with `k + 1`
free variables by fixing one of them, once for each of its `n - k` fixed variables. -/
theorem sum_restrictions_succ (k : ℕ) (H : (Fin n → Option Bool) → Fin n → ℕ) :
    ∑ ρ ∈ restrictions n (k + 1), ∑ i ∈ freeVars ρ, ∑ b : Bool,
        H (Function.update ρ i (some b)) i =
      ∑ ρ ∈ restrictions n k, ∑ i ∈ (freeVars ρ)ᶜ, H ρ i := by
  classical
  have e1 : ∀ ρ : Fin n → Option Bool,
      ∑ i ∈ freeVars ρ, ∑ b : Bool, H (Function.update ρ i (some b)) i =
        ∑ p ∈ freeVars ρ ×ˢ (Finset.univ : Finset Bool),
          H (Function.update ρ p.1 (some p.2)) p.1 :=
    fun ρ => (Finset.sum_product' _ _ _).symm
  simp_rw [e1]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨Function.update x.1 x.2.1 (some x.2.2), x.2.1⟩)
    (fun y => ⟨Function.update y.1 y.2 none, (y.2, (y.1 y.2).getD false)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ρ, i, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true,
      mem_restrictions] at hx
    simp only [Finset.mem_sigma, mem_restrictions, Finset.mem_compl, mem_freeVars]
    refine ⟨?_, by simp⟩
    rw [freeVars_update, Finset.card_erase_of_mem hx.2, hx.1]
    rfl
  · rintro ⟨ρ, i⟩ hy
    simp only [Finset.mem_sigma, mem_restrictions, Finset.mem_compl] at hy
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true,
      mem_restrictions, mem_freeVars]
    refine ⟨?_, by simp⟩
    rw [freeVars_update_none, Finset.card_insert_of_notMem hy.2, hy.1]
  · rintro ⟨ρ, i, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true,
      mem_restrictions, mem_freeVars] at hx
    have h1 : Function.update (Function.update ρ i (some b)) i none = ρ := by
      rw [Function.update_idem, ← hx.2, Function.update_eq_self]
    simp [h1]
  · rintro ⟨ρ, i⟩ hy
    simp only [Finset.mem_sigma, mem_restrictions, Finset.mem_compl, mem_freeVars] at hy
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hy.2
    have h1 : Function.update (Function.update ρ i none) i (some ((ρ i).getD false)) = ρ := by
      rw [Function.update_idem, hv, Option.getD_some, ← hv, Function.update_eq_self]
    simp [h1]
  · rintro ⟨ρ, i, b⟩ _
    rfl

theorem restrictFn_none (f : Pt n → Bool) : restrictFn (fun _ => none) f = f := by
  funext x
  have hx : applyR (fun _ => none) x = x := by
    funext j
    simp [applyR]
  simp only [restrictFn, hx]

theorem restrictions_self (n : ℕ) : restrictions n n = {fun _ => none} := by
  ext ρ
  rw [mem_restrictions, Finset.mem_singleton]
  constructor
  · intro h
    have huniv : freeVars ρ = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin])
    funext j
    exact mem_freeVars.mp (huniv ▸ Finset.mem_univ j)
  · rintro rfl
    simp [freeVars]

/-- The number of restrictions with `k` free variables satisfies
`(n - k) * N k = 2 * (k + 1) * N (k + 1)`. -/
theorem card_restrictions_succ (n k : ℕ) :
    (n - k) * (restrictions n k).card = 2 * (k + 1) * (restrictions n (k + 1)).card := by
  have h : ∑ ρ ∈ restrictions n (k + 1), ∑ _i ∈ freeVars ρ, ∑ _b : Bool, 1 =
      ∑ ρ ∈ restrictions n k, ∑ _i ∈ (freeVars ρ)ᶜ, 1 :=
    sum_restrictions_succ k (fun _ _ => 1)
  have hl : ∀ ρ ∈ restrictions n (k + 1), ∑ _i ∈ freeVars ρ, ∑ _b : Bool, 1 = 2 * (k + 1) := by
    intro ρ hρ
    simp [mem_restrictions.mp hρ, mul_comm]
  have hr : ∀ ρ ∈ restrictions n k, ∑ _i ∈ (freeVars ρ)ᶜ, 1 = n - k := by
    intro ρ hρ
    simp [Finset.card_compl, mem_restrictions.mp hρ]
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at h
  linarith

theorem card_restrictions_pos {k : ℕ} (hk : k ≤ n) : 0 < (restrictions n k).card := by
  have key : ∀ d k : ℕ, k + d = n → 0 < (restrictions n k).card := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkn : k = n := by omega
      subst hkn
      rw [restrictions_self]
      simp
    | succ d ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have h2 := card_restrictions_succ n k
      have h3 : 0 < 2 * (k + 1) * (restrictions n (k + 1)).card := by positivity
      rw [← h2] at h3
      exact Nat.pos_of_mul_pos_left h3
  exact key (n - k) k (by omega)

/-- The averaged one-variable step, summed over all restrictions with `k + 1` free
variables. -/
theorem sum_L_restrictions_step (f : Pt n → Bool) (k : ℕ) :
    (n - k) * ∑ ρ ∈ restrictions n k, L (restrictFn ρ f) +
        3 * ∑ ρ ∈ restrictions n (k + 1), L (restrictFn ρ f) ≤
      2 * (k + 1) * ∑ ρ ∈ restrictions n (k + 1), L (restrictFn ρ f) +
        (restrictions n (k + 1)).card := by
  have h : ∑ ρ ∈ restrictions n (k + 1), ∑ i ∈ freeVars ρ, ∑ b : Bool,
        L (restrictFn (Function.update ρ i (some b)) f) =
      ∑ ρ ∈ restrictions n k, ∑ _i ∈ (freeVars ρ)ᶜ, L (restrictFn ρ f) :=
    sum_restrictions_succ k (fun ρ _ => L (restrictFn ρ f))
  have hr : ∀ ρ ∈ restrictions n k,
      ∑ _i ∈ (freeVars ρ)ᶜ, L (restrictFn ρ f) = (n - k) * L (restrictFn ρ f) := by
    intro ρ hρ
    simp [Finset.card_compl, mem_restrictions.mp hρ]
  rw [Finset.sum_congr rfl hr, ← Finset.mul_sum] at h
  rw [← h]
  have hstep : ∀ ρ ∈ restrictions n (k + 1),
      ∑ i ∈ freeVars ρ, ∑ b : Bool, L (restrictFn (Function.update ρ i (some b)) f) +
        3 * L (restrictFn ρ f) ≤ 2 * (k + 1) * L (restrictFn ρ f) + 1 := by
    intro ρ hρ
    have h1 := shrink_avg_restriction f ρ
    rw [mem_restrictions.mp hρ] at h1
    exact h1
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  exact hsum

/-- `(1 - 3 / (2 (k + 1))) * ((k + 1) / n) ^ (3 / 2) ≤ (k / n) ^ (3 / 2)`, cleared of
denominators. -/
theorem sqrt_step (n k : ℕ) (hk : 1 ≤ k) :
    (2 * ((k : ℝ) + 1) - 3) * Real.sqrt ((((k : ℝ) + 1) / n) ^ 3) ≤
      2 * ((k : ℝ) + 1) * Real.sqrt (((k : ℝ) / n) ^ 3) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : (0 : ℝ) ≤ (((k : ℝ) + 1) / n) ^ 3 := by positivity
  have hB : (0 : ℝ) ≤ ((k : ℝ) / n) ^ 3 := by positivity
  have hl : (0 : ℝ) ≤ (2 * ((k : ℝ) + 1) - 3) * Real.sqrt ((((k : ℝ) + 1) / n) ^ 3) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hr : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) * Real.sqrt (((k : ℝ) / n) ^ 3) := by positivity
  rw [← pow_le_pow_iff_left₀ hl hr two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hA,
    Real.sq_sqrt hB, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (2 * (k : ℝ) - 1) ^ 2 * (k + 1) ≤ 4 * (k : ℝ) ^ 3 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((k : ℝ) + 1))
  calc (2 * ((k : ℝ) + 1) - 3) ^ 2 * ((k : ℝ) + 1) ^ 3
      = ((k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) - 1) ^ 2 * (k + 1)) := by ring
    _ ≤ ((k : ℝ) + 1) ^ 2 * (4 * (k : ℝ) ^ 3) := h2
    _ = (2 * ((k : ℝ) + 1)) ^ 2 * (k : ℝ) ^ 3 := by ring

theorem avg_shrinkage_aux (f : Pt n → Bool) :
    ∀ d k : ℕ, k + d = n → 1 ≤ k →
      3 * ((∑ ρ ∈ restrictions n k, L (restrictFn ρ f) : ℕ) : ℝ) ≤
        (restrictions n k).card * (1 + 3 * Real.sqrt (((k : ℝ) / n) ^ 3) * L f) := by
  intro d
  induction d with
  | zero =>
    intro k hkn hk
    have hkn' : k = n := by omega
    subst hkn'
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [restrictions_self]
    simp [restrictFn_none, div_self hk0]
  | succ d ih =>
    intro k hkn hk
    have IH := ih (k + 1) (by omega) (by omega)
    have hT := sum_L_restrictions_step f k
    have hN := card_restrictions_succ n k
    have hs := sqrt_step n k hk
    obtain ⟨T0, hT0⟩ : ∃ T0 : ℕ, T0 = ∑ ρ ∈ restrictions n k, L (restrictFn ρ f) := ⟨_, rfl⟩
    obtain ⟨T1, hT1⟩ : ∃ T1 : ℕ, T1 = ∑ ρ ∈ restrictions n (k + 1), L (restrictFn ρ f) :=
      ⟨_, rfl⟩
    obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = (restrictions n k).card := ⟨_, rfl⟩
    obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, N1 = (restrictions n (k + 1)).card := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = n - k := ⟨_, rfl⟩
    obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = Real.sqrt (((k : ℝ) / n) ^ 3) := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = Real.sqrt ((((k : ℝ) + 1) / n) ^ 3) := ⟨_, rfl⟩
    rw [← hT0, ← hT1, ← hN1, ← ha] at hT
    rw [← hN0, ← hN1, ← ha] at hN
    rw [← hs0, ← hs1] at hs
    rw [← hT1, ← hN1] at IH
    rw [← hT0, ← hN0, ← hs0]
    have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, ← hs1] at IH
    have ha0 : (0 : ℝ) < a := by
      have : 0 < a := by omega
      exact_mod_cast this
    have hT' : (a : ℝ) * T0 + 3 * T1 ≤ 2 * ((k : ℝ) + 1) * T1 + N1 := by exact_mod_cast hT
    have hN' : (a : ℝ) * N0 = 2 * ((k : ℝ) + 1) * N1 := by exact_mod_cast hN
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN1' : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    have hLf : (0 : ℝ) ≤ L f := Nat.cast_nonneg _
    have key : (a : ℝ) * (3 * T0) ≤ a * (N0 * (1 + 3 * s0 * L f)) := by
      calc (a : ℝ) * (3 * T0) = 3 * (a * T0) := by ring
        _ ≤ 3 * ((2 * ((k : ℝ) + 1) - 3) * T1 + N1) := by linarith
        _ = (2 * ((k : ℝ) + 1) - 3) * (3 * T1) + 3 * N1 := by ring
        _ ≤ (2 * ((k : ℝ) + 1) - 3) * (N1 * (1 + 3 * s1 * L f)) + 3 * N1 := by
            have h0 : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) - 3 := by linarith
            linarith [mul_le_mul_of_nonneg_left IH h0]
        _ = 2 * ((k : ℝ) + 1) * N1 + 3 * N1 * L f * ((2 * ((k : ℝ) + 1) - 3) * s1) := by ring
        _ ≤ 2 * ((k : ℝ) + 1) * N1 + 3 * N1 * L f * (2 * ((k : ℝ) + 1) * s0) := by
            have h0 : (0 : ℝ) ≤ 3 * N1 * L f := by positivity
            linarith [mul_le_mul_of_nonneg_left hs h0]
        _ = 2 * ((k : ℝ) + 1) * N1 * (1 + 3 * s0 * L f) := by ring
        _ = a * N0 * (1 + 3 * s0 * L f) := by rw [hN']
        _ = a * (N0 * (1 + 3 * s0 * L f)) := by ring
    exact le_of_mul_le_mul_left key ha0

/-- **Expected shrinkage (Subbotovskaya).** For `1 ≤ k ≤ n`, the average of `L (f|_ρ)` over
all restrictions `ρ` leaving exactly `k` variables free is at most
`(k / n) ^ (3 / 2) * L f + 1 / 3`. -/
theorem expected_shrinkage (f : Pt n → Bool) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ ρ ∈ restrictions n k, (L (restrictFn ρ f) : ℝ)) ≤
      (restrictions n k).card * (Real.sqrt (((k : ℝ) / n) ^ 3) * L f + 1 / 3) := by
  have h := avg_shrinkage_aux f (n - k) k (by omega) hk
  push_cast at h
  linarith

/-- **Shrinkage for most restrictions.** If at least half of the restrictions leaving `k`
variables free lie in a set `G`, and every restriction in `G` leaves a function of formula
complexity at least `M`, then `M / 2 - 1 / 3 ≤ (k / n) ^ (3 / 2) * L f`, that is
`(3 M - 2) ^ 2 * n ^ 3 ≤ 36 * L f ^ 2 * k ^ 3`. -/
theorem shrinkage_of_half (f : Pt n → Bool) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : Finset (Fin n → Option Bool)) (hG : G ⊆ restrictions n k)
    (hhalf : (restrictions n k).card ≤ 2 * G.card) (M : ℕ)
    (hM : ∀ ρ ∈ G, M ≤ L (restrictFn ρ f)) :
    (3 * M - 2) ^ 2 * n ^ 3 ≤ 36 * L f ^ 2 * k ^ 3 := by
  rcases Nat.lt_or_ge (3 * M) 2 with h | h
  · have h0 : 3 * M - 2 = 0 := by omega
    rw [h0]
    simp
  have hE := expected_shrinkage f k hk hkn
  have hpos : 0 < ((restrictions n k).card : ℝ) := by
    exact_mod_cast card_restrictions_pos hkn
  have h1 : (M : ℝ) * G.card ≤ ∑ ρ ∈ restrictions n k, (L (restrictFn ρ f) : ℝ) := by
    calc (M : ℝ) * G.card = ∑ _ρ ∈ G, (M : ℝ) := by simp [mul_comm]
      _ ≤ ∑ ρ ∈ G, (L (restrictFn ρ f) : ℝ) :=
          Finset.sum_le_sum (fun ρ hρ => by exact_mod_cast hM ρ hρ)
      _ ≤ ∑ ρ ∈ restrictions n k, (L (restrictFn ρ f) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => Nat.cast_nonneg _)
  have hhalf' : ((restrictions n k).card : ℝ) ≤ 2 * G.card := by exact_mod_cast hhalf
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (((k : ℝ) / n) ^ 3) := ⟨_, rfl⟩
  rw [← hs] at hE
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((restrictions n k).card : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hE hpos hhalf'
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h2 : (M : ℝ) * N ≤ N * (2 * (s * L f + 1 / 3)) := by
    have := mul_le_mul_of_nonneg_left hhalf' hM0
    linarith
  have h3 : (M : ℝ) ≤ 2 * (s * L f + 1 / 3) := by
    rw [mul_comm] at h2
    exact le_of_mul_le_mul_left h2 hpos
  have h4 : 3 * (M : ℝ) - 2 ≤ 6 * s * L f := by linarith
  have hM2 : (2 : ℝ) ≤ 3 * M := by exact_mod_cast h
  have h5 : (3 * (M : ℝ) - 2) ^ 2 ≤ (6 * s * L f) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h4 2
  have hs2 : s ^ 2 = ((k : ℝ) / n) ^ 3 := by
    rw [hs]
    exact Real.sq_sqrt (by positivity)
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h6 : (6 * s * L f) ^ 2 * (n : ℝ) ^ 3 = 36 * (L f : ℝ) ^ 2 * (k : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, hs2, div_pow]
    field_simp
    ring
  have h7 : (3 * (M : ℝ) - 2) ^ 2 * (n : ℝ) ^ 3 ≤ 36 * (L f : ℝ) ^ 2 * (k : ℝ) ^ 3 := by
    rw [← h6]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  have h8 : (((3 * M - 2) ^ 2 * n ^ 3 : ℕ) : ℝ) ≤ ((36 * L f ^ 2 * k ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h]
    exact h7
  exact_mod_cast h8

/-! ## Restrictions that keep every block alive -/

/-- The restrictions with `k` free variables that fix every variable of the block `B`. -/
def fixingAll (n k : ℕ) (B : Finset (Fin n)) : Finset (Fin n → Option Bool) :=
  (restrictions n k).filter fun ρ => ∀ j ∈ B, ρ j ≠ none

/-- Double counting for the restrictions that fix a whole block `B`. -/
theorem card_fixingAll_succ (k : ℕ) (B : Finset (Fin n)) :
    (n - k - B.card) * (fixingAll n k B).card = 2 * (k + 1) * (fixingAll n (k + 1) B).card := by
  classical
  have h : ∑ ρ ∈ restrictions n (k + 1), ∑ i ∈ freeVars ρ, ∑ b : Bool,
        (if (∀ j ∈ B, Function.update ρ i (some b) j ≠ none) ∧ i ∉ B then 1 else 0) =
      ∑ ρ ∈ restrictions n k, ∑ i ∈ (freeVars ρ)ᶜ,
        (if (∀ j ∈ B, ρ j ≠ none) ∧ i ∉ B then 1 else 0) :=
    sum_restrictions_succ k (fun ρ i => if (∀ j ∈ B, ρ j ≠ none) ∧ i ∉ B then 1 else 0)
  have hl : ∀ ρ ∈ restrictions n (k + 1), ∑ i ∈ freeVars ρ, ∑ b : Bool,
      (if (∀ j ∈ B, Function.update ρ i (some b) j ≠ none) ∧ i ∉ B then 1 else 0) =
      if (∀ j ∈ B, ρ j ≠ none) then 2 * (k + 1) else 0 := by
    intro ρ hρ
    have hcond : ∀ i ∈ freeVars ρ, ∀ b : Bool,
        ((∀ j ∈ B, Function.update ρ i (some b) j ≠ none) ∧ i ∉ B) ↔
          ∀ j ∈ B, ρ j ≠ none := by
      intro i hi b
      have hi' := mem_freeVars.mp hi
      constructor
      · rintro ⟨h1, h2⟩ j hj
        have hji : j ≠ i := fun h' : j = i => h2 (h' ▸ hj)
        have h3 := h1 j hj
        rwa [Function.update_of_ne hji] at h3
      · intro h1
        have h2 : i ∉ B := fun hiB => h1 i hiB hi'
        refine ⟨fun j hj => ?_, h2⟩
        have hji : j ≠ i := fun h' : j = i => h2 (h' ▸ hj)
        rw [Function.update_of_ne hji]
        exact h1 j hj
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl
      (fun b _ => if_congr (hcond i hi b) rfl rfl))]
    by_cases hB : ∀ j ∈ B, ρ j ≠ none
    · rw [ite_eq_left hB]
      simp only [ite_eq_left hB]
      simp [mem_restrictions.mp hρ, mul_comm]
    · rw [ite_eq_right hB]
      simp only [ite_eq_right hB]
      simp
  have hr : ∀ ρ ∈ restrictions n k, ∑ i ∈ (freeVars ρ)ᶜ,
      (if (∀ j ∈ B, ρ j ≠ none) ∧ i ∉ B then 1 else 0) =
      if (∀ j ∈ B, ρ j ≠ none) then n - k - B.card else 0 := by
    intro ρ hρ
    by_cases hB : ∀ j ∈ B, ρ j ≠ none
    · have hsub : B ⊆ (freeVars ρ)ᶜ := fun j hj => by
        rw [Finset.mem_compl, mem_freeVars]
        exact hB j hj
      rw [Finset.sum_congr rfl (fun i _ => if_congr (and_iff_right hB) rfl rfl),
        ite_eq_left hB, ← Finset.card_filter, Finset.filter_notMem_eq_sdiff,
        Finset.card_sdiff_of_subset hsub, Finset.card_compl, Fintype.card_fin,
        mem_restrictions.mp hρ]
    · rw [ite_eq_right hB]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (fun h' => hB h'.1)]
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
  unfold fixingAll
  linarith

theorem sub_sub_mul_le (n k w : ℕ) : (n - k - w) * n ≤ (n - k) * (n - w) := by
  rcases Nat.lt_or_ge n (k + w) with h | h
  · have h0 : n - k - w = 0 := by omega
    rw [h0]
    simp
  · obtain ⟨c, rfl⟩ : ∃ c, n = k + w + c := ⟨n - (k + w), by omega⟩
    have e1 : k + w + c - k - w = c := by omega
    have e2 : k + w + c - k = w + c := by omega
    have e3 : k + w + c - w = k + c := by omega
    rw [e1, e2, e3]
    nlinarith [Nat.zero_le (w * k)]

/-- The fraction of restrictions with `k` free variables that fix a whole block `B` is at
most `(1 - |B| / n) ^ k`. -/
theorem card_fixingAll_le (B : Finset (Fin n)) (k : ℕ) :
    (fixingAll n k B).card * n ^ k ≤ (restrictions n k).card * (n - B.card) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  | succ k ih =>
    have h1 := card_fixingAll_succ k B
    have h2 := card_restrictions_succ n k
    have h3 : (n - k - B.card) * n ≤ (n - k) * (n - B.card) := sub_sub_mul_le n k B.card
    have key : 2 * (k + 1) * ((fixingAll n (k + 1) B).card * n ^ (k + 1)) ≤
        2 * (k + 1) * ((restrictions n (k + 1)).card * (n - B.card) ^ (k + 1)) := by
      calc 2 * (k + 1) * ((fixingAll n (k + 1) B).card * n ^ (k + 1))
          = 2 * (k + 1) * (fixingAll n (k + 1) B).card * n ^ (k + 1) := by ring
        _ = (n - k - B.card) * (fixingAll n k B).card * n ^ (k + 1) := by rw [h1]
        _ = (n - k - B.card) * n * ((fixingAll n k B).card * n ^ k) := by ring
        _ ≤ (n - k) * (n - B.card) * ((restrictions n k).card * (n - B.card) ^ k) :=
            Nat.mul_le_mul h3 ih
        _ = (n - k) * (restrictions n k).card * (n - B.card) ^ (k + 1) := by ring
        _ = 2 * (k + 1) * (restrictions n (k + 1)).card * (n - B.card) ^ (k + 1) := by rw [h2]
        _ = 2 * (k + 1) * ((restrictions n (k + 1)).card * (n - B.card) ^ (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- **Theorem 4 (the shrinkage step of Andreev's argument).** Let `B t` be blocks of
variables with `∑ₜ (1 - |B t| / n) ^ k ≤ 1 / 2`. If every restriction that leaves `k`
variables free, at least one of them in every block, leaves a function of formula complexity
at least `M`, then `M / 2 - 1 / 3 ≤ (k / n) ^ (3 / 2) * L f`, that is
`(3 M - 2) ^ 2 * n ^ 3 ≤ 36 * L f ^ 2 * k ^ 3`. -/
theorem shrinkage_blocks (f : Pt n → Bool) {r : ℕ} (B : Fin r → Finset (Fin n)) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hB : 2 * ∑ t, (n - (B t).card) ^ k ≤ n ^ k) (M : ℕ)
    (hM : ∀ ρ : Fin n → Option Bool, (freeVars ρ).card = k → (∀ t, ∃ i ∈ B t, ρ i = none) →
      M ≤ L (restrictFn ρ f)) :
    (3 * M - 2) ^ 2 * n ^ 3 ≤ 36 * L f ^ 2 * k ^ 3 := by
  classical
  apply shrinkage_of_half f k hk hkn
    ((restrictions n k).filter fun ρ => ∀ t, ∃ i ∈ B t, ρ i = none) (Finset.filter_subset _ _)
  · have hsplit := Finset.card_filter_add_card_filter_not (s := restrictions n k)
      (fun ρ => ∀ t, ∃ i ∈ B t, ρ i = none)
    have hbad : ((restrictions n k).filter fun ρ => ¬ ∀ t, ∃ i ∈ B t, ρ i = none).card ≤
        ∑ t, (fixingAll n k (B t)).card := by
      have hsub : ((restrictions n k).filter fun ρ => ¬ ∀ t, ∃ i ∈ B t, ρ i = none) ⊆
          Finset.univ.biUnion fun t => fixingAll n k (B t) := by
        intro ρ hρ
        obtain ⟨hρ1, hρ2⟩ := Finset.mem_filter.mp hρ
        push Not at hρ2
        obtain ⟨t, ht⟩ := hρ2
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨hρ1, ht⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hpow : 0 < n ^ k := Nat.pow_pos (by omega)
    have h1 : 2 * (∑ t, (fixingAll n k (B t)).card) * n ^ k ≤ (restrictions n k).card * n ^ k := by
      calc 2 * (∑ t, (fixingAll n k (B t)).card) * n ^ k
          = 2 * ∑ t, (fixingAll n k (B t)).card * n ^ k := by rw [mul_assoc, Finset.sum_mul]
        _ ≤ 2 * ∑ t, (restrictions n k).card * (n - (B t).card) ^ k :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun t _ => card_fixingAll_le (B t) k)
        _ = (restrictions n k).card * (2 * ∑ t, (n - (B t).card) ^ k) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ (restrictions n k).card * n ^ k := Nat.mul_le_mul_left _ hB
    have h2 := Nat.le_of_mul_le_mul_right h1 hpow
    omega
  · intro ρ hρ
    obtain ⟨hρ1, hρ2⟩ := Finset.mem_filter.mp hρ
    exact hM ρ (mem_restrictions.mp hρ1) hρ2

/-! ## Composition with block parities -/

/-- Replace every literal of a formula by a formula on other variables. -/
def rename {r : ℕ} (τ : Fin n → Bool → Formula r) : Formula n → Formula r
  | Formula.const c => Formula.const c
  | Formula.lit j c => τ j c
  | Formula.and F G => Formula.and (rename τ F) (rename τ G)
  | Formula.or F G => Formula.or (rename τ F) (rename τ G)

theorem eval_rename {r : ℕ} (τ : Fin n → Bool → Formula r) (x : Pt n) (y : Pt r)
    (h : ∀ j c, (τ j c).eval y = (x j == c)) (F : Formula n) :
    (rename τ F).eval y = F.eval x := by
  induction F with
  | const c => rfl
  | lit j c => exact h j c
  | and F G ihF ihG => simp only [rename, Formula.eval, ihF, ihG]
  | or F G ihF ihG => simp only [rename, Formula.eval, ihF, ihG]

theorem leaves_rename_le {r : ℕ} (τ : Fin n → Bool → Formula r)
    (h : ∀ j c, (τ j c).leaves ≤ 1) (F : Formula n) : (rename τ F).leaves ≤ F.leaves := by
  induction F with
  | const c => exact le_rfl
  | lit j c => exact h j c
  | and F G ihF ihG =>
    simp only [rename, Formula.leaves]
    omega
  | or F G ihF ihG =>
    simp only [rename, Formula.leaves]
    omega

/-- If `h` is obtained from `g` by substituting literals and constants for the variables,
then `L h ≤ L g`. -/
theorem L_le_of_projection {r : ℕ} (g : Pt n → Bool) (h : Pt r → Bool)
    (τ : Fin n → Bool → Formula r) (X : Pt r → Pt n)
    (hτ : ∀ y j c, (τ j c).eval y = (X y j == c)) (hl : ∀ j c, (τ j c).leaves ≤ 1)
    (hg : ∀ y, g (X y) = h y) : L h ≤ L g := by
  obtain ⟨F, hF, hL⟩ := exists_optimal g
  have hc : Computes (rename τ F) h := fun y => by
    rw [eval_rename τ (X y) y (hτ y), hF, hg]
  exact (L_le hc).trans ((leaves_rename_le τ hl F).trans hL.le)

/-- The parities of the blocks `B t` of an input. -/
def blockParity {r : ℕ} (B : Fin r → Finset (Fin n)) (x : Pt n) : Pt r :=
  fun t => decide (Odd (∑ i ∈ B t, (x i).toNat))

/-- If a restriction leaves a free variable in every block, the restriction of
`h ∘ blockParity` still contains `h`: fix the other variables and use the free variable of
block `t`, possibly negated, as the `t`-th input of `h`. -/
theorem L_le_restrict_compose {r : ℕ} (h : Pt r → Bool) (B : Fin r → Finset (Fin n))
    (hdisj : ∀ s t, s ≠ t → Disjoint (B s) (B t)) (ρ : Fin n → Option Bool)
    (hρ : ∀ t, ∃ i ∈ B t, ρ i = none) :
    L h ≤ L (restrictFn ρ fun x => h (blockParity B x)) := by
  classical
  choose pick hpickB hpickρ using hρ
  have hinj : Function.Injective pick := by
    intro s t hst
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj s t hne) (hpickB s) (hst ▸ hpickB t)
  obtain ⟨p, hp⟩ : ∃ p : Fin r → Bool, p = fun t =>
      decide (Odd (∑ i ∈ (B t).erase (pick t), ((ρ i).getD false).toNat)) := ⟨_, rfl⟩
  refine L_le_of_projection _ h
    (fun j c => Function.extend pick (fun t => Formula.lit t (xor c (p t)))
      (fun _ => Formula.const (false == c)) j)
    (fun y => Function.extend pick (fun t => xor (y t) (p t)) (fun _ => false)) ?_ ?_ ?_
  · intro y j c
    by_cases hj : ∃ t, pick t = j
    · obtain ⟨t, rfl⟩ := hj
      rw [hinj.extend_apply, hinj.extend_apply]
      simp only [Formula.eval]
      cases y t <;> cases c <;> cases p t <;> rfl
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
      rfl
  · intro j c
    by_cases hj : ∃ t, pick t = j
    · obtain ⟨t, rfl⟩ := hj
      rw [hinj.extend_apply]
      exact le_rfl
    · rw [Function.extend_apply' _ _ _ hj]
      exact Nat.zero_le _
  · intro y
    have hbp : blockParity B (applyR ρ
        (Function.extend pick (fun t => xor (y t) (p t)) (fun _ => false))) = y := by
      funext t
      have hrest : ∀ i ∈ (B t).erase (pick t),
          (applyR ρ (Function.extend pick (fun t => xor (y t) (p t)) (fun _ => false)) i).toNat
            = ((ρ i).getD false).toNat := by
        intro i hi
        obtain ⟨hne, hiB⟩ := Finset.mem_erase.mp hi
        have hni : ¬ ∃ s, pick s = i := by
          rintro ⟨s, rfl⟩
          by_cases hst : s = t
          · exact hne (by rw [hst])
          · exact Finset.disjoint_left.mp (hdisj s t hst) (hpickB s) hiB
        simp only [applyR, Function.extend_apply' _ _ _ hni]
      have hpick : applyR ρ (Function.extend pick (fun t => xor (y t) (p t)) (fun _ => false))
          (pick t) = xor (y t) (p t) := by
        simp only [applyR, hpickρ t, Option.getD_none, hinj.extend_apply]
      simp only [blockParity]
      rw [← Finset.add_sum_erase _ _ (hpickB t), hpick, Finset.sum_congr rfl hrest]
      have hpt : p t = decide (Odd (∑ i ∈ (B t).erase (pick t), ((ρ i).getD false).toNat)) := by
        rw [hp]
      rw [hpt]
      by_cases hS : Odd (∑ i ∈ (B t).erase (pick t), ((ρ i).getD false).toNat) <;>
        cases y t <;> simp [hS, Nat.odd_iff] <;> simp only [Nat.odd_iff] at hS <;> omega
    simp only [restrictFn, hbp]

/-- **Shrinkage for a function composed with block parities.** Let `B t` be pairwise
disjoint blocks of the `n` variables with `∑ₜ (1 - |B t| / n) ^ k ≤ 1 / 2`. Then the function
`x ↦ h (parities of the blocks of x)` has formula complexity at least
`(L h / 2 - 1 / 3) * (n / k) ^ (3 / 2)`. -/
theorem shrinkage_compose_parity {r : ℕ} (h : Pt r → Bool) (B : Fin r → Finset (Fin n))
    (hdisj : ∀ s t, s ≠ t → Disjoint (B s) (B t)) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hB : 2 * ∑ t, (n - (B t).card) ^ k ≤ n ^ k) :
    (3 * L h - 2) ^ 2 * n ^ 3 ≤ 36 * L (fun x : Pt n => h (blockParity B x)) ^ 2 * k ^ 3 :=
  shrinkage_blocks _ B k hk hkn hB (L h)
    (fun ρ _ hρ => L_le_restrict_compose h B hdisj ρ hρ)

/-! ## Rows: equal blocks -/

/-- The `t`-th row of an `r × w` matrix of variables, as a block of `Fin (r * w)`. -/
def rowBlock (r w : ℕ) (t : Fin r) : Finset (Fin (r * w)) :=
  Finset.univ.image fun j : Fin w => finProdFinEquiv (t, j)

/-- The parities of the rows of an `r × w` matrix of bits. -/
def rowParities (r w : ℕ) (x : Pt (r * w)) : Pt r :=
  fun t => parity fun j : Fin w => x (finProdFinEquiv (t, j))

theorem row_injective (r w : ℕ) (t : Fin r) :
    Function.Injective fun j : Fin w => finProdFinEquiv (t, j) := by
  intro a b hab
  exact (Prod.mk.inj (finProdFinEquiv.injective hab)).2

theorem card_rowBlock (r w : ℕ) (t : Fin r) : (rowBlock r w t).card = w := by
  rw [rowBlock, Finset.card_image_of_injective _ (row_injective r w t), Finset.card_univ,
    Fintype.card_fin]

theorem disjoint_rowBlock (r w : ℕ) (s t : Fin r) (hst : s ≠ t) :
    Disjoint (rowBlock r w s) (rowBlock r w t) := by
  rw [Finset.disjoint_left]
  intro i hs ht
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp ht
  exact hst (Prod.mk.inj (finProdFinEquiv.injective hb)).1.symm

theorem blockParity_rowBlock (r w : ℕ) (x : Pt (r * w)) :
    blockParity (rowBlock r w) x = rowParities r w x := by
  funext t
  have hsum : ∑ i ∈ rowBlock r w t, (x i).toNat =
      ∑ j : Fin w, (x (finProdFinEquiv (t, j))).toNat := by
    rw [rowBlock, Finset.sum_image (fun a _ b _ h => row_injective r w t h)]
  simp only [blockParity, rowParities, parity, hsum]

/-- Shrinkage for a function of the row parities of an `r × w` matrix, with `k` free
variables, when `2 r (1 - 1 / r) ^ k ≤ 1`. -/
theorem shrinkage_rows (r w : ℕ) (h : Pt r → Bool) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ r * w)
    (hr : 2 * r * (r - 1) ^ k ≤ r ^ k) :
    (3 * L h - 2) ^ 2 * (r * w) ^ 3 ≤
      36 * L (fun x : Pt (r * w) => h (rowParities r w x)) ^ 2 * k ^ 3 := by
  have hB : 2 * ∑ t : Fin r, (r * w - (rowBlock r w t).card) ^ k ≤ (r * w) ^ k := by
    simp only [card_rowBlock, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have e : r * w - w = (r - 1) * w := by rw [Nat.sub_mul, one_mul]
    rw [e, mul_pow, mul_pow]
    calc 2 * (r * ((r - 1) ^ k * w ^ k)) = 2 * r * (r - 1) ^ k * w ^ k := by ring
      _ ≤ r ^ k * w ^ k := Nat.mul_le_mul_right _ hr
  have h1 := shrinkage_compose_parity h (rowBlock r w) (disjoint_rowBlock r w) k hk hkn hB
  simpa only [blockParity_rowBlock] using h1

theorem pow_succ_add_le (a m : ℕ) : a ^ (m + 1) + (m + 1) * a ^ m ≤ (a + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) =
        a ^ (m + 1 + 1) + (m + 1 + 1) * a ^ (m + 1) + (m + 1) * a ^ m := by ring
    calc a ^ (m + 1 + 1) + (m + 1 + 1) * a ^ (m + 1)
        ≤ (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) := by
          rw [e]
          exact Nat.le_add_right _ _
      _ ≤ (a + 1) * (a + 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih
      _ = (a + 1) ^ (m + 1 + 1) := by ring

/-- `(1 - 1 / (a + 1)) ^ (a + 1) ≤ 1 / 2`. -/
theorem two_mul_pow_le (a : ℕ) : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
  have h1 := pow_succ_add_le a a
  have h2 : a ^ (a + 1) ≤ (a + 1) * a ^ a := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ a)
  omega

/-- With `k = r * m` free variables and `2 r ≤ 2 ^ m`, at most half of the restrictions
miss a row. -/
theorem rows_condition (r m : ℕ) (hr : 1 ≤ r) (hm : 2 * r ≤ 2 ^ m) :
    2 * r * (r - 1) ^ (r * m) ≤ r ^ (r * m) := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  have h1 : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := two_mul_pow_le a
  calc 2 * (a + 1) * (a + 1 - 1) ^ ((a + 1) * m) = 2 * (a + 1) * (a ^ (a + 1)) ^ m := by
        rw [Nat.add_sub_cancel, pow_mul]
    _ ≤ 2 ^ m * (a ^ (a + 1)) ^ m := Nat.mul_le_mul_right _ hm
    _ = (2 * a ^ (a + 1)) ^ m := by rw [mul_pow]
    _ ≤ ((a + 1) ^ (a + 1)) ^ m := Nat.pow_le_pow_left h1 m
    _ = (a + 1) ^ ((a + 1) * m) := by rw [pow_mul]

/-- **Shrinkage for a function of row parities.** For `h` on `r` bits, rows of width `w`
and `m ≥ log₂ (2 r)`: the function `h (row parities)` on `r * w` variables has formula
complexity at least `(L h / 2 - 1 / 3) * (w / m) ^ (3 / 2)`. -/
theorem shrinkage_rows' (r w m : ℕ) (h : Pt r → Bool) (hr : 1 ≤ r) (hm : 2 * r ≤ 2 ^ m)
    (hmw : m ≤ w) :
    (3 * L h - 2) ^ 2 * w ^ 3 ≤
      36 * L (fun x : Pt (r * w) => h (rowParities r w x)) ^ 2 * m ^ 3 := by
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm
    omega
  have h1 := shrinkage_rows r w h (r * m) (Nat.mul_pos hr hm1) (Nat.mul_le_mul_left r hmw)
    (rows_condition r m hr hm)
  have h2 : r ^ 3 * ((3 * L h - 2) ^ 2 * w ^ 3) ≤
      r ^ 3 * (36 * L (fun x : Pt (r * w) => h (rowParities r w x)) ^ 2 * m ^ 3) := by
    calc r ^ 3 * ((3 * L h - 2) ^ 2 * w ^ 3) = (3 * L h - 2) ^ 2 * (r * w) ^ 3 := by ring
      _ ≤ 36 * L (fun x : Pt (r * w) => h (rowParities r w x)) ^ 2 * (r * m) ^ 3 := h1
      _ = r ^ 3 * (36 * L (fun x : Pt (r * w) => h (rowParities r w x)) ^ 2 * m ^ 3) := by
          ring
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-! ## A hard function exists (counting) -/

/-- The symbols of the prefix code of a formula: a constant, a literal, or a gate. -/
abbrev Symbol (r : ℕ) := Bool ⊕ (Fin r × Bool) ⊕ Bool

/-- Prefix (Polish) notation of a formula. -/
def enc {r : ℕ} : Formula r → List (Symbol r)
  | Formula.const c => [Sum.inl c]
  | Formula.lit i c => [Sum.inr (Sum.inl (i, c))]
  | Formula.and F G => Sum.inr (Sum.inr true) :: (enc F ++ enc G)
  | Formula.or F G => Sum.inr (Sum.inr false) :: (enc F ++ enc G)

/-- Prefix notation can be parsed uniquely. -/
theorem enc_append_inj {r : ℕ} (F : Formula r) :
    ∀ (G : Formula r) (l l' : List (Symbol r)), enc F ++ l = enc G ++ l' → F = G ∧ l = l' := by
  induction F with
  | const c =>
    intro G l l' h
    cases G <;> simp [enc] at h
    exact ⟨by rw [h.1], h.2⟩
  | lit i c =>
    intro G l l' h
    cases G <;> simp [enc] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | and F1 F2 ih1 ih2 =>
    intro G l l' h
    cases G with
    | and G1 G2 =>
      simp only [enc, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := ih1 _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih2 _ _ _ h'
      exact ⟨rfl, rfl⟩
    | const c => simp [enc] at h
    | lit i c => simp [enc] at h
    | or G1 G2 => simp [enc] at h
  | or F1 F2 ih1 ih2 =>
    intro G l l' h
    cases G with
    | or G1 G2 =>
      simp only [enc, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := ih1 _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih2 _ _ _ h'
      exact ⟨rfl, rfl⟩
    | const c => simp [enc] at h
    | lit i c => simp [enc] at h
    | and G1 G2 => simp [enc] at h

theorem length_enc_noConst {r : ℕ} {F : Formula r} (h : NoConst F) :
    (enc F).length + 1 = 2 * F.leaves := by
  induction F with
  | const c => exact h.elim
  | lit i c => rfl
  | and F G ihF ihG =>
    have h1 := ihF h.1
    have h2 := ihG h.2
    simp only [enc, List.length_cons, List.length_append, Formula.leaves]
    omega
  | or F G ihF ihG =>
    have h1 := ihF h.1
    have h2 := ihG h.2
    simp only [enc, List.length_cons, List.length_append, Formula.leaves]
    omega

theorem length_enc_le {r : ℕ} {F : Formula r} (h : Simplified F) :
    (enc F).length ≤ 2 * F.leaves + 1 := by
  rcases h with ⟨c, rfl⟩ | h
  · simp [enc]
  · have := length_enc_noConst h
    omega

/-- Every function has an optimal formula that is a constant or contains no constant. -/
theorem exists_simplified_optimal (f : Pt n → Bool) :
    ∃ F : Formula n, Computes F f ∧ F.leaves = L f ∧ Simplified F := by
  obtain ⟨F₀, hF₀, hL⟩ := exists_optimal f
  have hcomp : Computes (subst (fun _ => none) F₀) f := fun x => by
    have hx : applyR (fun _ => none) x = x := by
      funext j
      simp [applyR]
    rw [eval_subst, hx, hF₀]
  have h1 := leaves_subst_le (fun _ => none) F₀
  have h2 := L_le hcomp
  exact ⟨_, hcomp, by omega, simplified_subst _ _⟩

/-- **Counting.** There are at most `(2 r + 5) ^ (2 s + 1)` functions of `r` bits with
formula complexity at most `s`, so if this is less than `2 ^ 2 ^ r` some function has
formula complexity more than `s`. -/
theorem exists_hard (r s : ℕ) (hs : (2 * r + 5) ^ (2 * s + 1) < 2 ^ 2 ^ r) :
    ∃ h : Pt r → Bool, s < L h := by
  classical
  by_contra hcon
  push Not at hcon
  choose F hF hFL hFS using fun h : Pt r → Bool => exists_simplified_optimal h
  obtain ⟨code, hcode⟩ : ∃ code : (Pt r → Bool) → (Fin (2 * s + 1) → Option (Symbol r)),
      code = fun h (i : Fin (2 * s + 1)) => (enc (F h))[(i : ℕ)]? := ⟨_, rfl⟩
  have hlen : ∀ h, (enc (F h)).length ≤ 2 * s + 1 := by
    intro h
    have h1 := length_enc_le (hFS h)
    have h2 := hcon h
    rw [hFL h] at h1
    omega
  have hinj : Function.Injective code := by
    intro h1 h2 h12
    have henc : enc (F h1) = enc (F h2) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 2 * s + 1
      · have := congrFun h12 ⟨i, hi⟩
        rw [hcode] at this
        exact this
      · have hl1 := hlen h1
        have hl2 := hlen h2
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hFF : F h1 = F h2 :=
      (enc_append_inj (F h1) (F h2) [] [] (by rw [henc])).1
    funext x
    rw [← hF h1 x, ← hF h2 x, hFF]
  have hcard := Fintype.card_le_of_injective code hinj
  have e1 : Fintype.card (Pt r → Bool) = 2 ^ 2 ^ r := by
    simp [Pt]
  have e2 : Fintype.card (Fin (2 * s + 1) → Option (Symbol r)) = (2 * r + 5) ^ (2 * s + 1) := by
    have e3 : Fintype.card (Option (Symbol r)) = 2 * r + 5 := by
      simp [Symbol]
      omega
    rw [Fintype.card_fun, e3, Fintype.card_fin]
  omega

/-! ## Andreev's function -/

/-- The index in `Fin (2 ^ r)` of an `r`-bit string (its binary value). -/
def idx (r : ℕ) : Pt r ≃ Fin (2 ^ r) :=
  ((Equiv.refl (Fin r)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Andreev's function** on `2 ^ r + r * w` variables. The first `2 ^ r` variables are the
truth table of a function `a` of `r` bits, the other `r * w` variables form an `r × w`
matrix; the value is `a` applied to the parities of the `r` rows. -/
def andreev (r w : ℕ) (z : Pt (2 ^ r + r * w)) : Bool :=
  z (Fin.castAdd (r * w) (idx r (rowParities r w fun i => z (Fin.natAdd (2 ^ r) i))))

/-- Fixing the truth table part of Andreev's function to the truth table of `h` gives
`h (row parities)`, so the latter is no harder than Andreev's function. -/
theorem L_compose_le_andreev (r w : ℕ) (h : Pt r → Bool) :
    L (fun x : Pt (r * w) => h (rowParities r w x)) ≤ L (andreev r w) := by
  refine L_le_of_projection (andreev r w) _
    (fun i c => Fin.addCases (motive := fun _ => Formula (r * w))
      (fun a => Formula.const (h ((idx r).symm a) == c)) (fun j => Formula.lit j c) i)
    (fun y => Fin.addCases (motive := fun _ => Bool)
      (fun a => h ((idx r).symm a)) (fun j => y j)) ?_ ?_ ?_
  · intro y i c
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Formula.eval]
    · simp only [Fin.addCases_right, Formula.eval]
  · intro i c
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Formula.leaves]
      exact Nat.zero_le _
    · simp only [Fin.addCases_right, Formula.leaves]
      exact le_rfl
  · intro y
    simp only [andreev, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]

theorem two_mul_add_five_le (r : ℕ) (hr : 1 ≤ r) : 2 * r + 5 ≤ 2 ^ (r + 2) := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction a with
  | zero => norm_num
  | succ a ih =>
    have e : 2 ^ (a + 1 + 1 + 2) = 2 * 2 ^ (a + 1 + 2) := by ring
    omega

/-- **Andreev's lower bound, by Subbotovskaya's shrinkage.** If `2 r ≤ 2 ^ m`, `m ≤ w` and
`(r + 2) (2 s + 1) < 2 ^ r`, then Andreev's function on `2 ^ r + r * w` variables has formula
complexity at least `((3 s + 1) / 6) * (w / m) ^ (3 / 2)`. -/
theorem andreev_lower_bound (r w m s : ℕ) (hr : 1 ≤ r) (hm : 2 * r ≤ 2 ^ m) (hmw : m ≤ w)
    (hs : (r + 2) * (2 * s + 1) < 2 ^ r) :
    (3 * s + 1) ^ 2 * w ^ 3 ≤ 36 * L (andreev r w) ^ 2 * m ^ 3 := by
  have hs' : (2 * r + 5) ^ (2 * s + 1) < 2 ^ 2 ^ r :=
    calc (2 * r + 5) ^ (2 * s + 1) ≤ (2 ^ (r + 2)) ^ (2 * s + 1) :=
          Nat.pow_le_pow_left (two_mul_add_five_le r hr) _
      _ = 2 ^ ((r + 2) * (2 * s + 1)) := by rw [pow_mul]
      _ < 2 ^ 2 ^ r := Nat.pow_lt_pow_right (by norm_num) hs
  obtain ⟨h, hh⟩ := exists_hard r s hs'
  have h1 := shrinkage_rows' r w m h hr hm hmw
  have h2 := L_compose_le_andreev r w h
  calc (3 * s + 1) ^ 2 * w ^ 3 ≤ (3 * L h - 2) ^ 2 * w ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ 36 * L (fun x : Pt (r * w) => h (rowParities r w x)) ^ 2 * m ^ 3 := h1
    _ ≤ 36 * L (andreev r w) ^ 2 * m ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2))

theorem six_mul_add_le_two_pow (r : ℕ) (hr : 6 ≤ r) : 6 * r + 13 ≤ 2 ^ r := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 6 := ⟨r - 6, by omega⟩
  clear hr
  induction a with
  | zero => norm_num
  | succ a ih =>
    have e : 2 ^ (a + 1 + 6) = 2 * 2 ^ (a + 6) := by ring
    omega

/-- **Andreev's lower bound in closed form.** For `r ≥ 6`, rows of width `2 ^ r`, and `m`
with `2 r ≤ 2 ^ m` and `m ≤ 2 ^ r`, Andreev's function has formula complexity at least
`2 ^ (5 r / 2) / (6 (r + 2) m ^ (3 / 2))`. -/
theorem andreev_closed_form (r m : ℕ) (hr : 6 ≤ r) (hm : 2 * r ≤ 2 ^ m) (hmr : m ≤ 2 ^ r) :
    2 ^ (5 * r) ≤ 36 * (r + 2) ^ 2 * m ^ 3 * L (andreev r (2 ^ r)) ^ 2 := by
  have hpow := six_mul_add_le_two_pow r hr
  obtain ⟨q, hq⟩ : ∃ q, q = (2 ^ r - 1) / (r + 2) := ⟨_, rfl⟩
  have hq1 : (r + 2) * q ≤ 2 ^ r - 1 := by
    rw [hq]
    exact Nat.mul_div_le _ _
  have hq2 : 2 ^ r - 1 < (r + 2) * (q + 1) := by
    rw [hq]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hq6 : 6 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    omega
  obtain ⟨s, hs⟩ : ∃ s, s = (q - 1) / 2 := ⟨_, rfl⟩
  have hs1 : 2 * s + 1 ≤ q := by omega
  have hs2 : q + 1 ≤ 3 * s + 1 := by omega
  have hcond : (r + 2) * (2 * s + 1) < 2 ^ r :=
    calc (r + 2) * (2 * s + 1) ≤ (r + 2) * q := Nat.mul_le_mul_left _ hs1
      _ ≤ 2 ^ r - 1 := hq1
      _ < 2 ^ r := by omega
  have main := andreev_lower_bound r (2 ^ r) m s (by omega) hm hmr hcond
  have hlow : 2 ^ r ≤ (r + 2) * (3 * s + 1) :=
    calc 2 ^ r ≤ (r + 2) * (q + 1) := by omega
      _ ≤ (r + 2) * (3 * s + 1) := Nat.mul_le_mul_left _ hs2
  calc 2 ^ (5 * r) = (2 ^ r) ^ 2 * (2 ^ r) ^ 3 := by ring
    _ ≤ ((r + 2) * (3 * s + 1)) ^ 2 * (2 ^ r) ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlow 2)
    _ = (r + 2) ^ 2 * ((3 * s + 1) ^ 2 * (2 ^ r) ^ 3) := by ring
    _ ≤ (r + 2) ^ 2 * (36 * L (andreev r (2 ^ r)) ^ 2 * m ^ 3) := Nat.mul_le_mul_left _ main
    _ = 36 * (r + 2) ^ 2 * m ^ 3 * L (andreev r (2 ^ r)) ^ 2 := by ring

/-- **Andreev's lower bound in the number of variables.** For `r ≥ 6`, Andreev's function
with rows of width `2 ^ r` has `N = 2 ^ r + r * 2 ^ r` variables and
`N ^ 5 ≤ 36 (r + 2) ^ 2 r ^ 3 (r + 1) ^ 5 * L ^ 2`: its formula complexity is at least
`N ^ (5 / 2)` divided by a polynomial in `r ≤ log₂ N`. -/
theorem andreev_variables_bound (r : ℕ) (hr : 6 ≤ r) :
    (2 ^ r + r * 2 ^ r) ^ 5 ≤
      36 * (r + 2) ^ 2 * r ^ 3 * (r + 1) ^ 5 * L (andreev r (2 ^ r)) ^ 2 := by
  have hpow := six_mul_add_le_two_pow r hr
  have h := andreev_closed_form r r hr (by omega) (by omega)
  calc (2 ^ r + r * 2 ^ r) ^ 5 = (r + 1) ^ 5 * 2 ^ (5 * r) := by ring
    _ ≤ (r + 1) ^ 5 * (36 * (r + 2) ^ 2 * r ^ 3 * L (andreev r (2 ^ r)) ^ 2) :=
        Nat.mul_le_mul_left _ h
    _ = 36 * (r + 2) ^ 2 * r ^ 3 * (r + 1) ^ 5 * L (andreev r (2 ^ r)) ^ 2 := by ring

end PvsNP.Shrinkage
