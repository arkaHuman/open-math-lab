import Mathlib
import PvsNP.Comm

/-!
# The FORK game and the monotone depth of st-connectivity

This file proves the Karchmer–Wigderson lower bound: monotone formulas for directed
st-connectivity on `n` vertices need depth of order `(log n) ^ 2`. The proof goes through the
communication game FORK, in the style of Grigni–Sipser and of Kushilevitz–Nisan,
*Communication Complexity*. Protocols are the trees `PvsNP.Comm.Prot` of `PvsNP/Comm.lean`.

## Main results

* `monotone_kw`, `monotone_kw_leaves` (**monotone Karchmer–Wigderson**): for a non-constant
  `f`, there is a monotone formula (`MF`: variables, binary AND, binary OR) of depth at most
  `d` computing `f` iff there is a protocol of cost at most `d` for the monotone game of `f`:
  Alice holds `x` with `f x = true`, Bob holds `y` with `f y = false`, and they must find `i`
  with `x i = true` and `y i = false`. The same holds for the number of leaves.
  `ofFormula_solves` is the direction used for lower bounds.
* `IsFork`, `SolvesFork`: the game `FORK w ℓ`. Alice and Bob hold paths
  `x y : Fin ℓ → Fin w` through `ℓ` layers of width `w`; they must find a layer `i ≤ ℓ` with
  `x (i - 1) = y (i - 1)` and `x i ≠ y i`, where all paths start in a common source (so the
  first condition is empty for `i = 0`) and end in different sinks (so the second is empty
  for `i = ℓ`). A fork always exists (`exists_fork`).
* `solvesFork_of_stconn`, `exists_fork_prot_of_formula` (**the reduction**): a protocol for
  the monotone game of st-connectivity on a graph containing `ℓ` layers of width `w` between
  `s` and `t` gives a protocol for `FORK w ℓ` with the same tree; so a monotone formula of
  depth `d` for st-connectivity gives a protocol of cost `d` for FORK.
* `fork_cost_ge_log` (**weak bound**): every protocol for `FORK w ℓ`, `ℓ ≥ 1`, has
  `w ≤ 2 ^ cost`.
* `amplify` (**amplification**), `fork_lower_bound` (**the bound for FORK**): on `2 ^ ρ`
  layers of width `2 ^ W` with `W ≥ 2 * a + 2 * ρ` and `a ≥ 2`, every protocol for FORK has
  cost at least `(ρ + 1) * a`. For `W = 4 * ρ` this is `ρ * (ρ + 1)`, a quarter of
  `(log₂ w) * (log₂ ℓ)` (`fork_lower_bound_sq`).
* `stconn_depth_lower_bound`, `stconn_depth_sq`, `stconn_depth_log_sq` (**monotone depth of
  st-connectivity**): on any vertex set with `n ≥ 1026` vertices and any `s ≠ t`, every
  monotone formula computing st-connectivity has depth at least `(log₃₂ (n - 2)) ^ 2`.
* `exists_solvesFork`, `exists_formula_stconn`, `stconn_depth_bounds`: protocols for FORK and
  monotone formulas for st-connectivity exist, so the bounds are not vacuous.

## The proofs

*Karchmer–Wigderson.* Walk down the formula keeping it `true` on Alice's input and `false`
on Bob's: at an OR Alice says which side is `true` for her, at an AND Bob says which side is
`false` for him; at a variable `i` they have `x i = true` and `y i = false`. Conversely a
protocol that is right on a rectangle `A × B` is turned, node by node, into a formula that is
`true` on `A` and `false` on `B`.

*The reduction.* Alice turns her path `x` into the graph that consists of the path
`s → (0, x 0) → … → (ℓ - 1, x (ℓ - 1)) → t` (`pathGraph`), Bob turns `y` into the graph with
all edges except those leaving the set `{s} ∪ {(j, y j)}` (`cutGraph`). The first graph
connects `s` to `t`, the second does not. An edge of the first graph that is missing in the
second leaves Bob's set along Alice's path, and the layer of its head is a fork.

*The bound for FORK.* Consider protocols that are right only when both paths lie in a set
`S` of paths (`ForkOn`).

* Round elimination (`round_elim`): the first bit splits `S` into two parts; on the larger
  one the bit is constant, so one bit less is needed and `S` loses at most half.
* Base (`card_mul_le_of_leaf`): a constant answer must be `ℓ`, because of the pairs `x = y`,
  and then all paths of `S` agree in the last layer: `|S| ≤ w ^ ℓ / w`.
* Amplification (`amplify`): if `S` has density `1 / q ^ 2` among the paths of length
  `2 * h`, a protocol of the same cost is right on a set of density `1 / (2 * q)` of paths of
  length `h`. Either some first half `u` has that many second halves in `S`: then fix `u`; a
  fork of `u ++ v` and `u ++ v'` is a fork of `v` and `v'`. Or many first halves `u` have a
  fairly large set of second halves. Here Alice and Bob must append second halves that
  differ in *every* layer, since otherwise the paths could meet again and the protocol may
  answer with a fork in the second half. Call a set of strings `m`-thick (`Thick`) if it
  contains a tree in which every inner node has at least `m` children; a set that is not
  thick is small (`card_mul_le_of_not_thick`). Colour every letter of every later layer
  `true` or `false`. For an `m`-thick set, all but a `2 * h / 2 ^ m` fraction of the
  colourings leave an all-`true` and an all-`false` string in it (`card_bad_colourings`), so
  some colouring is good for most first halves (`exists_colouring`). Alice appends an
  all-`true` second half and Bob an all-`false` one.
* The induction (`fork_bound_aux`): on `2 ^ r` layers and for density `2 ^ (-a)`, the cost is
  at least `r * (a - 2) + (W - a)`. Each halving of the length pays for `a - 2` rounds.

All counts are statements about natural numbers; no probabilities or real numbers are used.

## What is not proved, and other remarks

* The amplification is proved under the hypothesis `2 * q ^ 2 * h * m ≤ w` with
  `4 * h ≤ 2 ^ m`, which depends on the length. The textbook statement asks only for density
  at least `λ / w` with a constant `λ`; that stronger form is **not** proved here. As a
  consequence `fork_lower_bound` needs a width `w ≥ 4 ^ a * ℓ ^ 2`, and it is stated only for
  `ℓ` and `w` powers of two. This is enough for the `(log n) ^ 2` bound, with the constant
  `1 / 25` in base 2.
* The bounds are for **monotone** formulas, that is for monotone depth, only. Nothing is
  proved about formulas or circuits with negations: st-connectivity lies in NL and has
  (even monotone) circuits of depth `O((log n) ^ 2)` by repeated squaring, and no
  superlogarithmic lower bound is known for depth with negations. The upper bound is not
  formalised here either, so the separation of monotone `NC¹` from monotone `NC²` is only
  half formalised (the lower-bound half). The statements are about formulas; that formula
  depth equals the depth of circuits of fan-in 2 is standard and not formalised.
* No lower bound on the *size* of monotone formulas for st-connectivity is stated: the
  leaves version of the argument is not done, and `leaves ≤ 2 ^ depth` goes the wrong way.
* The matching upper bound `O(log w * log ℓ)` for FORK (binary search) is not proved.
* The graph is directed, and its variables are all ordered pairs of vertices (loops are
  dummy variables). The answers of a FORK protocol are natural numbers; a right answer is at
  most `ℓ`.
* This says nothing about P versus NP.
-/

namespace PvsNP.Fork

open Finset PvsNP.Comm

/-! ## Part 1: monotone formulas and the monotone Karchmer–Wigderson game -/

/-- Monotone formulas over the variables `ι`: variables, binary AND and binary OR. -/
inductive MF (ι : Type) : Type
  /-- a variable -/
  | var : ι → MF ι
  /-- conjunction -/
  | and : MF ι → MF ι → MF ι
  /-- disjunction -/
  | or : MF ι → MF ι → MF ι

namespace MF

variable {ι : Type}

/-- The value of a monotone formula on an input. -/
def eval : MF ι → (ι → Bool) → Bool
  | var i, x => x i
  | and F G, x => F.eval x && G.eval x
  | or F G, x => F.eval x || G.eval x

/-- The depth of a monotone formula. -/
def depth : MF ι → ℕ
  | var _ => 0
  | and F G => max F.depth G.depth + 1
  | or F G => max F.depth G.depth + 1

/-- The number of leaves of a monotone formula. -/
def leaves : MF ι → ℕ
  | var _ => 1
  | and F G => F.leaves + G.leaves
  | or F G => F.leaves + G.leaves

/-- A monotone formula computes a monotone function. -/
theorem eval_mono (F : MF ι) {x y : ι → Bool} (h : ∀ i, x i = true → y i = true) :
    F.eval x = true → F.eval y = true := by
  induction F with
  | var i => exact h i
  | and F G ihF ihG =>
    simp only [eval, Bool.and_eq_true]
    exact fun hx => ⟨ihF hx.1, ihG hx.2⟩
  | or F G ihF ihG =>
    simp only [eval, Bool.or_eq_true]
    exact fun hx => hx.elim (fun h1 => Or.inl (ihF h1)) fun h2 => Or.inr (ihG h2)

/-- A formula of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_le_two_pow_depth (F : MF ι) : F.leaves ≤ 2 ^ F.depth := by
  induction F with
  | var i => simp [leaves, depth]
  | and F G ihF ihG =>
    have hl : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega
  | or F G ihF ihG =>
    have hl : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega

end MF

section KW

variable {ι : Type}

/-- Protocols for the monotone game: both players hold an input, the answer is a variable. -/
abbrev GProt (ι : Type) := Prot (ι → Bool) (ι → Bool) ι

/-- The protocol is correct on the rectangle `A × B`: for Alice's `x ∈ A` and Bob's `y ∈ B`
it finds a variable that is `true` in `x` and `false` in `y`. -/
def SolvesOn (p : GProt ι) (A B : Set (ι → Bool)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x (p.eval x y) = true ∧ y (p.eval x y) = false

/-- The protocol solves the monotone Karchmer–Wigderson game of `f`: Alice holds `x` with
`f x = true`, Bob holds `y` with `f y = false`, and they find `i` with `x i = true` and
`y i = false`. -/
def Solves (p : GProt ι) (f : (ι → Bool) → Bool) : Prop :=
  SolvesOn p {x | f x = true} {y | f y = false}

/-- Walk down the formula keeping it `true` on Alice's input and `false` on Bob's. At an OR
Alice says which side is `true` for her; at an AND Bob says which side is `false` for him. -/
def ofFormula : MF ι → GProt ι
  | .var i => .leaf i
  | .and F G => .bob (fun y => F.eval y) (ofFormula F) (ofFormula G)
  | .or F G => .alice (fun x => !F.eval x) (ofFormula F) (ofFormula G)

theorem cost_ofFormula (F : MF ι) : (ofFormula F).cost = F.depth := by
  induction F with
  | var i => rfl
  | and F G ihF ihG => simp [ofFormula, Prot.cost, MF.depth, ihF, ihG]
  | or F G ihF ihG => simp [ofFormula, Prot.cost, MF.depth, ihF, ihG]

theorem leaves_ofFormula (F : MF ι) : (ofFormula F).leaves = F.leaves := by
  induction F with
  | var i => rfl
  | and F G ihF ihG => simp [ofFormula, Prot.leaves, MF.leaves, ihF, ihG]
  | or F G ihF ihG => simp [ofFormula, Prot.leaves, MF.leaves, ihF, ihG]

theorem ofFormula_correct (F : MF ι) :
    ∀ x y : ι → Bool, F.eval x = true → F.eval y = false →
      x ((ofFormula F).eval x y) = true ∧ y ((ofFormula F).eval x y) = false := by
  induction F with
  | var i =>
    intro x y hx hy
    exact ⟨hx, hy⟩
  | and F G ihF ihG =>
    intro x y hx hy
    simp only [MF.eval, Bool.and_eq_true] at hx
    simp only [MF.eval, Bool.and_eq_false_iff] at hy
    cases hFy : F.eval y
    · simpa [ofFormula, Prot.eval, hFy] using ihF x y hx.1 hFy
    · have hGy : G.eval y = false := by
        rcases hy with h | h
        · rw [hFy] at h
          cases h
        · exact h
      simpa [ofFormula, Prot.eval, hFy] using ihG x y hx.2 hGy
  | or F G ihF ihG =>
    intro x y hx hy
    simp only [MF.eval, Bool.or_eq_true] at hx
    simp only [MF.eval, Bool.or_eq_false_iff] at hy
    cases hFx : F.eval x
    · have hGx : G.eval x = true := by
        rcases hx with h | h
        · rw [hFx] at h
          cases h
        · exact h
      simpa [ofFormula, Prot.eval, hFx] using ihG x y hGx hy.2
    · simpa [ofFormula, Prot.eval, hFx] using ihF x y hFx hy.1

/-- **Formula to protocol.** The protocol read off a monotone formula solves the monotone
game of the function it computes; its cost is the depth and its leaves are the leaves. -/
theorem ofFormula_solves (F : MF ι) : Solves (ofFormula F) F.eval :=
  fun x hx y hy => ofFormula_correct F x y hx hy

/-- A protocol that is correct on a non-empty rectangle `A × B` gives a monotone formula of
the same shape that is `true` on `A` and `false` on `B`. -/
theorem exists_formula (p : GProt ι) :
    ∀ A B : Set (ι → Bool), A.Nonempty → B.Nonempty → SolvesOn p A B →
      ∃ F : MF ι, F.depth ≤ p.cost ∧ F.leaves ≤ p.leaves ∧
        (∀ x ∈ A, F.eval x = true) ∧ ∀ y ∈ B, F.eval y = false := by
  induction p with
  | leaf z =>
    rintro A B ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hS
    exact ⟨.var z, Nat.zero_le _, le_refl _, fun x hx => (hS x hx y₀ hy₀).1,
      fun y hy => (hS x₀ hx₀ y hy).2⟩
  | alice f l r ihl ihr =>
    intro A B hA hB hS
    have hS₀ : SolvesOn l {x | x ∈ A ∧ f x = false} B := by
      intro x hx y hy
      have h := hS x hx.1 y hy
      simpa [Prot.eval, hx.2] using h
    have hS₁ : SolvesOn r {x | x ∈ A ∧ f x = true} B := by
      intro x hx y hy
      have h := hS x hx.1 y hy
      simpa [Prot.eval, hx.2] using h
    by_cases h₀ : {x | x ∈ A ∧ f x = false}.Nonempty
    · by_cases h₁ : {x | x ∈ A ∧ f x = true}.Nonempty
      · obtain ⟨F₀, hd₀, ht₀, hA₀, hB₀⟩ := ihl _ B h₀ hB hS₀
        obtain ⟨F₁, hd₁, ht₁, hA₁, hB₁⟩ := ihr _ B h₁ hB hS₁
        refine ⟨.or F₀ F₁, ?_, ?_, fun x hx => ?_, fun y hy => ?_⟩
        · simp only [MF.depth, Prot.cost]
          omega
        · simp only [MF.leaves, Prot.leaves]
          omega
        · simp only [MF.eval, Bool.or_eq_true]
          cases hfx : f x
          · exact Or.inl (hA₀ x ⟨hx, hfx⟩)
          · exact Or.inr (hA₁ x ⟨hx, hfx⟩)
        · simp only [MF.eval, hB₀ y hy, hB₁ y hy, Bool.or_self]
      · obtain ⟨F₀, hd₀, ht₀, hA₀, hB₀⟩ := ihl _ B h₀ hB hS₀
        have hr := r.leaves_pos
        refine ⟨F₀, ?_, ?_, fun x hx => hA₀ x ⟨hx, ?_⟩, hB₀⟩
        · simp only [Prot.cost]
          omega
        · simp only [Prot.leaves]
          omega
        · by_contra hfx
          exact h₁ ⟨x, hx, by simpa using hfx⟩
    · obtain ⟨F₁, hd₁, ht₁, hA₁, hB₁⟩ := ihr {x | x ∈ A ∧ f x = true} B (by
        obtain ⟨x, hx⟩ := hA
        refine ⟨x, hx, ?_⟩
        by_contra hfx
        exact h₀ ⟨x, hx, by simpa using hfx⟩) hB hS₁
      refine ⟨F₁, ?_, ?_, fun x hx => hA₁ x ⟨hx, ?_⟩, hB₁⟩
      · simp only [Prot.cost]
        omega
      · simp only [Prot.leaves]
        omega
      · by_contra hfx
        exact h₀ ⟨x, hx, by simpa using hfx⟩
  | bob g l r ihl ihr =>
    intro A B hA hB hS
    have hS₀ : SolvesOn l A {y | y ∈ B ∧ g y = false} := by
      intro x hx y hy
      have h := hS x hx y hy.1
      simpa [Prot.eval, hy.2] using h
    have hS₁ : SolvesOn r A {y | y ∈ B ∧ g y = true} := by
      intro x hx y hy
      have h := hS x hx y hy.1
      simpa [Prot.eval, hy.2] using h
    by_cases h₀ : {y | y ∈ B ∧ g y = false}.Nonempty
    · by_cases h₁ : {y | y ∈ B ∧ g y = true}.Nonempty
      · obtain ⟨F₀, hd₀, ht₀, hA₀, hB₀⟩ := ihl A _ hA h₀ hS₀
        obtain ⟨F₁, hd₁, ht₁, hA₁, hB₁⟩ := ihr A _ hA h₁ hS₁
        refine ⟨.and F₀ F₁, ?_, ?_, fun x hx => ?_, fun y hy => ?_⟩
        · simp only [MF.depth, Prot.cost]
          omega
        · simp only [MF.leaves, Prot.leaves]
          omega
        · simp only [MF.eval, hA₀ x hx, hA₁ x hx, Bool.and_self]
        · simp only [MF.eval, Bool.and_eq_false_iff]
          cases hgy : g y
          · exact Or.inl (hB₀ y ⟨hy, hgy⟩)
          · exact Or.inr (hB₁ y ⟨hy, hgy⟩)
      · obtain ⟨F₀, hd₀, ht₀, hA₀, hB₀⟩ := ihl A _ hA h₀ hS₀
        have hr := r.leaves_pos
        refine ⟨F₀, ?_, ?_, hA₀, fun y hy => hB₀ y ⟨hy, ?_⟩⟩
        · simp only [Prot.cost]
          omega
        · simp only [Prot.leaves]
          omega
        · by_contra hgy
          exact h₁ ⟨y, hy, by simpa using hgy⟩
    · obtain ⟨F₁, hd₁, ht₁, hA₁, hB₁⟩ := ihr A {y | y ∈ B ∧ g y = true} hA (by
        obtain ⟨y, hy⟩ := hB
        refine ⟨y, hy, ?_⟩
        by_contra hgy
        exact h₀ ⟨y, hy, by simpa using hgy⟩) hS₁
      have hl := l.leaves_pos
      refine ⟨F₁, ?_, ?_, hA₁, fun y hy => hB₁ y ⟨hy, ?_⟩⟩
      · simp only [Prot.cost]
        omega
      · simp only [Prot.leaves]
        omega
      · by_contra hgy
        exact h₀ ⟨y, hy, by simpa using hgy⟩

/-- **Protocol to formula.** A protocol for the monotone game of a non-constant `f` gives a
monotone formula for `f` of the same shape. In particular such an `f` is monotone. -/
theorem exists_formula_of_solves (f : (ι → Bool) → Bool) (h₁ : ∃ x, f x = true)
    (h₀ : ∃ y, f y = false) (p : GProt ι) (hp : Solves p f) :
    ∃ F : MF ι, F.eval = f ∧ F.depth ≤ p.cost ∧ F.leaves ≤ p.leaves := by
  obtain ⟨F, hd, ht, hA, hB⟩ :=
    exists_formula p {x | f x = true} {y | f y = false} h₁ h₀ hp
  refine ⟨F, funext fun x => ?_, hd, ht⟩
  cases hfx : f x
  · exact hB x hfx
  · exact hA x hfx

/-- **Monotone Karchmer–Wigderson, depth.** A non-constant `f` has a monotone formula of
depth at most `d` iff its monotone game has a protocol exchanging at most `d` bits. -/
theorem monotone_kw (f : (ι → Bool) → Bool) (h₁ : ∃ x, f x = true) (h₀ : ∃ y, f y = false)
    (d : ℕ) :
    (∃ F : MF ι, F.eval = f ∧ F.depth ≤ d) ↔ ∃ p : GProt ι, Solves p f ∧ p.cost ≤ d := by
  constructor
  · rintro ⟨F, rfl, hd⟩
    exact ⟨ofFormula F, ofFormula_solves F, by rw [cost_ofFormula]; exact hd⟩
  · rintro ⟨p, hp, hd⟩
    obtain ⟨F, hF, hFd, -⟩ := exists_formula_of_solves f h₁ h₀ p hp
    exact ⟨F, hF, hFd.trans hd⟩

/-- **Monotone Karchmer–Wigderson, size.** The same for the number of leaves. -/
theorem monotone_kw_leaves (f : (ι → Bool) → Bool) (h₁ : ∃ x, f x = true)
    (h₀ : ∃ y, f y = false) (s : ℕ) :
    (∃ F : MF ι, F.eval = f ∧ F.leaves ≤ s) ↔ ∃ p : GProt ι, Solves p f ∧ p.leaves ≤ s := by
  constructor
  · rintro ⟨F, rfl, hs⟩
    exact ⟨ofFormula F, ofFormula_solves F, by rw [leaves_ofFormula]; exact hs⟩
  · rintro ⟨p, hp, hs⟩
    obtain ⟨F, hF, -, hFt⟩ := exists_formula_of_solves f h₁ h₀ p hp
    exact ⟨F, hF, hFt.trans hs⟩

end KW

/-! ## Protocol utilities -/

section Util

variable {X Y Z X' Y' Z' : Type}

/-- Change the inputs and the answer of a protocol: the players first apply `fa` and `fb` to
their own inputs, and the answer is passed through `g`. No bit is added. -/
def remap (fa : X' → X) (fb : Y' → Y) (g : Z → Z') : Prot X Y Z → Prot X' Y' Z'
  | .leaf z => .leaf (g z)
  | .alice f l r => .alice (fun x => f (fa x)) (remap fa fb g l) (remap fa fb g r)
  | .bob f l r => .bob (fun y => f (fb y)) (remap fa fb g l) (remap fa fb g r)

theorem eval_remap (fa : X' → X) (fb : Y' → Y) (g : Z → Z') (p : Prot X Y Z) (x : X')
    (y : Y') : (remap fa fb g p).eval x y = g (p.eval (fa x) (fb y)) := by
  induction p with
  | leaf z => rfl
  | alice f l r ihl ihr =>
    simp only [remap, Prot.eval, ihl, ihr]
    split_ifs <;> rfl
  | bob f l r ihl ihr =>
    simp only [remap, Prot.eval, ihl, ihr]
    split_ifs <;> rfl

theorem cost_remap (fa : X' → X) (fb : Y' → Y) (g : Z → Z') (p : Prot X Y Z) :
    (remap fa fb g p).cost = p.cost := by
  induction p with
  | leaf z => rfl
  | alice f l r ihl ihr => simp only [remap, Prot.cost, ihl, ihr]
  | bob f l r ihl ihr => simp only [remap, Prot.cost, ihl, ihr]

theorem leaves_remap (fa : X' → X) (fb : Y' → Y) (g : Z → Z') (p : Prot X Y Z) :
    (remap fa fb g p).leaves = p.leaves := by
  induction p with
  | leaf z => rfl
  | alice f l r ihl ihr => simp only [remap, Prot.leaves, ihl, ihr]
  | bob f l r ihl ihr => simp only [remap, Prot.leaves, ihl, ihr]

/-- Bob can announce his input, one candidate at a time. -/
theorem exists_prot_bob (z₀ : Z) (g : Y → Z) :
    ∀ l : List Y, ∃ p : Prot X Y Z, ∀ x y, y ∈ l → p.eval x y = g y := by
  classical
  intro l
  induction l with
  | nil => exact ⟨.leaf z₀, fun x y hy => by simp at hy⟩
  | cons y₀ l ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.bob (fun y => decide (y = y₀)) p (.leaf (g y₀)), fun x y hy => ?_⟩
    by_cases h : y = y₀
    · simp [Prot.eval, h]
    · have hy' : y ∈ l := by simpa [h] using hy
      simp [Prot.eval, h, hp x y hy']

/-- Every function of two inputs from finite sets is computed by some protocol (both players
announce their inputs). The cost of this protocol is of no interest: it shows that the
hypotheses of the lower bounds below can be met. -/
theorem exists_prot [Fintype X] [Fintype Y] (z₀ : Z) (g : X → Y → Z) :
    ∃ p : Prot X Y Z, p.eval = g := by
  classical
  have hY : ∀ gx : Y → Z, ∃ p : Prot X Y Z, ∀ x y, p.eval x y = gx y := fun gx => by
    obtain ⟨p, hp⟩ := exists_prot_bob (X := X) z₀ gx (univ : Finset Y).toList
    exact ⟨p, fun x y => hp x y (mem_toList.mpr (mem_univ y))⟩
  have hX : ∀ l : List X, ∃ p : Prot X Y Z, ∀ x y, x ∈ l → p.eval x y = g x y := by
    intro l
    induction l with
    | nil => exact ⟨.leaf z₀, fun x y hx => by simp at hx⟩
    | cons x₀ l ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨q, hq⟩ := hY (g x₀)
      refine ⟨.alice (fun x => decide (x = x₀)) p q, fun x y hx => ?_⟩
      by_cases h : x = x₀
      · simp [Prot.eval, h, hq]
      · have hx' : x ∈ l := by simpa [h] using hx
        simp [Prot.eval, h, hp x y hx']
  obtain ⟨p, hp⟩ := hX (univ : Finset X).toList
  exact ⟨p, funext fun x => funext fun y => hp x y (mem_toList.mpr (mem_univ x))⟩

end Util

/-! ## Part 2: the FORK game -/

section Fork

variable {w ℓ : ℕ}

/-- Strings of length `ℓ` over an alphabet of `w` letters: a path through a layered graph
with `ℓ` layers of width `w`. -/
abbrev Str (w ℓ : ℕ) := Fin ℓ → Fin w

/-- `i ≤ ℓ` is a fork of the paths `x` and `y`: they agree in layer `i - 1` and differ in
layer `i`. All paths start in a common source before layer `0`, so the first condition is
empty for `i = 0`; they end in different sinks after layer `ℓ - 1`, so the second condition
is empty for `i = ℓ`. -/
def IsFork (x y : Str w ℓ) (i : ℕ) : Prop :=
  i ≤ ℓ ∧ (∀ j : Fin ℓ, j.val + 1 = i → x j = y j) ∧ ∀ j : Fin ℓ, j.val = i → x j ≠ y j

/-- Two paths always have a fork: the first layer where they differ, or `ℓ` if `x = y`. -/
theorem exists_fork (x y : Str w ℓ) : ∃ i, IsFork x y i := by
  classical
  by_cases h : ∃ k, ∃ hk : k < ℓ, x ⟨k, hk⟩ ≠ y ⟨k, hk⟩
  · refine ⟨Nat.find h, ?_, ?_, ?_⟩
    · obtain ⟨hk, -⟩ := Nat.find_spec h
      exact hk.le
    · intro j hj
      by_contra hne
      have h1 : Nat.find h ≤ j.val := Nat.find_min' h ⟨j.2, hne⟩
      omega
    · intro j hj
      obtain ⟨hk, hne⟩ := Nat.find_spec h
      have hj' : j = ⟨Nat.find h, hk⟩ := Fin.ext hj
      rw [hj']
      exact hne
  · refine ⟨ℓ, le_rfl, fun j _ => ?_, fun j hj => absurd hj (Nat.ne_of_lt j.2)⟩
    by_contra hne
    exact h ⟨j, j.2, hne⟩

/-- The only fork of a path with itself is the end. -/
theorem isFork_self {x : Str w ℓ} {i : ℕ} (h : IsFork x x i) : i = ℓ := by
  by_contra hne
  have hi : i < ℓ := lt_of_le_of_ne h.1 hne
  exact h.2.2 ⟨i, hi⟩ rfl rfl

/-- Protocols for FORK: Alice and Bob each hold a path, the answer is a layer. -/
abbrev FProt (w ℓ : ℕ) := Prot (Str w ℓ) (Str w ℓ) ℕ

/-- The protocol finds a fork whenever both paths belong to `S`. -/
def ForkOn (p : FProt w ℓ) (S : Finset (Str w ℓ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, IsFork x y (p.eval x y)

/-- The protocol solves `FORK w ℓ`: it finds a fork of any two paths. -/
def SolvesFork (p : FProt w ℓ) : Prop := ∀ x y, IsFork x y (p.eval x y)

/-- Some protocol solves FORK (so the lower bounds below are not vacuous). -/
theorem exists_solvesFork (w ℓ : ℕ) : ∃ p : FProt w ℓ, SolvesFork p := by
  obtain ⟨p, hp⟩ := exists_prot (X := Str w ℓ) (Y := Str w ℓ) 0
    fun x y => Classical.choose (exists_fork x y)
  refine ⟨p, fun x y => ?_⟩
  rw [hp]
  exact Classical.choose_spec (exists_fork x y)

/-! ### Round elimination and the base case -/

/-- **(i) Round elimination.** After the first bit both inputs can be restricted to the
larger half of `S` on which that bit is constant; the rest of the protocol is one bit
shorter. -/
theorem round_elim (p : FProt w ℓ) (S : Finset (Str w ℓ)) (hS : ForkOn p S) :
    ∃ (p' : FProt w ℓ) (S' : Finset (Str w ℓ)), S' ⊆ S ∧ p'.cost ≤ p.cost - 1 ∧
      S.card ≤ 2 * S'.card ∧ ForkOn p' S' := by
  cases p with
  | leaf z => exact ⟨.leaf z, S, Subset.rfl, Nat.zero_le _, by omega, hS⟩
  | alice f l r =>
    have hsplit : (S.filter fun x => f x = true).card +
        (S.filter fun x => ¬ f x = true).card = S.card :=
      card_filter_add_card_filter_not _
    by_cases hc : (S.filter fun x => ¬ f x = true).card ≤ (S.filter fun x => f x = true).card
    · refine ⟨r, S.filter fun x => f x = true, filter_subset _ _, ?_, by omega, ?_⟩
      · simp only [Prot.cost]
        omega
      · intro x hx y hy
        obtain ⟨hxS, hfx⟩ := mem_filter.mp hx
        have h := hS x hxS y (mem_filter.mp hy).1
        simpa [Prot.eval, hfx] using h
    · refine ⟨l, S.filter fun x => ¬ f x = true, filter_subset _ _, ?_, by omega, ?_⟩
      · simp only [Prot.cost]
        omega
      · intro x hx y hy
        obtain ⟨hxS, hfx⟩ := mem_filter.mp hx
        have h := hS x hxS y (mem_filter.mp hy).1
        simpa [Prot.eval, hfx] using h
  | bob g l r =>
    have hsplit : (S.filter fun x => g x = true).card +
        (S.filter fun x => ¬ g x = true).card = S.card :=
      card_filter_add_card_filter_not _
    by_cases hc : (S.filter fun x => ¬ g x = true).card ≤ (S.filter fun x => g x = true).card
    · refine ⟨r, S.filter fun x => g x = true, filter_subset _ _, ?_, by omega, ?_⟩
      · simp only [Prot.cost]
        omega
      · intro x hx y hy
        obtain ⟨hyS, hgy⟩ := mem_filter.mp hy
        have h := hS x (mem_filter.mp hx).1 y hyS
        simpa [Prot.eval, hgy] using h
    · refine ⟨l, S.filter fun x => ¬ g x = true, filter_subset _ _, ?_, by omega, ?_⟩
      · simp only [Prot.cost]
        omega
      · intro x hx y hy
        obtain ⟨hyS, hgy⟩ := mem_filter.mp hy
        have h := hS x (mem_filter.mp hx).1 y hyS
        simpa [Prot.eval, hgy] using h

/-- Round elimination, `j` times. -/
theorem round_elim_iter (j : ℕ) (p : FProt w ℓ) (S : Finset (Str w ℓ)) (hS : ForkOn p S) :
    ∃ (p' : FProt w ℓ) (S' : Finset (Str w ℓ)), S' ⊆ S ∧ p'.cost ≤ p.cost - j ∧
      S.card ≤ 2 ^ j * S'.card ∧ ForkOn p' S' := by
  induction j with
  | zero => exact ⟨p, S, Subset.rfl, le_rfl, by simp, hS⟩
  | succ j ih =>
    obtain ⟨p₁, S₁, h1, h2, h3, h4⟩ := ih
    obtain ⟨p₂, S₂, k1, k2, k3, k4⟩ := round_elim p₁ S₁ h4
    refine ⟨p₂, S₂, k1.trans h1, by omega, ?_, k4⟩
    calc S.card ≤ 2 ^ j * S₁.card := h3
      _ ≤ 2 ^ j * (2 * S₂.card) := Nat.mul_le_mul_left _ k3
      _ = 2 ^ (j + 1) * S₂.card := by ring

/-- **(ii) The base case.** A protocol without communication gives a constant answer. On
equal paths only the answer `ℓ` is right, and then any two paths of `S` end in the same
vertex of the last layer: `S` has at most a `1 / w` fraction of all paths. -/
theorem card_mul_le_of_leaf (hℓ : 1 ≤ ℓ) (i : ℕ) (S : Finset (Str w ℓ))
    (hS : ForkOn (.leaf i) S) : S.card * w ≤ w ^ ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hi : i = n + 1 := isFork_self (hS x₀ hx₀ x₀ hx₀)
  have hlast : ∀ x ∈ S, x (Fin.last n) = x₀ (Fin.last n) := fun x hx =>
    (hS x hx x₀ hx₀).2.1 (Fin.last n) (by rw [hi]; rfl)
  have hcard : S.card ≤ (univ : Finset (Fin n → Fin w)).card := by
    refine card_le_card_of_injOn (fun x : Str w (n + 1) => (Fin.init x : Fin n → Fin w))
      (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    intro x hx x' hx' heq
    have h1 : (Fin.init x : Fin n → Fin w) = Fin.init x' := heq
    rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self x', h1, hlast x (mem_coe.mp hx),
      hlast x' (mem_coe.mp hx')]
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  calc S.card * w ≤ w ^ n * w := Nat.mul_le_mul_right _ hcard
    _ = w ^ (n + 1) := (pow_succ w n).symm

theorem card_mul_le_of_cost_zero (hℓ : 1 ≤ ℓ) (p : FProt w ℓ) (hp : p.cost = 0)
    (S : Finset (Str w ℓ)) (hS : ForkOn p S) : S.card * w ≤ w ^ ℓ := by
  cases p with
  | leaf i => exact card_mul_le_of_leaf hℓ i S hS
  | alice f l r => simp [Prot.cost] at hp
  | bob g l r => simp [Prot.cost] at hp

/-- (i) and (ii) together: a protocol that is right on `S × S` has `|S| ≤ 2 ^ cost * w ^ ℓ / w`. -/
theorem card_mul_le_of_forkOn (hℓ : 1 ≤ ℓ) (p : FProt w ℓ) (S : Finset (Str w ℓ))
    (hS : ForkOn p S) : S.card * w ≤ 2 ^ p.cost * w ^ ℓ := by
  obtain ⟨p', S', -, h2, h3, h4⟩ := round_elim_iter p.cost p S hS
  have h5 := card_mul_le_of_cost_zero hℓ p' (by omega) S' h4
  calc S.card * w ≤ 2 ^ p.cost * S'.card * w := Nat.mul_le_mul_right _ h3
    _ = 2 ^ p.cost * (S'.card * w) := Nat.mul_assoc _ _ _
    _ ≤ 2 ^ p.cost * w ^ ℓ := Nat.mul_le_mul_left _ h5

/-- **The weak bound.** Every protocol for `FORK w ℓ` with `ℓ ≥ 1` exchanges at least
`log₂ w` bits. -/
theorem fork_cost_ge_log (hℓ : 1 ≤ ℓ) (p : FProt w ℓ) (hp : SolvesFork p) : w ≤ 2 ^ p.cost := by
  have h := card_mul_le_of_forkOn hℓ p univ fun x _ y _ => hp x y
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact Nat.zero_le _
  · rw [Nat.mul_comm] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos hw ℓ)

end Fork

/-! ## st-connectivity and the reduction from FORK -/

section STConn

variable {V : Type}

/-- `t` can be reached from `s` along edges of the directed graph `g`. -/
def Reach (g : V × V → Bool) (s t : V) : Prop :=
  Relation.ReflTransGen (fun u v => g (u, v) = true) s t

open Classical in
/-- Directed st-connectivity as a Boolean function of the edges; the variables are the
ordered pairs of vertices. -/
noncomputable def stconn (s t : V) (g : V × V → Bool) : Bool := decide (Reach g s t)

theorem stconn_eq_true_iff {s t : V} {g : V × V → Bool} :
    stconn s t g = true ↔ Reach g s t := by
  simp [stconn]

theorem stconn_eq_false_iff {s t : V} {g : V × V → Bool} :
    stconn s t g = false ↔ ¬ Reach g s t := by
  simp [stconn]

/-- st-connectivity is a monotone function. -/
theorem stconn_mono {s t : V} {g g' : V × V → Bool} (h : ∀ i, g i = true → g' i = true) :
    stconn s t g = true → stconn s t g' = true := by
  rw [stconn_eq_true_iff, stconn_eq_true_iff]
  intro hr
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ hbc)

variable {w ℓ : ℕ} (e : Fin ℓ × Fin w → V) (s t : V)

/-- The vertices of the path of `x`: the source `s`, then the vertex `e (j, x j)` of each
layer `j`, then the sink `t`. -/
def pathVertex (x : Str w ℓ) : ℕ → V
  | 0 => s
  | k + 1 => if h : k < ℓ then e (⟨k, h⟩, x ⟨k, h⟩) else t

theorem pathVertex_succ (x : Str w ℓ) (j : Fin ℓ) :
    pathVertex e s t x (j.val + 1) = e (j, x j) := by
  simp [pathVertex]

theorem pathVertex_last (x : Str w ℓ) : pathVertex e s t x (ℓ + 1) = t := by
  simp [pathVertex]

open Classical in
/-- Alice's graph: exactly the edges of the path of `x` from `s` to `t`. -/
noncomputable def pathGraph (x : Str w ℓ) (pq : V × V) : Bool :=
  decide (∃ k, k ≤ ℓ ∧ pq.1 = pathVertex e s t x k ∧ pq.2 = pathVertex e s t x (k + 1))

/-- Bob's side of the cut: the source and the vertices of the path of `y`. -/
def side (y : Str w ℓ) (v : V) : Prop := v = s ∨ ∃ j : Fin ℓ, v = e (j, y j)

open Classical in
/-- Bob's graph: all edges except those that leave his side of the cut. -/
noncomputable def cutGraph (y : Str w ℓ) (pq : V × V) : Bool :=
  decide (side e s y pq.1 → side e s y pq.2)

theorem pathGraph_eq_true_iff (x : Str w ℓ) (pq : V × V) :
    pathGraph e s t x pq = true ↔
      ∃ k, k ≤ ℓ ∧ pq.1 = pathVertex e s t x k ∧ pq.2 = pathVertex e s t x (k + 1) := by
  simp [pathGraph]

theorem cutGraph_eq_true_iff (y : Str w ℓ) (pq : V × V) :
    cutGraph e s y pq = true ↔ (side e s y pq.1 → side e s y pq.2) := by
  simp [cutGraph]

theorem cutGraph_eq_false_iff (y : Str w ℓ) (pq : V × V) :
    cutGraph e s y pq = false ↔ side e s y pq.1 ∧ ¬ side e s y pq.2 := by
  unfold cutGraph
  rw [decide_eq_false_iff_not, Classical.not_imp]

/-- In Alice's graph `t` is reachable from `s`. -/
theorem stconn_pathGraph (x : Str w ℓ) : stconn s t (pathGraph e s t x) = true := by
  rw [stconn_eq_true_iff]
  have h : ∀ k, k ≤ ℓ + 1 → Reach (pathGraph e s t x) s (pathVertex e s t x k) := by
    intro k
    induction k with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      exact (pathGraph_eq_true_iff e s t x _).mpr ⟨k, by omega, rfl, rfl⟩
  have h1 := h (ℓ + 1) le_rfl
  rwa [pathVertex_last] at h1

/-- In Bob's graph `t` is not reachable from `s`: no edge leaves his side of the cut. -/
theorem stconn_cutGraph (ht : ∀ q, e q ≠ t) (hst : s ≠ t) (y : Str w ℓ) :
    stconn s t (cutGraph e s y) = false := by
  rw [stconn_eq_false_iff]
  intro hr
  have h : ∀ v, Reach (cutGraph e s y) s v → side e s y v := by
    intro v hv
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ hbc ih => exact (cutGraph_eq_true_iff e s y _).mp hbc ih
  rcases h t hr with h1 | ⟨j, hj⟩
  · exact hst h1.symm
  · exact ht _ hj.symm

open Classical in
/-- The layer of a vertex: `j` for `e (j, a)`, and `ℓ` for the vertices outside the layers. -/
noncomputable def layerOf (v : V) : ℕ :=
  if h : ∃ q, e q = v then (Classical.choose h).1.val else ℓ

theorem layerOf_emb (he : Function.Injective e) (q : Fin ℓ × Fin w) :
    layerOf e (e q) = q.1.val := by
  have h : ∃ q', e q' = e q := ⟨q, rfl⟩
  unfold layerOf
  simp only [h, ↓reduceDIte]
  rw [he (Classical.choose_spec h)]

theorem layerOf_of_notRange {v : V} (h : ∀ q, e q ≠ v) : layerOf e v = ℓ := by
  have hn : ¬ ∃ q, e q = v := fun ⟨q, hq⟩ => h q hq
  unfold layerOf
  simp only [hn, ↓reduceDIte]

variable {e s t}

/-- An edge of Alice's path that leaves Bob's side of the cut ends in the layer of a fork. -/
theorem isFork_of_edge (he : Function.Injective e) (hs : ∀ q, e q ≠ s) (ht : ∀ q, e q ≠ t)
    (x y : Str w ℓ) (pq : V × V) (h1 : pathGraph e s t x pq = true)
    (h2 : cutGraph e s y pq = false) : IsFork x y (layerOf e pq.2) := by
  obtain ⟨k, hk, hp, hq⟩ := (pathGraph_eq_true_iff e s t x pq).mp h1
  obtain ⟨hin, hout⟩ := (cutGraph_eq_false_iff e s y pq).mp h2
  have hlayer : layerOf e pq.2 = k := by
    rcases Nat.lt_or_ge k ℓ with hlt | hge
    · rw [hq, pathVertex_succ e s t x ⟨k, hlt⟩, layerOf_emb e he]
    · have hkℓ : k = ℓ := le_antisymm hk hge
      rw [hq, hkℓ, pathVertex_last, layerOf_of_notRange e ht]
  rw [hlayer]
  refine ⟨hk, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hp, ← hj, pathVertex_succ] at hin
    rcases hin with h | ⟨j', hj'⟩
    · exact absurd h (hs _)
    · have h3 := he hj'
      have h4 : j = j' := congrArg Prod.fst h3
      have h5 : x j = y j' := congrArg Prod.snd h3
      rw [h5, h4]
  · intro hxy
    rw [hq, ← hj, pathVertex_succ] at hout
    exact hout (Or.inr ⟨j, by rw [hxy]⟩)

/-- **The reduction.** A protocol for the monotone Karchmer–Wigderson game of
st-connectivity, on any graph that contains the layers `e`, gives a protocol for `FORK w ℓ`
with the same tree: Alice plays her path, Bob plays his cut. -/
theorem solvesFork_of_stconn (he : Function.Injective e) (hs : ∀ q, e q ≠ s)
    (ht : ∀ q, e q ≠ t) (hst : s ≠ t) (P : GProt (V × V)) (hP : Solves P (stconn s t)) :
    SolvesFork (remap (pathGraph e s t) (cutGraph e s) (fun pq => layerOf e pq.2) P) := by
  intro x y
  rw [eval_remap]
  have h := hP (pathGraph e s t x) (stconn_pathGraph e s t x) (cutGraph e s y)
    (stconn_cutGraph e s t ht hst y)
  exact isFork_of_edge he hs ht x y _ h.1 h.2

/-- A monotone formula for st-connectivity gives a protocol for FORK whose cost is the depth
of the formula and whose number of leaves is that of the formula. -/
theorem exists_fork_prot_of_formula (he : Function.Injective e) (hs : ∀ q, e q ≠ s)
    (ht : ∀ q, e q ≠ t) (hst : s ≠ t) (F : MF (V × V)) (hF : F.eval = stconn s t) :
    ∃ p : FProt w ℓ, SolvesFork p ∧ p.cost = F.depth ∧ p.leaves = F.leaves := by
  refine ⟨remap (pathGraph e s t) (cutGraph e s) (fun pq => layerOf e pq.2) (ofFormula F),
    solvesFork_of_stconn he hs ht hst _ ?_, ?_, ?_⟩
  · rw [← hF]
    exact ofFormula_solves F
  · rw [cost_remap, cost_ofFormula]
  · rw [leaves_remap, leaves_ofFormula]

/-- A graph with at least `ℓ * w + 2` vertices contains `ℓ` layers of width `w` besides any
two given vertices `s ≠ t`. -/
theorem exists_layers [Fintype V] (w ℓ : ℕ) (s t : V) (hst : s ≠ t)
    (hV : ℓ * w + 2 ≤ Fintype.card V) :
    ∃ e : Fin ℓ × Fin w → V, Function.Injective e ∧ (∀ q, e q ≠ s) ∧ ∀ q, e q ≠ t := by
  classical
  have hcard : Fintype.card (Fin ℓ × Fin w) ≤ Fintype.card {v : V // v ≠ s ∧ v ≠ t} := by
    have h1 : (univ.filter fun v : V => v ≠ s ∧ v ≠ t) = (univ.erase s).erase t := by
      ext v
      simp [and_comm]
    rw [Fintype.card_subtype, h1, card_erase_of_mem (mem_erase.mpr ⟨hst.symm, mem_univ t⟩),
      card_erase_of_mem (mem_univ s), card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    omega
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun q => (φ q).1, fun a b hab => φ.injective (Subtype.ext hab),
    fun q => (φ q).2.1, fun q => (φ q).2.2⟩

end STConn

/-! ### Monotone functions have monotone formulas -/

/-- Every non-constant monotone function of finitely many variables has a monotone formula
(through the Karchmer–Wigderson correspondence; nothing is claimed about its size). -/
theorem exists_formula_of_monotone {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool)
    (hmono : ∀ x y : ι → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (h₁ : ∃ x, f x = true) (h₀ : ∃ y, f y = false) : ∃ F : MF ι, F.eval = f := by
  classical
  have key : ∀ x y, f x = true → f y = false → ∃ i, x i = true ∧ y i = false := by
    intro x y hx hy
    by_contra hno
    have h := hmono x y (fun i hi => by
      by_contra hyi
      exact hno ⟨i, hi, by simpa using hyi⟩) hx
    rw [hy] at h
    cases h
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨y₀, hy₀⟩ := h₀
  obtain ⟨i₀, -⟩ := key x₁ y₀ hx₁ hy₀
  have key' : ∀ x y, ∃ i, f x = true → f y = false → x i = true ∧ y i = false := fun x y => by
    by_cases h : f x = true ∧ f y = false
    · obtain ⟨i, hi⟩ := key x y h.1 h.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨i₀, fun hx hy => absurd ⟨hx, hy⟩ h⟩
  choose g hg using key'
  obtain ⟨p, hp⟩ := exists_prot (X := ι → Bool) (Y := ι → Bool) i₀ g
  have hsolves : Solves p f := by
    intro x hx y hy
    rw [hp]
    exact hg x y hx hy
  obtain ⟨F, hF, -, -⟩ := exists_formula_of_solves f ⟨x₁, hx₁⟩ ⟨y₀, hy₀⟩ p hsolves
  exact ⟨F, hF⟩

/-- st-connectivity has monotone formulas, so the depth bounds below are about a non-empty
set of formulas. -/
theorem exists_formula_stconn {V : Type} [Fintype V] (s t : V) (hst : s ≠ t) :
    ∃ F : MF (V × V), F.eval = stconn s t := by
  refine exists_formula_of_monotone _ (fun x y h => stconn_mono h) ⟨fun _ => true, ?_⟩
    ⟨fun _ => false, ?_⟩
  · rw [stconn_eq_true_iff]
    exact Relation.ReflTransGen.single rfl
  · rw [stconn_eq_false_iff]
    intro hr
    have h : ∀ v, Reach (fun _ => false) s v → v = s := by
      intro v hv
      induction hv with
      | refl => rfl
      | tail _ hbc _ => cases hbc
    exact hst (h t hr).symm

/-! ## Part 3: amplification -/

section Thick

variable {w : ℕ}

/-- The tails that continue the letter `a`. -/
def slice {t : ℕ} (F : Finset (Fin (t + 1) → Fin w)) (a : Fin w) : Finset (Fin t → Fin w) :=
  univ.filter fun v => (Fin.cons a v : Fin (t + 1) → Fin w) ∈ F

theorem mem_slice {t : ℕ} {F : Finset (Fin (t + 1) → Fin w)} {a : Fin w} {v : Fin t → Fin w} :
    v ∈ slice F a ↔ (Fin.cons a v : Fin (t + 1) → Fin w) ∈ F := by
  simp [slice]

/-- A set of strings of length `t` is `m`-thick if it contains a tree in which every node
above the leaves has at least `m` children. -/
def Thick (w m : ℕ) : (t : ℕ) → Finset (Fin t → Fin w) → Prop
  | 0, F => F.Nonempty
  | t + 1, F => ∃ C : Finset (Fin w), m ≤ C.card ∧ ∀ a ∈ C, Thick w m t (slice F a)

theorem card_le_sum_slice {t : ℕ} (F : Finset (Fin (t + 1) → Fin w)) :
    F.card ≤ ∑ a : Fin w, (slice F a).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun v : Fin (t + 1) → Fin w => v 0) (t := univ)
    (fun v _ => mem_coe.mpr (mem_univ _))]
  refine sum_le_sum fun a _ => ?_
  refine card_le_card_of_injOn (fun v : Fin (t + 1) → Fin w => (Fin.tail v : Fin t → Fin w))
    ?_ ?_
  · intro v hv
    obtain ⟨hvF, hva⟩ := mem_filter.mp (mem_coe.mp hv)
    refine mem_coe.mpr (mem_slice.mpr ?_)
    rw [← hva, Fin.cons_self_tail]
    exact hvF
  · intro v hv v' hv' heq
    have h1 : v 0 = a := (mem_filter.mp (mem_coe.mp hv)).2
    have h2 : v' 0 = a := (mem_filter.mp (mem_coe.mp hv')).2
    have heq' : (Fin.tail v : Fin t → Fin w) = Fin.tail v' := heq
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail v', heq', h1, h2]

/-- A set that is not `m`-thick is small: less than a `t * m / w` fraction of all strings. -/
theorem card_mul_le_of_not_thick (m : ℕ) :
    ∀ (t : ℕ) (F : Finset (Fin t → Fin w)), ¬ Thick w m t F → F.card * w ≤ t * m * w ^ t := by
  intro t
  induction t with
  | zero =>
    intro F hF
    have h0 : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    simp [h0]
  | succ t ih =>
    intro F hF
    classical
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Finset (Fin w),
      C₀ = univ.filter fun a => Thick w m t (slice F a) := ⟨_, rfl⟩
    have hC₀m : C₀.card < m := by
      by_contra hge
      exact hF ⟨C₀, by omega, fun a ha => by
        rw [hC₀] at ha
        exact (mem_filter.mp ha).2⟩
    have h1 : ∀ a ∈ C₀, (slice F a).card * w ≤ w ^ t * w := fun a _ => by
      have h0 := card_le_univ (slice F a)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h0
      exact Nat.mul_le_mul_right _ h0
    have h2 : ∀ a ∈ C₀ᶜ, (slice F a).card * w ≤ t * m * w ^ t := fun a ha => ih _ fun hth =>
      mem_compl.mp ha (by
        rw [hC₀]
        exact mem_filter.mpr ⟨mem_univ _, hth⟩)
    have hc : C₀ᶜ.card ≤ w := by
      have h0 := card_le_univ C₀ᶜ
      rwa [Fintype.card_fin] at h0
    obtain ⟨P, hP⟩ : ∃ P, P = w ^ t := ⟨_, rfl⟩
    rw [pow_succ, ← hP]
    rw [← hP] at h1 h2
    calc F.card * w ≤ (∑ a, (slice F a).card) * w :=
          Nat.mul_le_mul_right _ (card_le_sum_slice F)
      _ = ∑ a, (slice F a).card * w := sum_mul _ _ _
      _ = ∑ a ∈ C₀, (slice F a).card * w + ∑ a ∈ C₀ᶜ, (slice F a).card * w :=
          (sum_add_sum_compl C₀ _).symm
      _ ≤ C₀.card • (P * w) + C₀ᶜ.card • (t * m * P) :=
          Nat.add_le_add (sum_le_card_nsmul _ _ _ h1) (sum_le_card_nsmul _ _ _ h2)
      _ = C₀.card * (P * w) + C₀ᶜ.card * (t * m * P) := by rw [smul_eq_mul, smul_eq_mul]
      _ ≤ (m - 1) * (P * w) + w * (t * m * P) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hc)
      _ = (m - 1 + t * m) * (P * w) := by ring
      _ ≤ (t + 1) * m * (P * w) := Nat.mul_le_mul_right _ (by
          have e : (t + 1) * m = t * m + m := by ring
          omega)

/-- Colourings of one layer in which no letter of `C` has the colour `b`. -/
theorem card_avoid_mul_le (b : Bool) (C : Finset (Fin w)) :
    (univ.filter fun χ₀ : Fin w → Bool => ∀ a ∈ C, χ₀ a ≠ b).card * 2 ^ C.card ≤ 2 ^ w := by
  classical
  have hbool : ∀ b c : Bool, c ≠ b → c = !b := by decide
  have hcard : (univ.filter fun χ₀ : Fin w → Bool => ∀ a ∈ C, χ₀ a ≠ b).card ≤
      (univ : Finset (↥Cᶜ → Bool)).card := by
    refine card_le_card_of_injOn (fun χ₀ a => χ₀ a.1) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    intro χ hχ χ' hχ' heq
    have h1 := (mem_filter.mp (mem_coe.mp hχ)).2
    have h2 := (mem_filter.mp (mem_coe.mp hχ')).2
    funext a
    by_cases ha : a ∈ C
    · rw [hbool b _ (h1 a ha), hbool b _ (h2 a ha)]
    · exact congrFun heq ⟨a, mem_compl.mpr ha⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin,
    Fintype.card_bool] at hcard
  have hCw : C.card ≤ w := by
    have h0 := card_le_univ C
    rwa [Fintype.card_fin] at h0
  calc (univ.filter fun χ₀ : Fin w → Bool => ∀ a ∈ C, χ₀ a ≠ b).card * 2 ^ C.card
      ≤ 2 ^ (w - C.card) * 2 ^ C.card := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hCw]

theorem card_colourings (t : ℕ) : Fintype.card (Fin t → Fin w → Bool) = (2 ^ w) ^ t := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]

/-- Colour every letter of every layer with `true` or `false`. For an `m`-thick set `F`, the
colourings for which no string of `F` has the colour `b` in all layers are at most a
`t / 2 ^ m` fraction of all colourings. -/
theorem card_bad_colourings (m : ℕ) (b : Bool) :
    ∀ (t : ℕ) (F : Finset (Fin t → Fin w)), Thick w m t F →
      (univ.filter fun χ : Fin t → Fin w → Bool => ¬ ∃ v ∈ F, ∀ j, χ j (v j) = b).card * 2 ^ m ≤
        t * (2 ^ w) ^ t := by
  intro t
  induction t with
  | zero =>
    intro F hF
    obtain ⟨v, hv⟩ := hF
    have h0 : (univ.filter fun χ : Fin 0 → Fin w → Bool => ¬ ∃ v ∈ F, ∀ j, χ j (v j) = b) = ∅ :=
      filter_eq_empty_iff.mpr fun χ _ h => h ⟨v, hv, fun j => j.elim0⟩
    rw [h0]
    simp
  | succ t ih =>
    intro F hF
    classical
    obtain ⟨C, hCm, hC⟩ := hF
    rcases C.eq_empty_or_nonempty with hCe | ⟨a₀, ha₀⟩
    · have hm : m = 0 := by
        rw [hCe, card_empty] at hCm
        omega
      have h0 := card_le_univ
        (univ.filter fun χ : Fin (t + 1) → Fin w → Bool => ¬ ∃ v ∈ F, ∀ j, χ j (v j) = b)
      rw [card_colourings] at h0
      rw [hm, pow_zero, Nat.mul_one]
      exact h0.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))
    have hsel : ∀ χ₀ : Fin w → Bool, ∃ a ∈ C, (∃ a' ∈ C, χ₀ a' = b) → χ₀ a = b := fun χ₀ => by
      by_cases h : ∃ a' ∈ C, χ₀ a' = b
      · obtain ⟨a', ha', hb⟩ := h
        exact ⟨a', ha', fun _ => hb⟩
      · exact ⟨a₀, ha₀, fun h' => absurd h' h⟩
    choose sel hselC hselb using hsel
    obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = (univ.filter fun χ₀ : Fin w → Bool => ∀ a ∈ C, χ₀ a ≠ b) ×ˢ
      (univ : Finset (Fin t → Fin w → Bool)) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : (Fin w → Bool) → Finset (Fin t → Fin w → Bool), B = fun χ₀ =>
      univ.filter fun χ' : Fin t → Fin w → Bool =>
        ¬ ∃ v ∈ slice F (sel χ₀), ∀ j, χ' j (v j) = b := ⟨_, rfl⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = (univ : Finset (Fin w → Bool)).biUnion fun χ₀ =>
      (B χ₀).image fun χ' => (χ₀, χ') := ⟨_, rfl⟩
    have hmap : (univ.filter fun χ : Fin (t + 1) → Fin w → Bool =>
        ¬ ∃ v ∈ F, ∀ j, χ j (v j) = b).card ≤ (P₁ ∪ P₂).card := by
      refine card_le_card_of_injOn (fun χ : Fin (t + 1) → Fin w → Bool =>
        (χ 0, (Fin.tail χ : Fin t → Fin w → Bool))) ?_ ?_
      · intro χ hχ
        have hbad := (mem_filter.mp (mem_coe.mp hχ)).2
        refine mem_coe.mpr ?_
        by_cases h : ∃ a' ∈ C, χ 0 a' = b
        · refine mem_union_right _ ?_
          rw [hP₂]
          refine mem_biUnion.mpr ⟨χ 0, mem_univ _, mem_image.mpr ⟨Fin.tail χ, ?_, rfl⟩⟩
          rw [hB]
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rintro ⟨v', hv', hcol⟩
          refine hbad ⟨Fin.cons (sel (χ 0)) v', mem_slice.mp hv', fun j => ?_⟩
          refine Fin.cases ?_ (fun j' => ?_) j
          · rw [Fin.cons_zero]
            exact hselb (χ 0) h
          · rw [Fin.cons_succ]
            exact hcol j'
        · refine mem_union_left _ ?_
          rw [hP₁]
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun a ha hb => h ⟨a, ha, hb⟩⟩,
            mem_univ _⟩
      · intro χ _ χ' _ heq
        have heq' : (χ 0, (Fin.tail χ : Fin t → Fin w → Bool)) = (χ' 0, Fin.tail χ') := heq
        rw [← Fin.cons_self_tail χ, ← Fin.cons_self_tail χ', (Prod.mk.inj heq').1,
          (Prod.mk.inj heq').2]
    have hP₁card : P₁.card * 2 ^ m ≤ 2 ^ w * (2 ^ w) ^ t := by
      rw [hP₁, card_product, card_univ, card_colourings]
      calc (univ.filter fun χ₀ : Fin w → Bool => ∀ a ∈ C, χ₀ a ≠ b).card * (2 ^ w) ^ t * 2 ^ m
          = (univ.filter fun χ₀ : Fin w → Bool => ∀ a ∈ C, χ₀ a ≠ b).card * 2 ^ m *
            (2 ^ w) ^ t := by ring
        _ ≤ 2 ^ w * (2 ^ w) ^ t := Nat.mul_le_mul_right _
            ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hCm)).trans
              (card_avoid_mul_le b C))
    have hBcard : ∀ χ₀, (B χ₀).card * 2 ^ m ≤ t * (2 ^ w) ^ t := fun χ₀ => by
      rw [hB]
      exact ih _ (hC _ (hselC χ₀))
    have hP₂card : P₂.card * 2 ^ m ≤ 2 ^ w * (t * (2 ^ w) ^ t) := by
      calc P₂.card * 2 ^ m ≤ (∑ χ₀ : Fin w → Bool, (B χ₀).card) * 2 ^ m := by
            rw [hP₂]
            exact Nat.mul_le_mul_right _ (card_biUnion_le.trans
              (sum_le_sum fun χ₀ _ => card_image_le))
        _ = ∑ χ₀ : Fin w → Bool, (B χ₀).card * 2 ^ m := sum_mul _ _ _
        _ ≤ (univ : Finset (Fin w → Bool)).card • (t * (2 ^ w) ^ t) :=
            sum_le_card_nsmul _ _ _ fun χ₀ _ => hBcard χ₀
        _ = 2 ^ w * (t * (2 ^ w) ^ t) := by
            rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    calc (univ.filter fun χ : Fin (t + 1) → Fin w → Bool =>
          ¬ ∃ v ∈ F, ∀ j, χ j (v j) = b).card * 2 ^ m
        ≤ (P₁.card + P₂.card) * 2 ^ m :=
          Nat.mul_le_mul_right _ (hmap.trans (card_union_le _ _))
      _ = P₁.card * 2 ^ m + P₂.card * 2 ^ m := Nat.add_mul _ _ _
      _ ≤ 2 ^ w * (2 ^ w) ^ t + 2 ^ w * (t * (2 ^ w) ^ t) := Nat.add_le_add hP₁card hP₂card
      _ = (t + 1) * (2 ^ w) ^ (t + 1) := by ring

/-- For a family of `m`-thick sets `E u`, `u ∈ T`, some colouring is good for all but a
`2 * t / 2 ^ m` fraction of them: `E u` has a string that is `true` in all layers and a
string that is `false` in all layers. -/
theorem exists_colouring {U : Type} (m t : ℕ) (T : Finset U) (E : U → Finset (Fin t → Fin w))
    (hT : ∀ u ∈ T, Thick w m t (E u)) :
    ∃ χ : Fin t → Fin w → Bool,
      (T.filter fun u => ¬ ((∃ v ∈ E u, ∀ j, χ j (v j) = true) ∧
        ∃ v ∈ E u, ∀ j, χ j (v j) = false)).card * 2 ^ m ≤ 2 * t * T.card := by
  classical
  have hu : ∀ u ∈ T, (univ.filter fun χ : Fin t → Fin w → Bool =>
      ¬ ((∃ v ∈ E u, ∀ j, χ j (v j) = true) ∧ ∃ v ∈ E u, ∀ j, χ j (v j) = false)).card * 2 ^ m ≤
      2 * t * (2 ^ w) ^ t := by
    intro u hu
    have hsub : (univ.filter fun χ : Fin t → Fin w → Bool =>
        ¬ ((∃ v ∈ E u, ∀ j, χ j (v j) = true) ∧ ∃ v ∈ E u, ∀ j, χ j (v j) = false)) ⊆
        (univ.filter fun χ : Fin t → Fin w → Bool => ¬ ∃ v ∈ E u, ∀ j, χ j (v j) = true) ∪
        univ.filter fun χ : Fin t → Fin w → Bool => ¬ ∃ v ∈ E u, ∀ j, χ j (v j) = false := by
      intro χ hχ
      rcases not_and_or.mp (mem_filter.mp hχ).2 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h1 := card_bad_colourings m true t (E u) (hT u hu)
    have h2 := card_bad_colourings m false t (E u) (hT u hu)
    calc _ ≤ ((univ.filter fun χ : Fin t → Fin w → Bool =>
            ¬ ∃ v ∈ E u, ∀ j, χ j (v j) = true).card +
          (univ.filter fun χ : Fin t → Fin w → Bool =>
            ¬ ∃ v ∈ E u, ∀ j, χ j (v j) = false).card) * 2 ^ m :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
      _ = _ + _ := Nat.add_mul _ _ _
      _ ≤ t * (2 ^ w) ^ t + t * (2 ^ w) ^ t := Nat.add_le_add h1 h2
      _ = 2 * t * (2 ^ w) ^ t := by ring
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin t → Fin w → Bool))) (t := T)
    (r := fun χ u => ¬ ((∃ v ∈ E u, ∀ j, χ j (v j) = true) ∧
      ∃ v ∈ E u, ∀ j, χ j (v j) = false))
  simp only [bipartiteAbove, bipartiteBelow] at hdc
  have hsum : ∑ χ : Fin t → Fin w → Bool,
      (T.filter fun u => ¬ ((∃ v ∈ E u, ∀ j, χ j (v j) = true) ∧
        ∃ v ∈ E u, ∀ j, χ j (v j) = false)).card * 2 ^ m ≤
      ∑ _χ : Fin t → Fin w → Bool, 2 * t * T.card := by
    rw [← sum_mul, hdc, sum_mul, sum_const, card_univ, card_colourings, smul_eq_mul]
    calc _ ≤ T.card • (2 * t * (2 ^ w) ^ t) := sum_le_card_nsmul _ _ _ hu
      _ = (2 ^ w) ^ t * (2 * t * T.card) := by
          rw [smul_eq_mul]
          ring
  obtain ⟨χ, -, hχ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨χ, hχ⟩

end Thick

section Amplify

variable {w : ℕ}

/-- Two paths with a common first part fork in the second part. -/
theorem isFork_append_left {h t : ℕ} (u : Str w h) (v v' : Str w t) {i : ℕ}
    (hf : IsFork (Fin.append u v : Str w (h + t)) (Fin.append u v') i) :
    IsFork v v' (i - h) := by
  obtain ⟨hi, h1, h2⟩ := hf
  have hih : h ≤ i := by
    by_contra hlt
    have hlt' : i < h := by omega
    exact h2 (Fin.castAdd t ⟨i, hlt'⟩) rfl (by rw [Fin.append_left, Fin.append_left])
  refine ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩
  · have h3 := h1 (Fin.natAdd h j) (show h + j.val + 1 = i by omega)
    rwa [Fin.append_right, Fin.append_right] at h3
  · intro heq
    refine h2 (Fin.natAdd h j) (show h + j.val = i by omega) ?_
    rw [Fin.append_right, Fin.append_right]
    exact heq

/-- Two paths whose second parts differ in every layer fork in the first part. -/
theorem isFork_append_right {h t : ℕ} (u u' : Str w h) (v v' : Str w t)
    (hne : ∀ j, v j ≠ v' j) {i : ℕ}
    (hf : IsFork (Fin.append u v : Str w (h + t)) (Fin.append u' v') i) : IsFork u u' i := by
  obtain ⟨hi, h1, h2⟩ := hf
  have hih : i ≤ h := by
    by_contra hgt
    have hlt : i - 1 - h < t := by omega
    have h3 := h1 (Fin.natAdd h ⟨i - 1 - h, hlt⟩) (show h + (i - 1 - h) + 1 = i by omega)
    rw [Fin.append_right, Fin.append_right] at h3
    exact hne _ h3
  refine ⟨hih, fun j hj => ?_, fun j hj => ?_⟩
  · have h3 := h1 (Fin.castAdd t j) hj
    rwa [Fin.append_left, Fin.append_left] at h3
  · intro heq
    refine h2 (Fin.castAdd t j) hj ?_
    rw [Fin.append_left, Fin.append_left]
    exact heq

/-- The second parts `v` with which the first part `u` lies in `S`. -/
def row {h t : ℕ} (S : Finset (Str w (h + t))) (u : Str w h) : Finset (Str w t) :=
  univ.filter fun v => (Fin.append u v : Str w (h + t)) ∈ S

theorem mem_row {h t : ℕ} {S : Finset (Str w (h + t))} {u : Str w h} {v : Str w t} :
    v ∈ row S u ↔ (Fin.append u v : Str w (h + t)) ∈ S := by
  simp [row]

theorem card_le_sum_row {h t : ℕ} (S : Finset (Str w (h + t))) :
    S.card ≤ ∑ u : Str w h, (row S u).card := by
  classical
  rw [card_eq_sum_card_fiberwise
    (f := fun (x : Str w (h + t)) (i : Fin h) => x (Fin.castAdd t i)) (t := univ)
    (fun x _ => mem_coe.mpr (mem_univ _))]
  refine sum_le_sum fun u _ => ?_
  refine card_le_card_of_injOn (fun (x : Str w (h + t)) (i : Fin t) => x (Fin.natAdd h i))
    ?_ ?_
  · intro x hx
    obtain ⟨hxS, hxu⟩ := mem_filter.mp (mem_coe.mp hx)
    refine mem_coe.mpr (mem_row.mpr ?_)
    rw [← hxu, Fin.append_castAdd_natAdd]
    exact hxS
  · intro x hx x' hx' heq
    have h1 : (fun i : Fin h => x (Fin.castAdd t i)) = u := (mem_filter.mp (mem_coe.mp hx)).2
    have h2 : (fun i : Fin h => x' (Fin.castAdd t i)) = u :=
      (mem_filter.mp (mem_coe.mp hx')).2
    have heq' : (fun i : Fin t => x (Fin.natAdd h i)) = fun i : Fin t => x' (Fin.natAdd h i) :=
      heq
    calc x = Fin.append (fun i : Fin h => x (Fin.castAdd t i))
          (fun i : Fin t => x (Fin.natAdd h i)) := Fin.append_castAdd_natAdd.symm
      _ = Fin.append (fun i : Fin h => x' (Fin.castAdd t i))
          (fun i : Fin t => x' (Fin.natAdd h i)) := by rw [h1, h2, heq']
      _ = x' := Fin.append_castAdd_natAdd

/-- The arithmetic of the second case of the amplification. -/
theorem amplify_arith {w q c N R P T : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w) (hP : 1 ≤ P)
    (h1 : N * w ≤ R * w + P * (c * P)) (h2 : P * P ≤ N * q ^ 2) (h3 : 2 * q ^ 2 * c ≤ w)
    (h4 : R * (2 * q) ≤ T * P) : P ≤ q * T := by
  have hq2 : 0 < q ^ 2 := pow_pos hq 2
  have hN : N ≤ 2 * R := by
    have h5 : q ^ 2 * w * (2 * N) ≤ q ^ 2 * w * (2 * R + N) := by
      calc q ^ 2 * w * (2 * N) = 2 * q ^ 2 * (N * w) := by ring
        _ ≤ 2 * q ^ 2 * (R * w + P * (c * P)) := Nat.mul_le_mul_left _ h1
        _ = 2 * q ^ 2 * (R * w) + 2 * q ^ 2 * c * (P * P) := by ring
        _ ≤ 2 * q ^ 2 * (R * w) + w * (N * q ^ 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul h3 h2) _
        _ = q ^ 2 * w * (2 * R + N) := by ring
    have h6 := Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos hq2 hw)
    omega
  have h7 : 2 * q * P * P ≤ 2 * q * P * (q * T) := by
    calc 2 * q * P * P = 2 * q * (P * P) := by ring
      _ ≤ 2 * q * (N * q ^ 2) := Nat.mul_le_mul_left _ h2
      _ ≤ 2 * q * (2 * R * q ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
      _ = 2 * q ^ 2 * (R * (2 * q)) := by ring
      _ ≤ 2 * q ^ 2 * (T * P) := Nat.mul_le_mul_left _ h4
      _ = 2 * q * P * (q * T) := by ring
  exact Nat.le_of_mul_le_mul_left h7 (Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hP)

/-- **(iii) Amplification.** Let a protocol be right on `S × S`, where `S` has density at
least `1 / q ^ 2` among the paths of length `2 * h`, and let the width satisfy
`2 * q ^ 2 * h * m ≤ w` for some `m` with `4 * h ≤ 2 ^ m`. Then a protocol with the same cost
is right on `S' × S'` for a set `S'` of density at least `1 / (2 * q)` among the paths of
length `h`. Either some first half has many second halves in `S` (then fix it), or many first
halves have an `m`-thick set of second halves; then colour all letters of all later layers
so that most of them have an all-`true` and an all-`false` second half, which Alice and Bob
append. -/
theorem amplify {h q m : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (hm : 4 * h ≤ 2 ^ m)
    (hw : 2 * q ^ 2 * (h * m) ≤ w) (p : FProt w (h + h)) (S : Finset (Str w (h + h)))
    (hS : ForkOn p S) (hN : w ^ (h + h) ≤ S.card * q ^ 2) :
    ∃ (p' : FProt w h) (S' : Finset (Str w h)), p'.cost = p.cost ∧ ForkOn p' S' ∧
      w ^ h ≤ S'.card * (2 * q) := by
  classical
  by_cases ha : ∃ u : Str w h, w ^ h ≤ (row S u).card * (2 * q)
  · -- some first half has many second halves
    obtain ⟨u, hu⟩ := ha
    refine ⟨remap (fun v : Str w h => (Fin.append u v : Str w (h + h)))
      (fun v : Str w h => (Fin.append u v : Str w (h + h))) (fun i => i - h) p, row S u,
      cost_remap _ _ _ p, ?_, hu⟩
    intro x hx y hy
    rw [eval_remap]
    exact isFork_append_left u x y (hS _ (mem_row.mp hx) _ (mem_row.mp hy))
  · -- many first halves have a thick set of second halves
    have hb : ∀ u : Str w h, (row S u).card * (2 * q) ≤ w ^ h := fun u => by
      by_contra hc
      exact ha ⟨u, by omega⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have e : m = 0 := by omega
      rw [e] at hm
      simp at hm
      omega
    have hw1 : 1 ≤ w := by
      have h0 : 1 ≤ 2 * q ^ 2 * (h * m) :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq 2)) (Nat.mul_pos hh hm1)
      omega
    obtain ⟨T, hT⟩ : ∃ T : Finset (Str w h),
      T = univ.filter fun u => Thick w m h (row S u) := ⟨_, rfl⟩
    have hTc : Tᶜ.card ≤ w ^ h := by
      have h0 := card_le_univ Tᶜ
      rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h0
    have h1 : S.card * w ≤ (∑ u ∈ T, (row S u).card) * w + w ^ h * (h * m * w ^ h) := by
      calc S.card * w ≤ (∑ u : Str w h, (row S u).card) * w :=
            Nat.mul_le_mul_right _ (card_le_sum_row S)
        _ = ∑ u : Str w h, (row S u).card * w := sum_mul _ _ _
        _ = ∑ u ∈ T, (row S u).card * w + ∑ u ∈ Tᶜ, (row S u).card * w :=
            (sum_add_sum_compl T _).symm
        _ ≤ (∑ u ∈ T, (row S u).card) * w + Tᶜ.card • (h * m * w ^ h) :=
            Nat.add_le_add (le_of_eq (sum_mul _ _ _).symm)
              (sum_le_card_nsmul _ _ _ fun u hu => card_mul_le_of_not_thick m h _ fun hth =>
                mem_compl.mp hu (by
                  rw [hT]
                  exact mem_filter.mpr ⟨mem_univ _, hth⟩))
        _ ≤ (∑ u ∈ T, (row S u).card) * w + w ^ h * (h * m * w ^ h) := by
            rw [smul_eq_mul]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hTc) _
    have h4 : (∑ u ∈ T, (row S u).card) * (2 * q) ≤ T.card * w ^ h := by
      rw [sum_mul]
      calc ∑ u ∈ T, (row S u).card * (2 * q) ≤ T.card • w ^ h :=
            sum_le_card_nsmul _ _ _ fun u _ => hb u
        _ = T.card * w ^ h := smul_eq_mul _ _
    have hPT : w ^ h ≤ q * T.card :=
      amplify_arith hq hw1 (Nat.one_le_pow _ _ hw1) h1 (by rw [← pow_add]; exact hN) hw h4
    obtain ⟨χ, hχ⟩ := exists_colouring m h T (row S) fun u hu => by
      rw [hT] at hu
      exact (mem_filter.mp hu).2
    obtain ⟨G, hG⟩ : ∃ G : Finset (Str w h), G = T.filter fun u =>
      (∃ v ∈ row S u, ∀ j, χ j (v j) = true) ∧ ∃ v ∈ row S u, ∀ j, χ j (v j) = false :=
      ⟨_, rfl⟩
    have hGcard : T.card ≤ 2 * G.card := by
      have hsplit := card_filter_add_card_filter_not (s := T) fun u =>
        (∃ v ∈ row S u, ∀ j, χ j (v j) = true) ∧ ∃ v ∈ row S u, ∀ j, χ j (v j) = false
      rw [← hG] at hsplit
      obtain ⟨bad, hbad⟩ : ∃ bad, bad = (T.filter fun u =>
        ¬ ((∃ v ∈ row S u, ∀ j, χ j (v j) = true) ∧
          ∃ v ∈ row S u, ∀ j, χ j (v j) = false)).card := ⟨_, rfl⟩
      rw [← hbad] at hsplit hχ
      have h5 : 2 * h * (2 * bad) ≤ 2 * h * T.card := by
        calc 2 * h * (2 * bad) = bad * (4 * h) := by ring
          _ ≤ bad * 2 ^ m := Nat.mul_le_mul_left _ hm
          _ ≤ 2 * h * T.card := hχ
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
      omega
    have hex : ∀ u : Str w h, ∃ vA vB : Str w h, u ∈ G →
        ((Fin.append u vA : Str w (h + h)) ∈ S ∧ ∀ j, χ j (vA j) = true) ∧
          (Fin.append u vB : Str w (h + h)) ∈ S ∧ ∀ j, χ j (vB j) = false := by
      intro u
      by_cases hu : u ∈ G
      · rw [hG] at hu
        obtain ⟨⟨vA, hvA, hcA⟩, vB, hvB, hcB⟩ := (mem_filter.mp hu).2
        exact ⟨vA, vB, fun _ => ⟨⟨mem_row.mp hvA, hcA⟩, mem_row.mp hvB, hcB⟩⟩
      · exact ⟨fun _ => ⟨0, hw1⟩, fun _ => ⟨0, hw1⟩, fun hu' => absurd hu' hu⟩
    choose A B hAB using hex
    refine ⟨remap (fun u : Str w h => (Fin.append u (A u) : Str w (h + h)))
      (fun u : Str w h => (Fin.append u (B u) : Str w (h + h))) (fun i => i) p, G,
      cost_remap _ _ _ p, ?_, ?_⟩
    · intro x hx y hy
      rw [eval_remap]
      obtain ⟨hxS, hxc⟩ := (hAB x hx).1
      obtain ⟨hyS, hyc⟩ := (hAB y hy).2
      refine isFork_append_right x y (A x) (B y) (fun j heq => ?_) (hS _ hxS _ hyS)
      have h5 := hxc j
      rw [heq, hyc j] at h5
      cases h5
    · calc w ^ h ≤ q * T.card := hPT
        _ ≤ q * (2 * G.card) := Nat.mul_le_mul_left _ hGcard
        _ = G.card * (2 * q) := by ring

end Amplify

/-! ## The lower bound for FORK -/

section Bound

/-- A protocol that is right on a set of density at least `2 ^ (-a)` exchanges at least
`W - a` bits, where the width is `2 ^ W`. -/
theorem sub_le_cost_of_dense {a W ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : FProt (2 ^ W) ℓ)
    (S : Finset (Str (2 ^ W) ℓ)) (hS : ForkOn p S) (hN : (2 ^ W) ^ ℓ ≤ S.card * 2 ^ a) :
    W - a ≤ p.cost := by
  have h := card_mul_le_of_forkOn hℓ p S hS
  have h2 : (2 ^ W) ^ ℓ * 2 ^ W ≤ (2 ^ W) ^ ℓ * 2 ^ (p.cost + a) := by
    calc (2 ^ W) ^ ℓ * 2 ^ W ≤ S.card * 2 ^ a * 2 ^ W := Nat.mul_le_mul_right _ hN
      _ = S.card * 2 ^ W * 2 ^ a := by ring
      _ ≤ 2 ^ p.cost * (2 ^ W) ^ ℓ * 2 ^ a := Nat.mul_le_mul_right _ h
      _ = (2 ^ W) ^ ℓ * 2 ^ (p.cost + a) := by
          rw [pow_add]
          ring
  have h3 : 2 ^ W ≤ 2 ^ (p.cost + a) := Nat.le_of_mul_le_mul_left h2 (by positivity)
  have h4 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
  omega

/-- The induction behind `fork_lower_bound`: on paths of length `2 ^ r`, a protocol that is
right on a set of density `2 ^ (-a)` exchanges at least `r * (a - 2) + (W - a)` bits. Each
halving of the length costs `a - 2` rounds: they bring the density down to `4 ^ (1 - a)`, and
the amplification brings it back to `2 ^ (-a)`. -/
theorem fork_bound_aux {a W : ℕ} (ha : 2 ≤ a) :
    ∀ (r ℓ : ℕ), ℓ = 2 ^ r → 2 * a + 2 * r ≤ W →
      ∀ (p : FProt (2 ^ W) ℓ) (S : Finset (Str (2 ^ W) ℓ)), ForkOn p S →
        (2 ^ W) ^ ℓ ≤ S.card * 2 ^ a → r * (a - 2) + (W - a) ≤ p.cost := by
  intro r
  induction r with
  | zero =>
    intro ℓ hℓ _ p S hS hN
    have h := sub_le_cost_of_dense (by rw [hℓ]; norm_num) p S hS hN
    omega
  | succ r ih =>
    intro ℓ hℓ hW p S hS hN
    obtain ⟨h, hh⟩ : ∃ h, h = 2 ^ r := ⟨_, rfl⟩
    have hℓ' : ℓ = h + h := by
      rw [hℓ, hh, pow_succ]
      ring
    subst hℓ'
    have hh1 : 1 ≤ h := by
      rw [hh]
      exact Nat.one_le_two_pow
    obtain ⟨p₁, S₁, -, c1, c2, c3⟩ := round_elim_iter (a - 2) p S hS
    have hN₁ : (2 ^ W) ^ (h + h) ≤ S₁.card * (2 ^ (a - 1)) ^ 2 := by
      have e : (2 ^ (a - 1)) ^ 2 = 2 ^ (a - 2) * 2 ^ a := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      calc (2 ^ W) ^ (h + h) ≤ S.card * 2 ^ a := hN
        _ ≤ 2 ^ (a - 2) * S₁.card * 2 ^ a := Nat.mul_le_mul_right _ c2
        _ = S₁.card * (2 ^ (a - 1)) ^ 2 := by
            rw [e]
            ring
    have hcond : 2 * (2 ^ (a - 1)) ^ 2 * (h * (r + 2)) ≤ 2 ^ W := by
      have e1 : 2 * (2 ^ (a - 1)) ^ 2 = 2 ^ (2 * a - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        omega
      have e2 : r + 2 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self (n := r + 1)
      calc 2 * (2 ^ (a - 1)) ^ 2 * (h * (r + 2))
          = 2 ^ (2 * a - 1) * (2 ^ r * (r + 2)) := by rw [e1, hh]
        _ ≤ 2 ^ (2 * a - 1) * (2 ^ r * 2 ^ (r + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e2)
        _ = 2 ^ (2 * a - 1 + (r + (r + 1))) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : 4 * h ≤ 2 ^ (r + 2) := by
      rw [hh, pow_add]
      omega
    obtain ⟨p₂, S₂, d1, d2, d3⟩ :=
      amplify hh1 Nat.one_le_two_pow hm hcond p₁ S₁ c3 hN₁
    have hN₂ : (2 ^ W) ^ h ≤ S₂.card * 2 ^ a := by
      have e : 2 * 2 ^ (a - 1) = 2 ^ a := by
        rw [← pow_succ']
        congr 1
        omega
      rwa [e] at d3
    have h5 := ih h hh (by omega) p₂ S₂ d2 hN₂
    have e : (r + 1) * (a - 2) = r * (a - 2) + (a - 2) := by ring
    obtain ⟨X, hX⟩ : ∃ X, X = r * (a - 2) := ⟨_, rfl⟩
    rw [e, ← hX]
    rw [← hX] at h5
    omega

/-- **(iv) The lower bound for FORK.** On `2 ^ ρ` layers of width `2 ^ W`, where
`W ≥ 2 * a + 2 * ρ` and `a ≥ 2`, every protocol for FORK exchanges at least `(ρ + 1) * a`
bits. -/
theorem fork_lower_bound {a ρ W : ℕ} (ha : 2 ≤ a) (hW : 2 * a + 2 * ρ ≤ W)
    (p : FProt (2 ^ W) (2 ^ ρ)) (hp : SolvesFork p) : (ρ + 1) * a ≤ p.cost := by
  have h := fork_bound_aux ha ρ (2 ^ ρ) rfl hW p univ (fun x _ y _ => hp x y) (by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have e : (ρ + 1) * (b + 2) = ρ * b + (2 * ρ + b + 2) := by ring
  rw [Nat.add_sub_cancel] at h
  obtain ⟨X, hX⟩ : ∃ X, X = ρ * b := ⟨_, rfl⟩
  rw [e, ← hX]
  rw [← hX] at h
  omega

/-- The case `w = ℓ ^ 4`: on `ℓ = 2 ^ ρ` layers of width `16 ^ ρ`, FORK needs at least
`ρ * (ρ + 1) ≥ (log₂ w) * (log₂ ℓ) / 4` bits. -/
theorem fork_lower_bound_sq {ρ : ℕ} (hρ : 2 ≤ ρ) (p : FProt (2 ^ (4 * ρ)) (2 ^ ρ))
    (hp : SolvesFork p) : ρ * (ρ + 1) ≤ p.cost := by
  have h := fork_lower_bound hρ (by omega) p hp
  rwa [Nat.mul_comm] at h

end Bound

/-! ## The monotone depth of st-connectivity -/

section Depth

variable {V : Type} [Fintype V]

/-- **Monotone depth of st-connectivity.** On a vertex set with at least
`2 ^ ρ * 2 ^ W + 2` vertices, where `W ≥ 2 * a + 2 * ρ` and `a ≥ 2`, every monotone formula
for st-connectivity has depth at least `(ρ + 1) * a`. -/
theorem stconn_depth_lower_bound {a ρ W : ℕ} (ha : 2 ≤ a) (hW : 2 * a + 2 * ρ ≤ W) (s t : V)
    (hst : s ≠ t) (hV : 2 ^ ρ * 2 ^ W + 2 ≤ Fintype.card V) (F : MF (V × V))
    (hF : F.eval = stconn s t) : (ρ + 1) * a ≤ F.depth := by
  obtain ⟨e, he, hs, ht⟩ := exists_layers (2 ^ W) (2 ^ ρ) s t hst hV
  obtain ⟨p, hp, hc, -⟩ := exists_fork_prot_of_formula he hs ht hst F hF
  rw [← hc]
  exact fork_lower_bound ha hW p hp

/-- On at least `32 ^ ρ + 2` vertices, every monotone formula for st-connectivity has depth
at least `ρ ^ 2`. -/
theorem stconn_depth_sq {ρ : ℕ} (hρ : 2 ≤ ρ) (s t : V) (hst : s ≠ t)
    (hV : 32 ^ ρ + 2 ≤ Fintype.card V) (F : MF (V × V)) (hF : F.eval = stconn s t) :
    ρ ^ 2 ≤ F.depth := by
  have e : 2 ^ ρ * 2 ^ (4 * ρ) = 32 ^ ρ := by
    rw [← pow_add, show ρ + 4 * ρ = 5 * ρ by ring, pow_mul]
    norm_num
  have h := stconn_depth_lower_bound (a := ρ) (ρ := ρ) (W := 4 * ρ) hρ (by omega) s t hst
    (by rw [e]; exact hV) F hF
  calc ρ ^ 2 = ρ * ρ := sq ρ
    _ ≤ (ρ + 1) * ρ := Nat.mul_le_mul_right _ (Nat.le_succ ρ)
    _ ≤ F.depth := h

/-- **Monotone depth `Ω(log² n)`.** On `n ≥ 1026` vertices every monotone formula for
st-connectivity has depth at least `(log₃₂ (n - 2)) ^ 2`. -/
theorem stconn_depth_log_sq (s t : V) (hst : s ≠ t) (hV : 1026 ≤ Fintype.card V)
    (F : MF (V × V)) (hF : F.eval = stconn s t) :
    (Nat.log 32 (Fintype.card V - 2)) ^ 2 ≤ F.depth := by
  have h1 : 2 ≤ Nat.log 32 (Fintype.card V - 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2 : 32 ^ Nat.log 32 (Fintype.card V - 2) ≤ Fintype.card V - 2 :=
    Nat.pow_log_le_self 32 (by omega)
  exact stconn_depth_sq h1 s t hst (by omega) F hF

/-- The depth bound is about a non-empty set of formulas: st-connectivity has a monotone
formula, and each one has depth at least `ρ ^ 2`. -/
theorem stconn_depth_bounds {ρ : ℕ} (hρ : 2 ≤ ρ) (s t : V) (hst : s ≠ t)
    (hV : 32 ^ ρ + 2 ≤ Fintype.card V) :
    ∃ F : MF (V × V), F.eval = stconn s t ∧ ρ ^ 2 ≤ F.depth := by
  obtain ⟨F, hF⟩ := exists_formula_stconn s t hst
  exact ⟨F, hF, stconn_depth_sq hρ s t hst hV F hF⟩

end Depth

end PvsNP.Fork
