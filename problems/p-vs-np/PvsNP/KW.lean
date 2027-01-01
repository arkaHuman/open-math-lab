import PvsNP.Khrapchenko
import PvsNP.Comm

/-!
# The Karchmer–Wigderson theorem

For a Boolean function `f`, the Karchmer–Wigderson game is this communication problem: Alice
holds `x` with `f x = true`, Bob holds `y` with `f y = false`, and they must find a position
where `x` and `y` differ.

`karchmer_wigderson`: for a non-constant `f`, there is a De Morgan formula of depth `d`
computing `f` iff there is a protocol for the game exchanging at most `d` bits. The same holds
for the number of leaves (`karchmer_wigderson_leaves`). The two translations keep the shape of
the tree: OR becomes a message from Alice, AND a message from Bob.

So formula depth, the measure behind the question `NC¹` versus `P`, *is* a communication
complexity. `parity_game_lower_bound` transfers Khrapchenko's bound: every protocol for the
game of parity has at least `n ^ 2` leaves, hence exchanges at least `2 log₂ n` bits.
-/

namespace PvsNP

variable {n : ℕ}

namespace Formula

/-- The depth of a formula. -/
def depth : Formula n → ℕ
  | const _ => 0
  | lit _ _ => 0
  | and F G => max F.depth G.depth + 1
  | or F G => max F.depth G.depth + 1

/-- All leaves, constants included. -/
def tips : Formula n → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and F G => F.tips + G.tips
  | or F G => F.tips + G.tips

theorem leaves_le_tips (F : Formula n) : F.leaves ≤ F.tips := by
  induction F with
  | const c => simp [leaves, tips]
  | lit i c => simp [leaves, tips]
  | and F G ihF ihG => simp only [leaves, tips]; omega
  | or F G ihF ihG => simp only [leaves, tips]; omega

theorem tips_le_two_pow_depth (F : Formula n) : F.tips ≤ 2 ^ F.depth := by
  induction F with
  | const c => simp [tips, depth]
  | lit i c => simp [tips, depth]
  | and F G ihF ihG =>
    have hl : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [tips, depth, pow_succ]
    omega
  | or F G ihF ihG =>
    have hl : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [tips, depth, pow_succ]
    omega

end Formula

namespace KW

open Comm

/-- Protocols for the game: Alice and Bob each hold an input, the answer is a position (or
`none`, used only where the protocol can never arrive). -/
abbrev GProt (n : ℕ) := Prot (Pt n) (Pt n) (Option (Fin n))

/-- The protocol is correct whenever Alice's input is in `A` and Bob's is in `B`. -/
def SolvesOn (p : GProt n) (A B : Set (Pt n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∃ i, p.eval x y = some i ∧ x i ≠ y i

/-- The protocol solves the Karchmer–Wigderson game of `f`. -/
def Solves (p : GProt n) (f : Pt n → Bool) : Prop :=
  SolvesOn p {x | f x = true} {y | f y = false}

/-! ## From a formula to a protocol -/

/-- Walk down the formula keeping it `true` on Alice's input and `false` on Bob's. At an OR
Alice says which side is `true` for her; at an AND Bob says which side is `false` for him. -/
def ofFormula : Formula n → GProt n
  | .const _ => .leaf none
  | .lit i _ => .leaf (some i)
  | .and F G => .bob (fun y => F.eval y) (ofFormula F) (ofFormula G)
  | .or F G => .alice (fun x => !F.eval x) (ofFormula F) (ofFormula G)

theorem cost_ofFormula (F : Formula n) : (ofFormula F).cost = F.depth := by
  induction F with
  | const c => rfl
  | lit i c => rfl
  | and F G ihF ihG => simp [ofFormula, Prot.cost, Formula.depth, ihF, ihG]
  | or F G ihF ihG => simp [ofFormula, Prot.cost, Formula.depth, ihF, ihG]

theorem leaves_ofFormula (F : Formula n) : (ofFormula F).leaves = F.tips := by
  induction F with
  | const c => rfl
  | lit i c => rfl
  | and F G ihF ihG => simp [ofFormula, Prot.leaves, Formula.tips, ihF, ihG]
  | or F G ihF ihG => simp [ofFormula, Prot.leaves, Formula.tips, ihF, ihG]

theorem ofFormula_correct (F : Formula n) :
    ∀ x y : Pt n, F.eval x = true → F.eval y = false →
      ∃ i, (ofFormula F).eval x y = some i ∧ x i ≠ y i := by
  induction F with
  | const c =>
    intro x y hx hy
    simp only [Formula.eval] at hx hy
    rw [hx] at hy
    cases hy
  | lit i c =>
    intro x y hx hy
    refine ⟨i, rfl, ?_⟩
    simp only [Formula.eval] at hx hy
    intro e
    rw [e, hy] at hx
    cases hx
  | and F G ihF ihG =>
    intro x y hx hy
    simp only [Formula.eval, Bool.and_eq_true] at hx
    simp only [Formula.eval, Bool.and_eq_false_iff] at hy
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
    simp only [Formula.eval, Bool.or_eq_true] at hx
    simp only [Formula.eval, Bool.or_eq_false_iff] at hy
    cases hFx : F.eval x
    · have hGx : G.eval x = true := by
        rcases hx with h | h
        · rw [hFx] at h
          cases h
        · exact h
      simpa [ofFormula, Prot.eval, hFx] using ihG x y hGx hy.2
    · simpa [ofFormula, Prot.eval, hFx] using ihF x y hFx hy.1

theorem ofFormula_solves (F : Formula n) : Solves (ofFormula F) F.eval :=
  fun x hx y hy => ofFormula_correct F x y hx hy

/-! ## From a protocol to a formula -/

/-- A protocol that is correct on a non-empty rectangle `A × B` gives a formula of the same
shape that is `true` on `A` and `false` on `B`. -/
theorem exists_formula (p : GProt n) :
    ∀ A B : Set (Pt n), A.Nonempty → B.Nonempty → SolvesOn p A B →
      ∃ F : Formula n, F.depth ≤ p.cost ∧ F.tips ≤ p.leaves ∧
        (∀ x ∈ A, F.eval x = true) ∧ ∀ y ∈ B, F.eval y = false := by
  induction p with
  | leaf z =>
    rintro A B ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hS
    obtain ⟨i, hz, hne⟩ := hS x₀ hx₀ y₀ hy₀
    have hz' : z = some i := hz
    refine ⟨.lit i (x₀ i), Nat.zero_le _, le_refl _, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨j, hj, hxy⟩ := hS x hx y₀ hy₀
      have hj' : z = some j := hj
      rw [hz'] at hj'
      obtain rfl : i = j := Option.some.inj hj'
      simp only [Formula.eval, beq_iff_eq]
      cases h1 : x i <;> cases h2 : x₀ i <;> cases h3 : y₀ i <;> simp_all
    · obtain ⟨j, hj, hxy⟩ := hS x₀ hx₀ y hy
      have hj' : z = some j := hj
      rw [hz'] at hj'
      obtain rfl : i = j := Option.some.inj hj'
      simp only [Formula.eval]
      cases h1 : y i <;> cases h2 : x₀ i <;> simp_all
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
        · simp only [Formula.depth, Prot.cost]
          omega
        · simp only [Formula.tips, Prot.leaves]
          omega
        · simp only [Formula.eval, Bool.or_eq_true]
          cases hfx : f x
          · exact Or.inl (hA₀ x ⟨hx, hfx⟩)
          · exact Or.inr (hA₁ x ⟨hx, hfx⟩)
        · simp only [Formula.eval, hB₀ y hy, hB₁ y hy, Bool.or_self]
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
        · simp only [Formula.depth, Prot.cost]
          omega
        · simp only [Formula.tips, Prot.leaves]
          omega
        · simp only [Formula.eval, hA₀ x hx, hA₁ x hx, Bool.and_self]
        · simp only [Formula.eval, Bool.and_eq_false_iff]
          cases hgy : g y
          · exact Or.inl (hB₀ y ⟨hy, hgy⟩)
          · exact Or.inr (hB₁ y ⟨hy, hgy⟩)
      · obtain ⟨F₀, hd₀, ht₀, hA₀, hB₀⟩ := ihl A _ hA h₀ hS₀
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
      refine ⟨F₁, ?_, ?_, hA₁, fun y hy => hB₁ y ⟨hy, ?_⟩⟩
      · simp only [Prot.cost]
        omega
      · simp only [Prot.leaves]
        omega
      · by_contra hgy
        exact h₀ ⟨y, hy, by simpa using hgy⟩

/-- A protocol for the game of a non-constant `f` gives a formula for `f` of the same shape. -/
theorem exists_formula_of_solves (f : Pt n → Bool) (h₁ : ∃ x, f x = true)
    (h₀ : ∃ y, f y = false) (p : GProt n) (hp : Solves p f) :
    ∃ F : Formula n, F.eval = f ∧ F.depth ≤ p.cost ∧ F.tips ≤ p.leaves := by
  obtain ⟨F, hd, ht, hA, hB⟩ :=
    exists_formula p {x | f x = true} {y | f y = false} h₁ h₀ hp
  refine ⟨F, funext fun x => ?_, hd, ht⟩
  cases hfx : f x
  · exact hB x hfx
  · exact hA x hfx

/-- **Karchmer–Wigderson, depth.** A non-constant `f` has a formula of depth at most `d` iff
its game has a protocol exchanging at most `d` bits. -/
theorem karchmer_wigderson (f : Pt n → Bool) (h₁ : ∃ x, f x = true) (h₀ : ∃ y, f y = false)
    (d : ℕ) :
    (∃ F : Formula n, F.eval = f ∧ F.depth ≤ d) ↔ ∃ p : GProt n, Solves p f ∧ p.cost ≤ d := by
  constructor
  · rintro ⟨F, rfl, hd⟩
    exact ⟨ofFormula F, ofFormula_solves F, by rw [cost_ofFormula]; exact hd⟩
  · rintro ⟨p, hp, hd⟩
    obtain ⟨F, hF, hFd, -⟩ := exists_formula_of_solves f h₁ h₀ p hp
    exact ⟨F, hF, hFd.trans hd⟩

/-- **Karchmer–Wigderson, size.** The same for the number of leaves. -/
theorem karchmer_wigderson_leaves (f : Pt n → Bool) (h₁ : ∃ x, f x = true)
    (h₀ : ∃ y, f y = false) (s : ℕ) :
    (∃ F : Formula n, F.eval = f ∧ F.tips ≤ s) ↔ ∃ p : GProt n, Solves p f ∧ p.leaves ≤ s := by
  constructor
  · rintro ⟨F, rfl, hs⟩
    exact ⟨ofFormula F, ofFormula_solves F, by rw [leaves_ofFormula]; exact hs⟩
  · rintro ⟨p, hp, hs⟩
    obtain ⟨F, hF, -, hFt⟩ := exists_formula_of_solves f h₁ h₀ p hp
    exact ⟨F, hF, hFt.trans hs⟩

/-! ## Parity -/

/-- Every formula for parity has depth at least `2 log₂ n`. -/
theorem parity_depth_lower_bound (F : Formula n) (hF : ∀ x, F.eval x = parity x) :
    n ^ 2 ≤ 2 ^ F.depth :=
  (parity_formula_lower_bound F hF).trans (F.leaves_le_tips.trans F.tips_le_two_pow_depth)

/-- **The game of parity.** Every protocol that, given `x` of odd weight and `y` of even
weight, finds a position where they differ has at least `n ^ 2` leaves, so it exchanges at
least `2 log₂ n` bits. -/
theorem parity_game_lower_bound (p : GProt n) (hp : Solves p (parity (n := n))) :
    n ^ 2 ≤ p.leaves ∧ n ^ 2 ≤ 2 ^ p.cost := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have h₀ : parity (fun _ : Fin n => false) = false := by simp [parity]
    have h₁ : ∃ x : Pt n, parity x = true :=
      ⟨flipAt (fun _ => false) ⟨0, hn⟩, by rw [parity_flipAt, h₀]; rfl⟩
    obtain ⟨F, hF, -, hFt⟩ := exists_formula_of_solves parity h₁ ⟨_, h₀⟩ p hp
    have h := (parity_formula_lower_bound F fun x => congrFun hF x).trans F.leaves_le_tips
    exact ⟨h.trans hFt, (h.trans hFt).trans p.leaves_le_two_pow_cost⟩

end KW

end PvsNP
