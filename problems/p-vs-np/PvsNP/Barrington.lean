import Mathlib.GroupTheory.Perm.Basic
import PvsNP.KW

/-!
# Barrington's theorem

A *permutation program* of width 5 is a list of instructions. Each instruction reads one
input bit and applies one of two permutations of five points, depending on the bit. This is a
branching program with only five states of memory.

`barrington`: every De Morgan formula of depth `d` is computed by such a program of length at
most `4 ^ d`: the product of the applied permutations is a fixed 5-cycle when the formula is
`true` and the identity when it is `false`. So log-depth formulas (`NC¹`) have polynomial-size
width-5 branching programs.

Before this theorem it was conjectured that bounded-width programs need exponential length
for majority, because five states "cannot count". The proof (AND as a commutator in a
non-solvable group) is a standing warning about intuitions on what weak models cannot do.
-/

namespace PvsNP.Barrington

variable {n : ℕ}

/-- Permutations of five points. -/
abbrev S5 := Equiv.Perm (Fin 5)

/-- A permutation given by its table and the table of its inverse. -/
def perm5 (f g : Fin 5 → Fin 5) (h₁ : ∀ i, g (f i) = i := by decide)
    (h₂ : ∀ i, f (g i) = i := by decide) : S5 := ⟨f, g, h₁, h₂⟩

/-- The 5-cycle `i ↦ i + 1`. -/
def σ₀ : S5 := perm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]

/-- Conjugating `σ₀` by `τ₁` and by `τ₂` gives two 5-cycles whose commutator is `σ₀`. -/
def τ₁ : S5 := perm5 ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3]

@[inherit_doc τ₁]
def τ₂ : S5 := perm5 ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2]

/-- Conjugating `σ₀` by `τ₃` gives its inverse. -/
def τ₃ : S5 := perm5 ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1]

theorem σ₀_ne_one : σ₀ ≠ 1 := by
  intro h
  have := congrArg (fun p : S5 => p 0) h
  revert this
  decide

/-- The 5-cycle `σ₀` is a commutator of two of its conjugates. -/
theorem comm_eq :
    (τ₁ * σ₀ * τ₁⁻¹) * (τ₂ * σ₀ * τ₂⁻¹) * (τ₁ * σ₀ * τ₁⁻¹)⁻¹ * (τ₂ * σ₀ * τ₂⁻¹)⁻¹ = σ₀ := by
  ext i
  fin_cases i <;> rfl

/-- The inverse of `σ₀` is a conjugate of `σ₀`. -/
theorem inv_eq : σ₀⁻¹ = τ₃ * σ₀ * τ₃⁻¹ := by
  ext i
  fin_cases i <;> rfl

/-- The 5-cycles: the conjugates of `σ₀`. -/
def Good (σ : S5) : Prop := ∃ τ : S5, σ = τ * σ₀ * τ⁻¹

theorem good_σ₀ : Good σ₀ := ⟨1, by simp⟩

theorem good_inv {σ : S5} (h : Good σ) : Good σ⁻¹ := by
  obtain ⟨τ, rfl⟩ := h
  refine ⟨τ * τ₃, ?_⟩
  calc (τ * σ₀ * τ⁻¹)⁻¹ = τ * σ₀⁻¹ * τ⁻¹ := by group
    _ = τ * (τ₃ * σ₀ * τ₃⁻¹) * τ⁻¹ := by rw [inv_eq]
    _ = τ * τ₃ * σ₀ * (τ * τ₃)⁻¹ := by group

theorem good_comm {σ : S5} (h : Good σ) :
    ∃ α β : S5, Good α ∧ Good β ∧ α * β * α⁻¹ * β⁻¹ = σ := by
  obtain ⟨τ, rfl⟩ := h
  refine ⟨τ * (τ₁ * σ₀ * τ₁⁻¹) * τ⁻¹, τ * (τ₂ * σ₀ * τ₂⁻¹) * τ⁻¹, ⟨τ * τ₁, by group⟩,
    ⟨τ * τ₂, by group⟩, ?_⟩
  calc τ * (τ₁ * σ₀ * τ₁⁻¹) * τ⁻¹ * (τ * (τ₂ * σ₀ * τ₂⁻¹) * τ⁻¹) *
        (τ * (τ₁ * σ₀ * τ₁⁻¹) * τ⁻¹)⁻¹ * (τ * (τ₂ * σ₀ * τ₂⁻¹) * τ⁻¹)⁻¹
      = τ * ((τ₁ * σ₀ * τ₁⁻¹) * (τ₂ * σ₀ * τ₂⁻¹) * (τ₁ * σ₀ * τ₁⁻¹)⁻¹ *
          (τ₂ * σ₀ * τ₂⁻¹)⁻¹) * τ⁻¹ := by group
    _ = τ * σ₀ * τ⁻¹ := by rw [comm_eq]

/-! ## Programs -/

/-- An instruction: read variable `var`, apply `p1` if it is `true` and `p0` otherwise. -/
structure Instr (n : ℕ) where
  /-- the variable read -/
  var : Fin n
  /-- applied when the variable is `false` -/
  p0 : S5
  /-- applied when the variable is `true` -/
  p1 : S5

/-- The permutation an instruction applies on input `x`. -/
def Instr.eval (a : Instr n) (x : Pt n) : S5 := if x a.var then a.p1 else a.p0

/-- The product of the permutations a program applies on input `x`. -/
def run (P : List (Instr n)) (x : Pt n) : S5 := (P.map fun a => a.eval x).prod

theorem run_nil (x : Pt n) : run ([] : List (Instr n)) x = 1 := rfl

theorem run_append (P Q : List (Instr n)) (x : Pt n) : run (P ++ Q) x = run P x * run Q x := by
  simp [run]

theorem run_singleton (a : Instr n) (x : Pt n) : run [a] x = a.eval x := by
  simp [run]

/-- `P` computes `f` with output `σ`: it yields `σ` where `f` is `true` and the identity where
`f` is `false`. -/
def Computes (P : List (Instr n)) (σ : S5) (f : Pt n → Bool) : Prop :=
  ∀ x, run P x = if f x then σ else 1

/-- Multiplying the output by a constant costs nothing: fold it into the last instruction. -/
theorem exists_mul_right (P : List (Instr n)) (i₀ : Fin n) (ρ : S5) (L : ℕ) (hL : 1 ≤ L)
    (hP : P.length ≤ L) :
    ∃ P' : List (Instr n), P'.length ≤ L ∧ ∀ x, run P' x = run P x * ρ := by
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨[⟨i₀, ρ, ρ⟩], by simpa using hL, fun x => ?_⟩
    simp [run, Instr.eval]
  | append_singleton P₀ a _ =>
    refine ⟨P₀ ++ [⟨a.var, a.p0 * ρ, a.p1 * ρ⟩], by simpa using hP, fun x => ?_⟩
    rw [run_append, run_append, run_singleton, run_singleton, mul_assoc]
    congr 1
    cases h : x a.var <;> simp [Instr.eval, h]

/-- If `f` has programs for every 5-cycle, so does its negation, with the same length. -/
theorem exists_neg (i₀ : Fin n) (f : Pt n → Bool) (L : ℕ) (hL : 1 ≤ L)
    (h : ∀ σ, Good σ → ∃ P : List (Instr n), P.length ≤ L ∧ Computes P σ f) :
    ∀ σ, Good σ → ∃ P : List (Instr n), P.length ≤ L ∧ Computes P σ fun x => !f x := by
  intro σ hσ
  obtain ⟨P, hl, hc⟩ := h σ⁻¹ (good_inv hσ)
  obtain ⟨P', hl', he⟩ := exists_mul_right P i₀ σ L hL hl
  refine ⟨P', hl', fun x => ?_⟩
  rw [he, hc x]
  cases h : f x <;> simp [h]

theorem and_identity {G : Type} [Group G] (α β : G) (a b : Bool) :
    (if a then α else 1) * (if b then β else 1) * (if a then α⁻¹ else 1) *
        (if b then β⁻¹ else 1) = if a && b then α * β * α⁻¹ * β⁻¹ else 1 := by
  cases a <;> cases b <;> simp

theorem or_identity {G : Type} [Group G] (α β σ : G) (h : α * β * α⁻¹ * β⁻¹ = σ⁻¹)
    (a b : Bool) :
    (if !a then α else 1) * (if !b then β else 1) * (if !a then α⁻¹ else 1) *
        (if !b then β⁻¹ else 1) * σ = if a || b then σ else 1 := by
  obtain rfl : σ = (α * β * α⁻¹ * β⁻¹)⁻¹ := by rw [h, inv_inv]
  cases a <;> cases b <;>
    simp only [Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true, Bool.or_self,
      ↓reduceIte, Bool.false_eq_true] <;> group

theorem one_le_four_pow (d : ℕ) : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)

/-- The induction: a program for every 5-cycle. -/
theorem exists_prog (i₀ : Fin n) (F : Formula n) :
    ∀ σ : S5, Good σ → ∃ P : List (Instr n), P.length ≤ 4 ^ F.depth ∧ Computes P σ F.eval := by
  induction F with
  | const c =>
    intro σ _
    cases c
    · exact ⟨[], by simp, fun x => by simp [run, Formula.eval]⟩
    · exact ⟨[⟨i₀, σ, σ⟩], by simp [Formula.depth],
        fun x => by simp [run, Instr.eval, Formula.eval]⟩
  | lit i c =>
    intro σ _
    refine ⟨[⟨i, if c then 1 else σ, if c then σ else 1⟩], by simp [Formula.depth], fun x => ?_⟩
    cases c <;> cases h : x i <;> simp [run, Instr.eval, Formula.eval, h]
  | and F G ihF ihG =>
    intro σ hσ
    obtain ⟨α, β, hα, hβ, rfl⟩ := good_comm hσ
    obtain ⟨P₁, hl₁, hc₁⟩ := ihF α hα
    obtain ⟨P₂, hl₂, hc₂⟩ := ihG β hβ
    obtain ⟨P₃, hl₃, hc₃⟩ := ihF α⁻¹ (good_inv hα)
    obtain ⟨P₄, hl₄, hc₄⟩ := ihG β⁻¹ (good_inv hβ)
    have hF : 4 ^ F.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hG : 4 ^ G.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    refine ⟨P₁ ++ P₂ ++ P₃ ++ P₄, ?_, fun x => ?_⟩
    · simp only [List.length_append, Formula.depth, pow_succ]
      omega
    · rw [run_append, run_append, run_append, hc₁ x, hc₂ x, hc₃ x, hc₄ x, and_identity]
      rfl
  | or F G ihF ihG =>
    intro σ hσ
    obtain ⟨α, β, hα, hβ, hαβ⟩ := good_comm (good_inv hσ)
    obtain ⟨N₁, hl₁, hc₁⟩ := exists_neg i₀ _ _ (one_le_four_pow _) ihF α hα
    obtain ⟨N₂, hl₂, hc₂⟩ := exists_neg i₀ _ _ (one_le_four_pow _) ihG β hβ
    obtain ⟨N₃, hl₃, hc₃⟩ := exists_neg i₀ _ _ (one_le_four_pow _) ihF α⁻¹ (good_inv hα)
    obtain ⟨N₄, hl₄, hc₄⟩ := exists_neg i₀ _ _ (one_le_four_pow _) ihG β⁻¹ (good_inv hβ)
    have hF : 4 ^ F.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hG : 4 ^ G.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    obtain ⟨Q, hlQ, hQ⟩ := exists_mul_right (N₁ ++ N₂ ++ N₃ ++ N₄) i₀ σ
      (4 ^ (max F.depth G.depth + 1)) (one_le_four_pow _) (by
        simp only [List.length_append, pow_succ]
        omega)
    refine ⟨Q, hlQ, fun x => ?_⟩
    rw [hQ, run_append, run_append, run_append, hc₁ x, hc₂ x, hc₃ x, hc₄ x,
      or_identity α β σ hαβ]
    rfl

/-- **Barrington's theorem.** A formula of depth `d` on at least one variable is computed by a
width-5 permutation program of length at most `4 ^ d`. -/
theorem barrington (hn : 0 < n) (F : Formula n) :
    ∃ P : List (Instr n), P.length ≤ 4 ^ F.depth ∧ ∀ x, run P x = if F.eval x then σ₀ else 1 :=
  exists_prog ⟨0, hn⟩ F σ₀ good_σ₀

/-- The program accepts exactly the inputs of the formula: its product is not the identity. -/
theorem barrington_accepts (hn : 0 < n) (F : Formula n) :
    ∃ P : List (Instr n), P.length ≤ 4 ^ F.depth ∧ ∀ x, F.eval x = true ↔ run P x ≠ 1 := by
  obtain ⟨P, hl, hP⟩ := barrington hn F
  refine ⟨P, hl, fun x => ?_⟩
  rw [hP x]
  cases F.eval x <;> simp [σ₀_ne_one]

/-! ## The converse: programs to formulas -/

theorem σ₀_zero : σ₀ 0 = 1 := rfl

/-- With acceptance read off one point: the program sends `0` to `1` exactly on the inputs of
the formula. -/
theorem prog_of_formula (hn : 0 < n) (F : Formula n) :
    ∃ P : List (Instr n), P.length ≤ 4 ^ F.depth ∧ ∀ x, F.eval x = true ↔ run P x 0 = 1 := by
  obtain ⟨P, hl, hP⟩ := barrington hn F
  refine ⟨P, hl, fun x => ?_⟩
  rw [hP x]
  cases F.eval x
  · simp
  · simp [σ₀_zero]

/-- The disjunction of five formulas. -/
def or5 (f : Fin 5 → Formula n) : Formula n :=
  .or (.or (f 0) (f 1)) (.or (.or (f 2) (f 3)) (f 4))

theorem depth_or5_le (f : Fin 5 → Formula n) (d : ℕ) (h : ∀ m, (f m).depth ≤ d) :
    (or5 f).depth ≤ d + 3 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [or5, Formula.depth]
  omega

theorem eval_or5 (f : Fin 5 → Formula n) (x : Pt n) :
    (or5 f).eval x = true ↔ ∃ m, (f m).eval x = true := by
  constructor
  · intro h
    simp only [or5, Formula.eval, Bool.or_eq_true] at h
    rcases h with (h | h) | ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
  · rintro ⟨m, hm⟩
    simp only [or5, Formula.eval, Bool.or_eq_true]
    fin_cases m
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr (Or.inl (Or.inl hm))
    · exact Or.inr (Or.inl (Or.inr hm))
    · exact Or.inr (Or.inr hm)

/-- A program of length at most `2 ^ k` is simulated by formulas of depth `4 k`: one formula
for each pair of points `s, t`, saying that the program sends `s` to `t`. Split the program in
two halves and guess the point in the middle. -/
theorem exists_formula_of_prog : ∀ (k : ℕ) (P : List (Instr n)), P.length ≤ 2 ^ k →
    ∀ s t : Fin 5, ∃ F : Formula n, F.depth ≤ 4 * k ∧ ∀ x, F.eval x = true ↔ run P x s = t := by
  intro k
  induction k with
  | zero =>
    intro P hP s t
    match P, hP with
    | [], _ =>
      refine ⟨.const (decide (s = t)), by simp [Formula.depth], fun x => ?_⟩
      simp [Formula.eval, run]
    | [a], _ =>
      by_cases h0 : a.p0 s = t <;> by_cases h1 : a.p1 s = t
      · refine ⟨.const true, by simp [Formula.depth], fun x => ?_⟩
        cases hx : x a.var <;> simp [Formula.eval, run, Instr.eval, hx, h0, h1]
      · refine ⟨.lit a.var false, by simp [Formula.depth], fun x => ?_⟩
        cases hx : x a.var <;> simp [Formula.eval, run, Instr.eval, hx, h0, h1]
      · refine ⟨.lit a.var true, by simp [Formula.depth], fun x => ?_⟩
        cases hx : x a.var <;> simp [Formula.eval, run, Instr.eval, hx, h0, h1]
      · refine ⟨.const false, by simp [Formula.depth], fun x => ?_⟩
        cases hx : x a.var <;> simp [Formula.eval, run, Instr.eval, hx, h0, h1]
    | _ :: _ :: _, h => simp at h
  | succ k ih =>
    intro P hP s t
    have hsplit : P.take (2 ^ k) ++ P.drop (2 ^ k) = P := List.take_append_drop _ _
    have hl₁ : (P.take (2 ^ k)).length ≤ 2 ^ k := by simp
    have hl₂ : (P.drop (2 ^ k)).length ≤ 2 ^ k := by
      rw [List.length_drop]
      rw [pow_succ] at hP
      omega
    have h₂ : ∀ m : Fin 5, ∃ F : Formula n, F.depth ≤ 4 * k ∧
        ∀ x, F.eval x = true ↔ run (P.drop (2 ^ k)) x s = m := fun m => ih _ hl₂ s m
    have h₁ : ∀ m : Fin 5, ∃ F : Formula n, F.depth ≤ 4 * k ∧
        ∀ x, F.eval x = true ↔ run (P.take (2 ^ k)) x m = t := fun m => ih _ hl₁ m t
    choose F₂ hd₂ he₂ using h₂
    choose F₁ hd₁ he₁ using h₁
    refine ⟨or5 fun m => .and (F₂ m) (F₁ m), ?_, fun x => ?_⟩
    · have := depth_or5_le (fun m => Formula.and (F₂ m) (F₁ m)) (4 * k + 1) fun m => by
        have := hd₁ m
        have := hd₂ m
        simp only [Formula.depth]
        omega
      omega
    · rw [eval_or5, ← hsplit, run_append]
      constructor
      · rintro ⟨m, hm⟩
        simp only [Formula.eval, Bool.and_eq_true] at hm
        have e₂ := (he₂ m x).mp hm.1
        have e₁ := (he₁ m x).mp hm.2
        change run (P.take (2 ^ k)) x (run (P.drop (2 ^ k)) x s) = t
        rw [e₂, e₁]
      · intro h
        refine ⟨run (P.drop (2 ^ k)) x s, ?_⟩
        simp only [Formula.eval, Bool.and_eq_true]
        exact ⟨(he₂ _ x).mpr rfl, (he₁ _ x).mpr h⟩

/-- **The converse of Barrington's theorem.** A program of length at most `2 ^ k` is computed
by a formula of depth `4 k`. With `prog_of_formula`: log-depth formulas and polynomial-length
width-5 permutation programs compute the same functions. -/
theorem formula_of_prog (P : List (Instr n)) (k : ℕ) (hk : P.length ≤ 2 ^ k) :
    ∃ F : Formula n, F.depth ≤ 4 * k ∧ ∀ x, F.eval x = true ↔ run P x 0 = 1 :=
  exists_formula_of_prog k P hk 0 1

end PvsNP.Barrington
