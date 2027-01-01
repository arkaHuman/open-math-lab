import Mathlib
import PvsNP.CSP
import PvsNP.TwoSAT

/-!
# Schaefer's tractable cases

DOCSTRING PLACEHOLDER
-/

namespace PvsNP.Schaefer

open PvsNP.SAT

variable {V : Type}

/-! ## Solution sets and closure properties -/

/-- The set of assignments that satisfy the CNF `φ`. -/
def sols (φ : CNF V) : Set (V → Bool) := {a | satCNF a φ}

/-- Majority of three bits. -/
def maj3 (x y z : Bool) : Bool := (x && y) || (y && z) || (x && z)

/-- Ternary exclusive or. -/
def xor3 (x y z : Bool) : Bool := xor (xor x y) z

/-- `S` is closed under pointwise AND. -/
def ClosedAnd (S : Set (V → Bool)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, (fun v => a v && b v) ∈ S

/-- `S` is closed under pointwise OR. -/
def ClosedOr (S : Set (V → Bool)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, (fun v => a v || b v) ∈ S

/-- `S` is closed under pointwise majority. -/
def ClosedMaj (S : Set (V → Bool)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (fun v => maj3 (a v) (b v) (c v)) ∈ S

/-- `S` is closed under pointwise ternary XOR. -/
def ClosedXor3 (S : Set (V → Bool)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (fun v => xor3 (a v) (b v) (c v)) ∈ S

/-- `S` contains the all-false assignment. -/
def ZeroValid (S : Set (V → Bool)) : Prop := (fun _ => false) ∈ S

/-- `S` contains the all-true assignment. -/
def OneValid (S : Set (V → Bool)) : Prop := (fun _ => true) ∈ S

theorem maj3_left (x z : Bool) : maj3 x x z = x := by cases x <;> cases z <;> rfl
theorem maj3_mid (x z : Bool) : maj3 x z x = x := by cases x <;> cases z <;> rfl
theorem maj3_right (x z : Bool) : maj3 z x x = x := by cases x <;> cases z <;> rfl

/-! ## Formula classes -/

/-- A dual-Horn clause has at most one negative literal. -/
def DualHornClause (c : Clause V) : Prop :=
  ∀ l ∈ c, ∀ l' ∈ c, l.2 = false → l'.2 = false → l = l'

/-- A dual-Horn formula: every clause has at most one negative literal. -/
def DualHorn (φ : CNF V) : Prop := ∀ c ∈ φ, DualHornClause c

/-- A 2-CNF: every clause has at most two literals. -/
def TwoCNF (φ : CNF V) : Prop := ∀ c ∈ φ, c.length ≤ 2

/-! ## Part 1: every formula class is closed under its operation -/

section Part1

variable [DecidableEq V]

/-- **Horn formulas are AND-closed.** -/
theorem horn_closedAnd {φ : CNF V} (hφ : TwoSAT.Horn φ) : ClosedAnd (sols φ) := by
  intro a ha b hb c hc
  obtain ⟨l, hl, hal⟩ := ha c hc
  obtain ⟨l', hl', hbl'⟩ := hb c hc
  cases hlb : l.2
  · exact ⟨l, hl, by simp only; rw [hal, hlb]; simp⟩
  cases hlb' : l'.2
  · exact ⟨l', hl', by simp only; rw [hbl', hlb']; simp⟩
  have he : l = l' := hφ c hc l hl l' hl' hlb hlb'
  subst he
  exact ⟨l, hl, by simp only; rw [hal, hbl', hlb]; rfl⟩

/-- **Dual-Horn formulas are OR-closed.** -/
theorem dualHorn_closedOr {φ : CNF V} (hφ : DualHorn φ) : ClosedOr (sols φ) := by
  intro a ha b hb c hc
  obtain ⟨l, hl, hal⟩ := ha c hc
  obtain ⟨l', hl', hbl'⟩ := hb c hc
  cases hlb : l.2
  swap
  · exact ⟨l, hl, by simp only; rw [hal, hlb]; simp⟩
  cases hlb' : l'.2
  swap
  · exact ⟨l', hl', by simp only; rw [hbl', hlb']; simp⟩
  have he : l = l' := hφ c hc l hl l' hl' hlb hlb'
  subst he
  exact ⟨l, hl, by simp only; rw [hal, hbl', hlb]; rfl⟩

end Part1

/-- **2-CNF formulas are majority-closed.** -/
theorem twoCNF_closedMaj {φ : CNF V} (hφ : TwoCNF φ) : ClosedMaj (sols φ) := by
  intro a ha b hb d hd cl hcl
  obtain ⟨la, hla, ha'⟩ := ha cl hcl
  obtain ⟨lb, hlb, hb'⟩ := hb cl hcl
  obtain ⟨ld, hld, hd'⟩ := hd cl hcl
  have hlen := hφ cl hcl
  match cl, hlen with
  | [], _ => simp at hla
  | [l₁], _ =>
    simp only [List.mem_singleton] at hla hlb hld
    subst hla hlb hld
    exact ⟨la, List.mem_singleton_self _, by simp only; rw [ha', hb', hd', maj3_left]⟩
  | [l₁, l₂], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hla hlb hld
    have h1 : l₁ ∈ [l₁, l₂] := by simp
    have h2 : l₂ ∈ [l₁, l₂] := by simp
    rcases hla with rfl | rfl <;> rcases hlb with rfl | rfl <;> rcases hld with rfl | rfl
    all_goals first
      | exact ⟨l₁, h1, by simp only; rw [ha', hb', maj3_left]⟩
      | exact ⟨l₂, h2, by simp only; rw [ha', hb', maj3_left]⟩
      | exact ⟨l₁, h1, by simp only; rw [ha', hd', maj3_mid]⟩
      | exact ⟨l₂, h2, by simp only; rw [ha', hd', maj3_mid]⟩
      | exact ⟨l₁, h1, by simp only; rw [hb', hd', maj3_right]⟩
      | exact ⟨l₂, h2, by simp only; rw [hb', hd', maj3_right]⟩
  | _ :: _ :: _ :: _, h => simp at h

/-- If every clause has a negative literal, the all-false assignment is a solution. -/
theorem zeroValid_of_neg {φ : CNF V} (hφ : ∀ c ∈ φ, ∃ l ∈ c, l.2 = false) :
    ZeroValid (sols φ) := by
  intro c hc
  obtain ⟨l, hl, h⟩ := hφ c hc
  exact ⟨l, hl, h.symm⟩

/-- If every clause has a positive literal, the all-true assignment is a solution. -/
theorem oneValid_of_pos {φ : CNF V} (hφ : ∀ c ∈ φ, ∃ l ∈ c, l.2 = true) :
    OneValid (sols φ) := by
  intro c hc
  obtain ⟨l, hl, h⟩ := hφ c hc
  exact ⟨l, hl, h.symm⟩

/-- Conversely a 0-valid formula has a negative literal in every clause. -/
theorem neg_of_zeroValid {φ : CNF V} (h : ZeroValid (sols φ)) :
    ∀ c ∈ φ, ∃ l ∈ c, l.2 = false := by
  intro c hc
  obtain ⟨l, hl, h⟩ := h c hc
  exact ⟨l, hl, h.symm⟩

/-- Conversely a 1-valid formula has a positive literal in every clause. -/
theorem pos_of_oneValid {φ : CNF V} (h : OneValid (sols φ)) :
    ∀ c ∈ φ, ∃ l ∈ c, l.2 = true := by
  intro c hc
  obtain ⟨l, hl, h⟩ := h c hc
  exact ⟨l, hl, h.symm⟩

end PvsNP.Schaefer
