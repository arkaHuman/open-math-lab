import Mathlib
import PvsNP.CSP
import PvsNP.Haken

namespace PvsNP.ProverDelayer

open PvsNP.SAT

variable {V : Type}

/-! ### Part 1: search trees and tree-like resolution -/

/-- A decision tree that queries variables and ends in clauses. -/
inductive STree (V : Type) where
  | leaf (C : Clause V)
  | node (v : V) (t0 t1 : STree V)

namespace STree

/-- The number of leaves. -/
def leaves : STree V → ℕ
  | leaf _ => 1
  | node _ t0 t1 => t0.leaves + t1.leaves

/-- The depth (longest root-to-leaf path). -/
def depth : STree V → ℕ
  | leaf _ => 0
  | node _ t0 t1 => max t0.depth t1.depth + 1

/-- The clause at the leaf reached by the assignment `a` (at `node v` go right iff `a v`). -/
def follow (a : V → Bool) : STree V → Clause V
  | leaf C => C
  | node v t0 t1 => if a v then t1.follow a else t0.follow a

/-- A tree has at most `2 ^ depth` leaves. -/
theorem leaves_le_two_pow_depth : ∀ T : STree V, T.leaves ≤ 2 ^ T.depth
  | leaf _ => by simp [leaves, depth]
  | node _ t0 t1 => by
    have h0 := leaves_le_two_pow_depth t0
    have h1 := leaves_le_two_pow_depth t1
    have e0 : 2 ^ t0.depth ≤ 2 ^ max t0.depth t1.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have e1 : 2 ^ t1.depth ≤ 2 ^ max t0.depth t1.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega

end STree

/-- `T` solves the search problem of `φ`: every assignment reaches a clause of `φ` that it
falsifies. -/
def Solves (φ : CNF V) (T : STree V) : Prop :=
  ∀ a : V → Bool, T.follow a ∈ φ ∧ ¬ satClause a (T.follow a)

/-- Tree-like resolution proofs of `C` from the clauses of `φ`: every derived clause is used
once, so a proof is a tree. -/
inductive TreeRes (φ : CNF V) : Clause V → Type
  | ax {C : Clause V} (h : C ∈ φ) : TreeRes φ C
  | weaken {C D : Clause V} (p : TreeRes φ C) (h : ∀ l ∈ C, l ∈ D) : TreeRes φ D
  | res {C D : Clause V} (v : V) (p : TreeRes φ ((v, true) :: C))
      (q : TreeRes φ ((v, false) :: D)) : TreeRes φ (C ++ D)

namespace TreeRes

variable {φ : CNF V}

/-- The number of leaves (axiom uses) of a tree-like proof. -/
def leaves : {C : Clause V} → TreeRes φ C → ℕ
  | _, ax _ => 1
  | _, weaken p _ => p.leaves
  | _, res _ p q => p.leaves + q.leaves

/-- The search tree read off a tree-like proof: resolving on `v` becomes a query of `v`. -/
def toSTree : {C : Clause V} → TreeRes φ C → STree V
  | C, ax _ => STree.leaf C
  | _, weaken p _ => p.toSTree
  | _, res v p q => STree.node v p.toSTree q.toSTree

theorem leaves_toSTree : ∀ {C : Clause V} (p : TreeRes φ C), p.toSTree.leaves = p.leaves
  | _, ax _ => rfl
  | _, weaken p _ => leaves_toSTree p
  | _, res _ p q => by
    simp only [toSTree, leaves, STree.leaves, leaves_toSTree p, leaves_toSTree q]

/-- Following the search tree of a proof of `C` with an assignment falsifying `C` ends in a
falsified clause of `φ`. -/
theorem follow_toSTree : ∀ {C : Clause V} (p : TreeRes φ C) (a : V → Bool),
    ¬ satClause a C → p.toSTree.follow a ∈ φ ∧ ¬ satClause a (p.toSTree.follow a)
  | _, ax h, _, ha => ⟨h, ha⟩
  | _, weaken p hsub, a, ha => follow_toSTree p a fun ⟨l, hl, hal⟩ => ha ⟨l, hsub l hl, hal⟩
  | _, res v p q, a, ha => by
    simp only [toSTree, STree.follow]
    cases hv : a v
    · refine follow_toSTree p a ?_
      rintro ⟨l, hl, hal⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [hv] at hal
        exact Bool.noConfusion hal
      · exact ha ⟨l, List.mem_append_left _ hl, hal⟩
    · refine follow_toSTree q a ?_
      rintro ⟨l, hl, hal⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [hv] at hal
        exact Bool.noConfusion hal
      · exact ha ⟨l, List.mem_append_right _ hl, hal⟩

/-- **A tree-like refutation with `s` leaves gives a solving search tree with `s` leaves.** -/
theorem exists_solves (p : TreeRes φ []) : ∃ T : STree V, Solves φ T ∧ T.leaves ≤ p.leaves :=
  ⟨p.toSTree, ⟨fun a => p.follow_toSTree a fun h => by obtain ⟨_, hl, _⟩ := h; simp at hl,
    (leaves_toSTree p).le⟩⟩

/-- Every (DAG-like) resolution derivation can be unfolded into a tree-like one. -/
theorem nonempty_of_res {C : Clause V} (h : Res φ C) : Nonempty (TreeRes φ C) := by
  induction h with
  | ax hc => exact ⟨ax hc⟩
  | weaken _ hsub ih => exact ⟨weaken (Classical.choice ih) hsub⟩
  | res v _ _ ih₁ ih₂ => exact ⟨res v (Classical.choice ih₁) (Classical.choice ih₂)⟩

/-- Every unsatisfiable formula has a tree-like refutation. -/
theorem nonempty_of_unsat (h : ¬ Satisfiable φ) : Nonempty (TreeRes φ []) :=
  nonempty_of_res ((unsat_iff_res φ).mp h)

end TreeRes

/-! ### Part 2: the Prover–Delayer game -/

/-- A partial assignment: `none` means unset. -/
abbrev PAsg (V : Type) := V → Option Bool

/-- The total assignment `a` agrees with every set value of `ρ`. -/
def Extends (ρ : PAsg V) (a : V → Bool) : Prop := ∀ v b, ρ v = some b → a v = b

/-- Every literal of `C` is set to false by `ρ`. -/
def Falsified (ρ : PAsg V) (C : Clause V) : Prop := ∀ l ∈ C, ρ l.1 = some (!l.2)

/-- A Delayer strategy scoring `p` points against `φ`, given by an invariant `Good ρ j`
("at position `ρ` the Delayer can still score `j` points"). -/
structure Delayer [DecidableEq V] (φ : CNF V) (p : ℕ) where
  /-- The invariant. -/
  Good : PAsg V → ℕ → Prop
  /-- At the start the Delayer can score `p` points. -/
  init : Good (fun _ => none) p
  /-- While points remain, no clause of `φ` is falsified. -/
  safe : ∀ ρ j, Good ρ j → 0 < j → ∀ C ∈ φ, ¬ Falsified ρ C
  /-- On a query of an unset variable the Delayer either answers keeping `j`, or lets the
  Prover choose and scores a point. -/
  step : ∀ ρ j v, Good ρ j → ρ v = none →
    (∃ b, Good (Function.update ρ v (some b)) j) ∨
      (0 < j ∧ Good (Function.update ρ v (some false)) (j - 1) ∧
        Good (Function.update ρ v (some true)) (j - 1))

/-- If every extension of `ρ` falsifies `C`, then `ρ` falsifies `C`. -/
theorem falsified_of_forall {ρ : PAsg V} {C : Clause V}
    (h : ∀ a, Extends ρ a → ¬ satClause a C) : Falsified ρ C := by
  intro l hl
  have hext : Extends ρ (fun w => (ρ w).getD l.2) := fun v b hv => by simp [hv]
  cases hρ : ρ l.1 with
  | none => exact absurd ⟨l, hl, by simp [hρ]⟩ (h _ hext)
  | some b =>
    cases hb : b == l.2 with
    | true =>
      refine absurd ⟨l, hl, ?_⟩ (h _ hext)
      simp only [hρ, Option.getD_some]
      simpa using hb
    | false =>
      have : b ≠ l.2 := by simpa using hb
      cases b <;> cases hl2 : l.2 <;> simp_all

theorem extends_update [DecidableEq V] {ρ : PAsg V} {v : V} {b : Bool} {a : V → Bool}
    (hv : ρ v = none) (h : Extends (Function.update ρ v (some b)) a) :
    Extends ρ a ∧ a v = b := by
  refine ⟨fun w c hw => ?_, h v b (by simp)⟩
  have hwv : w ≠ v := by rintro rfl; rw [hv] at hw; cases hw
  exact h w c (by rw [Function.update_of_ne hwv]; exact hw)

theorem follow_node_of {a : V → Bool} {v : V} {t0 t1 : STree V} :
    (STree.node v t0 t1).follow a = (if a v then t1 else t0).follow a := by
  simp only [STree.follow]
  split_ifs <;> rfl

namespace Delayer

variable [DecidableEq V] {φ : CNF V} {p : ℕ}

/-- The game lemma, relative to a position: a tree that solves `φ` on all extensions of a
`Good ρ j` position has at least `2 ^ j` leaves. -/
theorem le_leaves_aux (D : Delayer φ p) (T : STree V) : ∀ (ρ : PAsg V) (j : ℕ), D.Good ρ j →
    (∀ a, Extends ρ a → T.follow a ∈ φ ∧ ¬ satClause a (T.follow a)) → 2 ^ j ≤ T.leaves := by
  induction T with
  | leaf C =>
    intro ρ j hg hT
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [STree.leaves]
    · exfalso
      have hext : Extends ρ (fun w => (ρ w).getD false) := fun v b hv => by simp [hv]
      have hC : C ∈ φ := (hT _ hext).1
      exact D.safe ρ j hg hj C hC (falsified_of_forall fun a ha => (hT a ha).2)
  | node v t0 t1 ih0 ih1 =>
    intro ρ j hg hT
    have key : ∀ (b : Bool) (ρ' : PAsg V) (j' : ℕ), D.Good ρ' j' →
        (∀ a, Extends ρ' a → Extends ρ a ∧ a v = b) →
        2 ^ j' ≤ (if b then t1 else t0).leaves := by
      intro b ρ' j' hg' himp
      have hsub : ∀ a, Extends ρ' a → (if b then t1 else t0).follow a ∈ φ ∧
          ¬ satClause a ((if b then t1 else t0).follow a) := by
        intro a ha
        obtain ⟨ha1, ha2⟩ := himp a ha
        have := hT a ha1
        rw [follow_node_of, ha2] at this
        exact this
      cases b
      · exact ih0 ρ' j' hg' hsub
      · exact ih1 ρ' j' hg' hsub
    simp only [STree.leaves]
    cases hv : ρ v with
    | some b =>
      have := key b ρ j hg fun a ha => ⟨ha, ha v b hv⟩
      cases b <;> simp at this <;> omega
    | none =>
      rcases D.step ρ j v hg hv with ⟨b, hb⟩ | ⟨hj, h0, h1⟩
      · have := key b _ j hb fun a ha => extends_update hv ha
        cases b <;> simp at this <;> omega
      · have e0 := key false _ (j - 1) h0 fun a ha => extends_update hv ha
        have e1 := key true _ (j - 1) h1 fun a ha => extends_update hv ha
        simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at e0 e1
        rw [pow_succ]
        omega

/-- **Game lemma.** If the Delayer scores `p` points, every solving search tree has at least
`2 ^ p` leaves. -/
theorem two_pow_le_leaves (D : Delayer φ p) {T : STree V} (hT : Solves φ T) :
    2 ^ p ≤ T.leaves :=
  D.le_leaves_aux T _ p D.init fun a _ => hT a

/-- The Delayer's score bounds the depth of every solving search tree. -/
theorem le_depth (D : Delayer φ p) {T : STree V} (hT : Solves φ T) : p ≤ T.depth :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    ((D.two_pow_le_leaves hT).trans T.leaves_le_two_pow_depth)

/-- **Tree-like resolution lower bound from the game.** Every tree-like refutation of `φ`
has at least `2 ^ p` leaves. -/
theorem two_pow_le_treeRes_leaves (D : Delayer φ p) (π : TreeRes φ []) :
    2 ^ p ≤ π.leaves := by
  obtain ⟨T, hT, hle⟩ := π.exists_solves
  exact (D.two_pow_le_leaves hT).trans hle

end Delayer

end PvsNP.ProverDelayer
