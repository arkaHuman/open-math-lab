import Mathlib
import PvsNP.CSP

/-!
# Short tree-like resolution proofs are narrow

This file proves the size-width relation of Ben-Sasson and Wigderson for **tree-like**
resolution: a CNF whose clauses have width at most `k` and which has a tree-like resolution
refutation with `S` leaves has a resolution refutation in which every clause has width at most
`k + log₂ S`. So a lower bound on the width of refutations gives an exponential lower bound on
the size of tree-like refutations.

## Definitions

Formulas are the list CNFs of `PvsNP.CSP`. Derived clauses are finite sets of literals, and the
width of a clause is its number of distinct literals (`width`).

* `TreeRes φ c`: the type of tree-like resolution derivations of `c` from `φ` (rules: a clause
  of `φ`, weakening, resolution on a variable), with `TreeRes.leaves` and `TreeRes.size`.
* `TreeRefutes φ s`: `φ` has a tree-like refutation with at most `s` leaves.
* `ResW φ w c`: `c` has a resolution derivation from `φ` (with weakening) in which every clause,
  including the clauses of `φ` that are used, has width at most `w`.
* `ResN φ w c`: the same without the weakening rule.
* `restrict φ x b`: the formula `φ` with the variable `x` set to `b`.
* `minWidth φ`, `minLeaves φ`: the least width of a refutation and the least number of leaves
  of a tree-like refutation.

## Main results

* `resW_of_treeRefutes`: if all clauses of `φ` have width at most `k` and `φ` has a tree-like
  refutation with at most `2 ^ d` leaves, then `ResW φ (k + d) ∅`.
* `resW_of_leaves_lt`, `resW_log_leaves`: the sharper form with fewer than `2 ^ (d + 1)`
  leaves, that is, width at most `k + ⌊log₂ S⌋`. `resN_of_treeRefutes`: the narrow refutation
  can be taken without weakening.
* `leaves_gt_of_not_resW`, `two_pow_succ_le_leaves`: if `φ` has no refutation of width `k + d`,
  then every tree-like refutation of `φ` has more than `2 ^ d` leaves (at least `2 ^ (d + 1)`).
* `minWidth_le_add_log`, `two_pow_le_minLeaves`: for unsatisfiable `φ`,
  `minWidth φ ≤ k + log₂ (minLeaves φ)` and `2 ^ (minWidth φ - k) ≤ minLeaves φ`.
* Sanity checks: both systems are sound (`TreeRes.sound`, `ResW.sound`) and complete
  (`unsat_iff_exists_treeRefutes`, `unsat_iff_exists_resW`), weakening can be removed from
  narrow derivations (`ResW.exists_resN`), and the formula `x ∧ ¬x` is a worked example
  (`contra_resW`, `contra_not_resW_zero`, `contra_minWidth`).
* A toy case for the lower bound: a formula whose clauses have `k` literals of one sign has no
  refutation of width below `2 * k - 2` (`not_resW_of_sameSign`), and `noThreeEqual` is an
  unsatisfiable formula of this kind with `k = 3` (`noThreeEqual_leaves`).

## Idea of the proof

Restricting a derivation tree by `x = b` gives a derivation from `restrict φ x b` with no more
leaves (`TreeRes.restriction`), so a refutation that ends by resolving on `x` splits into
refutations of the two restrictions of `φ` with `s₁ + s₂ ≤ s` leaves (`TreeRes.split`). A width
`w` refutation of `restrict φ x b` lifts to a width `w + 1` derivation of the unit clause
`(x, !b)` from `φ` (`ResW.lift`). Resolving this unit clause against the clauses of `φ` gives
all clauses of `restrict φ x (!b)`, so a width `w + 1` refutation of that formula can be redone
from `φ` (`ResW.of_restrict`, `ResW.combine`). The theorem follows by strong induction on the
number of leaves: one of the two restricted refutations has fewer than half of the leaves and
is used with `d - 1`, the other one is used with `d`.

## What is not proved

Only the tree-like relation is proved. The relation for general (DAG-like) resolution, where
the width is bounded by `k + O(√(n log S))`, is not proved here. No width lower bound for an
interesting family of formulas is proved in this file (the last section is a toy case), so the
file gives no size lower bound of interest by itself. Tree-like resolution is a weak proof
system, and nothing here says anything about P versus NP.
-/

namespace PvsNP.ResWidth

open PvsNP.SAT

variable {V : Type} [DecidableEq V]

/-! ## Definitions -/

/-- The width of a clause: its number of distinct literals. -/
abbrev width (c : Clause V) : ℕ := c.toFinset.card

/-- Tree-like resolution derivations (with weakening) from the clauses of `φ`. The index is the
derived clause, as a finite set of literals. In a tree, a clause that is used twice has to be
derived twice. -/
inductive TreeRes (φ : CNF V) : Finset (Lit V) → Type
  | ax {c : Clause V} (h : c ∈ φ) : TreeRes φ c.toFinset
  | weaken {c c' : Finset (Lit V)} (t : TreeRes φ c) (h : c ⊆ c') : TreeRes φ c'
  | res {c d : Finset (Lit V)} (v : V) (t₁ : TreeRes φ (insert (v, true) c))
      (t₂ : TreeRes φ (insert (v, false) d)) : TreeRes φ (c ∪ d)

/-- The number of leaves of a derivation tree, that is, of uses of a clause of `φ`. -/
def TreeRes.leaves {φ : CNF V} : {c : Finset (Lit V)} → TreeRes φ c → ℕ
  | _, .ax _ => 1
  | _, .weaken t _ => t.leaves
  | _, .res _ t₁ t₂ => t₁.leaves + t₂.leaves

/-- The number of nodes of a derivation tree: one for every inference, weakenings included. -/
def TreeRes.size {φ : CNF V} : {c : Finset (Lit V)} → TreeRes φ c → ℕ
  | _, .ax _ => 1
  | _, .weaken t _ => t.size + 1
  | _, .res _ t₁ t₂ => t₁.size + t₂.size + 1

/-- `φ` has a tree-like resolution refutation with at most `s` leaves. -/
def TreeRefutes (φ : CNF V) (s : ℕ) : Prop := ∃ t : TreeRes φ ∅, t.leaves ≤ s

/-- `ResW φ w c`: the clause `c` has a resolution derivation (with weakening) from `φ` in
which every clause has width at most `w`: the clauses of `φ` that are used, the intermediate
clauses, and `c` itself. This is a `Prop`, so it does not matter whether the derivation is
written as a tree or as a DAG. -/
inductive ResW (φ : CNF V) (w : ℕ) : Finset (Lit V) → Prop
  | ax {c : Clause V} : c ∈ φ → width c ≤ w → ResW φ w c.toFinset
  | weaken {c c' : Finset (Lit V)} : ResW φ w c → c ⊆ c' → c'.card ≤ w → ResW φ w c'
  | res {c d : Finset (Lit V)} (v : V) : ResW φ w (insert (v, true) c) →
      ResW φ w (insert (v, false) d) → (c ∪ d).card ≤ w → ResW φ w (c ∪ d)

/-- Set the variable `x` to `b`: drop the clauses containing the literal `(x, b)` and delete
the literal `(x, !b)` from the others. -/
def restrict (φ : CNF V) (x : V) (b : Bool) : CNF V :=
  (φ.filter fun c => (x, b) ∉ c).map fun c => c.filter fun l => l ≠ (x, !b)

/-- The assignment `a` satisfies the set clause `c`. -/
def satSet (a : V → Bool) (c : Finset (Lit V)) : Prop := ∃ l ∈ c, a l.1 = l.2

/-! ## Basic facts -/

/-- Every derivation tree has a leaf. -/
theorem TreeRes.leaves_pos {φ : CNF V} {c : Finset (Lit V)} (t : TreeRes φ c) :
    0 < t.leaves := by
  induction t with
  | ax h => exact Nat.one_pos
  | weaken t h ih => exact ih
  | res v t₁ t₂ ih₁ ih₂ => exact Nat.add_pos_left ih₁ _

/-- A tree has at most as many leaves as nodes. -/
theorem TreeRes.leaves_le_size {φ : CNF V} {c : Finset (Lit V)} (t : TreeRes φ c) :
    t.leaves ≤ t.size := by
  induction t with
  | ax h => exact le_refl _
  | weaken t h ih => exact Nat.le_succ_of_le ih
  | res v t₁ t₂ ih₁ ih₂ => exact Nat.le_succ_of_le (Nat.add_le_add ih₁ ih₂)

/-- The width is at most the length of the list, so a bound on the lengths of the clauses of
`φ` (as in `SAT.width_toCNF`) can be used as the width hypothesis of the theorems below. -/
theorem width_le_length (c : Clause V) : width c ≤ c.length :=
  List.toFinset_card_le c

/-- A clause derived in width `w` has width at most `w`. -/
theorem ResW.card_le {φ : CNF V} {w : ℕ} {c : Finset (Lit V)} (h : ResW φ w c) :
    c.card ≤ w := by
  cases h with
  | ax _ hw => exact hw
  | weaken _ _ hw => exact hw
  | res _ _ _ hw => exact hw

/-- A derivation of width `w` is a derivation of any larger width. -/
theorem ResW.mono {φ : CNF V} {w w' : ℕ} {c : Finset (Lit V)} (h : ResW φ w c) (hw : w ≤ w') :
    ResW φ w' c := by
  induction h with
  | ax hc hc' => exact ResW.ax hc (hc'.trans hw)
  | weaken _ hsub hc ih => exact ResW.weaken ih hsub (hc.trans hw)
  | res v _ _ hc ih₁ ih₂ => exact ResW.res v ih₁ ih₂ (hc.trans hw)

/-- Resolution on a literal of either sign. -/
theorem ResW.res' {φ : CNF V} {w : ℕ} {c d : Finset (Lit V)} (v : V) (b : Bool)
    (h₁ : ResW φ w (insert (v, b) c)) (h₂ : ResW φ w (insert (v, !b) d))
    (hw : (c ∪ d).card ≤ w) : ResW φ w (c ∪ d) := by
  cases b
  · rw [Finset.union_comm] at hw ⊢
    exact ResW.res v h₂ h₁ hw
  · exact ResW.res v h₁ h₂ hw

/-- A width-bounded derivation can be unfolded into a tree. -/
theorem ResW.toTree {φ : CNF V} {w : ℕ} {c : Finset (Lit V)} (h : ResW φ w c) :
    Nonempty (TreeRes φ c) := by
  induction h with
  | ax hc _ => exact ⟨TreeRes.ax hc⟩
  | weaken _ hsub _ ih => exact ih.elim fun t => ⟨t.weaken hsub⟩
  | res v _ _ _ ih₁ ih₂ =>
    exact ih₁.elim fun t₁ => ih₂.elim fun t₂ => ⟨TreeRes.res v t₁ t₂⟩

/-! ## Soundness -/

/-- A list clause and its set of literals are satisfied by the same assignments. -/
theorem satSet_toFinset (a : V → Bool) (c : Clause V) :
    satSet a c.toFinset ↔ satClause a c := by
  simp [satSet, satClause]

/-- **Soundness of tree-like derivations.** Every assignment that satisfies `φ` satisfies
every derived clause. -/
theorem TreeRes.sound {φ : CNF V} {c : Finset (Lit V)} (t : TreeRes φ c) (a : V → Bool)
    (ha : satCNF a φ) : satSet a c := by
  induction t with
  | ax h => exact (satSet_toFinset a _).mpr (ha _ h)
  | weaken t h ih =>
    obtain ⟨l, hl, hal⟩ := ih
    exact ⟨l, h hl, hal⟩
  | res v t₁ t₂ ih₁ ih₂ =>
    obtain ⟨l₁, hl₁, hal₁⟩ := ih₁
    obtain ⟨l₂, hl₂, hal₂⟩ := ih₂
    rcases Finset.mem_insert.mp hl₁ with h₁ | h₁
    · rcases Finset.mem_insert.mp hl₂ with h₂ | h₂
      · rw [h₁] at hal₁
        rw [h₂] at hal₂
        have e₁ : a v = true := hal₁
        have e₂ : a v = false := hal₂
        rw [e₁] at e₂
        cases e₂
      · exact ⟨l₂, Finset.mem_union_right _ h₂, hal₂⟩
    · exact ⟨l₁, Finset.mem_union_left _ h₁, hal₁⟩

/-- **Soundness of width-bounded derivations.** -/
theorem ResW.sound {φ : CNF V} {w : ℕ} {c : Finset (Lit V)} (h : ResW φ w c) (a : V → Bool)
    (ha : satCNF a φ) : satSet a c :=
  h.toTree.elim fun t => t.sound a ha

omit [DecidableEq V] in
/-- No assignment satisfies the empty clause. -/
theorem not_satSet_empty (a : V → Bool) : ¬ satSet a ∅ := by
  rintro ⟨l, hl, -⟩
  simp at hl

/-- A formula with a tree-like refutation is unsatisfiable. -/
theorem TreeRefutes.unsat {φ : CNF V} {s : ℕ} (h : TreeRefutes φ s) : ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  obtain ⟨t, -⟩ := h
  exact not_satSet_empty a (t.sound a ha)

/-- A formula with a width-bounded refutation is unsatisfiable. -/
theorem ResW.unsat {φ : CNF V} {w : ℕ} (h : ResW φ w ∅) : ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  exact not_satSet_empty a (h.sound a ha)

/-! ## Restriction of formulas and of derivation trees -/

/-- The clauses of the restricted formula. -/
theorem mem_restrict {φ : CNF V} {x : V} {b : Bool} {c : Clause V} :
    c ∈ restrict φ x b ↔
      ∃ c0 ∈ φ, (x, b) ∉ c0 ∧ c = c0.filter fun l => l ≠ (x, !b) := by
  simp only [restrict, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c0, ⟨h1, h2⟩, rfl⟩
    exact ⟨c0, h1, h2, rfl⟩
  · rintro ⟨c0, h1, h2, rfl⟩
    exact ⟨c0, ⟨h1, h2⟩, rfl⟩

/-- Deleting a literal from a list clause erases it from its set of literals. -/
theorem toFinset_filter_ne (c : Clause V) (l : Lit V) :
    (c.filter fun l' => l' ≠ l).toFinset = c.toFinset.erase l := by
  ext l'
  simp [and_comm]

/-- Restriction does not increase the width of the formula. -/
theorem width_restrict {φ : CNF V} {k : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k) (x : V) (b : Bool) :
    ∀ c ∈ restrict φ x b, width c ≤ k := by
  intro c hc
  obtain ⟨c0, hc0, -, rfl⟩ := mem_restrict.mp hc
  unfold width
  rw [toFinset_filter_ne]
  exact (Finset.card_erase_le).trans (hφ c0 hc0)

/-- **Restriction of derivations.** Restricting a tree-like derivation of `c` by `x = b` gives
a derivation of `c` minus the falsified literal from the restricted formula, with no more
leaves, unless `c` contains the literal `(x, b)` and is satisfied by the restriction. -/
theorem TreeRes.restriction {φ : CNF V} {c : Finset (Lit V)} (t : TreeRes φ c) (x : V)
    (b : Bool) :
    (x, b) ∈ c ∨
      ∃ t' : TreeRes (restrict φ x b) (c.erase (x, !b)), t'.leaves ≤ t.leaves := by
  induction t with
  | @ax c0 h =>
    by_cases hx : (x, b) ∈ c0
    · exact Or.inl (List.mem_toFinset.mpr hx)
    · right
      have hmem : (c0.filter fun l => l ≠ (x, !b)) ∈ restrict φ x b :=
        mem_restrict.mpr ⟨c0, h, hx, rfl⟩
      rw [← toFinset_filter_ne]
      exact ⟨TreeRes.ax hmem, le_refl _⟩
  | @weaken c c' t h ih =>
    rcases ih with h1 | ⟨t', ht'⟩
    · exact Or.inl (h h1)
    · exact Or.inr ⟨t'.weaken (Finset.erase_subset_erase _ h), ht'⟩
  | @res c d v t₁ t₂ ih₁ ih₂ =>
    by_cases hv : v = x
    · subst hv
      cases b
      · rcases ih₁ with h1 | ⟨t', ht'⟩
        · left
          simp only [Finset.mem_insert, Prod.mk.injEq, Bool.false_eq_true, and_false,
            false_or] at h1
          exact Finset.mem_union_left _ h1
        · right
          have e : (insert (v, true) c).erase (v, !false) ⊆ (c ∪ d).erase (v, !false) := by
            intro l hl
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union] at hl ⊢
            tauto
          exact ⟨t'.weaken e, ht'.trans (Nat.le_add_right _ _)⟩
      · rcases ih₂ with h1 | ⟨t', ht'⟩
        · left
          simp only [Finset.mem_insert, Prod.mk.injEq, Bool.true_eq_false, and_false,
            false_or] at h1
          exact Finset.mem_union_right _ h1
        · right
          have e : (insert (v, false) d).erase (v, !true) ⊆ (c ∪ d).erase (v, !true) := by
            intro l hl
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union] at hl ⊢
            tauto
          exact ⟨t'.weaken e, ht'.trans (Nat.le_add_left _ _)⟩
    · have hne : ∀ b' : Bool, (x, b) ≠ (v, b') := fun b' h => hv (congrArg Prod.fst h).symm
      rcases ih₁ with h1 | ⟨t₁', ht₁'⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_of_mem_insert_of_ne h1 (hne true)))
      rcases ih₂ with h2 | ⟨t₂', ht₂'⟩
      · exact Or.inl
          (Finset.mem_union_right _ (Finset.mem_of_mem_insert_of_ne h2 (hne false)))
      right
      have e₁ : (insert (v, true) c).erase (x, !b) ⊆ insert (v, true) (c.erase (x, !b)) := by
        intro l hl
        simp only [Finset.mem_erase, Finset.mem_insert] at hl ⊢
        tauto
      have e₂ :
          (insert (v, false) d).erase (x, !b) ⊆ insert (v, false) (d.erase (x, !b)) := by
        intro l hl
        simp only [Finset.mem_erase, Finset.mem_insert] at hl ⊢
        tauto
      have e₃ : c.erase (x, !b) ∪ d.erase (x, !b) ⊆ (c ∪ d).erase (x, !b) := by
        intro l hl
        simp only [Finset.mem_erase, Finset.mem_union] at hl ⊢
        tauto
      exact ⟨(TreeRes.res v (t₁'.weaken e₁) (t₂'.weaken e₂)).weaken e₃,
        Nat.add_le_add ht₁' ht₂'⟩

/-- A tree-like refutation either uses an empty clause of `φ` or ends, up to weakenings of the
empty clause, with a resolution of two unit clauses. -/
theorem TreeRes.inv_empty {φ : CNF V} {c : Finset (Lit V)} (t : TreeRes φ c) (hc : c = ∅) :
    [] ∈ φ ∨ ∃ (x : V) (t₁ : TreeRes φ {(x, true)}) (t₂ : TreeRes φ {(x, false)}),
      t₁.leaves + t₂.leaves ≤ t.leaves := by
  induction t with
  | @ax c0 h =>
    left
    rw [List.toFinset_eq_empty_iff] at hc
    rwa [hc] at h
  | @weaken c c' t h ih =>
    subst hc
    exact ih (Finset.subset_empty.mp h)
  | @res c d v t₁ t₂ _ _ =>
    right
    obtain ⟨hc', hd'⟩ := Finset.union_eq_empty.mp hc
    subst hc'
    subst hd'
    exact ⟨v, t₁.weaken (by simp), t₂.weaken (by simp), le_refl _⟩

/-- **Splitting a refutation.** A tree-like refutation of `φ` that does not just use an empty
clause of `φ` ends by resolving on some variable `x`, and restricting its two subtrees gives
refutations of `φ` with `x = false` and with `x = true` that have together no more leaves. -/
theorem TreeRes.split {φ : CNF V} (t : TreeRes φ ∅) :
    [] ∈ φ ∨ ∃ (x : V) (r₁ : TreeRes (restrict φ x false) ∅)
      (r₂ : TreeRes (restrict φ x true) ∅), r₁.leaves + r₂.leaves ≤ t.leaves := by
  rcases t.inv_empty rfl with h | ⟨x, t₁, t₂, hle⟩
  · exact Or.inl h
  · right
    obtain ⟨r₁, hr₁⟩ : ∃ r : TreeRes (restrict φ x false) ∅, r.leaves ≤ t₁.leaves := by
      rcases t₁.restriction x false with h | ⟨r, hr⟩
      · simp at h
      · have e : ({(x, true)} : Finset (Lit V)).erase (x, !false) ⊆ ∅ := by simp
        exact ⟨r.weaken e, hr⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r : TreeRes (restrict φ x true) ∅, r.leaves ≤ t₂.leaves := by
      rcases t₂.restriction x true with h | ⟨r, hr⟩
      · simp at h
      · have e : ({(x, false)} : Finset (Lit V)).erase (x, !true) ⊆ ∅ := by simp
        exact ⟨r.weaken e, hr⟩
    exact ⟨x, r₁, r₂, (Nat.add_le_add hr₁ hr₂).trans hle⟩

/-! ## Lifting narrow derivations from a restriction -/

/-- **Lifting.** A width `w` derivation of `c` from the restricted formula gives a width
`w + 1` derivation from `φ` of `c` plus the literal falsified by the restriction. -/
theorem ResW.lift {φ : CNF V} {x : V} {b : Bool} {w : ℕ} {c : Finset (Lit V)}
    (h : ResW (restrict φ x b) w c) : ResW φ (w + 1) (insert (x, !b) c) := by
  induction h with
  | @ax c' hc hw =>
    obtain ⟨c0, hc0, -, rfl⟩ := mem_restrict.mp hc
    unfold width at hw
    rw [toFinset_filter_ne] at hw ⊢
    have hsub : c0.toFinset ⊆ insert (x, !b) (c0.toFinset.erase (x, !b)) :=
      Finset.insert_erase_subset _ _
    have hcard : (insert (x, !b) (c0.toFinset.erase (x, !b))).card ≤ w + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hw)
    exact ResW.weaken (ResW.ax hc0 ((Finset.card_le_card hsub).trans hcard)) hsub hcard
  | @weaken c c' _ hsub hw ih =>
    exact ResW.weaken ih (Finset.insert_subset_insert _ hsub)
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hw))
  | @res c d v _ _ hw ih₁ ih₂ =>
    rw [Finset.insert_comm] at ih₁ ih₂
    rw [Finset.insert_union_distrib]
    refine ResW.res v ih₁ ih₂ ?_
    rw [← Finset.insert_union_distrib]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hw)

/-- If the unit clause `(x, b)` is derivable in width `w` and the clauses of `φ` have width at
most `w`, then every width `w` derivation from `φ` restricted by `x = b` can be redone from
`φ`: resolving the unit clause against a clause of `φ` gives its restriction. -/
theorem ResW.of_restrict {φ : CNF V} {x : V} {b : Bool} {w : ℕ}
    (hφ : ∀ c ∈ φ, width c ≤ w) (hu : ResW φ w {(x, b)}) {c : Finset (Lit V)}
    (h : ResW (restrict φ x b) w c) : ResW φ w c := by
  induction h with
  | @ax c' hc hw =>
    obtain ⟨c0, hc0, -, rfl⟩ := mem_restrict.mp hc
    unfold width at hw
    rw [toFinset_filter_ne] at hw ⊢
    by_cases hx : (x, !b) ∈ c0.toFinset
    · have h₁ : ResW φ w (insert (x, !b) (c0.toFinset.erase (x, !b))) := by
        rw [Finset.insert_erase hx]
        exact ResW.ax hc0 (hφ c0 hc0)
      have h₂ : ResW φ w (insert (x, !!b) ∅) := by
        simpa using hu
      have := ResW.res' x (!b) h₁ h₂ (by simpa using hw)
      simpa using this
    · rw [Finset.erase_eq_of_notMem hx] at hw ⊢
      exact ResW.ax hc0 hw
  | weaken _ hsub hw ih => exact ResW.weaken ih hsub hw
  | res v _ _ hw ih₁ ih₂ => exact ResW.res v ih₁ ih₂ hw

/-- **Combination.** A width `w` refutation of `φ` restricted by `x = b` and a width `w + 1`
refutation of `φ` restricted by `x = !b` combine to a width `w + 1` refutation of `φ`,
provided the clauses of `φ` have width at most `w + 1`. -/
theorem ResW.combine {φ : CNF V} {x : V} {b : Bool} {w : ℕ}
    (hφ : ∀ c ∈ φ, width c ≤ w + 1) (h₁ : ResW (restrict φ x b) w ∅)
    (h₂ : ResW (restrict φ x (!b)) (w + 1) ∅) : ResW φ (w + 1) ∅ :=
  ResW.of_restrict hφ (by simpa using h₁.lift) h₂

/-! ## The size-width relation -/

/-- The induction behind the size-width relation: strong induction on the number of leaves,
for all formulas and all `d` at once. -/
theorem resW_of_tree_aux : ∀ (s : ℕ) (φ : CNF V) (k d : ℕ), (∀ c ∈ φ, width c ≤ k) →
    ∀ t : TreeRes φ ∅, t.leaves = s → s < 2 ^ (d + 1) → ResW φ (k + d) ∅ := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro φ k d hφ t hts hsd
    rcases t.split with h | ⟨x, r₁, r₂, hle⟩
    · exact ResW.ax (c := []) h (by simp [width])
    · have p₁ := r₁.leaves_pos
      have p₂ := r₂.leaves_pos
      cases d with
      | zero =>
        have hs2 : s < 2 := by simpa using hsd
        omega
      | succ d =>
        obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (d + 1) := ⟨_, rfl⟩
        have hpow : 2 ^ (d + 1 + 1) = P + P := by rw [hP]; ring
        rw [hpow] at hsd
        have hk : ∀ c ∈ φ, width c ≤ k + d + 1 := fun c hc => (hφ c hc).trans (by omega)
        by_cases hcase : r₁.leaves < P
        · have a₁ := ih r₁.leaves (by omega) (restrict φ x false) k d
            (width_restrict hφ x false) r₁ rfl (by rw [← hP]; exact hcase)
          have a₂ := ih r₂.leaves (by omega) (restrict φ x true) k (d + 1)
            (width_restrict hφ x true) r₂ rfl (by rw [hpow]; omega)
          exact ResW.combine (b := false) hk a₁ a₂
        · have a₂ := ih r₂.leaves (by omega) (restrict φ x true) k d
            (width_restrict hφ x true) r₂ rfl (by rw [← hP]; omega)
          have a₁ := ih r₁.leaves (by omega) (restrict φ x false) k (d + 1)
            (width_restrict hφ x false) r₁ rfl (by rw [hpow]; omega)
          exact ResW.combine (b := true) hk a₂ a₁

/-- **Short tree-like proofs are narrow**, sharp form. If all clauses of `φ` have width at
most `k` and `t` is a tree-like refutation of `φ` with fewer than `2 ^ (d + 1)` leaves, then
`φ` has a resolution refutation of width at most `k + d`. -/
theorem resW_of_leaves_lt {φ : CNF V} {k d : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k) (t : TreeRes φ ∅)
    (ht : t.leaves < 2 ^ (d + 1)) : ResW φ (k + d) ∅ :=
  resW_of_tree_aux t.leaves φ k d hφ t rfl ht

/-- **Short tree-like proofs are narrow** (Ben-Sasson and Wigderson, tree-like case). If all
clauses of `φ` have width at most `k` and `φ` has a tree-like resolution refutation with at
most `2 ^ d` leaves, then `φ` has a resolution refutation of width at most `k + d`. -/
theorem resW_of_treeRefutes {φ : CNF V} {s k d : ℕ} (h : TreeRefutes φ s) (hs : s ≤ 2 ^ d)
    (hφ : ∀ c ∈ φ, width c ≤ k) : ResW φ (k + d) ∅ := by
  obtain ⟨t, ht⟩ := h
  exact resW_of_leaves_lt hφ t
    ((ht.trans hs).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self d)))

/-- The same with the logarithm written out: a tree-like refutation with `S` leaves gives a
refutation of width at most `k + ⌊log₂ S⌋`. -/
theorem resW_log_leaves {φ : CNF V} {k : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k) (t : TreeRes φ ∅) :
    ResW φ (k + Nat.log 2 t.leaves) ∅ :=
  resW_of_leaves_lt hφ t (Nat.lt_pow_succ_log_self one_lt_two _)

/-- The same for the number of nodes of the tree, the usual measure of size. -/
theorem resW_log_size {φ : CNF V} {k : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k) (t : TreeRes φ ∅) :
    ResW φ (k + Nat.log 2 t.size) ∅ :=
  (resW_log_leaves hφ t).mono (Nat.add_le_add_left (Nat.log_mono_right t.leaves_le_size) k)

/-- **Width lower bounds give tree-like size lower bounds**, sharp form. If the clauses of `φ`
have width at most `k` and `φ` has no refutation of width `k + d`, then every tree-like
refutation of `φ` has at least `2 ^ (d + 1)` leaves. -/
theorem two_pow_succ_le_leaves {φ : CNF V} {k d : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k)
    (hw : ¬ ResW φ (k + d) ∅) (t : TreeRes φ ∅) : 2 ^ (d + 1) ≤ t.leaves := by
  by_contra hlt
  exact hw (resW_of_leaves_lt hφ t (not_le.mp hlt))

/-- **Width lower bounds give tree-like size lower bounds.** If the clauses of `φ` have width
at most `k` and `φ` has no refutation of width `k + d`, then every tree-like refutation of `φ`
has more than `2 ^ d` leaves. -/
theorem leaves_gt_of_not_resW {φ : CNF V} {k d : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k)
    (hw : ¬ ResW φ (k + d) ∅) (t : TreeRes φ ∅) : 2 ^ d < t.leaves :=
  (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self d)).trans_le
    (two_pow_succ_le_leaves hφ hw t)

/-- The same lower bound for the number of nodes. -/
theorem size_gt_of_not_resW {φ : CNF V} {k d : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k)
    (hw : ¬ ResW φ (k + d) ∅) (t : TreeRes φ ∅) : 2 ^ d < t.size :=
  (leaves_gt_of_not_resW hφ hw t).trans_le t.leaves_le_size

/-- The lower bound in terms of `TreeRefutes`. -/
theorem not_treeRefutes_of_not_resW {φ : CNF V} {k d : ℕ} (hφ : ∀ c ∈ φ, width c ≤ k)
    (hw : ¬ ResW φ (k + d) ∅) : ¬ TreeRefutes φ (2 ^ d) :=
  fun h => hw (resW_of_treeRefutes h (le_refl _) hφ)

/-! ## Weakening is not needed in narrow refutations -/

/-- Width-bounded resolution without weakening: the resolved literals are removed from the
premises, and nothing else is added to the conclusion. -/
inductive ResN (φ : CNF V) (w : ℕ) : Finset (Lit V) → Prop
  | ax {c : Clause V} : c ∈ φ → width c ≤ w → ResN φ w c.toFinset
  | res {c d : Finset (Lit V)} (v : V) : (v, true) ∉ c → (v, false) ∉ d →
      ResN φ w (insert (v, true) c) → ResN φ w (insert (v, false) d) →
      (c ∪ d).card ≤ w → ResN φ w (c ∪ d)

/-- A derivation without weakening is a derivation. -/
theorem ResN.toResW {φ : CNF V} {w : ℕ} {c : Finset (Lit V)} (h : ResN φ w c) :
    ResW φ w c := by
  induction h with
  | ax hc hw => exact ResW.ax hc hw
  | res v _ _ _ _ hw ih₁ ih₂ => exact ResW.res v ih₁ ih₂ hw

/-- **Weakening elimination.** A width `w` derivation of `c` with weakening gives a width `w`
derivation without weakening of a subclause of `c`. -/
theorem ResW.exists_resN {φ : CNF V} {w : ℕ} {c : Finset (Lit V)} (h : ResW φ w c) :
    ∃ c' ⊆ c, ResN φ w c' := by
  induction h with
  | ax hc hw => exact ⟨_, Finset.Subset.refl _, ResN.ax hc hw⟩
  | weaken _ hsub _ ih =>
    obtain ⟨c'', hsub', h'⟩ := ih
    exact ⟨c'', hsub'.trans hsub, h'⟩
  | @res c d v _ _ hw ih₁ ih₂ =>
    obtain ⟨a, ha, h₁⟩ := ih₁
    obtain ⟨e, he, h₂⟩ := ih₂
    by_cases m₁ : (v, true) ∈ a
    · by_cases m₂ : (v, false) ∈ e
      · have s₁ : a.erase (v, true) ⊆ c := by
          rw [← Finset.subset_insert_iff]
          exact ha
        have s₂ : e.erase (v, false) ⊆ d := by
          rw [← Finset.subset_insert_iff]
          exact he
        have hsub : a.erase (v, true) ∪ e.erase (v, false) ⊆ c ∪ d :=
          Finset.union_subset_union s₁ s₂
        rw [← Finset.insert_erase m₁] at h₁
        rw [← Finset.insert_erase m₂] at h₂
        exact ⟨_, hsub, ResN.res v (Finset.notMem_erase _ _) (Finset.notMem_erase _ _) h₁ h₂
          ((Finset.card_le_card hsub).trans hw)⟩
      · exact ⟨e, ((Finset.subset_insert_iff_of_notMem m₂).mp he).trans
          Finset.subset_union_right, h₂⟩
    · exact ⟨a, ((Finset.subset_insert_iff_of_notMem m₁).mp ha).trans
        Finset.subset_union_left, h₁⟩

/-- Refutations of width `w` exist with weakening exactly when they exist without it. -/
theorem resW_empty_iff_resN {φ : CNF V} {w : ℕ} : ResW φ w ∅ ↔ ResN φ w ∅ := by
  refine ⟨fun h => ?_, ResN.toResW⟩
  obtain ⟨c', hsub, h'⟩ := h.exists_resN
  rwa [Finset.subset_empty.mp hsub] at h'

/-- **Short tree-like proofs are narrow**, with a narrow refutation that does not use
weakening. -/
theorem resN_of_treeRefutes {φ : CNF V} {s k d : ℕ} (h : TreeRefutes φ s) (hs : s ≤ 2 ^ d)
    (hφ : ∀ c ∈ φ, width c ≤ k) : ResN φ (k + d) ∅ :=
  resW_empty_iff_resN.mp (resW_of_treeRefutes h hs hφ)

/-! ## Completeness, and the relation between the least width and the least size -/

omit [DecidableEq V] in
/-- A literal on the variable `v` is `(v, b)` or `(v, !b)`. -/
theorem lit_cases {l : Lit V} {v : V} (b : Bool) (hv : l.1 = v) :
    l = (v, b) ∨ l = (v, !b) := by
  obtain ⟨u, s⟩ := l
  simp only at hv
  subst hv
  cases s <;> cases b <;> simp

/-- A satisfying assignment of a restriction of `φ` gives one of `φ`. -/
theorem restrict_sat {φ : CNF V} {v : V} {b : Bool} (h : Satisfiable (restrict φ v b)) :
    Satisfiable φ := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Function.update a v b, fun c0 hc0 => ?_⟩
  by_cases hvb : (v, b) ∈ c0
  · exact ⟨(v, b), hvb, by simp⟩
  · obtain ⟨l, hl, hal⟩ := ha _ (mem_restrict.mpr ⟨c0, hc0, hvb, rfl⟩)
    rw [List.mem_filter] at hl
    have hne : l ≠ (v, !b) := of_decide_eq_true hl.2
    have hlv : l.1 ≠ v := by
      intro hv
      rcases lit_cases b hv with h | h
      · rw [h] at hl
        exact hvb hl.1
      · exact hne h
    exact ⟨l, hl.1, by rw [Function.update_of_ne hlv]; exact hal⟩

/-- The restricted variable does not occur in the restricted formula. -/
theorem restrict_vars {φ : CNF V} {v : V} {b : Bool} {vs : List V}
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ v :: vs) :
    ∀ c ∈ restrict φ v b, ∀ l ∈ c, l.1 ∈ vs := by
  intro c hc l hl
  obtain ⟨c0, hc0, hvb, rfl⟩ := mem_restrict.mp hc
  rw [List.mem_filter] at hl
  have hne : l ≠ (v, !b) := of_decide_eq_true hl.2
  rcases List.mem_cons.mp (hvs c0 hc0 l hl.1) with hv | hv
  · exfalso
    rcases lit_cases b hv with h | h
    · rw [h] at hl
      exact hvb hl.1
    · exact hne h
  · exact hv

/-- Completeness by induction on a list of variables that contains those of `φ`. -/
theorem exists_resW_of_unsat_aux : ∀ (vs : List V) (φ : CNF V),
    (∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ vs) → ¬ Satisfiable φ → ∃ w, ResW φ w ∅ := by
  intro vs
  induction vs with
  | nil =>
    intro φ hvs hunsat
    by_cases hne : ∃ cl, cl ∈ φ
    · obtain ⟨cl, hcl⟩ := hne
      have hnil : cl = [] := by
        cases cl with
        | nil => rfl
        | cons l ls => exact absurd (hvs _ hcl l (by simp)) (by simp)
      rw [hnil] at hcl
      exact ⟨0, ResW.ax (c := []) hcl (by simp [width])⟩
    · exact absurd ⟨fun _ => false, fun cl hcl => absurd ⟨cl, hcl⟩ hne⟩ hunsat
  | cons v vs ih =>
    intro φ hvs hunsat
    obtain ⟨w₁, h₁⟩ :=
      ih (restrict φ v true) (restrict_vars hvs) fun h => hunsat (restrict_sat h)
    obtain ⟨w₂, h₂⟩ :=
      ih (restrict φ v false) (restrict_vars hvs) fun h => hunsat (restrict_sat h)
    have h₁' : ResW φ (max w₁ w₂ + 1) (insert (v, false) ∅) :=
      h₁.lift.mono (Nat.succ_le_succ (le_max_left _ _))
    have h₂' : ResW φ (max w₁ w₂ + 1) (insert (v, true) ∅) :=
      h₂.lift.mono (Nat.succ_le_succ (le_max_right _ _))
    exact ⟨max w₁ w₂ + 1, by simpa using ResW.res v h₂' h₁' (by simp)⟩

/-- **Completeness.** An unsatisfiable formula has a resolution refutation of some width. -/
theorem exists_resW_of_unsat (φ : CNF V) (h : ¬ Satisfiable φ) : ∃ w, ResW φ w ∅ :=
  exists_resW_of_unsat_aux (φ.flatMap fun cl => cl.map Prod.fst) φ
    (fun cl hcl l hl => List.mem_flatMap.mpr ⟨cl, hcl, List.mem_map.mpr ⟨l, hl, rfl⟩⟩) h

/-- Width-bounded resolution is sound and complete. -/
theorem unsat_iff_exists_resW (φ : CNF V) : ¬ Satisfiable φ ↔ ∃ w, ResW φ w ∅ :=
  ⟨exists_resW_of_unsat φ, fun ⟨_, h⟩ => h.unsat⟩

/-- Tree-like resolution is sound and complete. -/
theorem unsat_iff_exists_treeRefutes (φ : CNF V) :
    ¬ Satisfiable φ ↔ ∃ s, TreeRefutes φ s := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.unsat⟩
  obtain ⟨w, hw⟩ := exists_resW_of_unsat φ h
  exact hw.toTree.elim fun t => ⟨t.leaves, t, le_refl _⟩

/-- The least width of a resolution refutation of `φ` (and `0` if `φ` is satisfiable). -/
noncomputable def minWidth (φ : CNF V) : ℕ := sInf {w | ResW φ w ∅}

/-- The least number of leaves of a tree-like resolution refutation of `φ` (and `0` if `φ` is
satisfiable). -/
noncomputable def minLeaves (φ : CNF V) : ℕ := sInf {s | TreeRefutes φ s}

/-- An unsatisfiable formula has a refutation of width `minWidth φ`. -/
theorem resW_minWidth {φ : CNF V} (h : ¬ Satisfiable φ) : ResW φ (minWidth φ) ∅ :=
  Nat.sInf_mem (s := {w | ResW φ w ∅}) (exists_resW_of_unsat φ h)

/-- No refutation is narrower than `minWidth φ`. -/
theorem minWidth_le {φ : CNF V} {w : ℕ} (h : ResW φ w ∅) : minWidth φ ≤ w :=
  Nat.sInf_le (s := {w | ResW φ w ∅}) h

/-- An unsatisfiable formula has a tree-like refutation with `minLeaves φ` leaves. -/
theorem treeRefutes_minLeaves {φ : CNF V} (h : ¬ Satisfiable φ) :
    TreeRefutes φ (minLeaves φ) :=
  Nat.sInf_mem (s := {s | TreeRefutes φ s}) ((unsat_iff_exists_treeRefutes φ).mp h)

/-- No tree-like refutation has fewer leaves than `minLeaves φ`. -/
theorem minLeaves_le {φ : CNF V} (t : TreeRes φ ∅) : minLeaves φ ≤ t.leaves :=
  Nat.sInf_le (s := {s | TreeRefutes φ s}) ⟨t, le_refl _⟩

/-- **The size-width relation for tree-like resolution**, in terms of the two measures: if
`φ` is unsatisfiable and its clauses have width at most `k`, then
`minWidth φ ≤ k + ⌊log₂ (minLeaves φ)⌋`. -/
theorem minWidth_le_add_log {φ : CNF V} {k : ℕ} (hunsat : ¬ Satisfiable φ)
    (hφ : ∀ c ∈ φ, width c ≤ k) : minWidth φ ≤ k + Nat.log 2 (minLeaves φ) := by
  obtain ⟨t, ht⟩ := treeRefutes_minLeaves hunsat
  exact minWidth_le
    ((resW_log_leaves hφ t).mono (Nat.add_le_add_left (Nat.log_mono_right ht) k))

/-- **Tree-like size is exponential in the width**: if `φ` is unsatisfiable and its clauses
have width at most `k`, then every tree-like refutation of `φ` has at least
`2 ^ (minWidth φ - k)` leaves. -/
theorem two_pow_le_minLeaves {φ : CNF V} {k : ℕ} (hunsat : ¬ Satisfiable φ)
    (hφ : ∀ c ∈ φ, width c ≤ k) : 2 ^ (minWidth φ - k) ≤ minLeaves φ := by
  have h := minWidth_le_add_log hunsat hφ
  obtain ⟨t, ht⟩ := treeRefutes_minLeaves hunsat
  have hpos : minLeaves φ ≠ 0 := Nat.pos_iff_ne_zero.mp (t.leaves_pos.trans_le ht)
  calc 2 ^ (minWidth φ - k) ≤ 2 ^ Nat.log 2 (minLeaves φ) :=
        Nat.pow_le_pow_right two_pos (Nat.sub_le_iff_le_add'.mpr h)
    _ ≤ minLeaves φ := Nat.pow_log_le_self 2 hpos

/-! ## A small example -/

/-- The contradiction `x ∧ ¬x` as a CNF with two unit clauses. -/
def contra (v : V) : CNF V := [[(v, true)], [(v, false)]]

/-- The refutation of `contra v` with two leaves: resolve the two unit clauses. -/
def contraTree (v : V) : TreeRes (contra v) ∅ :=
  (TreeRes.res (c := ∅) (d := ∅) v
    ((TreeRes.ax (c := [(v, true)]) (by simp [contra])).weaken (by simp))
    ((TreeRes.ax (c := [(v, false)]) (by simp [contra])).weaken (by simp))).weaken (by simp)

/-- The refutation `contraTree v` has two leaves. -/
theorem contraTree_leaves (v : V) : (contraTree v).leaves = 2 := rfl

/-- `contra v` has a tree-like refutation with two leaves. -/
theorem contra_treeRefutes (v : V) : TreeRefutes (contra v) 2 :=
  ⟨contraTree v, le_of_eq rfl⟩

/-- The clauses of `contra v` have width `1`. -/
theorem contra_width (v : V) : ∀ c ∈ contra v, width c ≤ 1 := by
  simp [contra, width]

/-- The hypotheses of `resW_of_treeRefutes` hold for `contra v` with `k = 1` and `d = 1`, so
it has a refutation of width `2`. -/
theorem contra_resW (v : V) : ResW (contra v) 2 ∅ :=
  resW_of_treeRefutes (k := 1) (d := 1) (contra_treeRefutes v) (by norm_num) (contra_width v)

/-- `contra v` is unsatisfiable. -/
theorem contra_unsat (v : V) : ¬ Satisfiable (contra v) := (contra_treeRefutes v).unsat

/-- The width bound is a real restriction: nothing can be derived from `contra v` in width
`0`, because its two clauses have width `1`. -/
theorem contra_not_resW_zero (v : V) (c : Finset (Lit V)) : ¬ ResW (contra v) 0 c := by
  intro h
  induction h with
  | ax hc hw =>
    simp only [contra, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [width] at hw
  | weaken _ _ _ ih => exact ih
  | res _ _ _ _ ih _ => exact ih

/-- For `contra v` the least width of a refutation is exactly `1`. -/
theorem contra_minWidth (v : V) : minWidth (contra v) = 1 := by
  apply le_antisymm
  · refine minWidth_le ?_
    have h₁ : ResW (contra v) 1 (insert (v, true) ∅) :=
      ResW.weaken (ResW.ax (c := [(v, true)]) (by simp [contra]) (by simp [width]))
        (by simp) (by simp)
    have h₂ : ResW (contra v) 1 (insert (v, false) ∅) :=
      ResW.weaken (ResW.ax (c := [(v, false)]) (by simp [contra]) (by simp [width]))
        (by simp) (by simp)
    simpa using ResW.res v h₁ h₂ (by simp)
  · by_contra hlt
    have h0 : minWidth (contra v) = 0 := by omega
    exact contra_not_resW_zero v ∅ (h0 ▸ resW_minWidth (contra_unsat v))

/-! ## A toy case where the width hypothesis of the lower bound holds

The lower bound `leaves_gt_of_not_resW` needs a formula with no narrow refutation. Formulas in
which every clause has `k` literals of one sign are an easy source: resolving a positive clause
with a negative clause leaves `2 * k - 2` literals. The resulting size bound `2 ^ (k - 2)` is
weaker than the bound `2 ^ k` that a count of falsified assignments gives for such formulas
(not proved here). So this section only checks that the hypotheses of the lower bound can be
met by an unsatisfiable formula; it is not a lower bound of interest. -/

/-- If every clause of `φ` has at least `k` distinct literals, all of the same sign, then `φ`
has no refutation of width `w` when `w + 2 < 2 * k`. A clause derived in such a width always
contains a clause of `φ`, because resolving a positive clause of `φ` with a negative one
leaves at least `2 * k - 2` literals. -/
theorem not_resW_of_sameSign {φ : CNF V} {k w : ℕ}
    (hφ : ∀ c ∈ φ, k ≤ width c ∧ ∃ s : Bool, ∀ l ∈ c, l.2 = s) (hw : w + 2 < 2 * k) :
    ¬ ResW φ w ∅ := by
  have key : ∀ c : Finset (Lit V), ResW φ w c → ∃ c0 ∈ φ, c0.toFinset ⊆ c := by
    intro c h
    induction h with
    | @ax c hc _ => exact ⟨c, hc, Finset.Subset.refl _⟩
    | weaken _ hsub _ ih =>
      obtain ⟨c0, hc0, h0⟩ := ih
      exact ⟨c0, hc0, h0.trans hsub⟩
    | @res c d v _ _ hcard ih₁ ih₂ =>
      obtain ⟨A, hA, hAsub⟩ := ih₁
      obtain ⟨B, hB, hBsub⟩ := ih₂
      by_cases m₁ : (v, true) ∈ A.toFinset
      · by_cases m₂ : (v, false) ∈ B.toFinset
        · exfalso
          obtain ⟨hkA, sA, hsA⟩ := hφ A hA
          obtain ⟨hkB, sB, hsB⟩ := hφ B hB
          have eA : true = sA := hsA _ (List.mem_toFinset.mp m₁)
          have eB : false = sB := hsB _ (List.mem_toFinset.mp m₂)
          subst eA
          subst eB
          have s₁ : A.toFinset.erase (v, true) ⊆ c := by
            rw [← Finset.subset_insert_iff]
            exact hAsub
          have s₂ : B.toFinset.erase (v, false) ⊆ d := by
            rw [← Finset.subset_insert_iff]
            exact hBsub
          have hdisj :
              Disjoint (A.toFinset.erase (v, true)) (B.toFinset.erase (v, false)) := by
            rw [Finset.disjoint_left]
            intro l hl hl'
            have h1 := hsA l (List.mem_toFinset.mp (Finset.mem_of_mem_erase hl))
            have h2 := hsB l (List.mem_toFinset.mp (Finset.mem_of_mem_erase hl'))
            rw [h1] at h2
            cases h2
          have hc1 := Finset.card_erase_of_mem m₁
          have hc2 := Finset.card_erase_of_mem m₂
          have hle := Finset.card_le_card (Finset.union_subset_union s₁ s₂)
          rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
          unfold width at hkA hkB
          omega
        · exact ⟨B, hB, ((Finset.subset_insert_iff_of_notMem m₂).mp hBsub).trans
            Finset.subset_union_right⟩
      · exact ⟨A, hA, ((Finset.subset_insert_iff_of_notMem m₁).mp hAsub).trans
          Finset.subset_union_left⟩
  intro h
  obtain ⟨c0, hc0, hsub⟩ := key ∅ h
  have hk := (hφ c0 hc0).1
  unfold width at hk
  rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hk
  omega

/-- If every clause of `φ` has exactly `k ≥ 3` distinct literals, all of the same sign, then
every tree-like refutation of `φ` has at least `2 ^ (k - 2)` leaves. -/
theorem leaves_ge_of_sameSign {φ : CNF V} {k : ℕ} (hk : 3 ≤ k)
    (hφ : ∀ c ∈ φ, width c = k ∧ ∃ s : Bool, ∀ l ∈ c, l.2 = s) (t : TreeRes φ ∅) :
    2 ^ (k - 2) ≤ t.leaves := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have hno : ¬ ResW φ (d + 3 + d) ∅ :=
    not_resW_of_sameSign (k := d + 3) (fun c hc => ⟨(hφ c hc).1.ge, (hφ c hc).2⟩) (by omega)
  have h := two_pow_succ_le_leaves (fun c hc => (hφ c hc).1.le) hno t
  have e : d + 3 - 2 = d + 1 := by omega
  rw [e]
  exact h

/-- The ten 3-element subsets of five variables. -/
def fiveTriples : List (List (Fin 5)) :=
  [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4], [0, 3, 4], [1, 2, 3], [1, 2, 4],
    [1, 3, 4], [2, 3, 4]]

/-- "No three of five variables are equal": every triple once as a positive clause and once
as a negative clause. It is unsatisfiable, by the pigeonhole principle. -/
def noThreeEqual : CNF (Fin 5) :=
  fiveTriples.map (fun t => t.map fun i => (i, true)) ++
    fiveTriples.map (fun t => t.map fun i => (i, false))

/-- Every clause of `noThreeEqual` has three literals of one sign. -/
theorem noThreeEqual_sameSign :
    ∀ c ∈ noThreeEqual, width c = 3 ∧ ∃ s : Bool, ∀ l ∈ c, l.2 = s := by
  decide

/-- `noThreeEqual` is unsatisfiable. -/
theorem noThreeEqual_unsat : ¬ Satisfiable noThreeEqual := by
  rintro ⟨a, ha⟩
  have key : ∀ x0 x1 x2 x3 x4 : Bool, ¬ satCNF ![x0, x1, x2, x3, x4] noThreeEqual := by
    unfold satCNF satClause
    decide
  have ha' : a = ![a 0, a 1, a 2, a 3, a 4] := by
    funext i
    fin_cases i <;> rfl
  rw [ha'] at ha
  exact key _ _ _ _ _ ha

/-- `noThreeEqual` has clauses of width `3` but no refutation of width `3`, so the hypotheses
of `leaves_gt_of_not_resW` hold for it with `k = 3` and `d = 0`. -/
theorem noThreeEqual_not_resW : ¬ ResW noThreeEqual 3 ∅ :=
  not_resW_of_sameSign (k := 3)
    (fun c hc => ⟨(noThreeEqual_sameSign c hc).1.ge, (noThreeEqual_sameSign c hc).2⟩)
    (by norm_num)

/-- The least width of a refutation of `noThreeEqual` is larger than the width `3` of its
clauses. -/
theorem noThreeEqual_minWidth : 4 ≤ minWidth noThreeEqual := by
  by_contra hlt
  exact noThreeEqual_not_resW ((resW_minWidth noThreeEqual_unsat).mono (by omega))

/-- `noThreeEqual` has tree-like refutations, and `leaves_gt_of_not_resW` applies to each of
them (with `k = 3` and `d = 0`, so the conclusion is only that it has at least two leaves). -/
theorem noThreeEqual_leaves :
    (∃ s, TreeRefutes noThreeEqual s) ∧ ∀ t : TreeRes noThreeEqual ∅, 2 ^ 0 < t.leaves :=
  ⟨(unsat_iff_exists_treeRefutes noThreeEqual).mp noThreeEqual_unsat,
    leaves_gt_of_not_resW (k := 3) (d := 0) (fun c hc => (noThreeEqual_sameSign c hc).1.le)
      noThreeEqual_not_resW⟩

end PvsNP.ResWidth
