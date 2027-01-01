import Mathlib
import PvsNP.ResWidth
import PvsNP.TseitinWidth

/-!
# Short resolution proofs are narrow: general (DAG-like) resolution

This file proves the size-width relation of Ben-Sasson and Wigderson for *general* resolution,
in which a derived clause may be used any number of times. The tree-like case is in
`PvsNP/ResWidth.lean`, and this file reuses its definitions: formulas are `CNF V` from
`PvsNP/CSP.lean`, derived clauses are `Finset (Lit V)`, `ResW φ w c` says that `c` has a
derivation from `φ` in which every clause has at most `w` literals, and `restrict φ x b` is the
formula `φ` with the variable `x` set to `b`.

## Main definitions

* `Dag φ L`: the list `L` of clauses is a DAG-like derivation from `φ`. Every line is a clause
  of `φ`, a weakening of an earlier line, or a resolvent of two earlier lines. The size of the
  derivation is `L.length`.
* `DagRefutes φ s`: `φ` has a DAG-like refutation with at most `s` lines; `minDagSize φ` is the
  least such `s`.
* `restrictLines L x b`: the lines of `L` restricted by `x = b`.
* `fatSet d L`: the distinct lines of `L` with more than `d` literals.

## Main results

* `Dag.sound`, `DagRefutes.unsat`, `unsat_iff_exists_dagRefutes`: soundness and completeness.
* `Dag.resW`, `resW_iff_dag`: a refutation whose lines have at most `w` literals is a
  refutation of width `w`, and conversely.
* `Dag.restrict`: the restricted lines are a derivation from the restricted formula.
  `card_fatSet_restrictLines_add_le`: the fat lines that contain the literal made true
  disappear, and no fat line is created.
* `resW_of_dag_fat` (the main lemma): if `φ` has at most `n` variables, clauses of width at
  most `k`, and a DAG-like refutation with `F` fat lines, where
  `F * (2 * n - d) ^ b < (2 * n) ^ b`, then `φ` has a refutation of width `d + b + k`.
* `resW_of_dagRefutes`, `pow_le_dag_length_mul`: the same with the number of lines `S` in place
  of `F`, and the contrapositive `(2 * n) ^ b ≤ S * (2 * n - d) ^ b`.
* `resW_of_dagRefutes_sqrt_log`, `minWidth_le_add_sqrt_minDagSize`: a refutation with `S` lines
  gives a refutation of width at most `k + ⌊√(16 * n * (log₂ S + 1))⌋ + 1`, which is
  `k + O(√(n log S))`.
* `two_pow_le_dag_length`, `two_pow_le_minDagSize`: if there is no refutation of width `k + D`,
  every DAG-like refutation has at least `2 ^ (D ^ 2 / (16 * n))` lines.
* `tseitin_dag_lower_bound`: the resulting bound for the Tseitin formulas of
  `PvsNP/TseitinWidth.lean`, with the expansion of the graph as a hypothesis.
* `complete_dag_lower_bound`, `completeTseitin_superpolynomial`: for the complete graph on
  `3 * t` vertices the expansion is proved, and every DAG-like refutation of its Tseitin formula
  has at least `2 ^ ((2 * t - 3) ^ 2 / 72)` lines. This is more than any fixed power of the
  size of the formula once `t` is large.

## Proof idea

Call a line fat if it has more than `d` literals. The lines use at most `2 * n` literals, so
some literal `(x, c)` lies in at least a fraction `d / (2 * n)` of the fat lines
(`exists_popular_literal`). Restricting by `x = c` removes these lines, so the number of fat
lines drops by the factor `1 - d / (2 * n)`, and by induction on `b` the restricted formula has
a refutation of width `d + (b - 1) + k`. Restricting by `x = !c` does not create fat lines and
removes the literal `(x, c)` from all lines, so by induction on the number of literals the
restricted formula has a refutation of width `d + b + k`. The two refutations are combined by
`ResW.combine`. With `d = b` about `√(2 * n * log S)` this gives the square-root bound; the
arithmetic is done in the natural numbers with Bernoulli's inequality (`pow_mul_le_pow_succ`).

## What is not proved

* Only resolution is treated. A lower bound for one proof system says nothing about P versus
  NP, and nothing here should be read that way.
* No expander graphs are constructed. `tseitin_dag_lower_bound` is exponential in the number of
  variables only for graphs whose expansion is linear in the number of edges. For bounded
  degree that needs expander graphs, and their existence is not proved here. So there is no
  lower bound exponential in the size of a formula with clauses of bounded width.
* For the grid of `PvsNP/TseitinWidth.lean` the bound says nothing: the width lower bound is
  about the square root of the number of variables, and the exponent `D ^ 2 / (16 * n)` is `0`
  (`grid_dag_exponent_eq_zero`).
* For complete graphs the bound is exponential in the number of variables, but the formula has
  clauses of width `3 * t - 1` and up to `3 * t * 2 ^ (3 * t - 2)` clauses, so the bound is
  superpolynomial and not exponential in the size of the formula.
* The constant `16` is not optimal, and the tightness of the relation (Bonet and Galesi) is not
  proved.
-/

namespace PvsNP.ResWidth

open PvsNP.SAT

variable {V : Type} [DecidableEq V]

/-! ## DAG-like derivations -/

/-- A DAG-like resolution derivation from `φ`, written as the list of its lines, the most
recent line first. Every line is a clause of `φ`, a weakening of an earlier line, or the
resolvent of two earlier lines; a line can be used any number of times. The three rules are
those of `TreeRes` and `ResW`. -/
inductive Dag (φ : CNF V) : List (Finset (Lit V)) → Prop
  | nil : Dag φ []
  | ax {L : List (Finset (Lit V))} {c : Clause V} : Dag φ L → c ∈ φ → Dag φ (c.toFinset :: L)
  | weaken {L : List (Finset (Lit V))} {c c' : Finset (Lit V)} : Dag φ L → c ∈ L → c ⊆ c' →
      Dag φ (c' :: L)
  | res {L : List (Finset (Lit V))} {c d : Finset (Lit V)} (v : V) : Dag φ L →
      insert (v, true) c ∈ L → insert (v, false) d ∈ L → Dag φ ((c ∪ d) :: L)

/-- `φ` has a DAG-like resolution refutation with at most `s` lines. -/
def DagRefutes (φ : CNF V) (s : ℕ) : Prop := ∃ L, Dag φ L ∧ ∅ ∈ L ∧ L.length ≤ s

/-- If all lines of a derivation have width at most `w`, each line is derivable in width `w`. -/
theorem Dag.resW {φ : CNF V} {L : List (Finset (Lit V))} {w : ℕ} (h : Dag φ L)
    (hw : ∀ c ∈ L, c.card ≤ w) : ∀ c ∈ L, ResW φ w c := by
  induction h with
  | nil =>
    intro c hc
    exact absurd hc List.not_mem_nil
  | @ax L c _ hc ih =>
    have ih' := ih fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')
    intro c' hc'
    rcases List.mem_cons.mp hc' with h | h
    · rw [h]
      exact ResW.ax hc (hw _ List.mem_cons_self)
    · exact ih' c' h
  | @weaken L c c' _ hc hsub ih =>
    have ih' := ih fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')
    intro c'' hc''
    rcases List.mem_cons.mp hc'' with h | h
    · rw [h]
      exact ResW.weaken (ih' c hc) hsub (hw _ List.mem_cons_self)
    · exact ih' c'' h
  | @res L c d v _ h₁ h₂ ih =>
    have ih' := ih fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')
    intro c' hc'
    rcases List.mem_cons.mp hc' with h | h
    · rw [h]
      exact ResW.res v (ih' _ h₁) (ih' _ h₂) (hw _ List.mem_cons_self)
    · exact ih' c' h

omit [DecidableEq V] in
/-- The widths of the lines of a list are bounded. -/
theorem exists_card_bound (L : List (Finset (Lit V))) : ∃ w, ∀ c ∈ L, c.card ≤ w := by
  induction L with
  | nil => exact ⟨0, fun c hc => absurd hc List.not_mem_nil⟩
  | cons c L ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨max c.card w, fun c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with h | h
    · rw [h]
      exact le_max_left _ _
    · exact (hw c' h).trans (le_max_right _ _)

/-- **Soundness of DAG-like derivations.** -/
theorem Dag.sound {φ : CNF V} {L : List (Finset (Lit V))} (h : Dag φ L) (a : V → Bool)
    (ha : satCNF a φ) : ∀ c ∈ L, satSet a c := by
  obtain ⟨w, hw⟩ := exists_card_bound L
  exact fun c hc => (h.resW hw c hc).sound a ha

/-- A formula with a DAG-like refutation is unsatisfiable. -/
theorem DagRefutes.unsat {φ : CNF V} {s : ℕ} (h : DagRefutes φ s) : ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  obtain ⟨L, hL, h0, -⟩ := h
  exact not_satSet_empty a (hL.sound a ha ∅ h0)

/-- Two derivations can be put one after the other. -/
theorem Dag.append {φ : CNF V} {L₁ L₂ : List (Finset (Lit V))} (h₁ : Dag φ L₁)
    (h₂ : Dag φ L₂) : Dag φ (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | ax _ hc ih => exact Dag.ax ih hc
  | weaken _ hc hsub ih => exact Dag.weaken ih (List.mem_append_left _ hc) hsub
  | res v _ h₁ h₂ ih =>
    exact Dag.res v ih (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)

/-- A derivation of width `w` can be written as a list of lines of width at most `w`. -/
theorem ResW.exists_dag {φ : CNF V} {w : ℕ} {c : Finset (Lit V)} (h : ResW φ w c) :
    ∃ L, Dag φ L ∧ c ∈ L ∧ ∀ c' ∈ L, c'.card ≤ w := by
  induction h with
  | @ax c hc hw =>
    refine ⟨[c.toFinset], Dag.ax Dag.nil hc, List.mem_cons_self, fun c' hc' => ?_⟩
    rw [List.mem_singleton.mp hc']
    exact hw
  | @weaken c c' _ hsub hw ih =>
    obtain ⟨L, hL, hc, hbound⟩ := ih
    refine ⟨c' :: L, Dag.weaken hL hc hsub, List.mem_cons_self, fun c'' hc'' => ?_⟩
    rcases List.mem_cons.mp hc'' with h | h
    · rw [h]
      exact hw
    · exact hbound c'' h
  | @res c d v _ _ hw ih₁ ih₂ =>
    obtain ⟨L₁, hL₁, hc₁, hb₁⟩ := ih₁
    obtain ⟨L₂, hL₂, hc₂, hb₂⟩ := ih₂
    refine ⟨(c ∪ d) :: (L₁ ++ L₂), Dag.res v (hL₁.append hL₂) (List.mem_append_left _ hc₁)
      (List.mem_append_right _ hc₂), List.mem_cons_self, fun c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with h | h
    · rw [h]
      exact hw
    · rcases List.mem_append.mp h with h | h
      · exact hb₁ c' h
      · exact hb₂ c' h

/-- Refutations of width `w` are exactly the DAG-like refutations whose lines have width at
most `w`. -/
theorem resW_iff_dag {φ : CNF V} {w : ℕ} :
    ResW φ w ∅ ↔ ∃ L, Dag φ L ∧ ∅ ∈ L ∧ ∀ c ∈ L, c.card ≤ w :=
  ⟨ResW.exists_dag, fun ⟨_, hL, h0, hw⟩ => hL.resW hw ∅ h0⟩

/-- A tree-like derivation is a DAG-like derivation with at most as many lines as the tree has
nodes. -/
theorem TreeRes.exists_dag {φ : CNF V} {c : Finset (Lit V)} (t : TreeRes φ c) :
    ∃ L, Dag φ L ∧ c ∈ L ∧ L.length ≤ t.size := by
  induction t with
  | @ax c h => exact ⟨[c.toFinset], Dag.ax Dag.nil h, List.mem_cons_self, le_refl _⟩
  | @weaken c c' t h ih =>
    obtain ⟨L, hL, hc, hlen⟩ := ih
    exact ⟨c' :: L, Dag.weaken hL hc h, List.mem_cons_self, Nat.succ_le_succ hlen⟩
  | @res c d v t₁ t₂ ih₁ ih₂ =>
    obtain ⟨L₁, hL₁, hc₁, hlen₁⟩ := ih₁
    obtain ⟨L₂, hL₂, hc₂, hlen₂⟩ := ih₂
    refine ⟨(c ∪ d) :: (L₁ ++ L₂), Dag.res v (hL₁.append hL₂) (List.mem_append_left _ hc₁)
      (List.mem_append_right _ hc₂), List.mem_cons_self, ?_⟩
    rw [List.length_cons, List.length_append]
    exact Nat.succ_le_succ (Nat.add_le_add hlen₁ hlen₂)

/-- A tree-like refutation with `s` nodes gives a DAG-like refutation with at most `s` lines. -/
theorem TreeRes.dagRefutes {φ : CNF V} (t : TreeRes φ ∅) : DagRefutes φ t.size := by
  obtain ⟨L, hL, h0, hlen⟩ := t.exists_dag
  exact ⟨L, hL, h0, hlen⟩

/-- DAG-like resolution is sound and complete. -/
theorem unsat_iff_exists_dagRefutes (φ : CNF V) : ¬ Satisfiable φ ↔ ∃ s, DagRefutes φ s := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.unsat⟩
  obtain ⟨s, t, -⟩ := (unsat_iff_exists_treeRefutes φ).mp h
  exact ⟨t.size, t.dagRefutes⟩

/-! ## Restriction of a DAG-like derivation -/

/-- Restrict the lines of a derivation by `x = b`: drop the lines containing the literal
`(x, b)` and delete the literal `(x, !b)` from the others. -/
def restrictLines (L : List (Finset (Lit V))) (x : V) (b : Bool) : List (Finset (Lit V)) :=
  (L.filter fun c => (x, b) ∉ c).map fun c => c.erase (x, !b)

/-- The lines of the restricted derivation. -/
theorem mem_restrictLines {L : List (Finset (Lit V))} {x : V} {b : Bool}
    {c' : Finset (Lit V)} :
    c' ∈ restrictLines L x b ↔ ∃ c ∈ L, (x, b) ∉ c ∧ c.erase (x, !b) = c' := by
  simp only [restrictLines, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    exact ⟨c, h1, h2, rfl⟩
  · rintro ⟨c, h1, h2, rfl⟩
    exact ⟨c, ⟨h1, h2⟩, rfl⟩

/-- A line that contains the literal `(x, b)` disappears. -/
theorem restrictLines_cons_of_mem {L : List (Finset (Lit V))} {x : V} {b : Bool}
    {c : Finset (Lit V)} (h : (x, b) ∈ c) : restrictLines (c :: L) x b = restrictLines L x b := by
  simp [restrictLines, h]

/-- A line that does not contain the literal `(x, b)` loses the literal `(x, !b)`. -/
theorem restrictLines_cons_of_notMem {L : List (Finset (Lit V))} {x : V} {b : Bool}
    {c : Finset (Lit V)} (h : (x, b) ∉ c) :
    restrictLines (c :: L) x b = c.erase (x, !b) :: restrictLines L x b := by
  simp [restrictLines, h]

/-- Restriction does not make a derivation longer. -/
theorem length_restrictLines_le (L : List (Finset (Lit V))) (x : V) (b : Bool) :
    (restrictLines L x b).length ≤ L.length := by
  unfold restrictLines
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- **Restriction of a DAG-like derivation.** The restricted lines form a derivation from the
restricted formula. A resolution on the restricted variable becomes a weakening of the
premise that survives. -/
theorem Dag.restrict {φ : CNF V} {L : List (Finset (Lit V))} (h : Dag φ L) (x : V) (b : Bool) :
    Dag (restrict φ x b) (restrictLines L x b) := by
  induction h with
  | nil => exact Dag.nil
  | @ax L c _ hc ih =>
    by_cases hx : (x, b) ∈ c.toFinset
    · rw [restrictLines_cons_of_mem hx]
      exact ih
    · rw [restrictLines_cons_of_notMem hx, ← toFinset_filter_ne]
      exact Dag.ax ih (mem_restrict.mpr ⟨c, hc, fun h => hx (List.mem_toFinset.mpr h), rfl⟩)
  | @weaken L c c' _ hc hsub ih =>
    by_cases hx : (x, b) ∈ c'
    · rw [restrictLines_cons_of_mem hx]
      exact ih
    · rw [restrictLines_cons_of_notMem hx]
      exact Dag.weaken ih (mem_restrictLines.mpr ⟨c, hc, fun h => hx (hsub h), rfl⟩)
        (Finset.erase_subset_erase _ hsub)
  | @res L c d v _ h₁ h₂ ih =>
    by_cases hx : (x, b) ∈ c ∪ d
    · rw [restrictLines_cons_of_mem hx]
      exact ih
    · rw [restrictLines_cons_of_notMem hx]
      have hxc : (x, b) ∉ c := fun h => hx (Finset.mem_union_left _ h)
      have hxd : (x, b) ∉ d := fun h => hx (Finset.mem_union_right _ h)
      by_cases hv : v = x
      · subst hv
        cases b
        · have hp : (v, false) ∉ insert (v, true) c := by
            simp only [Finset.mem_insert, Prod.mk.injEq, Bool.false_eq_true, and_false,
              false_or]
            exact hxc
          refine Dag.weaken ih (mem_restrictLines.mpr ⟨_, h₁, hp, rfl⟩) ?_
          intro l hl
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union] at hl ⊢
          tauto
        · have hp : (v, true) ∉ insert (v, false) d := by
            simp only [Finset.mem_insert, Prod.mk.injEq, Bool.true_eq_false, and_false,
              false_or]
            exact hxd
          refine Dag.weaken ih (mem_restrictLines.mpr ⟨_, h₂, hp, rfl⟩) ?_
          intro l hl
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union] at hl ⊢
          tauto
      · have hne : ∀ s s' : Bool, (v, s) ≠ (x, s') := fun s s' h => hv (congrArg Prod.fst h)
        have hp₁ : (x, b) ∉ insert (v, true) c := fun h =>
          hxc (Finset.mem_of_mem_insert_of_ne h (hne true b).symm)
        have hp₂ : (x, b) ∉ insert (v, false) d := fun h =>
          hxd (Finset.mem_of_mem_insert_of_ne h (hne false b).symm)
        have hm₁ := mem_restrictLines.mpr ⟨_, h₁, hp₁, rfl⟩
        have hm₂ := mem_restrictLines.mpr ⟨_, h₂, hp₂, rfl⟩
        rw [Finset.erase_insert_of_ne (hne _ _)] at hm₁ hm₂
        rw [Finset.erase_union_distrib]
        exact Dag.res v ih hm₁ hm₂

/-! ## Fat clauses -/

/-- The fat lines of a derivation: its distinct clauses with more than `d` literals. -/
def fatSet (d : ℕ) (L : List (Finset (Lit V))) : Finset (Finset (Lit V)) :=
  L.toFinset.filter fun c => d < c.card

/-- The fat lines are the lines with more than `d` literals. -/
theorem mem_fatSet {d : ℕ} {L : List (Finset (Lit V))} {c : Finset (Lit V)} :
    c ∈ fatSet d L ↔ c ∈ L ∧ d < c.card := by
  simp [fatSet]

/-- There are at most as many fat lines as lines. -/
theorem card_fatSet_le_length (d : ℕ) (L : List (Finset (Lit V))) :
    (fatSet d L).card ≤ L.length :=
  (Finset.card_filter_le _ _).trans (List.toFinset_card_le L)

/-- A derivation without fat lines is a derivation of width `d`. -/
theorem Dag.resW_of_fatSet_eq_empty {φ : CNF V} {L : List (Finset (Lit V))} {d : ℕ}
    (h : Dag φ L) (hF : fatSet d L = ∅) : ∀ c ∈ L, ResW φ d c :=
  h.resW fun c hc => not_lt.mp fun hlt => by
    have hmem : c ∈ fatSet d L := mem_fatSet.mpr ⟨hc, hlt⟩
    rw [hF] at hmem
    exact Finset.notMem_empty _ hmem

/-- Restriction by `x = b` removes the fat lines that contain the literal `(x, b)` and creates
no new fat lines. -/
theorem card_fatSet_restrictLines_add_le (d : ℕ) (L : List (Finset (Lit V))) (x : V)
    (b : Bool) :
    (fatSet d (restrictLines L x b)).card + ((fatSet d L).filter fun c => (x, b) ∈ c).card ≤
      (fatSet d L).card := by
  have hsub : fatSet d (restrictLines L x b) ⊆
      ((fatSet d L).filter fun c => ¬ (x, b) ∈ c).image fun c => c.erase (x, !b) := by
    intro c' hc'
    rw [mem_fatSet] at hc'
    obtain ⟨c, hc, hx, rfl⟩ := mem_restrictLines.mp hc'.1
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨mem_fatSet.mpr ⟨hc, ?_⟩, hx⟩, rfl⟩
    exact hc'.2.trans_le (Finset.card_erase_le)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := Finset.card_filter_add_card_filter_not (s := fatSet d L) (fun c => (x, b) ∈ c)
  omega

/-- **A popular literal.** If the lines use only the literals of `Λ`, at most `N` of them, and
there is a fat line, then some literal lies in at least a fraction `d / N` of the fat lines.
Count the pairs (literal, fat line containing it): every fat line has more than `d` literals. -/
theorem exists_popular_literal {d N : ℕ} {L : List (Finset (Lit V))} {Λ : Finset (Lit V)}
    (hΛ : ∀ c ∈ L, c ⊆ Λ) (hN : Λ.card ≤ N) (hF : (fatSet d L).Nonempty) :
    ∃ l ∈ Λ, d * (fatSet d L).card ≤ N * ((fatSet d L).filter fun c => l ∈ c).card := by
  obtain ⟨c₀, hc₀⟩ := hF
  have hΛne : Λ.Nonempty := by
    have h := mem_fatSet.mp hc₀
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le d) h.2)
    exact ⟨l, hΛ c₀ h.1 hl⟩
  have hdc : ∑ l ∈ Λ, ((fatSet d L).filter fun c => l ∈ c).card = ∑ c ∈ fatSet d L, c.card := by
    have h1 : ∀ l ∈ Λ, ((fatSet d L).filter fun c => l ∈ c).card =
        ∑ c ∈ fatSet d L, if l ∈ c then 1 else 0 := fun l _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.card_filter]
    congr 1
    ext l
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hΛ c (mem_fatSet.mp hc).1 h, h⟩⟩
  have hsum : d * (fatSet d L).card ≤ ∑ c ∈ fatSet d L, c.card := by
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun c hc => (mem_fatSet.mp hc).2.le
  have key : ∑ _l ∈ Λ, d * (fatSet d L).card ≤
      ∑ l ∈ Λ, N * ((fatSet d L).filter fun c => l ∈ c).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hdc]
    exact (Nat.mul_le_mul_right _ hN).trans (Nat.mul_le_mul_left _ hsum)
  exact Finset.exists_le_of_sum_le hΛne key

/-- The arithmetic of one restriction step: if the popular literal removes `cnt` of the `F` fat
lines, with `d * F ≤ N * cnt`, then the bound on the number of fat lines improves from
exponent `b + 1` to exponent `b`. -/
theorem fat_step {F F₁ cnt N d b : ℕ} (h1 : F₁ + cnt ≤ F) (h2 : d * F ≤ N * cnt)
    (h : F * (N - d) ^ (b + 1) < N ^ (b + 1)) : F₁ * (N - d) ^ b < N ^ b := by
  have h3 : N * F₁ ≤ (N - d) * F := by
    rw [Nat.sub_mul]
    have h4 : N * F₁ + d * F ≤ N * F :=
      calc N * F₁ + d * F ≤ N * F₁ + N * cnt := Nat.add_le_add_left h2 _
        _ = N * (F₁ + cnt) := by ring
        _ ≤ N * F := Nat.mul_le_mul_left N h1
    omega
  by_contra hcon
  rw [not_lt] at hcon
  have h5 : N ^ (b + 1) ≤ F * (N - d) ^ (b + 1) :=
    calc N ^ (b + 1) = N * N ^ b := pow_succ' N b
      _ ≤ N * (F₁ * (N - d) ^ b) := Nat.mul_le_mul_left N hcon
      _ = (N * F₁) * (N - d) ^ b := by ring
      _ ≤ ((N - d) * F) * (N - d) ^ b := Nat.mul_le_mul_right _ h3
      _ = F * (N - d) ^ (b + 1) := by ring
  omega

/-! ## The main lemma -/

/-- The induction behind the size-width relation, on (a bound for) the number of literals
that the lines may use, for all `b`, formulas and derivations at once. -/
theorem resW_of_dag_aux (N d k : ℕ) : ∀ (m b : ℕ) (φ : CNF V) (L : List (Finset (Lit V)))
    (Λ : Finset (Lit V)), Λ.card < m → Λ.card ≤ N → (∀ c ∈ φ, width c ≤ k) → Dag φ L → ∅ ∈ L →
    (∀ c ∈ L, c ⊆ Λ) → (fatSet d L).card * (N - d) ^ b < N ^ b → ResW φ (d + b + k) ∅ := by
  intro m
  induction m with
  | zero =>
    intro b φ L Λ hm
    exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
    intro b φ L Λ hm hN hφ hL h0 hΛ hfat
    by_cases hF : fatSet d L = ∅
    · exact (hL.resW_of_fatSet_eq_empty hF ∅ h0).mono (by omega)
    · have hFne : (fatSet d L).Nonempty := Finset.nonempty_of_ne_empty hF
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := by
        cases b with
        | zero =>
          exfalso
          rw [pow_zero, pow_zero, mul_one, Nat.lt_one_iff, Finset.card_eq_zero] at hfat
          exact hF hfat
        | succ b' => exact ⟨b', rfl⟩
      obtain ⟨⟨x, s⟩, hlΛ, hpop⟩ := exists_popular_literal hΛ hN hFne
      have hcard : ((Λ.erase (x, s)).erase (x, !s)).card < Λ.card :=
        lt_of_le_of_lt (Finset.card_erase_le) (Finset.card_erase_lt_of_mem hlΛ)
      have hsub₁ : ∀ c ∈ restrictLines L x s, c ⊆ (Λ.erase (x, s)).erase (x, !s) := by
        intro c' hc' l hl
        obtain ⟨c, hc, hx, rfl⟩ := mem_restrictLines.mp hc'
        rw [Finset.mem_erase] at hl
        exact Finset.mem_erase.mpr ⟨hl.1, Finset.mem_erase.mpr
          ⟨fun h => hx (h ▸ hl.2), hΛ c hc hl.2⟩⟩
      have hsub₂ : ∀ c ∈ restrictLines L x (!s), c ⊆ (Λ.erase (x, s)).erase (x, !s) := by
        intro c' hc' l hl
        obtain ⟨c, hc, hx, rfl⟩ := mem_restrictLines.mp hc'
        rw [Bool.not_not, Finset.mem_erase] at hl
        exact Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hl.2), Finset.mem_erase.mpr
          ⟨hl.1, hΛ c hc hl.2⟩⟩
      have hempty : ∀ b : Bool, ∅ ∈ restrictLines L x b := fun b =>
        mem_restrictLines.mpr ⟨∅, h0, Finset.notMem_empty _, Finset.erase_empty _⟩
      have hF₁ := card_fatSet_restrictLines_add_le d L x s
      have hF₂ := card_fatSet_restrictLines_add_le d L x (!s)
      have a₁ := ih b' (restrict φ x s) (restrictLines L x s) _ (by omega) (by omega)
        (width_restrict hφ x s) (hL.restrict x s) (hempty s) hsub₁ (fat_step hF₁ hpop hfat)
      have a₂ := ih (b' + 1) (restrict φ x (!s)) (restrictLines L x (!s)) _ (by omega)
        (by omega) (width_restrict hφ x (!s)) (hL.restrict x (!s)) (hempty (!s)) hsub₂
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans hF₂)) hfat)
      have e : d + (b' + 1) + k = d + b' + k + 1 := by omega
      rw [e] at a₂ ⊢
      exact ResW.combine (b := s) (fun c hc => (hφ c hc).trans (by omega)) a₁ a₂

/-- **The main lemma, in terms of literals.** Let the clauses of `φ` have width at most `k`,
and let `L` be a DAG-like refutation of `φ` whose lines use only the literals of `Λ`, at most
`N` of them. If the number `F` of lines with more than `d` literals satisfies
`F * (N - d) ^ b < N ^ b`, that is `F < (1 - d / N) ^ (-b)`, then `φ` has a refutation of width
at most `d + b + k`. -/
theorem resW_of_dag_literals {φ : CNF V} {L : List (Finset (Lit V))} {Λ : Finset (Lit V)}
    {N d b k : ℕ} (hN : Λ.card ≤ N) (hφ : ∀ c ∈ φ, width c ≤ k) (hL : Dag φ L) (h0 : ∅ ∈ L)
    (hΛ : ∀ c ∈ L, c ⊆ Λ) (hfat : (fatSet d L).card * (N - d) ^ b < N ^ b) :
    ResW φ (d + b + k) ∅ :=
  resW_of_dag_aux N d k (Λ.card + 1) b φ L Λ (Nat.lt_succ_self _) hN hφ hL h0 hΛ hfat

/-! ## Formulas over `n` variables -/

/-- Intersecting every line with a set of literals that contains the clauses of `φ` gives a
derivation again: a resolution on a variable outside the set becomes a weakening. So a
refutation can be assumed to use only the variables of the formula. -/
theorem Dag.inter {φ : CNF V} {L : List (Finset (Lit V))} (h : Dag φ L) (Λ : Finset (Lit V))
    (hφ : ∀ c ∈ φ, c.toFinset ⊆ Λ) : Dag φ (L.map fun c => c ∩ Λ) := by
  induction h with
  | nil => exact Dag.nil
  | @ax L c _ hc ih =>
    rw [List.map_cons, Finset.inter_eq_left.mpr (hφ c hc)]
    exact Dag.ax ih hc
  | @weaken L c c' _ hc hsub ih =>
    rw [List.map_cons]
    exact Dag.weaken ih (List.mem_map.mpr ⟨c, hc, rfl⟩)
      (Finset.inter_subset_inter hsub (Finset.Subset.refl _))
  | @res L c d v _ h₁ h₂ ih =>
    rw [List.map_cons]
    have m₁ : insert (v, true) c ∩ Λ ∈ L.map fun c => c ∩ Λ := List.mem_map.mpr ⟨_, h₁, rfl⟩
    have m₂ : insert (v, false) d ∩ Λ ∈ L.map fun c => c ∩ Λ := List.mem_map.mpr ⟨_, h₂, rfl⟩
    by_cases hv₁ : (v, true) ∈ Λ
    · by_cases hv₂ : (v, false) ∈ Λ
      · rw [Finset.insert_inter_of_mem hv₁] at m₁
        rw [Finset.insert_inter_of_mem hv₂] at m₂
        rw [Finset.union_inter_distrib_right]
        exact Dag.res v ih m₁ m₂
      · rw [Finset.insert_inter_of_notMem hv₂] at m₂
        exact Dag.weaken ih m₂
          (Finset.inter_subset_inter Finset.subset_union_right (Finset.Subset.refl _))
    · rw [Finset.insert_inter_of_notMem hv₁] at m₁
      exact Dag.weaken ih m₁
        (Finset.inter_subset_inter Finset.subset_union_left (Finset.Subset.refl _))

/-- Intersecting the lines with a set of literals creates no new fat lines. -/
theorem card_fatSet_map_inter_le (d : ℕ) (L : List (Finset (Lit V))) (Λ : Finset (Lit V)) :
    (fatSet d (L.map fun c => c ∩ Λ)).card ≤ (fatSet d L).card := by
  have hsub : fatSet d (L.map fun c => c ∩ Λ) ⊆ (fatSet d L).image fun c => c ∩ Λ := by
    intro c' hc'
    rw [mem_fatSet] at hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'.1
    exact Finset.mem_image.mpr ⟨c, mem_fatSet.mpr
      ⟨hc, hc'.2.trans_le (Finset.card_le_card Finset.inter_subset_left)⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

omit [DecidableEq V] in
/-- A set of at most `n` variables has at most `2 * n` literals. -/
theorem card_literals_le {X : Finset V} {n : ℕ} (hX : X.card ≤ n) :
    (X ×ˢ (Finset.univ : Finset Bool)).card ≤ 2 * n := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  omega

/-- **The main lemma** (Ben-Sasson and Wigderson). Let `φ` be a formula over a set `X` of at
most `n` variables, with clauses of width at most `k`, and let `L` be a DAG-like refutation of
`φ`. If the number `F` of lines of `L` with more than `d` literals satisfies
`F * (2 * n - d) ^ b < (2 * n) ^ b`, that is `F < (1 - d / (2 * n)) ^ (-b)`, then `φ` has a
refutation of width at most `d + b + k`. -/
theorem resW_of_dag_fat {φ : CNF V} {L : List (Finset (Lit V))} {X : Finset V} {n d b k : ℕ}
    (hX : X.card ≤ n) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k)
    (hL : Dag φ L) (h0 : ∅ ∈ L) (hfat : (fatSet d L).card * (2 * n - d) ^ b < (2 * n) ^ b) :
    ResW φ (d + b + k) ∅ := by
  have hφΛ : ∀ c ∈ φ, c.toFinset ⊆ X ×ˢ (Finset.univ : Finset Bool) := by
    intro c hc l hl
    exact Finset.mem_product.mpr ⟨hvars c hc l (List.mem_toFinset.mp hl), Finset.mem_univ _⟩
  refine resW_of_dag_literals (card_literals_le hX) hφ (hL.inter _ hφΛ)
    (List.mem_map.mpr ⟨∅, h0, Finset.empty_inter _⟩) (fun c hc => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_fatSet_map_inter_le d L _)) hfat)
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  exact Finset.inter_subset_right

/-- **Short proofs are narrow, product form.** A formula over at most `n` variables with clauses
of width at most `k` and a DAG-like refutation with at most `S` lines, where
`S * (2 * n - d) ^ b < (2 * n) ^ b`, has a refutation of width at most `d + b + k`. -/
theorem resW_of_dagRefutes {φ : CNF V} {X : Finset V} {n d b k S : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k) (h : DagRefutes φ S)
    (hS : S * (2 * n - d) ^ b < (2 * n) ^ b) : ResW φ (d + b + k) ∅ := by
  obtain ⟨L, hL, h0, hlen⟩ := h
  exact resW_of_dag_fat hX hvars hφ hL h0
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ ((card_fatSet_le_length d L).trans hlen)) hS)

/-- A refutable formula over at most `n` variables has a refutation of width at most `2 * n`:
a clause has at most `2 * n` literals. -/
theorem resW_two_mul_of_dag {φ : CNF V} {L : List (Finset (Lit V))} {X : Finset V} {n : ℕ}
    (hX : X.card ≤ n) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hL : Dag φ L) (h0 : ∅ ∈ L) :
    ResW φ (2 * n) ∅ := by
  have hφΛ : ∀ c ∈ φ, c.toFinset ⊆ X ×ˢ (Finset.univ : Finset Bool) := by
    intro c hc l hl
    exact Finset.mem_product.mpr ⟨hvars c hc l (List.mem_toFinset.mp hl), Finset.mem_univ _⟩
  have hsub : ∀ c ∈ L.map (fun c => c ∩ X ×ˢ (Finset.univ : Finset Bool)),
      c ⊆ X ×ˢ (Finset.univ : Finset Bool) := by
    intro c hc
    obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
    exact Finset.inter_subset_right
  have hF : fatSet (2 * n) (L.map fun c => c ∩ X ×ˢ (Finset.univ : Finset Bool)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro c hc
    rw [mem_fatSet] at hc
    have h1 := Finset.card_le_card (hsub c hc.1)
    have h2 := card_literals_le hX
    omega
  exact (hL.inter _ hφΛ).resW_of_fatSet_eq_empty hF ∅
    (List.mem_map.mpr ⟨∅, h0, Finset.empty_inter _⟩)

/-- **Size lower bound, product form.** If a formula over at most `n` variables with clauses of
width at most `k` has no refutation of width `d + b + k`, then every DAG-like refutation `L`
satisfies `(2 * n) ^ b ≤ L.length * (2 * n - d) ^ b`. -/
theorem pow_le_dag_length_mul {φ : CNF V} {X : Finset V} {n d b k : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k)
    (hw : ¬ ResW φ (d + b + k) ∅) {L : List (Finset (Lit V))} (hL : Dag φ L) (h0 : ∅ ∈ L) :
    (2 * n) ^ b ≤ L.length * (2 * n - d) ^ b := by
  by_contra hlt
  exact hw (resW_of_dagRefutes hX hvars hφ ⟨L, hL, h0, le_refl _⟩ (not_le.mp hlt))

/-! ## The explicit bounds -/

/-- A form of Bernoulli's inequality `(1 - x) ^ j * (1 + j * x) ≤ 1`, for `x = d / (e + d)`. -/
theorem pow_mul_le_pow_succ (e d j : ℕ) : e ^ j * (e + d + j * d) ≤ (e + d) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have key : e * (e + d + (j + 1) * d) ≤ (e + d + j * d) * (e + d) := by
      have h : (e + d + j * d) * (e + d) = e * (e + d + (j + 1) * d) + (j + 1) * d * d := by
        ring
      rw [h]
      exact Nat.le_add_right _ _
    calc e ^ (j + 1) * (e + d + (j + 1) * d) = e ^ j * (e * (e + d + (j + 1) * d)) := by ring
      _ ≤ e ^ j * ((e + d + j * d) * (e + d)) := Nat.mul_le_mul_left _ key
      _ = (e ^ j * (e + d + j * d)) * (e + d) := by ring
      _ ≤ (e + d) ^ (j + 1) * (e + d) := Nat.mul_le_mul_right _ ih
      _ = (e + d) ^ (j + 1 + 1) := (pow_succ _ _).symm

/-- If `M ≤ j * d` then `(1 - d / M) ^ j ≤ 1 / 2`. -/
theorem two_mul_sub_pow_le {M d j : ℕ} (hM : 0 < M) (hj : M ≤ j * d) :
    2 * (M - d) ^ j ≤ M ^ j := by
  by_cases hd : d ≤ M
  · obtain ⟨e, rfl⟩ : ∃ e, M = e + d := ⟨M - d, by omega⟩
    rw [Nat.add_sub_cancel]
    have h3 : (2 * e ^ j) * (e + d) ≤ (e + d) ^ j * (e + d) :=
      calc (2 * e ^ j) * (e + d) = e ^ j * (2 * (e + d)) := by ring
        _ ≤ e ^ j * (e + d + j * d) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (e + d) ^ (j + 1) := pow_mul_le_pow_succ e d j
        _ = (e + d) ^ j * (e + d) := pow_succ _ _
    exact Nat.le_of_mul_le_mul_right h3 hM
  · have h0 : M - d = 0 := by omega
    have hjpos : j ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hj
      omega
    rw [h0, zero_pow hjpos, mul_zero]
    exact Nat.zero_le _

/-- If `M ≤ j * (j * q)` then `(1 - j * q / M) ^ (j * q) ≤ 2 ^ (-q)`. -/
theorem two_pow_mul_sub_pow_le {M j q : ℕ} (hM : 0 < M) (hj : M ≤ j * (j * q)) :
    2 ^ q * (M - j * q) ^ (j * q) ≤ M ^ (j * q) :=
  calc 2 ^ q * (M - j * q) ^ (j * q) = (2 * (M - j * q) ^ j) ^ q := by rw [mul_pow, ← pow_mul]
    _ ≤ (M ^ j) ^ q := Nat.pow_le_pow_left (two_mul_sub_pow_le hM hj) q
    _ = M ^ (j * q) := (pow_mul _ _ _).symm

/-- **Short resolution proofs are narrow** (Ben-Sasson and Wigderson, general resolution).
Let `φ` be a formula over at most `n ≥ 1` variables with clauses of width at most `k`. If `φ`
has a DAG-like refutation with fewer than `2 ^ q` lines and `2 * n ≤ j ^ 2 * q`, then `φ` has a
refutation of width at most `k + 2 * j * q`. With `q` about `log₂ S` and `j` about
`√(2 * n / q)` this is the bound `k + O(√(n log S))`. -/
theorem resW_of_dagRefutes_sqrt {φ : CNF V} {X : Finset V} {n k j q S : ℕ} (hn : 0 < n)
    (hX : X.card ≤ n) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k)
    (h : DagRefutes φ S) (hS : S < 2 ^ q) (hj : 2 * n ≤ j * j * q) :
    ResW φ (k + 2 * j * q) ∅ := by
  have hM : 0 < 2 * n := by omega
  have hkey := two_pow_mul_sub_pow_le (M := 2 * n) (j := j) (q := q) hM
    (by rw [← mul_assoc]; exact hj)
  have hS' : S * (2 * n - j * q) ^ (j * q) < (2 * n) ^ (j * q) := by
    rcases Nat.eq_zero_or_pos ((2 * n - j * q) ^ (j * q)) with h0 | hpos
    · rw [h0, mul_zero]
      exact pow_pos hM _
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hS hpos) hkey
  have hres := resW_of_dagRefutes (d := j * q) (b := j * q) hX hvars hφ h hS'
  have e : j * q + j * q + k = k + 2 * j * q := by ring
  rw [e] at hres
  exact hres

/-- **Wide refutations force long refutations** (Ben-Sasson and Wigderson, general
resolution). Let `φ` be a formula over at most `n` variables with clauses of width at most `k`.
If `φ` has no refutation of width `k + D`, then every DAG-like refutation of `φ` has at least
`2 ^ (D ^ 2 / (16 * n))` lines (the division is that of the natural numbers). -/
theorem two_pow_le_dag_length {φ : CNF V} {X : Finset V} {n k D : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k)
    (hw : ¬ ResW φ (k + D) ∅) {L : List (Finset (Lit V))} (hL : Dag φ L) (h0 : ∅ ∈ L) :
    2 ^ (D * D / (16 * n)) ≤ L.length := by
  have hD : D ≤ 2 * n := by
    by_contra hlt
    exact hw ((resW_two_mul_of_dag hX hvars hL h0).mono (by omega))
  obtain ⟨q, hq⟩ : ∃ q, q = D * D / (16 * n) := ⟨_, rfl⟩
  rw [← hq]
  rcases Nat.eq_zero_or_pos q with h0q | hqpos
  · rw [h0q, pow_zero]
    exact List.length_pos_of_mem h0
  · by_contra hlt
    rw [not_le] at hlt
    have hn : 0 < n := by
      by_contra hn0
      have hn0' : n = 0 := by omega
      rw [hn0', mul_zero, Nat.div_zero] at hq
      omega
    have hq1 : q * (16 * n) ≤ D * D := by
      rw [hq]
      exact Nat.div_mul_le_self _ _
    have h8 : 8 * q ≤ D := by
      have h : (8 * q) * (2 * n) ≤ D * (2 * n) :=
        calc (8 * q) * (2 * n) = q * (16 * n) := by ring
          _ ≤ D * D := hq1
          _ ≤ D * (2 * n) := Nat.mul_le_mul_left D hD
      exact Nat.le_of_mul_le_mul_right h (by omega)
    obtain ⟨j, hj⟩ : ∃ j, j = D / (2 * q) := ⟨_, rfl⟩
    have hj1 : 2 * (q * j) ≤ D := by
      have h := Nat.div_mul_le_self D (2 * q)
      rw [← hj] at h
      calc 2 * (q * j) = j * (2 * q) := by ring
        _ ≤ D := h
    have hj2 : D < 2 * (q * j) + 2 * q := by
      have h := Nat.lt_mul_div_succ D (by omega : 0 < 2 * q)
      rw [← hj] at h
      calc D < 2 * q * (j + 1) := h
        _ = 2 * (q * j) + 2 * q := by ring
    have hj3 : 3 * D ≤ 8 * (q * j) := by omega
    have hjj : 2 * n ≤ j * j * q := by
      have h10 : q * (144 * n) ≤ q * (64 * (j * j * q)) :=
        calc q * (144 * n) = 9 * (q * (16 * n)) := by ring
          _ ≤ 9 * (D * D) := Nat.mul_le_mul_left 9 hq1
          _ = (3 * D) * (3 * D) := by ring
          _ ≤ (8 * (q * j)) * (8 * (q * j)) := Nat.mul_le_mul hj3 hj3
          _ = q * (64 * (j * j * q)) := by ring
      have h11 := Nat.le_of_mul_le_mul_left h10 hqpos
      omega
    have hres := resW_of_dagRefutes_sqrt hn hX hvars hφ ⟨L, hL, h0, le_refl _⟩ hlt hjj
    have e : 2 * j * q = 2 * (q * j) := by ring
    exact hw (hres.mono (by rw [e]; omega))

/-- **Short resolution proofs are narrow**, logarithmic form. A formula over at most `n`
variables with clauses of width at most `k` and a DAG-like refutation with at most `S` lines has
a refutation of width at most `k + D`, for every `D` with `16 * n * (log₂ S + 1) ≤ D ^ 2`. -/
theorem resW_of_dagRefutes_log {φ : CNF V} {X : Finset V} {n k D S : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k) (h : DagRefutes φ S)
    (hD : 16 * n * (Nat.log 2 S + 1) ≤ D * D) : ResW φ (k + D) ∅ := by
  obtain ⟨L, hL, h0, hlen⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (resW_two_mul_of_dag hX hvars hL h0).mono (by omega)
  · by_contra hw
    have h1 := two_pow_le_dag_length hX hvars hφ hw hL h0
    have h2 : Nat.log 2 S + 1 ≤ D * D / (16 * n) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (Nat.log 2 S + 1) * (16 * n) = 16 * n * (Nat.log 2 S + 1) := by ring
        _ ≤ D * D := hD
    have h3 : 2 ^ (Nat.log 2 S + 1) ≤ S :=
      (Nat.pow_le_pow_right two_pos h2).trans (h1.trans hlen)
    exact absurd (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S) (not_lt.mpr h3)

/-- **Short resolution proofs are narrow**, in the form `width ≤ k + O(√(n log S))`. A formula
over at most `n` variables with clauses of width at most `k` and a DAG-like refutation with at
most `S` lines has a refutation of width at most `k + ⌊√(16 * n * (log₂ S + 1))⌋ + 1`. -/
theorem resW_of_dagRefutes_sqrt_log {φ : CNF V} {X : Finset V} {n k S : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k) (h : DagRefutes φ S) :
    ResW φ (k + (Nat.sqrt (16 * n * (Nat.log 2 S + 1)) + 1)) ∅ :=
  resW_of_dagRefutes_log hX hvars hφ h (Nat.lt_succ_sqrt _).le

/-- The size-width relation for the least width of a refutation. -/
theorem minWidth_le_add_sqrt {φ : CNF V} {X : Finset V} {n k S : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k) (h : DagRefutes φ S) :
    minWidth φ ≤ k + (Nat.sqrt (16 * n * (Nat.log 2 S + 1)) + 1) :=
  minWidth_le (resW_of_dagRefutes_sqrt_log hX hvars hφ h)

/-- The size lower bound in terms of the least width `w` of a refutation: every DAG-like
refutation has at least `2 ^ ((w - k - 1) ^ 2 / (16 * n))` lines. -/
theorem two_pow_le_dag_length_minWidth {φ : CNF V} {X : Finset V} {n k : ℕ} (hX : X.card ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k)
    {L : List (Finset (Lit V))} (hL : Dag φ L) (h0 : ∅ ∈ L) :
    2 ^ ((minWidth φ - (k + 1)) * (minWidth φ - (k + 1)) / (16 * n)) ≤ L.length := by
  rcases Nat.eq_zero_or_pos (minWidth φ - (k + 1)) with hz | hpos
  · rw [hz, Nat.zero_mul, Nat.zero_div, pow_zero]
    exact List.length_pos_of_mem h0
  · refine two_pow_le_dag_length hX hvars hφ (fun hw => ?_) hL h0
    have h1 := minWidth_le hw
    omega

/-- The least number of lines of a DAG-like resolution refutation of `φ` (and `0` if `φ` is
satisfiable). -/
noncomputable def minDagSize (φ : CNF V) : ℕ := sInf {s | DagRefutes φ s}

/-- An unsatisfiable formula has a DAG-like refutation with `minDagSize φ` lines. -/
theorem dagRefutes_minDagSize {φ : CNF V} (h : ¬ Satisfiable φ) :
    DagRefutes φ (minDagSize φ) :=
  Nat.sInf_mem (s := {s | DagRefutes φ s}) ((unsat_iff_exists_dagRefutes φ).mp h)

/-- No DAG-like refutation has fewer than `minDagSize φ` lines. -/
theorem minDagSize_le {φ : CNF V} {L : List (Finset (Lit V))} (hL : Dag φ L) (h0 : ∅ ∈ L) :
    minDagSize φ ≤ L.length :=
  Nat.sInf_le (s := {s | DagRefutes φ s}) ⟨L, hL, h0, le_refl _⟩

/-- DAG-like refutations are at most as long as tree-like ones. -/
theorem minDagSize_le_size {φ : CNF V} (t : TreeRes φ ∅) : minDagSize φ ≤ t.size :=
  Nat.sInf_le (s := {s | DagRefutes φ s}) t.dagRefutes

/-- **Width is at most `k + O(√(n log S))`**, for the least width and the least DAG-like size of
a refutation of an unsatisfiable formula over at most `n` variables with clauses of width at
most `k`. -/
theorem minWidth_le_add_sqrt_minDagSize {φ : CNF V} {X : Finset V} {n k : ℕ}
    (hunsat : ¬ Satisfiable φ) (hX : X.card ≤ n) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X)
    (hφ : ∀ c ∈ φ, width c ≤ k) :
    minWidth φ ≤ k + (Nat.sqrt (16 * n * (Nat.log 2 (minDagSize φ) + 1)) + 1) :=
  minWidth_le_add_sqrt hX hvars hφ (dagRefutes_minDagSize hunsat)

/-- **Size is at least `2 ^ ((w - k - 1) ^ 2 / (16 * n))`**, for the least width `w` and the
least DAG-like size of a refutation of an unsatisfiable formula over at most `n` variables with
clauses of width at most `k`. -/
theorem two_pow_le_minDagSize {φ : CNF V} {X : Finset V} {n k : ℕ} (hunsat : ¬ Satisfiable φ)
    (hX : X.card ≤ n) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ X) (hφ : ∀ c ∈ φ, width c ≤ k) :
    2 ^ ((minWidth φ - (k + 1)) * (minWidth φ - (k + 1)) / (16 * n)) ≤ minDagSize φ := by
  obtain ⟨L, hL, h0, hlen⟩ := dagRefutes_minDagSize hunsat
  exact (two_pow_le_dag_length_minWidth hX hvars hφ hL h0).trans hlen

/-! ## An instance, and the application to Tseitin formulas -/

/-- The formula `x ∧ ¬x` has a DAG-like refutation with at most `6` lines. -/
theorem contra_dagRefutes (v : V) : DagRefutes (contra v) 6 :=
  (contraTree v).dagRefutes

/-- The hypotheses of `resW_of_dagRefutes` hold for `contra v` with `n = 1`, `d = 1`, `b = 3`
and `k = 1`. -/
theorem contra_resW_of_dag (v : V) : ResW (contra v) 5 ∅ :=
  resW_of_dagRefutes (X := {v}) (n := 1) (d := 1) (b := 3) (k := 1) (by simp)
    (by simp [contra]) (contra_width v) (contra_dagRefutes v) (by norm_num)

section Tseitin

open PvsNP.TseitinFormula

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- **DAG-like size lower bound for Tseitin formulas, conditional on expansion.** Let every
vertex have at most `Δ` edges, let every nonempty set of fewer than `m` vertices have a
boundary edge, and let every set of `m` to `2 * m - 2` vertices have more than `Δ + D` boundary
edges. Then every DAG-like resolution refutation of the Tseitin formula has at least
`2 ^ (D ^ 2 / (16 * N))` lines, where `N` is the number of edges. This is exponential in `N`
only when `D` is linear in `N`. For graphs of bounded degree that needs expander graphs, which
are not constructed here; the complete graphs treated below have unbounded degree. -/
theorem tseitin_dag_lower_bound {inc : W → Finset E} {χ : W → ZMod 2} {m Δ D : ℕ} (hm : 2 ≤ m)
    (hΔ : ∀ v, (inc v).card ≤ Δ)
    (hconn : ∀ S : Finset W, S.Nonempty → S.card < m → (boundary inc S).Nonempty)
    (hexp : ∀ S : Finset W, m ≤ S.card → S.card ≤ 2 * m - 2 → Δ + D < (boundary inc S).card)
    {L : List (Finset (Lit E))} (hL : Dag (tseitin inc χ) L) (h0 : ∅ ∈ L) :
    2 ^ (D * D / (16 * Fintype.card E)) ≤ L.length :=
  two_pow_le_dag_length (X := Finset.univ) (le_of_eq Finset.card_univ)
    (fun _ _ _ _ => Finset.mem_univ _) (width_tseitin_le hΔ) (not_resW_tseitin hm hconn hexp)
    hL h0

/-- For the grid the bound above says nothing. Its formula has clauses of width `4` and no
refutation of width `k = 4 + (k - 4)`, so `D = k - 4`, and with `N = 2 * k * (k + 1)` edges the
exponent `D ^ 2 / (16 * N)` is `0`. -/
theorem grid_dag_exponent_eq_zero (k : ℕ) :
    (k - 4) * (k - 4) / (16 * Fintype.card (GridEdge k)) = 0 := by
  rw [card_gridEdge, Nat.div_eq_zero_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left
    rfl
  · right
    have h1 : (k - 4) * (k - 4) ≤ k * k := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h2 : 16 * (2 * k * (k + 1)) = k * k + (31 * (k * k) + 32 * k) := by ring
    omega

end Tseitin

/-! ## Complete graphs: an unconditional instance -/

section Complete

open PvsNP.TseitinFormula

/-- The edges of the complete graph on `v` vertices: the unordered pairs of distinct
vertices. -/
abbrev CompleteEdge (v : ℕ) : Type := {e : Sym2 (Fin v) // ¬ e.IsDiag}

/-- The edges of the complete graph at the vertex `u`. -/
def completeInc (v : ℕ) (u : Fin v) : Finset (CompleteEdge v) :=
  Finset.univ.filter fun e => u ∈ e.1

/-- A charge with odd total: the vertex `0` is odd and the others are even. -/
def completeCharge (v : ℕ) (u : Fin v) : ZMod 2 := if (u : ℕ) = 0 then 1 else 0

/-- The Tseitin formula of the complete graph on `3 * t` vertices with one odd vertex. It has
`(3 * t).choose 2` variables, one for each edge. -/
noncomputable def completeTseitin (t : ℕ) : CNF (CompleteEdge (3 * t)) :=
  tseitin (completeInc (3 * t)) (completeCharge (3 * t))

/-- The edges at `u` are the edges with endpoint `u`. -/
theorem mem_completeInc {v : ℕ} {u : Fin v} {e : CompleteEdge v} :
    e ∈ completeInc v u ↔ u ∈ e.1 := by
  simp [completeInc]

/-- Every vertex of the complete graph on `v` vertices has at most `v - 1` edges. -/
theorem card_completeInc_le (v : ℕ) (u : Fin v) : (completeInc v u).card ≤ v - 1 := by
  have h1 : ((completeInc v u).image Subtype.val).card = (completeInc v u).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have h2 : (completeInc v u).image Subtype.val ⊆
      ((Finset.univ : Finset (Fin v)).erase u).image fun w => s(u, w) := by
    intro e he
    obtain ⟨⟨e', hd⟩, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w, rfl⟩ : ∃ w, e' = s(u, w) := mem_completeInc.mp he'
    refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    rintro rfl
    exact hd (Sym2.mk_isDiag_iff.mpr rfl)
  calc (completeInc v u).card = ((completeInc v u).image Subtype.val).card := h1.symm
    _ ≤ (((Finset.univ : Finset (Fin v)).erase u).image fun w => s(u, w)).card :=
      Finset.card_le_card h2
    _ ≤ ((Finset.univ : Finset (Fin v)).erase u).card := Finset.card_image_le
    _ = v - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Every edge of the complete graph has exactly two endpoints. -/
theorem complete_two (v : ℕ) (e : CompleteEdge v) :
    (Finset.univ.filter fun u => e ∈ completeInc v u).card = 2 := by
  obtain ⟨e, hd⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
    have hset : (Finset.univ.filter fun u =>
        (⟨s(a, b), hd⟩ : CompleteEdge v) ∈ completeInc v u) = {a, b} := by
      ext u
      simp only [mem_completeInc, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hset, Finset.card_pair hab]

/-- **Edge expansion of the complete graph**: a set `S` of vertices has at least
`|S| * (v - |S|)` boundary edges. -/
theorem le_card_boundary_complete {v : ℕ} (S : Finset (Fin v)) :
    S.card * (v - S.card) ≤ (boundary (completeInc v) S).card := by
  have h1 : (S ×ˢ Sᶜ).card = S.card * (v - S.card) := by
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
  have hinj : Set.InjOn (fun p : Fin v × Fin v => s(p.1, p.2)) (S ×ˢ Sᶜ : Finset _) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_compl] at hab hab'
    rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · exact absurd hab.1 (by rw [show a = b' from e1]; exact hab'.2)
  have hsub : (S ×ˢ Sᶜ).image (fun p : Fin v × Fin v => s(p.1, p.2)) ⊆
      (boundary (completeInc v) S).image Subtype.val := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product, Finset.mem_compl] at hab
    have hd : ¬ (s(a, b)).IsDiag := fun h => hab.2 (Sym2.mk_isDiag_iff.mp h ▸ hab.1)
    refine Finset.mem_image.mpr ⟨⟨s(a, b), hd⟩, ?_, rfl⟩
    have hset : (S.filter fun u => (⟨s(a, b), hd⟩ : CompleteEdge v) ∈ completeInc v u) =
        {a} := by
      ext u
      simp only [mem_completeInc, Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, rfl | rfl⟩
        · rfl
        · exact absurd hu hab.2
      · rintro rfl
        exact ⟨hab.1, Or.inl rfl⟩
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset, Finset.card_singleton]
  calc S.card * (v - S.card) = (S ×ˢ Sᶜ).card := h1.symm
    _ = ((S ×ˢ Sᶜ).image fun p : Fin v × Fin v => s(p.1, p.2)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((boundary (completeInc v) S).image Subtype.val).card := Finset.card_le_card hsub
    _ ≤ (boundary (completeInc v) S).card := Finset.card_image_le

/-- The complete graph on `v` vertices has `v.choose 2`, that is `v * (v - 1) / 2`, edges. -/
theorem card_completeEdge (v : ℕ) : Fintype.card (CompleteEdge v) = v.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- **Width lower bound for complete graphs.** The Tseitin formula of the complete graph on
`3 * t` vertices, with any charges, has no resolution refutation of width `2 * t ^ 2 - 1`. -/
theorem complete_not_resW {t : ℕ} (ht : 1 ≤ t) (χ : Fin (3 * t) → ZMod 2) :
    ¬ ResW (tseitin (completeInc (3 * t)) χ) (2 * t * t - 1) ∅ := by
  refine not_resW_tseitin (m := t + 1) (by omega) (fun S hne hlt => ?_) (fun S hlo hhi => ?_)
  · rw [← Finset.card_pos]
    exact lt_of_lt_of_le (Nat.mul_pos hne.card_pos (by omega)) (le_card_boundary_complete S)
  · have h := le_card_boundary_complete S
    obtain ⟨i, hi⟩ : ∃ i, S.card = t + i := ⟨S.card - t, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, t = i + j := ⟨t - i, by omega⟩
    have h3 : 3 * t - S.card = i + 2 * j := by omega
    rw [h3, hi] at h
    have h4 : 2 * t * t ≤ (t + i) * (i + 2 * j) := by
      have e : (t + i) * (i + 2 * j) = 2 * t * t + i * j := by
        rw [hj]
        ring
      rw [e]
      exact Nat.le_add_right _ _
    have h5 : 0 < 2 * t * t := Nat.mul_pos (by omega) (by omega)
    omega

/-- The clauses of the complete-graph formulas have width at most `3 * t - 1`. -/
theorem width_complete_le (t : ℕ) (χ : Fin (3 * t) → ZMod 2) :
    ∀ c ∈ tseitin (completeInc (3 * t)) χ, width c ≤ 3 * t - 1 :=
  width_tseitin_le (card_completeInc_le (3 * t))

/-- The complete-graph formula has at most `3 * t * 2 ^ (3 * t - 2)` clauses. -/
theorem length_complete_le (t : ℕ) (χ : Fin (3 * t) → ZMod 2) :
    (tseitin (completeInc (3 * t)) χ).length ≤ 3 * t * 2 ^ (3 * t - 2) := by
  have h := length_tseitin_le (χ := χ) (card_completeInc_le (3 * t))
  rw [Fintype.card_fin] at h
  exact h

/-- The complete-graph formula with odd total charge is unsatisfiable. -/
theorem complete_unsat {v : ℕ} {χ : Fin v → ZMod 2} (hχ : ∑ u, χ u = 1) :
    ¬ Satisfiable (tseitin (completeInc v) χ) :=
  tseitin_unsat (complete_two v) hχ

/-- The charge `completeCharge` has odd total. -/
theorem sum_completeCharge {v : ℕ} (hv : 0 < v) : ∑ u, completeCharge v u = 1 := by
  rw [Finset.sum_eq_single (⟨0, hv⟩ : Fin v)]
  · simp [completeCharge]
  · intro u _ hu
    have hne : (u : ℕ) ≠ 0 := fun h => hu (Fin.ext h)
    simp [completeCharge, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The formula `completeTseitin t` is unsatisfiable. -/
theorem completeTseitin_unsat {t : ℕ} (ht : 1 ≤ t) : ¬ Satisfiable (completeTseitin t) :=
  complete_unsat (sum_completeCharge (by omega))

/-- The formula `completeTseitin t` has a DAG-like resolution refutation. -/
theorem completeTseitin_refutable {t : ℕ} (ht : 1 ≤ t) : ∃ s, DagRefutes (completeTseitin t) s :=
  (unsat_iff_exists_dagRefutes _).mp (completeTseitin_unsat ht)

/-- **Lower bound for general resolution on complete graphs.** Every DAG-like resolution
refutation of the Tseitin formula of the complete graph on `3 * t` vertices, with any charges,
has at least `2 ^ ((2 * t - 3) ^ 2 / 72)` lines. The formula has `(3 * t).choose 2` variables,
so this is exponential in the number of variables. The formula has up to
`3 * t * 2 ^ (3 * t - 2)` clauses (`length_complete_le`; in fact exactly that many, which is
not proved here), so the bound should be read as superpolynomial, not exponential, in the size
of the formula; `completeTseitin_superpolynomial` makes this precise. -/
theorem complete_dag_lower_bound {t : ℕ} (χ : Fin (3 * t) → ZMod 2)
    {L : List (Finset (Lit (CompleteEdge (3 * t))))}
    (hL : Dag (tseitin (completeInc (3 * t)) χ) L) (h0 : ∅ ∈ L) :
    2 ^ ((2 * t - 3) ^ 2 / 72) ≤ L.length := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · have hz : 2 * t - 3 = 0 := by omega
    rw [hz]
    exact List.length_pos_of_mem h0
  · obtain ⟨u, hu⟩ : ∃ u, 2 * t = u + 3 := ⟨2 * t - 3, by omega⟩
    have hu' : 2 * t - 3 = u := by omega
    rw [hu']
    have hw : ¬ ResW (tseitin (completeInc (3 * t)) χ) (3 * t - 1 + t * u) ∅ := by
      have e : 3 * t - 1 + t * u = 2 * t * t - 1 := by
        have e' : 2 * t * t = t * u + 3 * t :=
          calc 2 * t * t = t * (2 * t) := by ring
            _ = t * (u + 3) := by rw [hu]
            _ = t * u + 3 * t := by ring
        omega
      rw [e]
      exact complete_not_resW (by omega) χ
    have hmain := two_pow_le_dag_length (X := Finset.univ) (n := (3 * t).choose 2)
      (le_of_eq (by rw [Finset.card_univ, card_completeEdge]))
      (fun _ _ _ _ => Finset.mem_univ _) (width_complete_le t χ) hw hL h0
    refine le_trans (Nat.pow_le_pow_right two_pos ?_) hmain
    have hpos : 0 < 16 * (3 * t).choose 2 :=
      Nat.mul_pos (by norm_num) (Nat.choose_pos (by omega))
    have hN : 16 * (3 * t).choose 2 ≤ 72 * (t * t) := by
      rw [Nat.choose_two_right]
      have h1 := Nat.div_mul_le_self (3 * t * (3 * t - 1)) 2
      have h2 : 3 * t * (3 * t - 1) ≤ 3 * t * (3 * t) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : 3 * t * (3 * t) = 9 * (t * t) := by ring
      omega
    rw [Nat.le_div_iff_mul_le hpos]
    calc u ^ 2 / 72 * (16 * (3 * t).choose 2) ≤ u ^ 2 / 72 * (72 * (t * t)) :=
        Nat.mul_le_mul_left _ hN
      _ = (u ^ 2 / 72 * 72) * (t * t) := by ring
      _ ≤ u ^ 2 * (t * t) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = t * u * (t * u) := by ring

/-- **General resolution is not polynomially bounded.** For every exponent `c` and every
`t ≥ 360 * c + 9`, each DAG-like resolution refutation of the unsatisfiable formula
`completeTseitin t` has more than `(3 * t * m) ^ c` lines, where `m` is the number of clauses
of the formula. Every clause has width at most `3 * t - 1` (`width_complete_le`), so
`3 * t * m` bounds the sum of the widths of the clauses. Refutations exist
(`completeTseitin_refutable`), so the statement is not vacuous. -/
theorem completeTseitin_superpolynomial (c t : ℕ) (ht : 360 * c + 9 ≤ t)
    {L : List (Finset (Lit (CompleteEdge (3 * t))))} (hL : Dag (completeTseitin t) L)
    (h0 : ∅ ∈ L) : (3 * t * (completeTseitin t).length) ^ c < L.length := by
  have hlow := complete_dag_lower_bound (completeCharge (3 * t)) hL h0
  have hlen := length_complete_le t (completeCharge (3 * t))
  have h3t : 3 * t ≤ 2 ^ (t + 2) := by
    have h := Nat.lt_two_pow_self (n := t)
    rw [pow_add]
    omega
  have hsize : 3 * t * (completeTseitin t).length ≤ 2 ^ (5 * t + 2) :=
    calc 3 * t * (completeTseitin t).length ≤ 2 ^ (t + 2) * (2 ^ (t + 2) * 2 ^ (3 * t - 2)) :=
        Nat.mul_le_mul h3t (hlen.trans (Nat.mul_le_mul_right _ h3t))
      _ = 2 ^ (5 * t + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  have hexp : (5 * t + 2) * c < (2 * t - 3) ^ 2 / 72 := by
    have h1 : t * t ≤ (2 * t - 3) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : t * (360 * c + 9) ≤ t * t := Nat.mul_le_mul_left t ht
    have h3 : ((5 * t + 2) * c + 1) * 72 ≤ t * t := by
      have e1 : t * (360 * c + 9) = 360 * (t * c) + 9 * t := by ring
      have e2 : ((5 * t + 2) * c + 1) * 72 = 360 * (t * c) + 144 * c + 72 := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (h3.trans h1)
  calc (3 * t * (completeTseitin t).length) ^ c ≤ (2 ^ (5 * t + 2)) ^ c :=
      Nat.pow_le_pow_left hsize c
    _ = 2 ^ ((5 * t + 2) * c) := (pow_mul _ _ _).symm
    _ < 2 ^ ((2 * t - 3) ^ 2 / 72) := Nat.pow_lt_pow_right (by norm_num) hexp
    _ ≤ L.length := hlow

/-- The same statement for the least size of a refutation: `minDagSize (completeTseitin t)` is
larger than any fixed power of the size of the formula, once `t` is large. -/
theorem completeTseitin_minDagSize (c t : ℕ) (ht : 360 * c + 9 ≤ t) :
    (3 * t * (completeTseitin t).length) ^ c < minDagSize (completeTseitin t) := by
  obtain ⟨L, hL, h0, hlen⟩ := dagRefutes_minDagSize (completeTseitin_unsat (t := t) (by omega))
  exact lt_of_lt_of_le (completeTseitin_superpolynomial c t ht hL h0) hlen

end Complete

end PvsNP.ResWidth
