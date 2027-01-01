import Mathlib
import PvsNP.CSP
import PvsNP.ResWidth
import PvsNP.Haken

/-!
# 2-SAT and Horn-SAT: two tractable cases with explicit polynomial bounds

Formulas are the list CNFs of `PvsNP.CSP`. Derived clauses are finite sets of literals, and
`ResW φ w c` is the width-bounded resolution of `PvsNP.ResWidth`. Throughout, `n` stands for
`(vars φ).card`, the number of variables that occur in `φ`.

## 2-SAT

* `unsat_iff_resW_two`: if every clause of `φ` has at most two literals, then `φ` is
  unsatisfiable exactly when the empty clause has a resolution derivation of width two
  (`ResW φ 2 ∅`).
* `card_small_le`: over `n` variables there are at most `2 n² + n + 1` clauses with at most
  two literals.
* `sat φ k`: the computable saturation. Round `0` is the set of clauses of `φ`, and every
  round adds all resolvents with at most two literals. It is monotone (`sat_mono`), it stops
  changing after `2 n² + n + 1` rounds (`sat_fixed`, `sat_eq`), and the empty clause is in
  `sat φ (2 n² + n + 1)` exactly when `φ` is unsatisfiable (`sat_decides`). The Boolean test
  is `twoSat` (`twoSat_iff`).
* `exists_short_refutation`: an unsatisfiable 2-CNF has a resolution refutation with pairwise
  distinct lines, each with at most two literals, and at most `2 n² + n + 1` lines in all.
  The format is `Lines` (a list of clauses; every line is a clause of `φ` or a resolvent of
  two earlier lines; no weakening). It is sound (`Lines.sound`) and its proofs are `ResW`
  derivations (`Lines.resW`).
* `exists_short_resLines`: the same in the list format `Haken.ResLines` of
  `PvsNP/Haken.lean`, with at most `3 * (2 n² + n + 1)` lines. In that format
  `Haken.resolution_php_lower_bound` says that every refutation of the pigeonhole formula
  `php m` has at least `2 ^ (m / 90)` lines. The pigeonhole formulas are not 2-CNFs.
* `resW_three_incomplete`: the first theorem fails for three literals per clause. The formula
  `ResWidth.noThreeEqual` is an unsatisfiable 3-CNF with no refutation of width three.

## Horn-SAT

* `Horn φ`: every clause of `φ` has at most one positive literal.
* `hornStep φ T`: one round of forward chaining, a single pass over the clauses of `φ`
  (`mem_hornStep` says what it adds). `hornClosure φ` is the result of `n` rounds starting
  from the empty set. It is a fixed point, and more rounds change nothing
  (`hornStep_closure`, `chain_eq_closure`).
* `horn_sat_iff`: a Horn formula is satisfiable exactly when no purely negative clause has
  all its variables in the closure. `horn_least_model`: in that case the closure is the
  least model. The Boolean test is `hornSat` (`hornSat_iff`).
* `horn_unit_refutation`, `horn_unit_refutation'`: an unsatisfiable Horn formula whose
  clauses have at most `w` literals has a refutation by positive unit resolution (`ULines`:
  one premise of every step is a positive unit clause) with at most `(n + 1) * (w + 1)`
  lines, hence at most `(n + 1) * (n + 2)` lines. `horn_unsat_iff_ulines`: positive unit
  resolution is sound and complete for Horn formulas.

## Ideas of the proofs

2-SAT. Read a derivable clause `{¬ l, l'}` as an implication `l → l'` (`Imp`). Implications
compose by one resolution step, so the literals forced by `l` are those it implies directly.
If the empty clause is not derivable, go through the variables of `φ` and keep a set of
literals that is consistent and closed under the implications (`exists_trail`). For a new
variable one of its two literals forces a consistent set, because otherwise both unit
clauses on the variable are derivable and then so is the empty clause; and the forced set
does not clash with the earlier literals, because those are closed under the implications.
The final set contains a literal of every derivable clause, so it gives a model.

Bounds. An operator on finite sets that only adds elements of a fixed set `U` reaches a
fixed point within `U.card` rounds (`iterate_fixed`). This is used with the clauses of at
most two literals for the saturation and with the variables of `φ` for forward chaining.

Horn-SAT. Every variable derived by forward chaining is true in every model. Conversely the
assignment "true exactly on the closure" satisfies every clause with a positive literal,
because the closure is a fixed point, and it satisfies the purely negative clauses by
assumption.

## What the bounds mean, and what is not proved

These are decision procedures with explicit polynomial bounds stated combinatorially: the
number of clauses, of rounds and of proof lines. A round of the saturation looks at pairs of
clauses from a set of at most `2 n² + n + 1` clauses, and a round of forward chaining is one
pass over the clauses; this count of elementary operations is a remark, not a theorem of
the file. The procedures are Lean functions and are not connected to the Turing-machine
class `P` of this project, so the file does not prove "2-SAT is in `P`" in that formal
sense. The method stops at three literals per clause: a resolvent of two clauses with three
literals can have four, so the clauses to saturate are no longer drawn from a set of
polynomial size, and `resW_three_incomplete` shows that width three is not enough. That
refutations of 3-CNFs need unbounded width is a known theorem that is not proved here.
Nothing in this file says anything about P versus NP.
-/

namespace PvsNP.TwoSAT

open PvsNP.SAT PvsNP.ResWidth

variable {V : Type} [DecidableEq V]

/-! ## Literals and the variables of a formula -/

/-- The complementary literal. -/
def neg (l : Lit V) : Lit V := (l.1, !l.2)

omit [DecidableEq V] in
@[simp] theorem neg_neg (l : Lit V) : neg (neg l) = l := by
  obtain ⟨v, b⟩ := l
  simp [neg]

omit [DecidableEq V] in
theorem neg_ne (l : Lit V) : neg l ≠ l := by
  obtain ⟨v, b⟩ := l
  simp [neg]

/-- The set of variables that occur in `φ`. -/
def vars (φ : CNF V) : Finset V := (φ.flatMap fun c => c.map Prod.fst).toFinset

theorem mem_vars {φ : CNF V} {c : Clause V} {l : Lit V} (hc : c ∈ φ) (hl : l ∈ c) :
    l.1 ∈ vars φ :=
  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)

/-! ## Part 1: width-2 resolution is complete for 2-CNF -/

section Complete

variable {φ : CNF V}

/-- Resolution on a literal, in width `w`. -/
theorem resL {w : ℕ} {c d : Finset (Lit V)} (l : Lit V) (h₁ : ResW φ w (insert l c))
    (h₂ : ResW φ w (insert (neg l) d)) (hw : (c ∪ d).card ≤ w) : ResW φ w (c ∪ d) :=
  ResW.res' l.1 l.2 h₁ h₂ hw

/-- `Imp φ l l'`: the clause `¬ l ∨ l'`, read as the implication `l → l'`, has a resolution
derivation of width `2` from `φ`. -/
def Imp (φ : CNF V) (l l' : Lit V) : Prop := ResW φ 2 {neg l, l'}

/-- Implications compose: this is one resolution step. -/
theorem Imp.trans {l l' l'' : Lit V} (h₁ : Imp φ l l') (h₂ : Imp φ l' l'') : Imp φ l l'' := by
  have h₁' : ResW φ 2 (insert l' {neg l}) := by
    rw [Finset.pair_comm]
    exact h₁
  have h := resL l' h₁' h₂ ((Finset.card_union_le _ _).trans (by simp))
  rwa [← Finset.insert_eq] at h

/-- The contrapositive of an implication is the same clause. -/
theorem Imp.contra {l l' : Lit V} (h : Imp φ l l') : Imp φ (neg l') (neg l) := by
  unfold Imp at h ⊢
  rw [neg_neg, Finset.pair_comm]
  exact h

/-- A unit clause `l` is the implication `¬ l → l`. -/
theorem imp_neg_self {l : Lit V} : Imp φ (neg l) l ↔ ResW φ 2 {l} := by
  unfold Imp
  rw [neg_neg, Finset.pair_eq_singleton]

/-- A clause with two literals is an implication. -/
theorem imp_neg_iff {l l' : Lit V} : Imp φ (neg l) l' ↔ ResW φ 2 {l, l'} := by
  unfold Imp
  rw [neg_neg]

/-- A set of literals that does not contain a literal together with its complement. -/
def Consistent (T : Set (Lit V)) : Prop := ∀ l ∈ T, neg l ∉ T

/-- A set of literals that is closed under the derivable implications. -/
def Closed (φ : CNF V) (T : Set (Lit V)) : Prop := ∀ l ∈ T, ∀ l', Imp φ l l' → l' ∈ T

/-- The literals forced by `l`: `l` itself and everything it implies. Because implications
compose, one step is enough. -/
def Forced (φ : CNF V) (l : Lit V) : Set (Lit V) := {l' | l' = l ∨ Imp φ l l'}

theorem forced_closed (φ : CNF V) (l : Lit V) : Closed φ (Forced φ l) := by
  rintro l' (rfl | h) l'' h'
  · exact Or.inr h'
  · exact Or.inr (h.trans h')

/-- If the literals forced by `l` clash, the unit clause `¬ l` is derivable. -/
theorem unit_of_clash {l l' : Lit V} (h : l' ∈ Forced φ l) (h' : neg l' ∈ Forced φ l) :
    ResW φ 2 {neg l} := by
  rcases h with h | h
  · rcases h' with h' | h'
    · rw [h] at h'
      exact absurd h' (neg_ne l)
    · rw [h] at h'
      exact imp_neg_self.mp (by rw [neg_neg]; exact h')
  · rcases h' with h' | h'
    · have e : l' = neg l := by rw [← h', neg_neg]
      rw [e] at h
      exact imp_neg_self.mp (by rw [neg_neg]; exact h)
    · have h₁ : ResW φ 2 (insert l' {neg l}) := by
        rw [Finset.pair_comm]
        exact h
      have h₂ : ResW φ 2 (insert (neg l') {neg l}) := by
        rw [Finset.pair_comm]
        exact h'
      have hres := resL l' h₁ h₂ (by simp)
      rwa [Finset.union_self] at hres

/-- If the empty clause is not derivable, one of the two values of a variable forces a
consistent set. -/
theorem exists_consistent_forced (h0 : ¬ ResW φ 2 ∅) (v : V) :
    ∃ b : Bool, Consistent (Forced φ (v, b)) := by
  by_contra hno
  have key : ∀ b : Bool, ResW φ 2 {(v, !b)} := by
    intro b
    by_contra hb
    refine hno ⟨b, fun l hl hl' => hb ?_⟩
    exact unit_of_clash hl hl'
  have h₁ : ResW φ 2 (insert (v, true) ∅) := by simpa using key false
  have h₂ : ResW φ 2 (insert (v, false) ∅) := by simpa using key true
  exact h0 (by simpa using ResW.res v h₁ h₂ (by simp))

/-- **The construction.** If the empty clause is not derivable in width `2`, then for every
list of variables there is a consistent set of literals, closed under the derivable
implications, that decides all variables of the list. -/
theorem exists_trail (h0 : ¬ ResW φ 2 ∅) (vs : List V) :
    ∃ T : Set (Lit V), Consistent T ∧ Closed φ T ∧
      ∀ v ∈ vs, (v, true) ∈ T ∨ (v, false) ∈ T := by
  induction vs with
  | nil => exact ⟨∅, fun l hl => absurd hl (Set.notMem_empty l),
      fun l hl => absurd hl (Set.notMem_empty l), fun v hv => absurd hv List.not_mem_nil⟩
  | cons v vs ih =>
    obtain ⟨T, hc, hcl, hdec⟩ := ih
    by_cases hv : (v, true) ∈ T ∨ (v, false) ∈ T
    · exact ⟨T, hc, hcl, fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ hv) (hdec u)⟩
    · obtain ⟨b, hb⟩ := exists_consistent_forced h0 v
      have hnb : neg (v, b) ∉ T := by
        intro h
        apply hv
        cases b
        · exact Or.inl h
        · exact Or.inr h
      -- a literal of `T` never clashes with a forced literal
      have hmix : ∀ l ∈ T, neg l ∉ Forced φ (v, b) := by
        rintro l hl (h | h)
        · apply hnb
          rw [← h, neg_neg]
          exact hl
        · have h' : Imp φ l (neg (v, b)) := by
            have := h.contra
            rwa [neg_neg] at this
          exact hnb (hcl l hl _ h')
      refine ⟨T ∪ Forced φ (v, b), ?_, ?_, ?_⟩
      · rintro l (hl | hl) (hl' | hl')
        · exact hc l hl hl'
        · exact hmix l hl hl'
        · exact hmix (neg l) hl' (by rw [neg_neg]; exact hl)
        · exact hb l hl hl'
      · rintro l (hl | hl) l' h
        · exact Or.inl (hcl l hl l' h)
        · exact Or.inr (forced_closed φ (v, b) l hl l' h)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · have hmem : (u, b) ∈ T ∪ Forced φ (u, b) := Or.inr (Or.inl rfl)
          cases b
          · exact Or.inr hmem
          · exact Or.inl hmem
        · exact (hdec u hu).imp (fun h => Or.inl h) (fun h => Or.inl h)

/-- A consistent closed set of literals contains a literal of every derivable clause whose
variables it decides. -/
theorem exists_mem_trail {T : Set (Lit V)} (hcl : Closed φ T) {c : Finset (Lit V)}
    (hS : ResW φ 2 c) (hne : c.Nonempty)
    (hdec : ∀ l ∈ c, (l.1, true) ∈ T ∨ (l.1, false) ∈ T) : ∃ l ∈ c, l ∈ T := by
  obtain ⟨l₁, hl₁⟩ := hne
  by_cases h₁ : l₁ ∈ T
  · exact ⟨l₁, hl₁, h₁⟩
  have hneg : neg l₁ ∈ T := by
    obtain ⟨v, b⟩ := l₁
    rcases hdec _ hl₁ with h | h <;> cases b
    · exact h
    · exact absurd h h₁
    · exact absurd h h₁
    · exact h
  by_cases h₂ : ∃ l₂ ∈ c, l₂ ≠ l₁
  · obtain ⟨l₂, hl₂, hne⟩ := h₂
    have hsub : ({l₁, l₂} : Finset (Lit V)) ⊆ c := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hl₁
      · rw [Finset.mem_singleton.mp hl]
        exact hl₂
    have hcard : c.card ≤ ({l₁, l₂} : Finset (Lit V)).card := by
      rw [Finset.card_pair (Ne.symm hne)]
      exact hS.card_le
    have e : ({l₁, l₂} : Finset (Lit V)) = c := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← e] at hS
    exact ⟨l₂, hl₂, hcl _ hneg l₂ (imp_neg_iff.mpr hS)⟩
  · have e : c = {l₁} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hl₁, fun l hl => by_contra fun hne => h₂ ⟨l, hl, hne⟩⟩
    rw [e] at hS
    exact absurd (hcl _ hneg l₁ (imp_neg_self.mpr hS)) h₁

/-- **Width-2 resolution is complete for 2-CNF.** A formula whose clauses have at most two
literals is unsatisfiable exactly when the empty clause has a resolution derivation in which
every clause has at most two literals. -/
theorem unsat_iff_resW_two (hφ : ∀ c ∈ φ, width c ≤ 2) : ¬ Satisfiable φ ↔ ResW φ 2 ∅ := by
  refine ⟨fun hunsat => ?_, ResW.unsat⟩
  by_contra h0
  apply hunsat
  obtain ⟨T, hc, hcl, hdec⟩ := exists_trail h0 (φ.flatMap fun c => c.map Prod.fst)
  classical
  refine ⟨fun v => decide ((v, true) ∈ T), fun c hcφ => ?_⟩
  have hS : ResW φ 2 c.toFinset := ResW.ax hcφ (hφ c hcφ)
  have hne : c.toFinset.Nonempty := Finset.nonempty_of_ne_empty fun e => h0 (e ▸ hS)
  obtain ⟨l, hl, hlT⟩ := exists_mem_trail hcl hS hne fun l hl =>
    hdec l.1 (List.mem_flatMap.mpr ⟨c, hcφ, List.mem_map.mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩⟩)
  refine ⟨l, List.mem_toFinset.mp hl, ?_⟩
  obtain ⟨v, b⟩ := l
  cases b
  · have : (v, true) ∉ T := hc _ hlT
    simp [this]
  · simp [hlT]

end Complete

/-! ## Iterating an operator that only adds elements of a fixed finite set -/

section Iterate

variable {α : Type} (f : Finset α → Finset α) {U T₀ : Finset α}

/-- The iterates stay inside the bounding set. -/
theorem iterate_subset (hU : ∀ T, T ⊆ U → f T ⊆ U) (h0 : T₀ ⊆ U) (k : ℕ) : f^[k] T₀ ⊆ U := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hU _ ih

/-- The iterates increase. -/
theorem iterate_mono (hinf : ∀ T, T ⊆ f T) (T₀ : Finset α) {j k : ℕ} (hjk : j ≤ k) :
    f^[j] T₀ ⊆ f^[k] T₀ := by
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hinf _)

/-- Once an iterate is a fixed point, all later iterates are equal to it. -/
theorem iterate_of_fixed (T₀ : Finset α) {j : ℕ} (hj : f (f^[j] T₀) = f^[j] T₀) (k : ℕ)
    (hjk : j ≤ k) : f^[k] T₀ = f^[j] T₀ := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [Function.iterate_succ_apply', ih, hj]

/-- A fixed point is reached within `U.card` rounds: every round that is not yet a fixed
point adds an element of `U`. -/
theorem exists_fixed (hinf : ∀ T, T ⊆ f T) (hU : ∀ T, T ⊆ U → f T ⊆ U) (h0 : T₀ ⊆ U) :
    ∃ j ≤ U.card, f (f^[j] T₀) = f^[j] T₀ := by
  have key : ∀ k, (∃ j ≤ k, f (f^[j] T₀) = f^[j] T₀) ∨ k ≤ (f^[k] T₀).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with ⟨j, hj, hfix⟩ | hcard
      · exact Or.inl ⟨j, Nat.le_succ_of_le hj, hfix⟩
      · by_cases hfix : f (f^[k] T₀) = f^[k] T₀
        · exact Or.inl ⟨k, Nat.le_succ k, hfix⟩
        · right
          rw [Function.iterate_succ_apply']
          have hss : f^[k] T₀ ⊂ f (f^[k] T₀) := (hinf _).ssubset_of_ne (Ne.symm hfix)
          exact Nat.succ_le_of_lt (hcard.trans_lt (Finset.card_lt_card hss))
  rcases key U.card with h | h
  · exact h
  · have e : f^[U.card] T₀ = U := Finset.eq_of_subset_of_card_le (iterate_subset f hU h0 _) h
    refine ⟨U.card, le_rfl, ?_⟩
    rw [e]
    exact Finset.Subset.antisymm (hU U (Finset.Subset.refl U)) (hinf U)

/-- After `U.card` rounds the iterate is a fixed point. -/
theorem iterate_fixed (hinf : ∀ T, T ⊆ f T) (hU : ∀ T, T ⊆ U → f T ⊆ U) (h0 : T₀ ⊆ U) {k : ℕ}
    (hk : U.card ≤ k) : f (f^[k] T₀) = f^[k] T₀ := by
  obtain ⟨j, hj, hfix⟩ := exists_fixed f hinf hU h0
  rw [iterate_of_fixed f T₀ hfix k (hj.trans hk), hfix]

/-- After `U.card` rounds nothing changes any more. -/
theorem iterate_eq (hinf : ∀ T, T ⊆ f T) (hU : ∀ T, T ⊆ U → f T ⊆ U) (h0 : T₀ ⊆ U) {k m : ℕ}
    (hk : U.card ≤ k) (hm : U.card ≤ m) : f^[k] T₀ = f^[m] T₀ := by
  obtain ⟨j, hj, hfix⟩ := exists_fixed f hinf hU h0
  rw [iterate_of_fixed f T₀ hfix k (hj.trans hk), iterate_of_fixed f T₀ hfix m (hj.trans hm)]

end Iterate

/-! ## Part 2: counting clauses, saturation, and short refutations -/

section Count

/-- The clauses with at most two literals over the variables in `U`. -/
def small (U : Finset V) : Finset (Finset (Lit V)) :=
  ((U ×ˢ (Finset.univ : Finset Bool)).powerset).filter fun c => c.card ≤ 2

omit [DecidableEq V] in
theorem mem_small {U : Finset V} {c : Finset (Lit V)} :
    c ∈ small U ↔ (∀ l ∈ c, l.1 ∈ U) ∧ c.card ≤ 2 := by
  unfold small
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact and_congr ⟨fun h l hl => (Finset.mem_product.mp (h hl)).1,
    fun h l hl => Finset.mem_product.mpr ⟨h l hl, Finset.mem_univ _⟩⟩ Iff.rfl

omit [DecidableEq V] in
theorem choose_two_double (n : ℕ) : (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

omit [DecidableEq V] in
theorem count_arith (n : ℕ) : 1 + (2 * n + (2 * n).choose 2) = 2 * n ^ 2 + n + 1 := by
  rw [choose_two_double]
  cases n with
  | zero => rfl
  | succ m =>
    have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [e]
    ring

/-- **Counting.** Over `n` variables there are at most `2 n² + n + 1` clauses with at most
two literals: the empty clause, `2 n` unit clauses, and `(2 n choose 2)` pairs of literals. -/
theorem card_small_le (U : Finset V) : (small U).card ≤ 2 * U.card ^ 2 + U.card + 1 := by
  obtain ⟨L, hL⟩ : ∃ L, L = U ×ˢ (Finset.univ : Finset Bool) := ⟨_, rfl⟩
  have hLc : L.card = 2 * U.card := by
    rw [hL, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hsub : small U ⊆ L.powersetCard 0 ∪ (L.powersetCard 1 ∪ L.powersetCard 2) := by
    intro c hc
    unfold small at hc
    rw [Finset.mem_filter, Finset.mem_powerset, ← hL] at hc
    simp only [Finset.mem_union, Finset.mem_powersetCard]
    have h3 : c.card = 0 ∨ c.card = 1 ∨ c.card = 2 := by omega
    rcases h3 with h | h | h
    · exact Or.inl ⟨hc.1, h⟩
    · exact Or.inr (Or.inl ⟨hc.1, h⟩)
    · exact Or.inr (Or.inr ⟨hc.1, h⟩)
  calc (small U).card ≤ (L.powersetCard 0 ∪ (L.powersetCard 1 ∪ L.powersetCard 2)).card :=
        Finset.card_le_card hsub
    _ ≤ (L.powersetCard 0).card + ((L.powersetCard 1).card + (L.powersetCard 2).card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ = 1 + (2 * U.card + (2 * U.card).choose 2) := by
        simp only [Finset.card_powersetCard, hLc, Nat.choose_zero_right, Nat.choose_one_right]
    _ = 2 * U.card ^ 2 + U.card + 1 := count_arith _

end Count

section Saturation

/-- The clauses of `φ` as sets of literals. -/
def base (φ : CNF V) : Finset (Finset (Lit V)) := (φ.map List.toFinset).toFinset

theorem mem_base {φ : CNF V} {c : Finset (Lit V)} : c ∈ base φ ↔ ∃ c0 ∈ φ, c0.toFinset = c := by
  unfold base
  rw [List.mem_toFinset, List.mem_map]

/-- One round of saturation: add every resolvent of two clauses of `S` that has at most two
literals. The resolvent of `c` and `d` on a literal `l ∈ c` with `¬ l ∈ d` is
`c.erase l ∪ d.erase (neg l)`. -/
def resStep (S : Finset (Finset (Lit V))) : Finset (Finset (Lit V)) :=
  S ∪ (S.biUnion fun c => S.biUnion fun d =>
    (c.filter fun l => neg l ∈ d).image fun l => c.erase l ∪ d.erase (neg l)).filter
      fun r => r.card ≤ 2

theorem mem_resStep {S : Finset (Finset (Lit V))} {r : Finset (Lit V)} :
    r ∈ resStep S ↔ r ∈ S ∨ (r.card ≤ 2 ∧ ∃ c ∈ S, ∃ d ∈ S, ∃ l ∈ c, neg l ∈ d ∧
      c.erase l ∪ d.erase (neg l) = r) := by
  unfold resStep
  rw [Finset.mem_union, Finset.mem_filter]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h, hr⟩
    obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l, hl, e⟩ := Finset.mem_image.mp h
    rw [Finset.mem_filter] at hl
    exact ⟨hr, c, hc, d, hd, l, hl.1, hl.2, e⟩
  · rintro ⟨hr, c, hc, d, hd, l, hlc, hld, e⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_biUnion.mpr ⟨d, hd,
      Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlc, hld⟩, e⟩⟩⟩, hr⟩

/-- The saturation: round `0` is the set of clauses of `φ`, and every round adds all
resolvents with at most two literals. -/
def sat (φ : CNF V) (k : ℕ) : Finset (Finset (Lit V)) := resStep^[k] (base φ)

variable {φ : CNF V}

theorem subset_resStep (S : Finset (Finset (Lit V))) : S ⊆ resStep S :=
  Finset.subset_union_left

theorem resStep_subset_small {U : Finset V} {S : Finset (Finset (Lit V))} (h : S ⊆ small U) :
    resStep S ⊆ small U := by
  intro r hr
  rcases mem_resStep.mp hr with hr | ⟨hcard, c, hc, d, hd, l, -, -, rfl⟩
  · exact h hr
  · refine mem_small.mpr ⟨fun l' hl' => ?_, hcard⟩
    rcases Finset.mem_union.mp hl' with h' | h'
    · exact (mem_small.mp (h hc)).1 l' (Finset.mem_of_mem_erase h')
    · exact (mem_small.mp (h hd)).1 l' (Finset.mem_of_mem_erase h')

theorem base_subset_small (hφ : ∀ c ∈ φ, width c ≤ 2) : base φ ⊆ small (vars φ) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := mem_base.mp hc
  exact mem_small.mpr ⟨fun l hl => mem_vars hc0 (List.mem_toFinset.mp hl), hφ c0 hc0⟩

/-- **The saturation is monotone** in the number of rounds. -/
theorem sat_mono (φ : CNF V) {j k : ℕ} (hjk : j ≤ k) : sat φ j ⊆ sat φ k :=
  iterate_mono resStep subset_resStep (base φ) hjk

/-- All clauses of the saturation have at most two literals, over the variables of `φ`. -/
theorem sat_subset_small (hφ : ∀ c ∈ φ, width c ≤ 2) (k : ℕ) : sat φ k ⊆ small (vars φ) :=
  iterate_subset resStep (fun _ h => resStep_subset_small h) (base_subset_small hφ) k

/-- **The saturation stabilizes** after at most `2 n² + n + 1` rounds, `n` the number of
variables of `φ`: one more round adds nothing. -/
theorem sat_fixed (hφ : ∀ c ∈ φ, width c ≤ 2) {k : ℕ}
    (hk : 2 * (vars φ).card ^ 2 + (vars φ).card + 1 ≤ k) : resStep (sat φ k) = sat φ k :=
  iterate_fixed resStep subset_resStep (fun _ h => resStep_subset_small h)
    (base_subset_small hφ) ((card_small_le _).trans hk)

/-- More rounds than `2 n² + n + 1` give the same set of clauses. -/
theorem sat_eq (hφ : ∀ c ∈ φ, width c ≤ 2) {k : ℕ}
    (hk : 2 * (vars φ).card ^ 2 + (vars φ).card + 1 ≤ k) :
    sat φ k = sat φ (2 * (vars φ).card ^ 2 + (vars φ).card + 1) :=
  iterate_eq resStep subset_resStep (fun _ h => resStep_subset_small h)
    (base_subset_small hφ) ((card_small_le _).trans hk) (card_small_le _)

/-- A resolvent is satisfied by every assignment that satisfies both premises. -/
theorem satSet_resolvent {a : V → Bool} {c d : Finset (Lit V)} (l : Lit V) (h₁ : satSet a c)
    (h₂ : satSet a d) : satSet a (c.erase l ∪ d.erase (neg l)) := by
  obtain ⟨l₁, hl₁, ha₁⟩ := h₁
  by_cases e : l₁ = l
  · obtain ⟨l₂, hl₂, ha₂⟩ := h₂
    have hne : l₂ ≠ neg l := by
      intro e2
      rw [e2] at ha₂
      rw [e] at ha₁
      have h3 : a l.1 = !l.2 := ha₂
      rw [ha₁] at h3
      cases hb : l.2 <;> simp [hb] at h3
    exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl₂⟩), ha₂⟩
  · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hl₁⟩), ha₁⟩

/-- Soundness of the saturation: every clause in it holds in every model of `φ`. -/
theorem sat_sound {a : V → Bool} (ha : satCNF a φ) (k : ℕ) : ∀ c ∈ sat φ k, satSet a c := by
  induction k with
  | zero =>
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := mem_base.mp hc
    exact (satSet_toFinset a c0).mpr (ha c0 hc0)
  | succ k ih =>
    intro r hr
    rw [sat, Function.iterate_succ_apply'] at hr
    rcases mem_resStep.mp hr with hr | ⟨-, c, hc, d, hd, l, -, -, rfl⟩
    · exact ih r hr
    · exact satSet_resolvent l (ih c hc) (ih d hd)

/-- A set of clauses that contains the clauses of `φ` and is closed under `resStep` contains
every clause with a width-2 derivation without weakening. -/
theorem resN_mem_of_fixed {S : Finset (Finset (Lit V))} (hbase : base φ ⊆ S)
    (hfix : resStep S = S) {c : Finset (Lit V)} (h : ResN φ 2 c) : c ∈ S := by
  induction h with
  | @ax c hc _ => exact hbase (mem_base.mpr ⟨c, hc, rfl⟩)
  | @res c d v hvc hvd _ _ hw ih₁ ih₂ =>
    rw [← hfix]
    have e : neg ((v, true) : Lit V) = (v, false) := rfl
    refine mem_resStep.mpr (Or.inr ⟨hw, _, ih₁, _, ih₂, (v, true), Finset.mem_insert_self _ _,
      ?_, ?_⟩)
    · rw [e]
      exact Finset.mem_insert_self _ _
    · rw [e, Finset.erase_insert hvc, Finset.erase_insert hvd]

/-- **The saturation decides 2-SAT.** For a formula with `n` variables whose clauses have at
most two literals, the empty clause appears within `2 n² + n + 1` rounds exactly when the
formula is unsatisfiable. -/
theorem sat_decides (hφ : ∀ c ∈ φ, width c ≤ 2) :
    ∅ ∈ sat φ (2 * (vars φ).card ^ 2 + (vars φ).card + 1) ↔ ¬ Satisfiable φ := by
  constructor
  · rintro h ⟨a, ha⟩
    exact not_satSet_empty a (sat_sound ha _ ∅ h)
  · intro hunsat
    exact resN_mem_of_fixed (sat_mono φ (Nat.zero_le _)) (sat_fixed hφ le_rfl)
      (resW_empty_iff_resN.mp ((unsat_iff_resW_two hφ).mp hunsat))

/-- The 2-SAT test as a Boolean function: saturate for `2 n² + n + 1` rounds and look for
the empty clause. -/
def twoSat (φ : CNF V) : Bool :=
  decide (∅ ∉ sat φ (2 * (vars φ).card ^ 2 + (vars φ).card + 1))

/-- The test `twoSat` decides satisfiability of formulas with at most two literals per
clause. -/
theorem twoSat_iff (hφ : ∀ c ∈ φ, width c ≤ 2) : twoSat φ = true ↔ Satisfiable φ := by
  unfold twoSat
  rw [decide_eq_true_iff, sat_decides hφ, not_not]

end Saturation

section Lines

/-- A resolution proof from `φ` written as a list of clauses, newest line first. Every line
is a clause of `φ` or the resolvent of two earlier lines. Lines can be used several times
(a DAG-like proof), there is no weakening rule, and the length of the list is the size of
the proof. -/
inductive Lines (φ : CNF V) : List (Finset (Lit V)) → Prop
  | nil : Lines φ []
  | ax {L : List (Finset (Lit V))} {c : Clause V} : Lines φ L → c ∈ φ →
      Lines φ (c.toFinset :: L)
  | res {L : List (Finset (Lit V))} {c d : Finset (Lit V)} (l : Lit V) : Lines φ L →
      c ∈ L → d ∈ L → l ∈ c → neg l ∈ d → Lines φ ((c.erase l ∪ d.erase (neg l)) :: L)

variable {φ : CNF V}

/-- Soundness of the line format: every line holds in every model of `φ`. -/
theorem Lines.sound {L : List (Finset (Lit V))} (h : Lines φ L) {a : V → Bool}
    (ha : satCNF a φ) : ∀ c ∈ L, satSet a c := by
  induction h with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | @ax L c0 _ hc0 ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (satSet_toFinset a c0).mpr (ha c0 hc0)
    · exact ih c hc
  | @res L c d l _ hc hd _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact satSet_resolvent l (ih c hc) (ih d hd)
    · exact ih r hr

/-- A proof in the line format with a line `∅` refutes `φ`. -/
theorem Lines.unsat {L : List (Finset (Lit V))} (h : Lines φ L) (h0 : ∅ ∈ L) :
    ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  exact not_satSet_empty a (h.sound ha ∅ h0)

/-- A proof in the line format whose lines have at most `w` literals is a width-`w`
derivation in the sense of `ResWidth.ResW`. -/
theorem Lines.resW {L : List (Finset (Lit V))} (h : Lines φ L) {w : ℕ}
    (hw : ∀ c ∈ L, c.card ≤ w) : ∀ c ∈ L, ResW φ w c := by
  induction h with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | @ax L c0 _ hc0 ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ResW.ax hc0 (hw _ List.mem_cons_self)
    · exact ih (fun c hc => hw c (List.mem_cons_of_mem _ hc)) c hc
  | @res L c d l _ hc hd hlc hld ih =>
    have ih' := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have h₁ : ResW φ w (insert l (c.erase l)) := by
        rw [Finset.insert_erase hlc]
        exact ih' c hc
      have h₂ : ResW φ w (insert (neg l) (d.erase (neg l))) := by
        rw [Finset.insert_erase hld]
        exact ih' d hd
      exact resL l h₁ h₂ (hw _ List.mem_cons_self)
    · exact ih' r hr

/-- The clauses of `φ`, each written once, form a proof. -/
theorem lines_base (φ : CNF V) :
    ∃ L : List (Finset (Lit V)), Lines φ L ∧ L.Nodup ∧ ∀ c, c ∈ L ↔ c ∈ base φ := by
  have key : ∀ ψ : CNF V, (∀ c ∈ ψ, c ∈ φ) → ∃ L : List (Finset (Lit V)),
      Lines φ L ∧ L.Nodup ∧ ∀ c, c ∈ L ↔ ∃ c0 ∈ ψ, c0.toFinset = c := by
    intro ψ
    induction ψ with
    | nil => exact fun _ => ⟨[], Lines.nil, List.nodup_nil, by simp⟩
    | cons c0 ψ ih =>
      intro hψ
      obtain ⟨L, hL, hnd, hmem⟩ := ih fun c hc => hψ c (List.mem_cons_of_mem _ hc)
      by_cases hin : c0.toFinset ∈ L
      · refine ⟨L, hL, hnd, fun c => ?_⟩
        rw [hmem c]
        constructor
        · rintro ⟨c1, hc1, e⟩
          exact ⟨c1, List.mem_cons_of_mem _ hc1, e⟩
        · rintro ⟨c1, hc1, e⟩
          rcases List.mem_cons.mp hc1 with rfl | hc1
          · rw [← e]
            exact (hmem _).mp hin
          · exact ⟨c1, hc1, e⟩
      · refine ⟨c0.toFinset :: L, Lines.ax hL (hψ c0 List.mem_cons_self),
          List.nodup_cons.mpr ⟨hin, hnd⟩, fun c => ?_⟩
        rw [List.mem_cons, hmem c]
        constructor
        · rintro (rfl | ⟨c1, hc1, e⟩)
          · exact ⟨c0, List.mem_cons_self, rfl⟩
          · exact ⟨c1, List.mem_cons_of_mem _ hc1, e⟩
        · rintro ⟨c1, hc1, e⟩
          rcases List.mem_cons.mp hc1 with rfl | hc1
          · exact Or.inl e.symm
          · exact Or.inr ⟨c1, hc1, e⟩
  obtain ⟨L, hL, hnd, hmem⟩ := key φ fun _ h => h
  exact ⟨L, hL, hnd, fun c => (hmem c).trans mem_base.symm⟩

/-- Resolvents of lines of a proof can be added to it, one line each. -/
theorem lines_append {L : List (Finset (Lit V))} (hL : Lines φ L)
    (ns : List (Finset (Lit V)))
    (hns : ∀ r ∈ ns, ∃ c ∈ L, ∃ d ∈ L, ∃ l ∈ c, neg l ∈ d ∧ c.erase l ∪ d.erase (neg l) = r) :
    Lines φ (ns ++ L) := by
  induction ns with
  | nil => exact hL
  | cons r ns ih =>
    obtain ⟨c, hc, d, hd, l, hlc, hld, rfl⟩ := hns _ List.mem_cons_self
    exact Lines.res l (ih fun r hr => hns r (List.mem_cons_of_mem _ hr))
      (List.mem_append_right _ hc) (List.mem_append_right _ hd) hlc hld

/-- Every round of the saturation is the set of lines of a proof without repeated lines. -/
theorem lines_sat (φ : CNF V) (k : ℕ) :
    ∃ L : List (Finset (Lit V)), Lines φ L ∧ L.Nodup ∧ ∀ c, c ∈ L ↔ c ∈ sat φ k := by
  induction k with
  | zero => exact lines_base φ
  | succ k ih =>
    obtain ⟨L, hL, hnd, hmem⟩ := ih
    have hsucc : sat φ (k + 1) = resStep (sat φ k) := by
      rw [sat, Function.iterate_succ_apply']
      rfl
    refine ⟨(resStep (sat φ k) \ sat φ k).toList ++ L, lines_append hL _ ?_, ?_, ?_⟩
    · intro r hr
      rw [Finset.mem_toList, Finset.mem_sdiff] at hr
      rcases mem_resStep.mp hr.1 with h | ⟨-, c, hc, d, hd, l, hlc, hld, e⟩
      · exact absurd h hr.2
      · exact ⟨c, (hmem c).mpr hc, d, (hmem d).mpr hd, l, hlc, hld, e⟩
    · refine List.Nodup.append (Finset.nodup_toList _) hnd ?_
      intro r hr hr'
      rw [Finset.mem_toList, Finset.mem_sdiff] at hr
      exact hr.2 ((hmem r).mp hr')
    · intro c
      rw [List.mem_append, Finset.mem_toList, Finset.mem_sdiff, hmem, hsucc]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact subset_resStep _ h
      · intro h
        by_cases hc : c ∈ sat φ k
        · exact Or.inr hc
        · exact Or.inl ⟨h, hc⟩

/-- **Unsatisfiable 2-CNFs have short resolution refutations.** If the clauses of `φ` have
at most two literals, `φ` has `n` variables and is unsatisfiable, then there is a resolution
refutation of `φ` with pairwise distinct lines, each with at most two literals, and with at
most `2 n² + n + 1` lines in total (the clauses of `φ` that are used included). -/
theorem exists_short_refutation (hφ : ∀ c ∈ φ, width c ≤ 2) (hunsat : ¬ Satisfiable φ) :
    ∃ L : List (Finset (Lit V)), Lines φ L ∧ ∅ ∈ L ∧ L.Nodup ∧ (∀ c ∈ L, c.card ≤ 2) ∧
      L.length ≤ 2 * (vars φ).card ^ 2 + (vars φ).card + 1 := by
  obtain ⟨L, hL, hnd, hmem⟩ := lines_sat φ (2 * (vars φ).card ^ 2 + (vars φ).card + 1)
  have hsub : L.toFinset ⊆ small (vars φ) := fun c hc =>
    sat_subset_small hφ _ ((hmem c).mp (List.mem_toFinset.mp hc))
  refine ⟨L, hL, (hmem ∅).mpr ((sat_decides hφ).mpr hunsat), hnd,
    fun c hc => (mem_small.mp (hsub (List.mem_toFinset.mpr hc))).2, ?_⟩
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (small (vars φ)).card := Finset.card_le_card hsub
    _ ≤ 2 * (vars φ).card ^ 2 + (vars φ).card + 1 := card_small_le _

end Lines

section HakenFormat

variable {φ : CNF V}

/-- One resolution step on set clauses costs three lines in the list format
`Haken.ResLines`: two weakenings that bring the resolved literals to the front (and remove
repetitions), then the resolution rule. -/
theorem resLines_step {L' : List (Clause V)} (hL' : Haken.ResLines φ L') {C D : Clause V}
    (hC : C ∈ L') (hD : D ∈ L') (v : V) :
    ∃ L'' : List (Clause V), Haken.ResLines φ L'' ∧ (∀ X ∈ L', X ∈ L'') ∧
      (∃ E ∈ L'', E.toFinset = C.toFinset.erase (v, true) ∪ D.toFinset.erase (v, false)) ∧
      L''.length = L'.length + 3 := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = (C.toFinset.erase (v, true)).toList := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (D.toFinset.erase (v, false)).toList := ⟨_, rfl⟩
  have h1 : Haken.ResLines φ (((v, true) :: C₀) :: L') := by
    refine Haken.ResLines.weaken hL' hC fun l hl => ?_
    by_cases e : l = (v, true)
    · exact List.mem_cons.mpr (Or.inl e)
    · refine List.mem_cons_of_mem _ ?_
      rw [hC₀, Finset.mem_toList]
      exact Finset.mem_erase.mpr ⟨e, List.mem_toFinset.mpr hl⟩
  have h2 : Haken.ResLines φ (((v, false) :: D₀) :: ((v, true) :: C₀) :: L') := by
    refine Haken.ResLines.weaken h1 (List.mem_cons_of_mem _ hD) fun l hl => ?_
    by_cases e : l = (v, false)
    · exact List.mem_cons.mpr (Or.inl e)
    · refine List.mem_cons_of_mem _ ?_
      rw [hD₀, Finset.mem_toList]
      exact Finset.mem_erase.mpr ⟨e, List.mem_toFinset.mpr hl⟩
  have h3 := Haken.ResLines.res v h2 (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self
  refine ⟨_, h3, fun X hX => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hX)), ⟨C₀ ++ D₀, List.mem_cons_self, ?_⟩, by simp⟩
  rw [List.toFinset_append, hC₀, hD₀, Finset.toList_toFinset, Finset.toList_toFinset]

/-- A proof in the format `Lines` can be rewritten in the list format `Haken.ResLines` of
`PvsNP/Haken.lean` with at most three times as many lines. -/
theorem Lines.toResLines {L : List (Finset (Lit V))} (h : Lines φ L) :
    ∃ L' : List (Clause V), Haken.ResLines φ L' ∧ (∀ c ∈ L, ∃ C ∈ L', C.toFinset = c) ∧
      L'.length ≤ 3 * L.length := by
  induction h with
  | nil => exact ⟨[], Haken.ResLines.nil, fun c hc => absurd hc List.not_mem_nil, le_rfl⟩
  | @ax L c0 _ hc0 ih =>
    obtain ⟨L', hL', hrep, hlen⟩ := ih
    refine ⟨c0 :: L', Haken.ResLines.ax hL' hc0, fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨c0, List.mem_cons_self, rfl⟩
      · obtain ⟨C, hC, e⟩ := hrep c hc
        exact ⟨C, List.mem_cons_of_mem _ hC, e⟩
    · simp only [List.length_cons]
      omega
  | @res L c d l _ hc hd hlc hld ih =>
    obtain ⟨L', hL', hrep, hlen⟩ := ih
    obtain ⟨C, hC, hCc⟩ := hrep c hc
    obtain ⟨D, hD, hDd⟩ := hrep d hd
    obtain ⟨v, b⟩ := l
    have key : ∃ L'' : List (Clause V), Haken.ResLines φ L'' ∧ (∀ X ∈ L', X ∈ L'') ∧
        (∃ E ∈ L'', E.toFinset = c.erase (v, b) ∪ d.erase (neg (v, b))) ∧
        L''.length = L'.length + 3 := by
      rw [← hCc, ← hDd]
      cases b
      · obtain ⟨L'', h1, h2, ⟨E, hE, e⟩, h4⟩ := resLines_step hL' hD hC v
        exact ⟨L'', h1, h2, ⟨E, hE, e.trans (Finset.union_comm _ _)⟩, h4⟩
      · exact resLines_step hL' hC hD v
    obtain ⟨L'', hL'', hsub, ⟨E, hE, e⟩, hlen''⟩ := key
    refine ⟨L'', hL'', fun r hr => ?_, ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨E, hE, e⟩
      · obtain ⟨X, hX, e'⟩ := hrep r hr
        exact ⟨X, hsub X hX, e'⟩
    · simp only [List.length_cons]
      omega

/-- **Short refutations in the format of `Haken.lean`.** An unsatisfiable formula with `n`
variables and at most two literals per clause has a resolution refutation `L` in the format
`Haken.ResLines` with at most `3 * (2 n² + n + 1)` lines. Compare
`Haken.resolution_php_lower_bound`: in the same format every refutation of the pigeonhole
formula `php m` has at least `2 ^ (m / 90)` lines. -/
theorem exists_short_resLines (hφ : ∀ c ∈ φ, width c ≤ 2) (hunsat : ¬ Satisfiable φ) :
    ∃ L : List (Clause V), Haken.ResLines φ L ∧ [] ∈ L ∧
      L.length ≤ 3 * (2 * (vars φ).card ^ 2 + (vars φ).card + 1) := by
  obtain ⟨L, hL, h0, -, -, hlen⟩ := exists_short_refutation hφ hunsat
  obtain ⟨L', hL', hrep, hlen'⟩ := hL.toResLines
  obtain ⟨C, hC, e⟩ := hrep ∅ h0
  rw [List.toFinset_eq_empty_iff] at e
  rw [e] at hC
  exact ⟨L', hL', hC, hlen'.trans (Nat.mul_le_mul_left 3 hlen)⟩

/-- **Three literals are different.** The analogue of `unsat_iff_resW_two` fails for clauses
with three literals: the formula `ResWidth.noThreeEqual` has clauses with three literals and
is unsatisfiable, but has no resolution refutation of width three. -/
theorem resW_three_incomplete :
    ∃ ψ : CNF (Fin 5), (∀ c ∈ ψ, width c ≤ 3) ∧ ¬ Satisfiable ψ ∧ ¬ ResW ψ 3 ∅ :=
  ⟨noThreeEqual, fun c hc => (noThreeEqual_sameSign c hc).1.le, noThreeEqual_unsat,
    noThreeEqual_not_resW⟩

end HakenFormat

/-! ## Part 3: Horn formulas and forward chaining -/

section Horn

/-- A Horn clause has at most one positive literal. -/
def HornClause (c : Clause V) : Prop :=
  ∀ l ∈ c, ∀ l' ∈ c, l.2 = true → l'.2 = true → l = l'

/-- A Horn formula: every clause is a Horn clause. -/
def Horn (φ : CNF V) : Prop := ∀ c ∈ φ, HornClause c

instance (c : Clause V) : Decidable (HornClause c) := by
  unfold HornClause
  infer_instance

instance (φ : CNF V) : Decidable (Horn φ) := by
  unfold Horn
  infer_instance

/-- The clause `c` fires for its literal `l` when `l` is positive and all other literals of
`c` are negative literals of variables in `T`: then `c` forces the variable of `l` to be true
in every model in which the variables of `T` are true. -/
def Fires (T : Finset V) (c : Clause V) (l : Lit V) : Prop :=
  l.2 = true ∧ ∀ l' ∈ c, l' ≠ l → l'.2 = false ∧ l'.1 ∈ T

instance (T : Finset V) (c : Clause V) (l : Lit V) : Decidable (Fires T c l) := by
  unfold Fires
  infer_instance

/-- One round of forward chaining, as one pass over the clauses of `φ`: add the variable of
every literal for which its clause fires. -/
def hornStep (φ : CNF V) (T : Finset V) : Finset V :=
  T ∪ (φ.flatMap fun c => (c.filter fun l => Fires T c l).map Prod.fst).toFinset

/-- What a round adds: the variables `v` with a clause that contains `v` positively and
otherwise only negative literals of variables in `T`. -/
theorem mem_hornStep {φ : CNF V} {T : Finset V} {v : V} :
    v ∈ hornStep φ T ↔ v ∈ T ∨ ∃ c ∈ φ, (v, true) ∈ c ∧
      ∀ l ∈ c, l ≠ (v, true) → l.2 = false ∧ l.1 ∈ T := by
  unfold hornStep
  rw [Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, hc, hv⟩
    obtain ⟨⟨u, b⟩, hl, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_filter] at hl
    obtain ⟨hlc, hf⟩ := hl
    have hf' : Fires T c (u, b) := of_decide_eq_true hf
    have hb : b = true := hf'.1
    subst hb
    exact ⟨c, hc, hlc, hf'.2⟩
  · rintro ⟨c, hc, hvc, h⟩
    exact ⟨c, hc, List.mem_map.mpr
      ⟨(v, true), List.mem_filter.mpr ⟨hvc, decide_eq_true ⟨rfl, h⟩⟩, rfl⟩⟩

/-- The set of variables derived after `k` rounds of forward chaining. -/
def chain (φ : CNF V) (k : ℕ) : Finset V := (hornStep φ)^[k] ∅

/-- The result of forward chaining: `n` rounds, where `n` is the number of variables that
occur in `φ`. -/
def hornClosure (φ : CNF V) : Finset V := chain φ (vars φ).card

variable {φ : CNF V}

theorem subset_hornStep (φ : CNF V) (T : Finset V) : T ⊆ hornStep φ T :=
  Finset.subset_union_left

theorem hornStep_subset_vars {T : Finset V} (h : T ⊆ vars φ) : hornStep φ T ⊆ vars φ := by
  intro v hv
  rcases mem_hornStep.mp hv with h' | ⟨c, hc, hvc, -⟩
  · exact h h'
  · exact mem_vars hc hvc

/-- The rounds only add variables. -/
theorem chain_mono (φ : CNF V) {j k : ℕ} (hjk : j ≤ k) : chain φ j ⊆ chain φ k :=
  iterate_mono (hornStep φ) (subset_hornStep φ) ∅ hjk

/-- Only variables of `φ` are derived. -/
theorem chain_subset_vars (φ : CNF V) (k : ℕ) : chain φ k ⊆ vars φ :=
  iterate_subset (hornStep φ) (fun _ h => hornStep_subset_vars h) (Finset.empty_subset _) k

/-- **Forward chaining stops after `n` rounds**, `n` the number of variables of `φ`: one more
round adds nothing. -/
theorem hornStep_closure (φ : CNF V) : hornStep φ (hornClosure φ) = hornClosure φ :=
  iterate_fixed (hornStep φ) (subset_hornStep φ) (fun _ h => hornStep_subset_vars h)
    (Finset.empty_subset _) le_rfl

/-- More than `n` rounds give the same set. -/
theorem chain_eq_closure (φ : CNF V) {k : ℕ} (hk : (vars φ).card ≤ k) :
    chain φ k = hornClosure φ :=
  iterate_eq (hornStep φ) (subset_hornStep φ) (fun _ h => hornStep_subset_vars h)
    (Finset.empty_subset _) hk le_rfl

/-- With finitely many variables, `Fintype.card V` rounds are enough. -/
theorem chain_card_eq_closure [Fintype V] (φ : CNF V) :
    chain φ (Fintype.card V) = hornClosure φ :=
  chain_eq_closure φ (Finset.card_le_univ _)

/-- Every variable derived by forward chaining is true in every model of `φ`. This does not
need the Horn condition. -/
theorem chain_subset_model {a : V → Bool} (ha : satCNF a φ) (k : ℕ) :
    ∀ v ∈ chain φ k, a v = true := by
  induction k with
  | zero =>
    intro v hv
    simp [chain] at hv
  | succ k ih =>
    intro v hv
    rw [chain, Function.iterate_succ_apply'] at hv
    rcases mem_hornStep.mp hv with h | ⟨c, hc, hvc, hrest⟩
    · exact ih v h
    · obtain ⟨l, hl, hal⟩ := ha c hc
      by_cases e : l = (v, true)
      · rw [e] at hal
        exact hal
      · obtain ⟨h2, h1⟩ := hrest l hl e
        have h3 := ih l.1 h1
        rw [hal, h2] at h3
        cases h3

/-- If no purely negative clause of a Horn formula has all its variables in the closure,
then "true exactly on the closure" is a model. -/
theorem closure_model (hφ : Horn φ)
    (hneg : ∀ c ∈ φ, (∀ l ∈ c, l.2 = false) → ∃ l ∈ c, l.1 ∉ hornClosure φ) :
    satCNF (fun v => decide (v ∈ hornClosure φ)) φ := by
  intro c hc
  by_cases hpos : ∃ l ∈ c, l.2 = true
  · obtain ⟨⟨v, b⟩, hl, hb⟩ := hpos
    have hb' : b = true := hb
    subst hb'
    by_cases hv : v ∈ hornClosure φ
    · exact ⟨(v, true), hl, by simp [hv]⟩
    · have hnf : ¬ ∀ l ∈ c, l ≠ (v, true) → l.2 = false ∧ l.1 ∈ hornClosure φ := by
        intro h
        apply hv
        rw [← hornStep_closure φ]
        exact mem_hornStep.mpr (Or.inr ⟨c, hc, hl, h⟩)
      obtain ⟨l, hnl⟩ := not_forall.mp hnf
      obtain ⟨hlc, hnl⟩ := Classical.not_imp.mp hnl
      obtain ⟨hne, hnl⟩ := Classical.not_imp.mp hnl
      have hlneg : l.2 = false := by
        by_contra hp
        exact hne (hφ c hc l hlc (v, true) hl (by simpa using hp) rfl)
      have hlM : l.1 ∉ hornClosure φ := fun h => hnl ⟨hlneg, h⟩
      exact ⟨l, hlc, by simp [hlneg, hlM]⟩
  · have hall : ∀ l ∈ c, l.2 = false := by
      intro l hl
      by_contra hp
      exact hpos ⟨l, hl, by simpa using hp⟩
    obtain ⟨l, hl, hlM⟩ := hneg c hc hall
    exact ⟨l, hl, by simp [hall l hl, hlM]⟩

/-- **Horn-SAT by forward chaining.** A Horn formula is satisfiable exactly when no purely
negative clause has all its variables in the closure. -/
theorem horn_sat_iff (hφ : Horn φ) :
    Satisfiable φ ↔ ∀ c ∈ φ, (∀ l ∈ c, l.2 = false) → ∃ l ∈ c, l.1 ∉ hornClosure φ := by
  constructor
  · rintro ⟨a, ha⟩ c hc hall
    obtain ⟨l, hl, hal⟩ := ha c hc
    refine ⟨l, hl, fun hmem => ?_⟩
    have h := chain_subset_model ha _ l.1 hmem
    rw [hal, hall l hl] at h
    cases h
  · intro h
    exact ⟨_, closure_model hφ h⟩

/-- **The closure is the least model** of a satisfiable Horn formula: it is a model, and its
variables are true in every model. -/
theorem horn_least_model (hφ : Horn φ) (hsat : Satisfiable φ) :
    satCNF (fun v => decide (v ∈ hornClosure φ)) φ ∧
      ∀ a : V → Bool, satCNF a φ → ∀ v ∈ hornClosure φ, a v = true :=
  ⟨closure_model hφ ((horn_sat_iff hφ).mp hsat), fun _ ha => chain_subset_model ha _⟩

/-- The Horn-SAT test as a Boolean function: run forward chaining, then look for a purely
negative clause inside the closure. -/
def hornSat (φ : CNF V) : Bool :=
  decide (∀ c ∈ φ, (∀ l ∈ c, l.2 = false) → ∃ l ∈ c, l.1 ∉ hornClosure φ)

/-- The test `hornSat` decides satisfiability of Horn formulas. -/
theorem hornSat_iff (hφ : Horn φ) : hornSat φ = true ↔ Satisfiable φ := by
  unfold hornSat
  rw [decide_eq_true_iff]
  exact (horn_sat_iff hφ).symm

end Horn

/-! ## Part 4: positive unit resolution for Horn formulas -/

section UnitResolution

/-- Proofs by positive unit resolution, as lists of clauses, newest line first. Every line is
a clause of `φ`, or it comes from an earlier line `d` by removing a negative literal
`(v, false)` whose positive unit clause `{(v, true)}` is an earlier line. So one premise of
every resolution step is a unit clause. -/
inductive ULines (φ : CNF V) : List (Finset (Lit V)) → Prop
  | nil : ULines φ []
  | ax {L : List (Finset (Lit V))} {c : Clause V} : ULines φ L → c ∈ φ →
      ULines φ (c.toFinset :: L)
  | res {L : List (Finset (Lit V))} {d : Finset (Lit V)} (v : V) : ULines φ L →
      {(v, true)} ∈ L → d ∈ L → (v, false) ∈ d → ULines φ (d.erase (v, false) :: L)

variable {φ : CNF V}

/-- A unit resolution proof is a resolution proof in the line format `Lines`. -/
theorem ULines.lines {L : List (Finset (Lit V))} (h : ULines φ L) : Lines φ L := by
  induction h with
  | nil => exact Lines.nil
  | ax _ hc ih => exact Lines.ax ih hc
  | @res L d v _ hu hd hv ih =>
    have h := Lines.res (v, true) ih hu hd (Finset.mem_singleton_self _) hv
    have e : ({(v, true)} : Finset (Lit V)).erase (v, true) ∪ d.erase (neg (v, true)) =
        d.erase (v, false) := by
      rw [Finset.erase_singleton, Finset.empty_union]
      rfl
    rwa [e] at h

/-- Removing from a line `d` the negative literals of a set `N` of variables whose unit
clauses are lines costs at most one new line per variable of `N`. -/
theorem ulines_erase {L : List (Finset (Lit V))} (hL : ULines φ L) {d : Finset (Lit V)}
    (hd : d ∈ L) (N : Finset V) (hN : ∀ u ∈ N, {(u, true)} ∈ L) :
    ∃ L' : List (Finset (Lit V)), ULines φ L' ∧ (∀ c ∈ L, c ∈ L') ∧
      (d \ N.image fun u => (u, false)) ∈ L' ∧ L'.length ≤ L.length + N.card := by
  induction N using Finset.induction_on with
  | empty => exact ⟨L, hL, fun c h => h, by simpa using hd, by simp⟩
  | insert u N hu ih =>
    obtain ⟨L', hL', hsub, hmem, hlen⟩ := ih fun x hx => hN x (Finset.mem_insert_of_mem hx)
    have hcard : (insert u N).card = N.card + 1 := Finset.card_insert_of_notMem hu
    have himg : d \ (insert u N).image (fun u => (u, false)) =
        (d \ N.image fun u => (u, false)).erase (u, false) := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
        exists_eq_or_imp]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h2 (Or.inl e.symm), h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, fun h => h.elim (fun e => h1 e.symm) h3⟩
    rw [himg, hcard]
    by_cases hin : (u, false) ∈ d \ N.image fun u => (u, false)
    · refine ⟨_ :: L', ULines.res u hL' (hsub _ (hN u (Finset.mem_insert_self _ _))) hmem hin,
        fun c hc => List.mem_cons_of_mem _ (hsub c hc), List.mem_cons_self, ?_⟩
      rw [List.length_cons]
      omega
    · rw [Finset.erase_eq_of_notMem hin]
      exact ⟨L', hL', hsub, hmem, by omega⟩

/-- One round of forward chaining in unit resolution: if the unit clauses of `T` are lines,
the unit clauses of any set `A` of variables added by the round can be derived, with at most
`w + 1` lines per new variable when the clauses of `φ` have at most `w` literals. -/
theorem ulines_step {w : ℕ} (hw : ∀ c ∈ φ, width c ≤ w) {T : Finset V}
    {L : List (Finset (Lit V))} (hL : ULines φ L) (hT : ∀ v ∈ T, {(v, true)} ∈ L)
    (hlen : L.length ≤ T.card * (w + 1)) (A : Finset V) (hA : A ⊆ hornStep φ T) :
    ∃ L' : List (Finset (Lit V)), ULines φ L' ∧ (∀ v ∈ T ∪ A, {(v, true)} ∈ L') ∧
      L'.length ≤ (T ∪ A).card * (w + 1) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨L, hL, by simpa using hT, by simpa using hlen⟩
  | insert v A hv ih =>
    obtain ⟨L', hL', hunits, hlen'⟩ := ih fun x hx => hA (Finset.mem_insert_of_mem hx)
    rw [Finset.union_insert]
    by_cases hin : v ∈ T ∪ A
    · rw [Finset.insert_eq_of_mem hin]
      exact ⟨L', hL', hunits, hlen'⟩
    · have hvT : v ∉ T := fun h => hin (Finset.mem_union_left _ h)
      rcases mem_hornStep.mp (hA (Finset.mem_insert_self v A)) with h | ⟨c, hc, hvc, hrest⟩
      · exact absurd h hvT
      · -- the line `c`, then remove its negative literals
        have hL₁ : ULines φ (c.toFinset :: L') := ULines.ax hL' hc
        obtain ⟨N, hNdef⟩ : ∃ N : Finset V, N = (c.toFinset.erase (v, true)).image Prod.fst :=
          ⟨_, rfl⟩
        have hNT : ∀ u ∈ N, u ∈ T := by
          intro u hu
          rw [hNdef] at hu
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
          rw [Finset.mem_erase, List.mem_toFinset] at hl
          exact (hrest l hl.2 hl.1).2
        obtain ⟨L₂, hL₂, hsub, hmem, hlen₂⟩ := ulines_erase hL₁ List.mem_cons_self N
          fun u hu => List.mem_cons_of_mem _ (hunits u (Finset.mem_union_left _ (hNT u hu)))
        have hunit : c.toFinset \ N.image (fun u => (u, false)) = {(v, true)} := by
          ext l
          rw [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset]
          constructor
          · rintro ⟨hlc, hnot⟩
            by_contra hne
            apply hnot
            have h2 := (hrest l hlc hne).1
            refine Finset.mem_image.mpr ⟨l.1, ?_, ?_⟩
            · rw [hNdef]
              exact Finset.mem_image.mpr
                ⟨l, Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hlc⟩, rfl⟩
            · rw [← h2]
          · rintro rfl
            refine ⟨hvc, fun h => ?_⟩
            obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h
            cases hu
        rw [hunit] at hmem
        have hNcard : N.card + 1 ≤ w := by
          have h1 : N.card ≤ (c.toFinset.erase (v, true)).card := by
            rw [hNdef]
            exact Finset.card_image_le
          have h2 := Finset.card_erase_of_mem (List.mem_toFinset.mpr hvc)
          have h3 : 0 < c.toFinset.card := Finset.card_pos.mpr ⟨_, List.mem_toFinset.mpr hvc⟩
          have h4 : c.toFinset.card ≤ w := hw c hc
          omega
        refine ⟨L₂, hL₂, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmem
          · exact hsub _ (List.mem_cons_of_mem _ (hunits x hx))
        · rw [Finset.card_insert_of_notMem hin, Nat.succ_mul]
          rw [List.length_cons] at hlen₂
          omega

/-- The unit clauses of all variables derived by `k` rounds of forward chaining have a unit
resolution proof with at most `w + 1` lines per variable. -/
theorem ulines_chain {w : ℕ} (hw : ∀ c ∈ φ, width c ≤ w) (k : ℕ) :
    ∃ L : List (Finset (Lit V)), ULines φ L ∧ (∀ v ∈ chain φ k, {(v, true)} ∈ L) ∧
      L.length ≤ (chain φ k).card * (w + 1) := by
  induction k with
  | zero => exact ⟨[], ULines.nil, by simp [chain], by simp⟩
  | succ k ih =>
    obtain ⟨L, hL, hunits, hlen⟩ := ih
    have hsucc : chain φ (k + 1) = chain φ k ∪ hornStep φ (chain φ k) := by
      rw [Finset.union_eq_right.mpr (subset_hornStep φ _), chain, Function.iterate_succ_apply']
      rfl
    rw [hsucc]
    exact ulines_step hw hL hunits hlen _ (Finset.Subset.refl _)

/-- **Unit resolution refutes unsatisfiable Horn formulas with few lines.** If `φ` is an
unsatisfiable Horn formula with `n` variables whose clauses have at most `w` literals, then
`φ` has a refutation by positive unit resolution with at most `(n + 1) * (w + 1)` lines. -/
theorem horn_unit_refutation (hφ : Horn φ) (hunsat : ¬ Satisfiable φ) {w : ℕ}
    (hw : ∀ c ∈ φ, width c ≤ w) :
    ∃ L : List (Finset (Lit V)), ULines φ L ∧ ∅ ∈ L ∧
      L.length ≤ ((vars φ).card + 1) * (w + 1) := by
  have hex : ∃ c ∈ φ, (∀ l ∈ c, l.2 = false) ∧ ∀ l ∈ c, l.1 ∈ hornClosure φ := by
    by_contra hno
    apply hunsat
    rw [horn_sat_iff hφ]
    intro c hc hall
    by_contra hno'
    exact hno ⟨c, hc, hall, fun l hl => by_contra fun h => hno' ⟨l, hl, h⟩⟩
  obtain ⟨c, hc, hall, hin⟩ := hex
  obtain ⟨L, hL, hunits, hlen⟩ := ulines_chain hw (vars φ).card
  have hL₁ : ULines φ (c.toFinset :: L) := ULines.ax hL hc
  obtain ⟨L₂, hL₂, -, hmem, hlen₂⟩ := ulines_erase hL₁ List.mem_cons_self
    (c.toFinset.image Prod.fst) (by
      intro u hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
      exact List.mem_cons_of_mem _ (hunits _ (hin l (List.mem_toFinset.mp hl))))
  have hempty : c.toFinset \ (c.toFinset.image Prod.fst).image (fun u => (u, false)) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    refine Finset.mem_image.mpr ⟨l.1, Finset.mem_image.mpr ⟨l, hl, rfl⟩, ?_⟩
    rw [← hall l (List.mem_toFinset.mp hl)]
  rw [hempty] at hmem
  refine ⟨L₂, hL₂, hmem, ?_⟩
  have h1 : (c.toFinset.image Prod.fst).card ≤ w :=
    Finset.card_image_le.trans (hw c hc)
  have h2 : (chain φ (vars φ).card).card * (w + 1) ≤ (vars φ).card * (w + 1) :=
    Nat.mul_le_mul_right _ (Finset.card_le_card (chain_subset_vars φ _))
  rw [List.length_cons] at hlen₂
  rw [Nat.succ_mul]
  omega

/-- A Horn clause of `φ` has at most `n + 1` distinct literals, `n` the number of variables
of `φ`: one positive literal and at most one negative literal per variable. -/
theorem HornClause.width_le {c : Clause V} (h : HornClause c) (hc : c ∈ φ) :
    width c ≤ (vars φ).card + 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := c.toFinset)
    (fun l : Lit V => l.2 = true)
  have hpos : (c.toFinset.filter fun l : Lit V => l.2 = true).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, List.mem_toFinset] at ha hb
    exact h a ha.1 b hb.1 ha.2 hb.2
  have hneg : (c.toFinset.filter fun l : Lit V => ¬ l.2 = true).card ≤ (vars φ).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun l hl => ?_) ?_
    · exact mem_vars hc (List.mem_toFinset.mp (Finset.mem_filter.mp hl).1)
    · intro a ha b hb hab
      have ha2 : a.2 = false := by simpa using (Finset.mem_filter.mp ha).2
      have hb2 : b.2 = false := by simpa using (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (ha2.trans hb2.symm)
  unfold width
  omega

/-- The same bound in terms of the number `n` of variables only: at most
`(n + 1) * (n + 2)` lines. -/
theorem horn_unit_refutation' (hφ : Horn φ) (hunsat : ¬ Satisfiable φ) :
    ∃ L : List (Finset (Lit V)), ULines φ L ∧ ∅ ∈ L ∧
      L.length ≤ ((vars φ).card + 1) * ((vars φ).card + 2) :=
  horn_unit_refutation hφ hunsat fun c hc => (hφ c hc).width_le hc

/-- **Positive unit resolution is sound and complete for Horn formulas.** -/
theorem horn_unsat_iff_ulines (hφ : Horn φ) :
    ¬ Satisfiable φ ↔ ∃ L : List (Finset (Lit V)), ULines φ L ∧ ∅ ∈ L := by
  constructor
  · intro h
    obtain ⟨L, hL, h0, -⟩ := horn_unit_refutation' hφ h
    exact ⟨L, hL, h0⟩
  · rintro ⟨L, hL, h0⟩
    exact hL.lines.unsat h0

end UnitResolution

/-! ## Examples

Small formulas on which the two procedures are run by `decide`, so the definitions compute
and the hypotheses of the theorems can be met. -/

section Examples

/-- All four clauses with two literals on two variables: an unsatisfiable 2-CNF. -/
def exTwoUnsat : CNF (Fin 2) :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
    [(0, false), (1, false)]]

/-- `(x₀ ∨ x₁) ∧ (¬ x₀ ∨ x₁)`: a satisfiable 2-CNF. -/
def exTwoSat : CNF (Fin 2) := [[(0, true), (1, true)], [(0, false), (1, true)]]

theorem exTwoUnsat_width : ∀ c ∈ exTwoUnsat, width c ≤ 2 := by decide

theorem exTwoSat_width : ∀ c ∈ exTwoSat, width c ≤ 2 := by decide

set_option maxRecDepth 100000 in
/-- The saturation finds the empty clause of `exTwoUnsat` already in round two. -/
theorem exTwoUnsat_round : ∅ ∈ sat exTwoUnsat 2 := by decide

set_option maxRecDepth 100000 in
/-- The 2-SAT test rejects `exTwoUnsat`, so it is unsatisfiable. -/
theorem exTwoUnsat_unsat : ¬ Satisfiable exTwoUnsat := by
  rw [← twoSat_iff exTwoUnsat_width]
  decide

/-- The 2-SAT test accepts `exTwoSat`, so it is satisfiable. -/
theorem exTwoSat_sat : Satisfiable exTwoSat :=
  (twoSat_iff exTwoSat_width).mp (by decide)

/-- For `exTwoUnsat` the bound `2 n² + n + 1` on the length of a refutation is `11`. -/
theorem exTwoUnsat_refutation :
    ∃ L : List (Finset (Lit (Fin 2))), Lines exTwoUnsat L ∧ ∅ ∈ L ∧ L.length ≤ 11 := by
  obtain ⟨L, hL, h0, -, -, hlen⟩ := exists_short_refutation exTwoUnsat_width exTwoUnsat_unsat
  have hn : (vars exTwoUnsat).card = 2 := by decide
  rw [hn] at hlen
  exact ⟨L, hL, h0, hlen⟩

/-- `x₀`, `x₀ → x₁`, `¬ x₁ ∨ ¬ x₂`: a satisfiable Horn formula. -/
def exHorn : CNF (Fin 3) := [[(0, true)], [(0, false), (1, true)], [(1, false), (2, false)]]

/-- `exHorn` together with the unit clause `x₂`: an unsatisfiable Horn formula. -/
def exHornUnsat : CNF (Fin 3) := [(2, true)] :: exHorn

theorem exHorn_horn : Horn exHorn := by decide

theorem exHornUnsat_horn : Horn exHornUnsat := by decide

/-- Forward chaining on `exHorn` derives `x₀` and `x₁`. -/
theorem exHorn_closure : hornClosure exHorn = {0, 1} := by decide

/-- The Horn-SAT test accepts `exHorn`. -/
theorem exHorn_sat : Satisfiable exHorn := (hornSat_iff exHorn_horn).mp (by decide)

/-- The Horn-SAT test rejects `exHornUnsat`. -/
theorem exHornUnsat_unsat : ¬ Satisfiable exHornUnsat := by
  rw [← hornSat_iff exHornUnsat_horn]
  decide

/-- `exHornUnsat` has three variables and clauses with at most two literals, so the bound
`(n + 1) * (w + 1)` on the length of a unit refutation is `12`. -/
theorem exHornUnsat_refutation :
    ∃ L : List (Finset (Lit (Fin 3))), ULines exHornUnsat L ∧ ∅ ∈ L ∧ L.length ≤ 12 := by
  obtain ⟨L, hL, h0, hlen⟩ := horn_unit_refutation exHornUnsat_horn exHornUnsat_unsat (w := 2)
    (by decide)
  have hn : (vars exHornUnsat).card = 3 := by decide
  rw [hn] at hlen
  exact ⟨L, hL, h0, hlen⟩

end Examples

end PvsNP.TwoSAT
