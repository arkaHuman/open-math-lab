import PvsNP.Resolution

/-!
# Haken's theorem: resolution needs exponential size for the pigeonhole principle

`PHP.lean` proves an exponential lower bound for *tree-like* resolution. This file proves one
for general resolution, where a derived clause may be used any number of times, so a proof
is a sequence of clauses (a DAG) and its size is the number of lines.

* `Lines Ax L`: `L` is a sequence of clauses in which every line is an axiom or follows
  *semantically* from two earlier lines. Resolution and weakening are special cases
  (`ResLines.lines`), so the bound covers every sound rule with two premises.
* `haken_lines`: every such derivation of the empty clause from the pigeonhole clauses for
  `n + 1` pigeons and `n` holes has at least `2 ^ (n / 90)` lines.
* `resolution_php_lower_bound`: the same for resolution refutations of the CNF `php n`.
* `php_unsat`, `php_refutable`: the formula is unsatisfiable and refutations exist.

The proof follows Beame and Pitassi. A *critical assignment* matches all pigeons but one to
the holes bijectively; it is a bijection `Fin (n + 1) ≃ Option (Fin n)`. On critical
assignments every clause is equivalent to a positive clause (`sat_iff_pos`). After any
partial matching has been fixed, some line of the refutation mentions many free variables
(`width`), by a complexity measure that counts how many pigeon axioms a line needs. On the
other hand, fixing a most popular variable removes a constant fraction of the wide lines
(`step_lemma`), so a short refutation would lose all its wide lines after a few steps.

This is a lower bound for one proof system. `NP ≠ coNP` would need it for all of them.
-/

namespace PvsNP.Haken

open PvsNP.SAT Finset Classical

variable {n : ℕ}

/-- The variable `(i, j)`: pigeon `i` sits in hole `j`. -/
abbrev Var (n : ℕ) := Fin (n + 1) × Fin n

/-- Pigeon `i` sits somewhere. -/
def pigeonClause (i : Fin (n + 1)) : Clause (Var n) :=
  (List.finRange n).map fun j => ((i, j), true)

/-- Pigeons `i` and `i'` do not share hole `j`. -/
def holeClause (i i' : Fin (n + 1)) (j : Fin n) : Clause (Var n) :=
  [((i, j), false), ((i', j), false)]

/-- The clauses of the pigeonhole principle. -/
def PHPAx (n : ℕ) (C : Clause (Var n)) : Prop :=
  (∃ i, C = pigeonClause i) ∨ ∃ i i' j, i ≠ i' ∧ C = holeClause i i' j

/-- A derivation: every line is an axiom or follows semantically from two earlier lines.
New lines are added at the front. -/
inductive Lines {V : Type} (Ax : Clause V → Prop) : List (Clause V) → Prop
  | nil : Lines Ax []
  | ax {L : List (Clause V)} {C : Clause V} : Lines Ax L → Ax C → Lines Ax (C :: L)
  | step {L : List (Clause V)} {A B C : Clause V} : Lines Ax L → A ∈ L → B ∈ L →
      (∀ a : V → Bool, satClause a A → satClause a B → satClause a C) → Lines Ax (C :: L)

theorem Lines.mono {V : Type} {Ax Ax' : Clause V → Prop} (h : ∀ C, Ax C → Ax' C)
    {L : List (Clause V)} (hL : Lines Ax L) : Lines Ax' L := by
  induction hL with
  | nil => exact Lines.nil
  | ax _ hC ih => exact Lines.ax ih (h _ hC)
  | step _ hA hB hs ih => exact Lines.step ih hA hB hs

/-! ### Critical assignments -/

/-- A critical assignment: all pigeons but one are matched bijectively to the holes. -/
abbrev Cta (n : ℕ) := Fin (n + 1) ≃ Option (Fin n)

/-- The truth assignment of a critical assignment. -/
def asg (e : Cta n) : Var n → Bool := fun p => decide (e p.1 = some p.2)

theorem asg_eq_true (e : Cta n) (p : Var n) : asg e p = true ↔ e p.1 = some p.2 := by
  simp [asg]

theorem asg_eq_false (e : Cta n) (p : Var n) : asg e p = false ↔ e p.1 ≠ some p.2 := by
  simp [asg]

/-- The variables of the positive clause that agrees with `C` on critical assignments: a
negative literal on `(i, j)` is replaced by all `(i', j)` with `i' ≠ i`. -/
noncomputable def pos (C : Clause (Var n)) : Finset (Var n) :=
  univ.filter fun p => (p, true) ∈ C ∨ ∃ i, i ≠ p.1 ∧ ((i, p.2), false) ∈ C

theorem sat_iff_pos (e : Cta n) (C : Clause (Var n)) :
    satClause (asg e) C ↔ ∃ p ∈ pos C, e p.1 = some p.2 := by
  constructor
  · rintro ⟨⟨q, b⟩, hl, hq⟩
    cases b with
    | true =>
      exact ⟨q, mem_filter.mpr ⟨mem_univ _, Or.inl hl⟩, (asg_eq_true e q).mp hq⟩
    | false =>
      have hne : e q.1 ≠ some q.2 := (asg_eq_false e q).mp hq
      refine ⟨(e.symm (some q.2), q.2), mem_filter.mpr ⟨mem_univ _, Or.inr ⟨q.1, ?_, hl⟩⟩,
        e.apply_symm_apply _⟩
      intro h
      have h' : q.1 = e.symm (some q.2) := h
      exact hne (by rw [h']; exact e.apply_symm_apply _)
  · rintro ⟨p, hp, hep⟩
    rcases (mem_filter.mp hp).2 with h | ⟨i, hi, h⟩
    · exact ⟨(p, true), h, (asg_eq_true e p).mpr hep⟩
    · exact ⟨((i, p.2), false), h,
        (asg_eq_false e (i, p.2)).mpr fun h' => hi (e.injective (h'.trans hep.symm))⟩

/-- Exchange the roles of two pigeons. -/
def swapCta (e : Cta n) (i j : Fin (n + 1)) : Cta n := (Equiv.swap i j).trans e

theorem swapCta_left (e : Cta n) (i j : Fin (n + 1)) : swapCta e i j i = e j := by
  simp [swapCta]

theorem swapCta_right (e : Cta n) (i j : Fin (n + 1)) : swapCta e i j j = e i := by
  simp [swapCta]

theorem swapCta_of_ne (e : Cta n) {i j x : Fin (n + 1)} (hi : x ≠ i) (hj : x ≠ j) :
    swapCta e i j x = e x := by
  simp [swapCta, Equiv.swap_apply_of_ne_of_ne hi hj]

/-! ### Restrictions

A restriction is a critical assignment `e₀` together with a set `R` of pigeons whose holes
are fixed as in `e₀`. The pigeon that `e₀` leaves out is never in `R`. -/

/-- `e` agrees with `e₀` on the fixed pigeons. -/
def Ext (e₀ : Cta n) (R : Finset (Fin (n + 1))) (e : Cta n) : Prop := ∀ r ∈ R, e r = e₀ r

/-- A variable whose pigeon and hole are both not fixed. -/
def Free (e₀ : Cta n) (R : Finset (Fin (n + 1))) (p : Var n) : Prop :=
  p.1 ∉ R ∧ ∀ r ∈ R, e₀ r ≠ some p.2

/-- The restriction satisfies the clause. -/
def Killed (e₀ : Cta n) (R : Finset (Fin (n + 1))) (C : Clause (Var n)) : Prop :=
  ∃ p ∈ pos C, p.1 ∈ R ∧ e₀ p.1 = some p.2

/-- The number of free variables of the positive form of `C`. -/
noncomputable def fw (e₀ : Cta n) (R : Finset (Fin (n + 1))) (C : Clause (Var n)) : ℕ :=
  ((pos C).filter (Free e₀ R)).card

/-- `C` holds under every critical assignment that extends the restriction and matches all
pigeons of `S`. -/
def Wit (e₀ : Cta n) (R S : Finset (Fin (n + 1))) (C : Clause (Var n)) : Prop :=
  ∀ e, Ext e₀ R e → (∀ i ∈ S, e i ≠ none) → satClause (asg e) C

/-- The complexity of `C` is at most `k`. -/
def Cx (e₀ : Cta n) (R : Finset (Fin (n + 1))) (k : ℕ) (C : Clause (Var n)) : Prop :=
  ∃ S : Finset (Fin (n + 1)), S.card ≤ k ∧ Wit e₀ R S C

theorem Ext.swap {e₀ e : Cta n} {R : Finset (Fin (n + 1))} (h : Ext e₀ R e)
    {i j : Fin (n + 1)} (hi : i ∉ R) (hj : j ∉ R) : Ext e₀ R (swapCta e i j) := by
  intro r hr
  rw [swapCta_of_ne e (fun h' : r = i => hi (h' ▸ hr)) (fun h' : r = j => hj (h' ▸ hr))]
  exact h r hr

theorem exists_ext_none {e₀ : Cta n} {R : Finset (Fin (n + 1))} (hR : ∀ r ∈ R, e₀ r ≠ none)
    {i : Fin (n + 1)} (hi : i ∉ R) : ∃ e, Ext e₀ R e ∧ e i = none := by
  have h0 : e₀.symm none ∉ R := fun h => hR _ h (e₀.apply_symm_apply none)
  refine ⟨swapCta e₀ i (e₀.symm none), Ext.swap (fun r _ => rfl) hi h0, ?_⟩
  rw [swapCta_left]
  exact e₀.apply_symm_apply none

theorem Cx.mono {e₀ : Cta n} {R : Finset (Fin (n + 1))} {k l : ℕ} {C : Clause (Var n)}
    (h : Cx e₀ R k C) (hkl : k ≤ l) : Cx e₀ R l C := by
  obtain ⟨S, hS, hW⟩ := h
  exact ⟨S, hS.trans hkl, hW⟩

/-- Axioms have complexity at most `1`. -/
theorem cx_ax (e₀ : Cta n) (R : Finset (Fin (n + 1))) {C : Clause (Var n)} (h : PHPAx n C) :
    Cx e₀ R 1 C := by
  unfold PHPAx at h
  rcases h with ⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩
  · refine ⟨{i}, by simp, fun e _ hS => ?_⟩
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hS i (mem_singleton_self i))
    exact ⟨((i, j), true), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
      (asg_eq_true e (i, j)).mpr hj⟩
  · refine ⟨∅, by simp, fun e _ _ => ?_⟩
    by_cases h : e i = some j
    · exact ⟨((i', j), false), by simp [holeClause],
        (asg_eq_false e (i', j)).mpr fun h' => hne (e.injective (h.trans h'.symm))⟩
    · exact ⟨((i, j), false), by simp [holeClause], (asg_eq_false e (i, j)).mpr h⟩

/-- Complexity is subadditive along sound inferences. -/
theorem cx_step {e₀ : Cta n} {R : Finset (Fin (n + 1))} {k l : ℕ} {A B C : Clause (Var n)}
    (hA : Cx e₀ R k A) (hB : Cx e₀ R l B)
    (h : ∀ a : Var n → Bool, satClause a A → satClause a B → satClause a C) :
    Cx e₀ R (k + l) C := by
  obtain ⟨S, hS, hWS⟩ := hA
  obtain ⟨T, hT, hWT⟩ := hB
  refine ⟨S ∪ T, (card_union_le S T).trans (Nat.add_le_add hS hT), fun e he hST => ?_⟩
  exact h _ (hWS e he fun i hi => hST i (mem_union_left _ hi))
    (hWT e he fun i hi => hST i (mem_union_right _ hi))

/-- The empty clause needs all free pigeons. -/
theorem not_cx_nil {e₀ : Cta n} {R : Finset (Fin (n + 1))} (hR : ∀ r ∈ R, e₀ r ≠ none) {k : ℕ}
    (hk : k + R.card < n + 1) : ¬ Cx e₀ R k [] := by
  rintro ⟨S, hS, hW⟩
  have hsub : (univ : Finset (Fin (n + 1))) ⊆ S ∪ R := by
    intro i _
    by_contra hi
    rw [mem_union, not_or] at hi
    obtain ⟨e, he, hei⟩ := exists_ext_none hR hi.2
    obtain ⟨l, hl, -⟩ := hW e he fun i' hi' h' =>
      hi.1 (e.injective (h'.trans hei.symm) ▸ hi')
    cases hl
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le S R
  omega

/-- Some line has complexity above `b` and at most `2 * b`, unless the line in question has
complexity at most `b`. -/
theorem exists_mid (e₀ : Cta n) (R : Finset (Fin (n + 1))) {b : ℕ} (hb : 1 ≤ b)
    {L : List (Clause (Var n))} (hL : Lines (PHPAx n) L) :
    ∀ C ∈ L, Cx e₀ R b C ∨ ∃ D ∈ L, ¬ Cx e₀ R b D ∧ Cx e₀ R (2 * b) D := by
  induction hL with
  | nil =>
    intro C hC
    cases hC
  | @ax L C _ hax ih =>
    intro C' hC'
    rcases List.mem_cons.mp hC' with hEq | hC'
    · rw [hEq]
      exact Or.inl ((cx_ax e₀ R hax).mono hb)
    · rcases ih C' hC' with h | ⟨D, hD, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨D, List.mem_cons_of_mem _ hD, h⟩
  | @step L A B C _ hA hB hstep ih =>
    intro C' hC'
    rcases List.mem_cons.mp hC' with hEq | hC'
    · rw [hEq]
      rcases ih A hA with h1 | ⟨D, hD, h⟩
      · rcases ih B hB with h2 | ⟨D, hD, h⟩
        · by_cases hc : Cx e₀ R b C
          · exact Or.inl hc
          · refine Or.inr ⟨C, List.mem_cons.mpr (Or.inl rfl), hc, ?_⟩
            have h12 := cx_step h1 h2 hstep
            rwa [← two_mul] at h12
        · exact Or.inr ⟨D, List.mem_cons_of_mem _ hD, h⟩
      · exact Or.inr ⟨D, List.mem_cons_of_mem _ hD, h⟩
    · rcases ih C' hC' with h | ⟨D, hD, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨D, List.mem_cons_of_mem _ hD, h⟩

/-- **A line of middle complexity is wide**: it is not satisfied by the restriction, and its
positive form has at least `2 * b * b` free variables. -/
theorem width {e₀ : Cta n} {R : Finset (Fin (n + 1))} (hR : ∀ r ∈ R, e₀ r ≠ none) {b : ℕ}
    {D : Clause (Var n)} (hnb : ¬ Cx e₀ R b D) (h2b : Cx e₀ R (2 * b) D)
    (hm : 3 * b + R.card ≤ n + 1) : ¬ Killed e₀ R D ∧ 2 * b * b ≤ fw e₀ R D := by
  constructor
  · rintro ⟨p, hp, hpR, hep⟩
    refine hnb ⟨∅, by simp, fun e he _ => (sat_iff_pos e D).mpr ⟨p, hp, ?_⟩⟩
    rw [he p.1 hpR]
    exact hep
  · obtain ⟨S0, hS0, hW0⟩ := h2b
    have hne : (univ.filter fun S : Finset (Fin (n + 1)) => Wit e₀ R S D).Nonempty :=
      ⟨S0, mem_filter.mpr ⟨mem_univ _, hW0⟩⟩
    obtain ⟨S, hSmem, hSmin⟩ := exists_min_image _ Finset.card hne
    have hWS : Wit e₀ R S D := (mem_filter.mp hSmem).2
    have hS2 : S.card ≤ 2 * b := (hSmin S0 (mem_filter.mpr ⟨mem_univ _, hW0⟩)).trans hS0
    have hS1 : b < S.card := by
      by_contra h
      exact hnb ⟨S, not_lt.mp h, hWS⟩
    -- for every pigeon of `S`, a critical assignment that leaves it out and falsifies `D`
    have hα : ∀ i, ∃ α : Cta n, i ∈ S → Ext e₀ R α ∧ α i = none ∧ ¬ satClause (asg α) D := by
      intro i
      by_cases hi : i ∈ S
      · have hnW : ¬ Wit e₀ R (S.erase i) D := fun hW => by
          have h1 := hSmin (S.erase i) (mem_filter.mpr ⟨mem_univ _, hW⟩)
          have h2 := card_erase_lt_of_mem hi
          omega
        unfold Wit at hnW
        push Not at hnW
        obtain ⟨e, he, hS', hns⟩ := hnW
        refine ⟨e, fun _ => ⟨he, ?_, hns⟩⟩
        by_contra hei
        refine hns (hWS e he fun i' hi' => ?_)
        by_cases h : i' = i
        · rw [h]
          exact hei
        · exact hS' i' (mem_erase.mpr ⟨h, hi'⟩)
      · exact ⟨e₀, fun h => absurd h hi⟩
    choose α hα using hα
    have hSR : ∀ i ∈ S, i ∉ R := fun i hi hiR => by
      obtain ⟨he, hei, -⟩ := hα i hi
      exact hR i hiR ((he i hiR).symm.trans hei)
    -- every pair of a pigeon in `S` and a free pigeon outside gives a free variable of `D`
    have hsub : S ×ˢ ((univ \ R) \ S) ⊆ ((pos D).filter (Free e₀ R)).image
        (fun p : Var n => (p.1, (α p.1).symm (some p.2))) := by
      rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj⟩ := mem_product.mp hij
      have hi : i ∈ S := hi
      have hj : j ∈ (univ \ R) \ S := hj
      obtain ⟨hjR, hjS⟩ := mem_sdiff.mp hj
      have hjR : j ∉ R := (mem_sdiff.mp hjR).2
      obtain ⟨he, hei, hns⟩ := hα i hi
      have hij' : j ≠ i := fun h => hjS (h ▸ hi)
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp
        (fun h : α i j = none => hij' ((α i).injective (h.trans hei.symm)))
      have hiR := hSR i hi
      have hsat : satClause (asg (swapCta (α i) i j)) D := by
        refine hWS _ (he.swap hiR hjR) fun i' hi' => ?_
        by_cases h : i' = i
        · rw [h, swapCta_left, hl]
          simp
        · have h' : i' ≠ j := fun h' => hjS (h' ▸ hi')
          rw [swapCta_of_ne _ h h']
          exact fun h0 => h ((α i).injective (h0.trans hei.symm))
      obtain ⟨p, hp, hep⟩ := (sat_iff_pos _ D).mp hsat
      have hp1 : p.1 = i := by
        by_contra h
        by_cases h' : p.1 = j
        · rw [h', swapCta_right, hei] at hep
          cases hep
        · rw [swapCta_of_ne _ h h'] at hep
          exact hns ((sat_iff_pos _ D).mpr ⟨p, hp, hep⟩)
      have hp2 : p.2 = l := by
        rw [hp1, swapCta_left, hl] at hep
        exact (Option.some.inj hep).symm
      refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,
        (show p.1 ∉ R ∧ ∀ r ∈ R, e₀ r ≠ some p.2 from ⟨?_, ?_⟩)⟩, ?_⟩
      · rw [hp1]
        exact hiR
      · intro r hr h
        have hrj : α i r = α i j := by rw [he r hr, h, hp2, hl]
        exact hjR ((α i).injective hrj ▸ hr)
      · show (p.1, (α p.1).symm (some p.2)) = (i, j)
        rw [hp1, hp2, ← hl, Equiv.symm_apply_apply]
    have hcard : S.card * ((univ \ R) \ S).card ≤ fw e₀ R D := by
      rw [← card_product]
      exact (card_le_card hsub).trans card_image_le
    have hT : n + 1 ≤ ((univ \ R) \ S).card + S.card + R.card := by
      have hu : (univ : Finset (Fin (n + 1))) ⊆ ((univ \ R) \ S) ∪ S ∪ R := by
        intro i _
        by_cases hiR : i ∈ R
        · exact mem_union_right _ hiR
        · by_cases hiS : i ∈ S
          · exact mem_union_left _ (mem_union_right _ hiS)
          · exact mem_union_left _ (mem_union_left _
              (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hiR⟩, hiS⟩))
      have h1 := card_le_card hu
      rw [card_univ, Fintype.card_fin] at h1
      have h2 := card_union_le (((univ \ R) \ S) ∪ S) R
      have h3 := card_union_le ((univ \ R) \ S) S
      omega
    obtain ⟨t, ht⟩ : ∃ t, t = S.card := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = ((univ \ R) \ S).card := ⟨_, rfl⟩
    rw [← ht, ← hu] at hcard hT
    rw [← ht] at hS1 hS2
    refine le_trans ?_ hcard
    obtain ⟨s, hs⟩ : ∃ s, t = b + s := ⟨t - b, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, b = s + r := ⟨b - s, by omega⟩
    have hu' : s + 2 * r ≤ u := by omega
    rw [hs, hr]
    calc 2 * (s + r) * (s + r) ≤ (s + r + s) * (s + 2 * r) := by nlinarith [Nat.zero_le (s * r)]
      _ ≤ (s + r + s) * u := Nat.mul_le_mul_left _ hu'

/-! ### Removing the wide lines -/

/-- The lines that the restriction does not satisfy and that have at least `w` free
variables. -/
noncomputable def Wset (L : List (Clause (Var n))) (w : ℕ) (e₀ : Cta n)
    (R : Finset (Fin (n + 1))) : Finset (Clause (Var n)) :=
  L.toFinset.filter fun C => ¬ Killed e₀ R C ∧ w ≤ fw e₀ R C

theorem mem_Wset {L : List (Clause (Var n))} {w : ℕ} {e₀ : Cta n} {R : Finset (Fin (n + 1))}
    {C : Clause (Var n)} :
    C ∈ Wset L w e₀ R ↔ C ∈ L ∧ ¬ Killed e₀ R C ∧ w ≤ fw e₀ R C := by
  simp [Wset]

/-- Fixing a most popular free variable removes a `w / ((n + 1) * n)` fraction of the wide
lines. -/
theorem step_lemma (L : List (Clause (Var n))) (w : ℕ) {e₀ : Cta n} {R : Finset (Fin (n + 1))}
    (hR : ∀ r ∈ R, e₀ r ≠ none) (hk : R.card + 2 ≤ n + 1) :
    ∃ (e₀' : Cta n) (R' : Finset (Fin (n + 1))), (∀ r ∈ R', e₀' r ≠ none) ∧
      R'.card = R.card + 1 ∧
      (Wset L w e₀' R').card * ((n + 1) * n) ≤ (Wset L w e₀ R).card * ((n + 1) * n - w) := by
  -- a free variable exists
  have hFr : (univ.filter (Free e₀ R)).Nonempty := by
    have hlt : (insert (e₀.symm none) R).card < (univ : Finset (Fin (n + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      have := card_insert_le (e₀.symm none) R
      omega
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [mem_insert, not_or] at hj
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp
      (fun h : e₀ j = none => hj.1 (by rw [← h, Equiv.symm_apply_apply]))
    exact ⟨(j, l), mem_filter.mpr ⟨mem_univ _,
      (show (j, l).1 ∉ R ∧ ∀ r ∈ R, e₀ r ≠ some (j, l).2 from
        ⟨hj.2, fun r hr h => hj.2 (e₀.injective (h.trans hl.symm) ▸ hr)⟩)⟩⟩
  -- double counting
  have hsum : (Wset L w e₀ R).card * w ≤
      ∑ p ∈ univ.filter (Free e₀ R), ((Wset L w e₀ R).filter fun C => p ∈ pos C).card := by
    have h1 : ∀ C ∈ Wset L w e₀ R,
        w ≤ ∑ p ∈ univ.filter (Free e₀ R), if p ∈ pos C then 1 else 0 := by
      intro C hC
      have hw : w ≤ fw e₀ R C := (mem_Wset.mp hC).2.2
      have he : (pos C).filter (Free e₀ R) =
          (univ.filter (Free e₀ R)).filter fun p => p ∈ pos C := by
        ext p
        simp only [mem_filter, mem_univ, true_and]
        exact and_comm
      rw [← card_filter, ← he]
      exact hw
    calc (Wset L w e₀ R).card * w = ∑ _C ∈ Wset L w e₀ R, w := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ Wset L w e₀ R, ∑ p ∈ univ.filter (Free e₀ R), if p ∈ pos C then 1 else 0 :=
          sum_le_sum h1
      _ = ∑ p ∈ univ.filter (Free e₀ R), ∑ C ∈ Wset L w e₀ R, if p ∈ pos C then 1 else 0 :=
          sum_comm
      _ = _ := sum_congr rfl fun p _ => (card_filter _ _).symm
  obtain ⟨p, hpFr, hpmax⟩ := exists_max_image (univ.filter (Free e₀ R))
    (fun p => ((Wset L w e₀ R).filter fun C => p ∈ pos C).card) hFr
  have hN : (Wset L w e₀ R).card * w ≤
      (n + 1) * n * ((Wset L w e₀ R).filter fun C => p ∈ pos C).card := by
    calc (Wset L w e₀ R).card * w
        ≤ ∑ q ∈ univ.filter (Free e₀ R), ((Wset L w e₀ R).filter fun C => q ∈ pos C).card := hsum
      _ ≤ ∑ _q ∈ univ.filter (Free e₀ R), ((Wset L w e₀ R).filter fun C => p ∈ pos C).card :=
          sum_le_sum hpmax
      _ = (univ.filter (Free e₀ R)).card * ((Wset L w e₀ R).filter fun C => p ∈ pos C).card := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (n + 1) * n * ((Wset L w e₀ R).filter fun C => p ∈ pos C).card := by
          refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (le_of_eq ?_))
          rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hpfree : p.1 ∉ R ∧ ∀ r ∈ R, e₀ r ≠ some p.2 := (mem_filter.mp hpFr).2
  obtain ⟨hp1, hp2⟩ := hpfree
  have hi' : e₀.symm (some p.2) ∉ R := fun h => hp2 _ h (e₀.apply_symm_apply _)
  have hagree : ∀ r ∈ R, swapCta e₀ p.1 (e₀.symm (some p.2)) r = e₀ r := fun r hr =>
    swapCta_of_ne _ (fun h => hp1 (h ▸ hr)) (fun h => hi' (h ▸ hr))
  have hnew : swapCta e₀ p.1 (e₀.symm (some p.2)) p.1 = some p.2 := by
    rw [swapCta_left, Equiv.apply_symm_apply]
  refine ⟨swapCta e₀ p.1 (e₀.symm (some p.2)), insert p.1 R, ?_, card_insert_of_notMem hp1, ?_⟩
  · intro r hr
    rcases mem_insert.mp hr with hrp | hr
    · rw [hrp, hnew]
      simp
    · rw [hagree r hr]
      exact hR r hr
  · have hsubW : Wset L w (swapCta e₀ p.1 (e₀.symm (some p.2))) (insert p.1 R) ⊆
        (Wset L w e₀ R).filter fun C => ¬ p ∈ pos C := by
      intro C hC
      obtain ⟨hCL, hnk, hw⟩ := mem_Wset.mp hC
      refine mem_filter.mpr ⟨mem_Wset.mpr ⟨hCL, ?_, ?_⟩, ?_⟩
      · rintro ⟨q, hq, hqR, heq⟩
        exact hnk ⟨q, hq, mem_insert_of_mem hqR, (hagree q.1 hqR).trans heq⟩
      · refine hw.trans (card_le_card fun q hq => ?_)
        have hq' := mem_filter.mp hq
        have hf : q.1 ∉ insert p.1 R ∧
            ∀ r ∈ insert p.1 R, swapCta e₀ p.1 (e₀.symm (some p.2)) r ≠ some q.2 := hq'.2
        exact mem_filter.mpr ⟨hq'.1, (show q.1 ∉ R ∧ ∀ r ∈ R, e₀ r ≠ some q.2 from
          ⟨fun h => hf.1 (mem_insert_of_mem h),
            fun r hr h => hf.2 r (mem_insert_of_mem hr) ((hagree r hr).trans h)⟩)⟩
      · intro hp
        exact hnk ⟨p, hp, mem_insert_self _ _, hnew⟩
    have hsplit := card_filter_add_card_filter_not (s := Wset L w e₀ R)
      (fun C => p ∈ pos C)
    have hle := card_le_card hsubW
    obtain ⟨N, hNdef⟩ : ∃ N, N = (n + 1) * n := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = (Wset L w (swapCta e₀ p.1 (e₀.symm (some p.2)))
      (insert p.1 R)).card := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = ((Wset L w e₀ R).filter fun C => p ∈ pos C).card := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = ((Wset L w e₀ R).filter fun C => ¬ p ∈ pos C).card := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W, W = (Wset L w e₀ R).card := ⟨_, rfl⟩
    rw [← hc, ← hd, ← hWdef] at hsplit
    rw [← hx, ← hd] at hle
    rw [← hNdef, ← hc, ← hWdef] at hN
    rw [← hNdef, ← hx, ← hWdef]
    rcases Nat.lt_or_ge N w with hlt | hge
    · have hW0 : W = 0 := by
        by_contra h0
        have h1 : W * w ≤ W * N := by
          calc W * w ≤ N * c := hN
            _ ≤ N * W := Nat.mul_le_mul_left _ (by omega)
            _ = W * N := Nat.mul_comm _ _
        have h2 : w ≤ N := Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero h0)
        omega
      have hx0 : x = 0 := by omega
      rw [hx0, hW0]
      simp
    · obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hge
      rw [hdd, Nat.add_sub_cancel_left]
      rw [hdd] at hN
      nlinarith [Nat.mul_le_mul_right (w + dd) (show x + c ≤ W by omega)]

/-- After `k` steps, at most a `(1 - w / N) ^ k` fraction of the lines is still wide. -/
theorem iterate (L : List (Clause (Var n))) (w : ℕ) : ∀ k, k + 1 ≤ n →
    ∃ (e₀ : Cta n) (R : Finset (Fin (n + 1))), (∀ r ∈ R, e₀ r ≠ none) ∧ R.card = k ∧
      (Wset L w e₀ R).card * ((n + 1) * n) ^ k ≤ L.length * ((n + 1) * n - w) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨finSuccEquiv n, ∅, by simp, rfl, ?_⟩
    rw [pow_zero, pow_zero, mul_one, mul_one]
    exact (card_filter_le _ _).trans (List.toFinset_card_le L)
  | succ k ih =>
    intro hk
    obtain ⟨e₀, R, hR, hRk, hW⟩ := ih (by omega)
    obtain ⟨e₀', R', hR', hRk', hW'⟩ := step_lemma L w hR (by omega)
    refine ⟨e₀', R', hR', by omega, ?_⟩
    calc (Wset L w e₀' R').card * ((n + 1) * n) ^ (k + 1)
        = (Wset L w e₀' R').card * ((n + 1) * n) * ((n + 1) * n) ^ k := by
          rw [pow_succ]
          ring
      _ ≤ (Wset L w e₀ R).card * ((n + 1) * n - w) * ((n + 1) * n) ^ k :=
          Nat.mul_le_mul_right _ hW'
      _ = (Wset L w e₀ R).card * ((n + 1) * n) ^ k * ((n + 1) * n - w) :=
          Nat.mul_right_comm _ _ _
      _ ≤ L.length * ((n + 1) * n - w) ^ k * ((n + 1) * n - w) := Nat.mul_le_mul_right _ hW
      _ = L.length * ((n + 1) * n - w) ^ (k + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- The lower bound with its parameters: fix `k` pigeons and look for lines of complexity
between `b` and `2 * b`. -/
theorem haken_param {L : List (Clause (Var n))} (hL : Lines (PHPAx n) L) (h0 : [] ∈ L)
    (k b : ℕ) (hb : 1 ≤ b) (hk : k + 1 ≤ n) (hkb : k + 3 * b ≤ n + 1) :
    ((n + 1) * n) ^ k ≤ L.length * ((n + 1) * n - 2 * b * b) ^ k := by
  obtain ⟨e₀, R, hR, hRk, hW⟩ := iterate L (2 * b * b) k hk
  rcases exists_mid e₀ R hb hL [] h0 with h | ⟨D, hD, hnb, h2b⟩
  · exact absurd h (not_cx_nil hR (by omega))
  · obtain ⟨hnk, hw⟩ := width hR hnb h2b (by omega)
    have hmem : D ∈ Wset L (2 * b * b) e₀ R := mem_Wset.mpr ⟨hD, hnk, hw⟩
    have hpos : 1 ≤ (Wset L (2 * b * b) e₀ R).card := card_pos.mpr ⟨D, hmem⟩
    calc ((n + 1) * n) ^ k = 1 * ((n + 1) * n) ^ k := (one_mul _).symm
      _ ≤ (Wset L (2 * b * b) e₀ R).card * ((n + 1) * n) ^ k := Nat.mul_le_mul_right _ hpos
      _ ≤ _ := hW

theorem two_pow_mul_le (j r : ℕ) : 2 ^ j * 39 ^ (40 * j + r) ≤ 40 ^ (40 * j + r) := by
  have h : ∀ A B : ℕ, 2 * A ≤ B → 2 ^ j * (A ^ j * 39 ^ r) ≤ B ^ j * 40 ^ r := fun A B hAB => by
    calc 2 ^ j * (A ^ j * 39 ^ r) = (2 * A) ^ j * 39 ^ r := by rw [mul_pow, mul_assoc]
      _ ≤ B ^ j * 40 ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hAB j) (Nat.pow_le_pow_left (by norm_num) r)
  rw [pow_add, pow_add, pow_mul, pow_mul]
  exact h _ _ (by norm_num)

/-- **Haken's theorem.** Every derivation of the empty clause from the pigeonhole clauses
(`n + 1` pigeons, `n` holes), by any sound rules with at most two premises, has at least
`2 ^ (n / 90)` lines. -/
theorem haken_lines {L : List (Clause (Var n))} (hL : Lines (PHPAx n) L) (h0 : [] ∈ L) :
    2 ^ (n / 90) ≤ L.length := by
  have hlen : 1 ≤ L.length := List.length_pos_of_mem h0
  rcases Nat.lt_or_ge n 12 with hn | hn
  · have hz : n / 90 = 0 := by omega
    rw [hz]
    simpa using hlen
  · obtain ⟨q, hq⟩ : ∃ q, q = n / 6 := ⟨_, rfl⟩
    have hq2 : 2 ≤ q := by omega
    have hq6 : 6 * q ≤ n := by omega
    have hq5 : n ≤ 6 * q + 5 := by omega
    have hmain := haken_param hL h0 (3 * q) q (by omega) (by omega) (by omega)
    have hN : (n + 1) * n ≤ 80 * (q * q) := by
      calc (n + 1) * n ≤ (6 * q + 6) * (6 * q + 5) := Nat.mul_le_mul (by omega) hq5
        _ ≤ 80 * (q * q) := by nlinarith
    have h39 : 40 * ((n + 1) * n - 2 * q * q) ≤ 39 * ((n + 1) * n) := by
      have hqq : 2 * q * q = 2 * (q * q) := Nat.mul_assoc 2 q q
      omega
    have hNpos : 0 < ((n + 1) * n) ^ (3 * q) :=
      pow_pos (Nat.mul_pos (Nat.succ_pos n) (by omega)) _
    have h40 : 40 ^ (3 * q) * ((n + 1) * n) ^ (3 * q) ≤
        L.length * 39 ^ (3 * q) * ((n + 1) * n) ^ (3 * q) := by
      calc 40 ^ (3 * q) * ((n + 1) * n) ^ (3 * q)
          ≤ 40 ^ (3 * q) * (L.length * ((n + 1) * n - 2 * q * q) ^ (3 * q)) :=
            Nat.mul_le_mul_left _ hmain
        _ = L.length * (40 * ((n + 1) * n - 2 * q * q)) ^ (3 * q) := by
            rw [mul_pow, Nat.mul_left_comm]
        _ ≤ L.length * (39 * ((n + 1) * n)) ^ (3 * q) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h39 _)
        _ = L.length * 39 ^ (3 * q) * ((n + 1) * n) ^ (3 * q) := by
            rw [mul_pow, Nat.mul_assoc]
    have h40' : 40 ^ (3 * q) ≤ L.length * 39 ^ (3 * q) := Nat.le_of_mul_le_mul_right h40 hNpos
    obtain ⟨j, hj⟩ : ∃ j, j = 3 * q / 40 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, 3 * q = 40 * j + r := ⟨3 * q - 40 * j, by omega⟩
    have h2 : 2 ^ j * 39 ^ (3 * q) ≤ 40 ^ (3 * q) := by
      rw [hr]
      exact two_pow_mul_le j r
    have h4 : 2 ^ j ≤ L.length :=
      Nat.le_of_mul_le_mul_right (h2.trans h40') (pow_pos (by norm_num) _)
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h4

/-! ### The formula and syntactic resolution -/

/-- The pigeonhole principle as a CNF. -/
def php (n : ℕ) : CNF (Var n) :=
  (List.finRange (n + 1)).map pigeonClause ++
    (List.finRange (n + 1)).flatMap fun i => (List.finRange (n + 1)).flatMap fun i' =>
      if i = i' then [] else (List.finRange n).map fun j => holeClause i i' j

theorem mem_php {C : Clause (Var n)} : C ∈ php n ↔ PHPAx n C := by
  unfold PHPAx
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨i', -, h⟩ := List.mem_flatMap.mp h
      by_cases hii : i = i'
      · subst hii
        simp at h
      · simp only [hii, ↓reduceIte] at h
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
        exact Or.inr ⟨i, i', j, hii, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, i', j, hii, rfl⟩)
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    · refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_flatMap.mpr ⟨i', List.mem_finRange i', ?_⟩⟩))
      simp only [hii, ↓reduceIte]
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

/-- The pigeonhole formula is unsatisfiable. -/
theorem php_unsat (n : ℕ) : ¬ Satisfiable (php n) := by
  rintro ⟨a, ha⟩
  have hp : ∀ i : Fin (n + 1), ∃ j : Fin n, a (i, j) = true := by
    intro i
    obtain ⟨l, hl, hal⟩ := ha _ (mem_php.mpr (Or.inl ⟨i, rfl⟩))
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    exact ⟨j, hal⟩
  choose f hf using hp
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨l, hl, hal⟩ := ha _ (mem_php.mpr (Or.inr ⟨i, i', f i, hne, rfl⟩))
  rcases List.mem_cons.mp hl with rfl | hl
  · have h1 : a (i, f i) = false := hal
    rw [hf i] at h1
    exact Bool.noConfusion h1
  · rcases List.mem_cons.mp hl with rfl | hl
    · have h1 : a (i', f i) = false := hal
      rw [heq, hf i'] at h1
      exact Bool.noConfusion h1
    · cases hl

/-- A resolution proof as a sequence of clauses: every line is a clause of `φ`, a weakening
of an earlier line, or the resolvent of two earlier lines. -/
inductive ResLines {V : Type} (φ : CNF V) : List (Clause V) → Prop
  | nil : ResLines φ []
  | ax {L : List (Clause V)} {C : Clause V} : ResLines φ L → C ∈ φ → ResLines φ (C :: L)
  | weaken {L : List (Clause V)} {C D : Clause V} : ResLines φ L → C ∈ L →
      (∀ l ∈ C, l ∈ D) → ResLines φ (D :: L)
  | res {L : List (Clause V)} {C D : Clause V} (v : V) : ResLines φ L →
      ((v, true) :: C) ∈ L → ((v, false) :: D) ∈ L → ResLines φ ((C ++ D) :: L)

/-- Resolution steps are sound, so a resolution proof is a semantic derivation. -/
theorem ResLines.lines {V : Type} {φ : CNF V} {L : List (Clause V)} (h : ResLines φ L) :
    Lines (fun C => C ∈ φ) L := by
  induction h with
  | nil => exact Lines.nil
  | ax _ hC ih => exact Lines.ax ih hC
  | weaken _ hC hsub ih =>
    refine Lines.step ih hC hC fun a hA _ => ?_
    obtain ⟨l, hl, hal⟩ := hA
    exact ⟨l, hsub l hl, hal⟩
  | res v _ hC hD ih =>
    refine Lines.step ih hC hD fun a hA hB => ?_
    obtain ⟨l, hl, hal⟩ := hA
    obtain ⟨l', hl', hal'⟩ := hB
    rcases List.mem_cons.mp hl with rfl | hl
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · have h1 : a v = true := hal
        have h2 : a v = false := hal'
        rw [h1] at h2
        exact Bool.noConfusion h2
      · exact ⟨l', List.mem_append_right _ hl', hal'⟩
    · exact ⟨l, List.mem_append_left _ hl, hal⟩

theorem ResLines.append {V : Type} {φ : CNF V} {L₁ L₂ : List (Clause V)} (h₁ : ResLines φ L₁)
    (h₂ : ResLines φ L₂) : ResLines φ (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | ax _ hC ih => exact ResLines.ax ih hC
  | weaken _ hC hsub ih => exact ResLines.weaken ih (List.mem_append_left _ hC) hsub
  | res v _ hC hD ih =>
    exact ResLines.res v ih (List.mem_append_left _ hC) (List.mem_append_left _ hD)

/-- Every clause derivable by resolution is a line of some resolution proof. -/
theorem exists_lines_of_res {V : Type} {φ : CNF V} {C : Clause V} (h : Res φ C) :
    ∃ L, ResLines φ L ∧ C ∈ L := by
  induction h with
  | ax hc => exact ⟨[_], ResLines.ax ResLines.nil hc, List.mem_cons.mpr (Or.inl rfl)⟩
  | weaken _ hsub ih =>
    obtain ⟨L, hL, hC⟩ := ih
    exact ⟨_ :: L, ResLines.weaken hL hC hsub, List.mem_cons.mpr (Or.inl rfl)⟩
  | res v _ _ ih₁ ih₂ =>
    obtain ⟨L₁, hL₁, hC₁⟩ := ih₁
    obtain ⟨L₂, hL₂, hC₂⟩ := ih₂
    exact ⟨_ :: (L₁ ++ L₂), ResLines.res v (hL₁.append hL₂) (List.mem_append_left _ hC₁)
      (List.mem_append_right _ hC₂), List.mem_cons.mpr (Or.inl rfl)⟩

/-- Refutations of the pigeonhole formula exist. -/
theorem php_refutable (n : ℕ) : ∃ L, ResLines (php n) L ∧ [] ∈ L :=
  exists_lines_of_res ((unsat_iff_res _).mp (php_unsat n))

/-- **Resolution needs exponential size for the pigeonhole principle.** -/
theorem resolution_php_lower_bound (n : ℕ) {L : List (Clause (Var n))}
    (hL : ResLines (php n) L) (h0 : [] ∈ L) : 2 ^ (n / 90) ≤ L.length :=
  haken_lines (hL.lines.mono fun _ hC => mem_php.mp hC) h0

end PvsNP.Haken
