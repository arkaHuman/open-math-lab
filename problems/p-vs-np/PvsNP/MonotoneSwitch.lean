import Mathlib

/-!
# A lower bound criterion for monotone circuits

Monotone circuits use AND and OR gates only. Inputs are sets `x : Finset V` of the variables
that are true.

* `dnf 𝒜 x`: some member of `𝒜` is contained in `x`. `cnf 𝒜 x`: every member of `𝒜` meets
  `x`.
* `switching`: a CNF with clauses of size at most `s` lies between a DNF `ℱ` with monomials
  of size at most `r` and `ℱ ∨ 𝒟`, where `𝒟` has at most `s ^ (r + 1)` monomials, all of
  size exactly `r + 1`. `switching_dual` is the same with the roles exchanged.
* `criterion`: if `f` has a monotone circuit with `t` gates, then for all `r, s ≥ 1` either
  some CNF with at most `t * r ^ (s + 1)` clauses of size `s + 1` implies `f`, or `f` implies
  `D ∨ (some variable of I is true)` for a DNF `D` with at most `t * s ^ (r + 1)` monomials
  of size `r + 1` and a set `I` of at most `s` variables.

So a function that is far from both forms needs many gates. The argument is Jukna's
symmetric version of Razborov's method of approximations: every gate gets a CNF and a DNF
approximator, AND gates switch the CNF into a DNF, OR gates the DNF into a CNF, and each
switch costs one small error term.
-/

namespace PvsNP.Monotone

open Finset Classical

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The DNF with monomials `𝒜`. -/
def dnf (𝒜 : Finset (Finset V)) (x : Finset V) : Prop := ∃ A ∈ 𝒜, A ⊆ x

/-- The CNF with clauses `𝒜`. -/
def cnf (𝒜 : Finset (Finset V)) (x : Finset V) : Prop := ∀ A ∈ 𝒜, ¬ Disjoint A x

theorem cnf_iff_not_dnf_compl (𝒜 : Finset (Finset V)) (x : Finset V) :
    cnf 𝒜 x ↔ ¬ dnf 𝒜 xᶜ := by
  unfold cnf dnf
  constructor
  · rintro h ⟨A, hA, hsub⟩
    exact h A hA (subset_compl_iff_disjoint_right.mp hsub)
  · intro h A hA hd
    exact h ⟨A, hA, subset_compl_iff_disjoint_right.mpr hd⟩

theorem dnf_mono {E E' : Finset (Finset V)} (h : E ⊆ E') {x : Finset V} (hx : dnf E x) :
    dnf E' x := by
  obtain ⟨A, hA, hAx⟩ := hx
  exact ⟨A, h hA, hAx⟩

theorem cnf_mono {E E' : Finset (Finset V)} (h : E ⊆ E') {x : Finset V} (hx : cnf E' x) :
    cnf E x := fun A hA => hx A (h hA)

theorem dnf_union (A B : Finset (Finset V)) (x : Finset V) :
    dnf (A ∪ B) x ↔ dnf A x ∨ dnf B x := by
  unfold dnf
  constructor
  · rintro ⟨m, hm, hmx⟩
    rcases mem_union.mp hm with h | h
    · exact Or.inl ⟨m, h, hmx⟩
    · exact Or.inr ⟨m, h, hmx⟩
  · rintro (⟨m, hm, hmx⟩ | ⟨m, hm, hmx⟩)
    · exact ⟨m, mem_union_left _ hm, hmx⟩
    · exact ⟨m, mem_union_right _ hm, hmx⟩

theorem cnf_union (A B : Finset (Finset V)) (x : Finset V) :
    cnf (A ∪ B) x ↔ cnf A x ∧ cnf B x := by
  unfold cnf
  constructor
  · intro h
    exact ⟨fun m hm => h m (mem_union_left _ hm), fun m hm => h m (mem_union_right _ hm)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases mem_union.mp hm with h | h
    · exact h1 m h
    · exact h2 m h

/-! ### The switching lemma -/

/-- Extend a monomial by each variable of a clause that it does not meet. -/
noncomputable def grow (𝒜 : Finset (Finset V)) (m : Finset V) : Finset (Finset V) :=
  if h : ∃ A ∈ 𝒜, Disjoint A m then (Classical.choose h).image fun v => insert v m else ∅

/-- The monomials at depth `k` of the tree of partial transversals. -/
noncomputable def level (𝒜 : Finset (Finset V)) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | k + 1 => (level 𝒜 k).biUnion (grow 𝒜)

theorem level_succ (𝒜 : Finset (Finset V)) (k : ℕ) :
    level 𝒜 (k + 1) = (level 𝒜 k).biUnion (grow 𝒜) := rfl

theorem card_grow_le {𝒜 : Finset (Finset V)} {s : ℕ} (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ s)
    (m : Finset V) : (grow 𝒜 m).card ≤ s := by
  unfold grow
  split_ifs with h
  · exact card_image_le.trans (h𝒜 _ (Classical.choose_spec h).1)
  · simp

theorem card_of_mem_grow {𝒜 : Finset (Finset V)} {m m' : Finset V} (hm' : m' ∈ grow 𝒜 m) :
    m'.card = m.card + 1 := by
  unfold grow at hm'
  split_ifs at hm' with h
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hm'
    exact card_insert_of_notMem (disjoint_left.mp (Classical.choose_spec h).2 hv)
  · simp at hm'

theorem exists_grow {𝒜 : Finset (Finset V)} {x m : Finset V} (hx : cnf 𝒜 x) (hm : m ⊆ x)
    (hnt : ¬ ∀ A ∈ 𝒜, ¬ Disjoint A m) : ∃ m' ∈ grow 𝒜 m, m' ⊆ x := by
  have h : ∃ A ∈ 𝒜, Disjoint A m := by
    by_contra h'
    exact hnt fun A hA hd => h' ⟨A, hA, hd⟩
  obtain ⟨v, hv⟩ := not_disjoint_iff.mp (hx _ (Classical.choose_spec h).1)
  refine ⟨insert v m, ?_, insert_subset hv.2 hm⟩
  unfold grow
  split_ifs
  exact mem_image_of_mem _ hv.1

theorem card_level_le {𝒜 : Finset (Finset V)} {s : ℕ} (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ s) (k : ℕ) :
    (level 𝒜 k).card ≤ s ^ k := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    calc (level 𝒜 (k + 1)).card ≤ ∑ m ∈ level 𝒜 k, (grow 𝒜 m).card := card_biUnion_le
      _ ≤ (level 𝒜 k).card • s := sum_le_card_nsmul _ _ _ fun m _ => card_grow_le h𝒜 m
      _ ≤ s ^ k * s := by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ ih
      _ = s ^ (k + 1) := (pow_succ s k).symm

theorem card_of_mem_level {𝒜 : Finset (Finset V)} :
    ∀ (k : ℕ) {m : Finset V}, m ∈ level 𝒜 k → m.card = k := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have h0 : m = ∅ := by simpa [level] using hm
    rw [h0, card_empty]
  | succ k ih =>
    intro m hm
    rw [level_succ] at hm
    obtain ⟨m₀, hm₀, hm⟩ := mem_biUnion.mp hm
    rw [card_of_mem_grow hm, ih hm₀]

theorem level_cover {𝒜 : Finset (Finset V)} {x : Finset V} (hx : cnf 𝒜 x) : ∀ k,
    (∃ j ≤ k, ∃ m ∈ level 𝒜 j, (∀ A ∈ 𝒜, ¬ Disjoint A m) ∧ m ⊆ x) ∨
      ∃ m ∈ level 𝒜 (k + 1), m ⊆ x := by
  have step : ∀ k, (∃ m ∈ level 𝒜 k, m ⊆ x) →
      (∃ j ≤ k, ∃ m ∈ level 𝒜 j, (∀ A ∈ 𝒜, ¬ Disjoint A m) ∧ m ⊆ x) ∨
        ∃ m ∈ level 𝒜 (k + 1), m ⊆ x := by
    rintro k ⟨m, hm, hmx⟩
    by_cases ht : ∀ A ∈ 𝒜, ¬ Disjoint A m
    · exact Or.inl ⟨k, le_rfl, m, hm, ht, hmx⟩
    · obtain ⟨m', hm', hm'x⟩ := exists_grow hx hmx ht
      refine Or.inr ⟨m', ?_, hm'x⟩
      rw [level_succ]
      exact mem_biUnion.mpr ⟨m, hm, hm'⟩
  intro k
  induction k with
  | zero => exact step 0 ⟨∅, by simp [level], empty_subset _⟩
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · exact Or.inl ⟨j, Nat.le_succ_of_le hj, h⟩
    · exact step (k + 1) h

/-- **The monotone switching lemma.** -/
theorem switching (𝒜 : Finset (Finset V)) (s r : ℕ) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ s) :
    ∃ ℱ 𝒟 : Finset (Finset V), (∀ A ∈ ℱ, A.card ≤ r) ∧ (∀ A ∈ 𝒟, A.card = r + 1) ∧
      𝒟.card ≤ s ^ (r + 1) ∧ (∀ x, dnf ℱ x → cnf 𝒜 x) ∧
      ∀ x, cnf 𝒜 x → dnf ℱ x ∨ dnf 𝒟 x := by
  refine ⟨((range (r + 1)).biUnion (level 𝒜)).filter fun m => ∀ A ∈ 𝒜, ¬ Disjoint A m,
    level 𝒜 (r + 1), ?_, fun A hA => card_of_mem_level _ hA, card_level_le h𝒜 _, ?_, ?_⟩
  · intro m hm
    obtain ⟨j, hj, hmj⟩ := mem_biUnion.mp (mem_filter.mp hm).1
    rw [card_of_mem_level j hmj]
    exact Nat.lt_succ_iff.mp (mem_range.mp hj)
  · rintro x ⟨m, hm, hmx⟩ A hA hd
    exact (mem_filter.mp hm).2 A hA (hd.mono_right hmx)
  · intro x hx
    rcases level_cover hx r with ⟨j, hj, m, hm, ht, hmx⟩ | ⟨m, hm, hmx⟩
    · exact Or.inl ⟨m, mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), hm⟩, ht⟩, hmx⟩
    · exact Or.inr ⟨m, hm, hmx⟩

/-- The switching lemma from DNF to CNF, by duality. -/
theorem switching_dual (ℬ : Finset (Finset V)) (r s : ℕ) (hℬ : ∀ A ∈ ℬ, A.card ≤ r) :
    ∃ 𝒞₀ 𝒞 : Finset (Finset V), (∀ A ∈ 𝒞₀, A.card ≤ s) ∧ (∀ A ∈ 𝒞, A.card = s + 1) ∧
      𝒞.card ≤ r ^ (s + 1) ∧ (∀ x, dnf ℬ x → cnf 𝒞₀ x) ∧
      ∀ x, cnf 𝒞₀ x → cnf 𝒞 x → dnf ℬ x := by
  obtain ⟨ℱ, 𝒟, h1, h2, h3, h4, h5⟩ := switching ℬ r s hℬ
  refine ⟨ℱ, 𝒟, h1, h2, h3, fun x hx => ?_, fun x hx0 hx1 => ?_⟩
  · rw [cnf_iff_not_dnf_compl]
    intro hd
    have hc := h4 _ hd
    rw [cnf_iff_not_dnf_compl, compl_compl] at hc
    exact hc hx
  · by_contra hn
    have hc : cnf ℬ xᶜ := by
      rw [cnf_iff_not_dnf_compl, compl_compl]
      exact hn
    rcases h5 _ hc with h | h
    · exact (cnf_iff_not_dnf_compl ℱ x).mp hx0 h
    · exact (cnf_iff_not_dnf_compl 𝒟 x).mp hx1 h

/-! ### Monotone circuits and their approximators -/

/-- Monotone circuits as straight-line programs: the list holds the functions computed at
the nodes, and the index counts the AND and OR gates. Inputs and constants are free. -/
inductive MProg : ℕ → List (Finset V → Prop) → Prop
  | nil : MProg 0 []
  | var {t : ℕ} {L : List (Finset V → Prop)} (i : V) :
      MProg t L → MProg t ((fun x => i ∈ x) :: L)
  | tt {t : ℕ} {L : List (Finset V → Prop)} : MProg t L → MProg t ((fun _ => True) :: L)
  | ff {t : ℕ} {L : List (Finset V → Prop)} : MProg t L → MProg t ((fun _ => False) :: L)
  | and {t : ℕ} {L : List (Finset V → Prop)} {g h : Finset V → Prop} :
      MProg t L → g ∈ L → h ∈ L → MProg (t + 1) ((fun x => g x ∧ h x) :: L)
  | or {t : ℕ} {L : List (Finset V → Prop)} {g h : Finset V → Prop} :
      MProg t L → g ∈ L → h ∈ L → MProg (t + 1) ((fun x => g x ∨ h x) :: L)

/-- `g` has a CNF approximator `𝒞` and a DNF approximator `𝒟` with `𝒟 ≤ 𝒞`, correct up to
the error terms `E₁` (a CNF) and `E₂` (a DNF). -/
abbrev Appr (r s : ℕ) (E₁ E₂ : Finset (Finset V)) (g : Finset V → Prop) : Prop :=
  ∃ 𝒞 𝒟 : Finset (Finset V), (∀ A ∈ 𝒞, A.card ≤ s) ∧ (∀ A ∈ 𝒟, A.card ≤ r) ∧
    (∀ x, dnf 𝒟 x → cnf 𝒞 x) ∧ (∀ x, cnf 𝒞 x → cnf E₁ x → g x) ∧
    (∀ x, g x → dnf 𝒟 x ∨ dnf E₂ x)

theorem Appr.mono {r s : ℕ} {E₁ E₂ E₁' E₂' : Finset (Finset V)} {g : Finset V → Prop}
    (h : Appr r s E₁ E₂ g) (h₁ : E₁ ⊆ E₁') (h₂ : E₂ ⊆ E₂') : Appr r s E₁' E₂' g := by
  obtain ⟨𝒞, 𝒟, a1, a2, a3, a4, a5⟩ := h
  exact ⟨𝒞, 𝒟, a1, a2, a3, fun x hx hE => a4 x hx (cnf_mono h₁ hE),
    fun x hx => (a5 x hx).imp id (dnf_mono h₂)⟩

theorem appr_var (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (E₁ E₂ : Finset (Finset V)) (i : V) :
    Appr r s E₁ E₂ fun x => i ∈ x := by
  refine ⟨{{i}}, {{i}}, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [mem_singleton.mp hA, card_singleton]
    exact hs
  · intro A hA
    rw [mem_singleton.mp hA, card_singleton]
    exact hr
  · rintro x ⟨A, hA, hAx⟩ B hB hd
    rw [mem_singleton.mp hA] at hAx
    rw [mem_singleton.mp hB] at hd
    exact disjoint_left.mp hd (mem_singleton_self i) (hAx (mem_singleton_self i))
  · intro x hx _
    by_contra hi
    exact hx {i} (mem_singleton_self _) (disjoint_singleton_left.mpr hi)
  · intro x hx
    exact Or.inl ⟨{i}, mem_singleton_self _, singleton_subset_iff.mpr hx⟩

theorem appr_tt (r s : ℕ) (E₁ E₂ : Finset (Finset V)) : Appr r s E₁ E₂ fun _ => True := by
  refine ⟨∅, {∅}, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact absurd hA (notMem_empty A)
  · intro A hA
    rw [mem_singleton.mp hA, card_empty]
    exact Nat.zero_le r
  · intro x _ A hA
    exact absurd hA (notMem_empty A)
  · intro x _ _
    trivial
  · intro x _
    exact Or.inl ⟨∅, mem_singleton_self _, empty_subset _⟩

theorem appr_ff (r s : ℕ) (E₁ E₂ : Finset (Finset V)) : Appr r s E₁ E₂ fun _ => False := by
  refine ⟨{∅}, ∅, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [mem_singleton.mp hA, card_empty]
    exact Nat.zero_le s
  · intro A hA
    exact absurd hA (notMem_empty A)
  · rintro x ⟨A, hA, -⟩
    exact absurd hA (notMem_empty A)
  · intro x hx _
    exact hx ∅ (mem_singleton_self _) (disjoint_empty_left _)
  · intro x hx
    exact hx.elim

theorem appr_and {r s : ℕ} {E₁ E₂ : Finset (Finset V)} {g h : Finset V → Prop}
    (hg : Appr r s E₁ E₂ g) (hh : Appr r s E₁ E₂ h) :
    ∃ 𝒟' : Finset (Finset V), (∀ A ∈ 𝒟', A.card = r + 1) ∧ 𝒟'.card ≤ s ^ (r + 1) ∧
      Appr r s E₁ (E₂ ∪ 𝒟') fun x => g x ∧ h x := by
  obtain ⟨𝒞g, 𝒟g, hg1, hg2, hg3, hg4, hg5⟩ := hg
  obtain ⟨𝒞h, 𝒟h, hh1, hh2, hh3, hh4, hh5⟩ := hh
  have hCs : ∀ A ∈ 𝒞g ∪ 𝒞h, A.card ≤ s := fun A hA =>
    (mem_union.mp hA).elim (hg1 A) (hh1 A)
  obtain ⟨ℱ, 𝒟', hF, hD, hDc, hsw1, hsw2⟩ := switching (𝒞g ∪ 𝒞h) s r hCs
  refine ⟨𝒟', hD, hDc, 𝒞g ∪ 𝒞h, ℱ, hCs, hF, hsw1, ?_, ?_⟩
  · intro x hx hE
    obtain ⟨hxg, hxh⟩ := (cnf_union _ _ x).mp hx
    exact ⟨hg4 x hxg hE, hh4 x hxh hE⟩
  · rintro x ⟨hgx, hhx⟩
    rcases hg5 x hgx with h1 | h1
    · rcases hh5 x hhx with h2 | h2
      · rcases hsw2 x ((cnf_union _ _ x).mpr ⟨hg3 x h1, hh3 x h2⟩) with h3 | h3
        · exact Or.inl h3
        · exact Or.inr ((dnf_union _ _ x).mpr (Or.inr h3))
      · exact Or.inr ((dnf_union _ _ x).mpr (Or.inl h2))
    · exact Or.inr ((dnf_union _ _ x).mpr (Or.inl h1))

theorem appr_or {r s : ℕ} {E₁ E₂ : Finset (Finset V)} {g h : Finset V → Prop}
    (hg : Appr r s E₁ E₂ g) (hh : Appr r s E₁ E₂ h) :
    ∃ 𝒞' : Finset (Finset V), (∀ A ∈ 𝒞', A.card = s + 1) ∧ 𝒞'.card ≤ r ^ (s + 1) ∧
      Appr r s (E₁ ∪ 𝒞') E₂ fun x => g x ∨ h x := by
  obtain ⟨𝒞g, 𝒟g, hg1, hg2, hg3, hg4, hg5⟩ := hg
  obtain ⟨𝒞h, 𝒟h, hh1, hh2, hh3, hh4, hh5⟩ := hh
  have hDr : ∀ A ∈ 𝒟g ∪ 𝒟h, A.card ≤ r := fun A hA =>
    (mem_union.mp hA).elim (hg2 A) (hh2 A)
  obtain ⟨𝒞₀, 𝒞', hC0, hC, hCc, hsw1, hsw2⟩ := switching_dual (𝒟g ∪ 𝒟h) r s hDr
  refine ⟨𝒞', hC, hCc, 𝒞₀, 𝒟g ∪ 𝒟h, hC0, hDr, hsw1, ?_, ?_⟩
  · intro x hx hE
    obtain ⟨hE1, hE'⟩ := (cnf_union _ _ x).mp hE
    rcases (dnf_union _ _ x).mp (hsw2 x hx hE') with h1 | h1
    · exact Or.inl (hg4 x (hg3 x h1) hE1)
    · exact Or.inr (hh4 x (hh3 x h1) hE1)
  · rintro x (hgx | hhx)
    · rcases hg5 x hgx with h1 | h1
      · exact Or.inl ((dnf_union _ _ x).mpr (Or.inl h1))
      · exact Or.inr h1
    · rcases hh5 x hhx with h1 | h1
      · exact Or.inl ((dnf_union _ _ x).mpr (Or.inr h1))
      · exact Or.inr h1

/-- Every node of a circuit with `t` gates has approximators, with error terms of size
proportional to `t`. -/
theorem approx (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) {t : ℕ} {L : List (Finset V → Prop)}
    (hL : MProg t L) :
    ∃ E₁ E₂ : Finset (Finset V),
      (∀ A ∈ E₁, A.card = s + 1) ∧ E₁.card ≤ t * r ^ (s + 1) ∧
      (∀ A ∈ E₂, A.card = r + 1) ∧ E₂.card ≤ t * s ^ (r + 1) ∧ ∀ g ∈ L, Appr r s E₁ E₂ g := by
  induction hL with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩
  | var i _ ih =>
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨E₁, E₂, h1, h2, h3, h4, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact appr_var r s hr hs E₁ E₂ i
    · exact h5 g hg
  | tt _ ih =>
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨E₁, E₂, h1, h2, h3, h4, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact appr_tt r s E₁ E₂
    · exact h5 g hg
  | ff _ ih =>
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨E₁, E₂, h1, h2, h3, h4, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact appr_ff r s E₁ E₂
    · exact h5 g hg
  | @and t L g h _ hg hh ih =>
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨𝒟', hD, hDc, hA⟩ := appr_and (h5 g hg) (h5 h hh)
    refine ⟨E₁, E₂ ∪ 𝒟', h1, h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)), ?_, ?_,
      fun g' hg' => ?_⟩
    · intro A hA'
      exact (mem_union.mp hA').elim (h3 A) (hD A)
    · calc (E₂ ∪ 𝒟').card ≤ E₂.card + 𝒟'.card := card_union_le _ _
        _ ≤ t * s ^ (r + 1) + s ^ (r + 1) := Nat.add_le_add h4 hDc
        _ = (t + 1) * s ^ (r + 1) := (Nat.succ_mul _ _).symm
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hA
      · exact (h5 g' hg').mono subset_rfl subset_union_left
  | @or t L g h _ hg hh ih =>
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨𝒞', hC, hCc, hA⟩ := appr_or (h5 g hg) (h5 h hh)
    refine ⟨E₁ ∪ 𝒞', E₂, ?_, ?_, h3, h4.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)),
      fun g' hg' => ?_⟩
    · intro A hA'
      exact (mem_union.mp hA').elim (h1 A) (hC A)
    · calc (E₁ ∪ 𝒞').card ≤ E₁.card + 𝒞'.card := card_union_le _ _
        _ ≤ t * r ^ (s + 1) + r ^ (s + 1) := Nat.add_le_add h2 hCc
        _ = (t + 1) * r ^ (s + 1) := (Nat.succ_mul _ _).symm
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hA
      · exact (h5 g' hg').mono subset_union_left subset_rfl

/-- **The lower bound criterion.** A function with a monotone circuit of `t` gates is, for
all `r, s ≥ 1`, implied by a small CNF with clauses of size `s + 1`, or it implies a small
DNF with monomials of size `r + 1` together with a disjunction of at most `s` variables. -/
theorem criterion (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) {t : ℕ} {L : List (Finset V → Prop)}
    (hL : MProg t L) {f : Finset V → Prop} (hf : f ∈ L) :
    (∃ C : Finset (Finset V), (∀ A ∈ C, A.card = s + 1) ∧ C.card ≤ t * r ^ (s + 1) ∧
        ∀ x, cnf C x → f x) ∨
    ∃ D : Finset (Finset V), (∀ A ∈ D, A.card = r + 1) ∧ D.card ≤ t * s ^ (r + 1) ∧
      ∃ I : Finset V, I.card ≤ s ∧ ∀ x, f x → dnf D x ∨ ¬ Disjoint I x := by
  obtain ⟨E₁, E₂, h1, h2, h3, h4, h5⟩ := approx r s hr hs hL
  obtain ⟨𝒞, 𝒟, a1, a2, a3, a4, a5⟩ := h5 f hf
  rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact Or.inl ⟨E₁, h1, h2, fun x hx => a4 x (fun A hA => absurd hA (notMem_empty A)) hx⟩
  · refine Or.inr ⟨E₂, h3, h4, q, a1 q hq, fun x hx => ?_⟩
    rcases a5 x hx with h | h
    · exact Or.inr (a3 x h q hq)
    · exact Or.inl h

end PvsNP.Monotone
