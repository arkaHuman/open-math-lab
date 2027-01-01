import PvsNP.CookLevin

/-!
# From SAT to 3-SAT to Independent Set

* `SAT.to3`: every CNF becomes a CNF with clauses of at most three literals. There is one new
  variable for each list of literals, standing for their disjunction; a clause
  `l₁ ∨ l₂ ∨ … ∨ lₖ` becomes `y[l₁ … lₖ]`, `¬y[lᵢ … lₖ] ∨ lᵢ ∨ y[lᵢ₊₁ … lₖ]` and `¬y[]`.
  `satisfiable_to3`: the new formula is satisfiable exactly when the old one is.
  `length_to3_le`: it has at most `(w + 2)` clauses per clause of width at most `w`.
* `SAT.sat_iff_indep`: a CNF with `m` clauses is satisfiable exactly when its conflict graph
  has an independent set of size `m`. The vertices are the occurrences of literals; two
  occurrences are joined if they are in the same clause or are opposite literals.
* `OneTape.verifier_iff_indep`: both steps applied to the Cook–Levin formula.

As in `CookLevin.lean`, these are the combinatorial reductions. That Turing machines compute
them in polynomial time is not formalized.
-/

namespace PvsNP.SAT

variable {V : Type}

/-! ## Width three -/

/-- The clauses that make the link variable of a list imply one of its literals. -/
def chain : List (Lit V) → CNF (V ⊕ List (Lit V))
  | [] => [[(Sum.inr [], false)]]
  | l :: ls =>
    [(Sum.inr (l :: ls), false), (Sum.inl l.1, l.2), (Sum.inr ls, true)] :: chain ls

/-- A CNF with clauses of at most three literals. -/
def to3 (φ : CNF V) : CNF (V ⊕ List (Lit V)) :=
  φ.flatMap fun c => [(Sum.inr c, true)] :: chain c

theorem width_chain (ls : List (Lit V)) : ∀ c ∈ chain ls, c.length ≤ 3 := by
  induction ls with
  | nil =>
    intro c hc
    rw [chain, List.mem_singleton] at hc
    subst hc
    simp
  | cons l ls ih =>
    intro c hc
    rw [chain, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact ih c hc

theorem length_chain (ls : List (Lit V)) : (chain ls).length = ls.length + 1 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [chain, List.length_cons, ih, List.length_cons]

theorem chain_sound (a : V ⊕ List (Lit V) → Bool) (ls : List (Lit V))
    (h : satCNF a (chain ls)) (hy : a (Sum.inr ls) = true) :
    ∃ l ∈ ls, a (Sum.inl l.1) = l.2 := by
  induction ls with
  | nil =>
    obtain ⟨lit, hlit, hl⟩ := h [(Sum.inr [], false)] (by simp [chain])
    rw [List.mem_singleton] at hlit
    subst hlit
    simp [hy] at hl
  | cons l ls ih =>
    have hmem : ([(Sum.inr (l :: ls), false), (Sum.inl l.1, l.2), (Sum.inr ls, true)] :
        Clause (V ⊕ List (Lit V))) ∈ chain (l :: ls) := by simp [chain]
    have h2 : satCNF a (chain ls) := fun c hc => h c (by
      rw [chain]
      exact List.mem_cons_of_mem _ hc)
    obtain ⟨lit, hlit, hl⟩ := h _ hmem
    obtain rfl | rfl | rfl : lit = (Sum.inr (l :: ls), false) ∨ lit = (Sum.inl l.1, l.2) ∨
        lit = (Sum.inr ls, true) := by simpa using hlit
    · simp [hy] at hl
    · exact ⟨l, by simp, hl⟩
    · obtain ⟨l', hl', h'⟩ := ih h2 hl
      exact ⟨l', List.mem_cons_of_mem _ hl', h'⟩

/-- Extend an assignment: a link variable is the disjunction of its literals. -/
def extend (a : V → Bool) : V ⊕ List (Lit V) → Bool :=
  Sum.elim a fun ls => ls.any fun l => a l.1 == l.2

theorem chain_complete (a : V → Bool) (ls : List (Lit V)) : satCNF (extend a) (chain ls) := by
  induction ls with
  | nil =>
    intro c hc
    rw [chain, List.mem_singleton] at hc
    subst hc
    exact ⟨(Sum.inr [], false), by simp, rfl⟩
  | cons l ls ih =>
    intro c hc
    rw [chain, List.mem_cons] at hc
    rcases hc with rfl | hc
    · by_cases h1 : a l.1 = l.2
      · exact ⟨(Sum.inl l.1, l.2), by simp, h1⟩
      · by_cases h2 : (ls.any fun l' => a l'.1 == l'.2) = true
        · exact ⟨(Sum.inr ls, true), by simp, h2⟩
        · refine ⟨(Sum.inr (l :: ls), false), by simp, ?_⟩
          change ((l :: ls).any fun l' => a l'.1 == l'.2) = false
          rw [List.any_cons]
          simp only [Bool.not_eq_true] at h2
          simp [h1, h2]
    · exact ih c hc

/-- **SAT reduces to 3-SAT.** -/
theorem satisfiable_to3 (φ : CNF V) : Satisfiable (to3 φ) ↔ Satisfiable φ := by
  constructor
  · rintro ⟨a, ha⟩
    unfold to3 at ha
    refine ⟨fun v => a (Sum.inl v), fun c hc => ?_⟩
    have hunit : satClause a [(Sum.inr c, true)] :=
      ha _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩)
    obtain ⟨lit, hlit, hl⟩ := hunit
    rw [List.mem_singleton] at hlit
    subst hlit
    exact chain_sound a c (fun cl hcl => ha cl
      (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_of_mem _ hcl⟩)) hl
  · rintro ⟨a, ha⟩
    refine ⟨extend a, fun cl hcl => ?_⟩
    unfold to3 at hcl
    obtain ⟨c, hc, hcl'⟩ := List.mem_flatMap.mp hcl
    rcases List.mem_cons.mp hcl' with rfl | hcl'
    · obtain ⟨l, hl, h⟩ := ha c hc
      refine ⟨(Sum.inr c, true), by simp, ?_⟩
      change (c.any fun l' => a l'.1 == l'.2) = true
      exact List.any_eq_true.mpr ⟨l, hl, by simp [h]⟩
    · exact chain_complete a c cl hcl'

theorem width_to3 (φ : CNF V) : ∀ c ∈ to3 φ, c.length ≤ 3 := by
  intro cl hcl
  unfold to3 at hcl
  obtain ⟨c, -, hcl'⟩ := List.mem_flatMap.mp hcl
  rcases List.mem_cons.mp hcl' with rfl | hcl'
  · simp
  · exact width_chain c cl hcl'

theorem length_to3_le (φ : CNF V) (w : ℕ) (hw : ∀ c ∈ φ, c.length ≤ w) :
    (to3 φ).length ≤ φ.length * (w + 2) := by
  unfold to3
  refine length_flatMap_le _ _ _ fun c hc => ?_
  rw [List.length_cons, length_chain]
  have := hw c hc
  omega

/-! ## Independent sets -/

theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) :
    i < l.length := by
  by_contra hlt
  rw [List.getElem?_eq_none (not_lt.mp hlt)] at h
  cases h

/-- The literal at position `p.2` of clause number `p.1`, if there is one. -/
def litAt (φ : CNF V) (p : ℕ × ℕ) : Option (Lit V) := (φ[p.1]?).bind fun cl => cl[p.2]?

theorem litAt_eq_some {φ : CNF V} {p : ℕ × ℕ} {l : Lit V} :
    litAt φ p = some l ↔ ∃ cl, φ[p.1]? = some cl ∧ cl[p.2]? = some l := by
  unfold litAt
  cases h : φ[p.1]? with
  | none => simp
  | some c => simp

/-- Two occurrences of literals conflict if they are different and either lie in the same
clause or are a variable and its negation. This is the edge relation of the graph. -/
def Conflict (φ : CNF V) (p q : ℕ × ℕ) : Prop :=
  p ≠ q ∧ (p.1 = q.1 ∨ ∃ v s, litAt φ p = some (v, s) ∧ litAt φ q = some (v, !s))

theorem conflict_symm {φ : CNF V} {p q : ℕ × ℕ} (h : Conflict φ p q) : Conflict φ q p := by
  obtain ⟨hne, h | ⟨v, s, h1, h2⟩⟩ := h
  · exact ⟨hne.symm, Or.inl h.symm⟩
  · exact ⟨hne.symm, Or.inr ⟨v, !s, h2, by rw [Bool.not_not]; exact h1⟩⟩

/-- **SAT reduces to Independent Set.** A CNF with `m` clauses is satisfiable exactly when
there are `m` occurrences of literals no two of which conflict. -/
theorem sat_iff_indep (φ : CNF V) :
    Satisfiable φ ↔ ∃ S : Finset (ℕ × ℕ), S.card = φ.length ∧
      (∀ p ∈ S, ∃ l, litAt φ p = some l) ∧ ∀ p ∈ S, ∀ q ∈ S, ¬ Conflict φ p q := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    have hex : ∀ i : ℕ, ∃ j, i < φ.length → ∃ l, litAt φ (i, j) = some l ∧ a l.1 = l.2 := by
      intro i
      by_cases hi : i < φ.length
      · obtain ⟨l, hl, hal⟩ := ha φ[i] (List.getElem_mem hi)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
        exact ⟨j, fun _ => ⟨l, litAt_eq_some.mpr ⟨φ[i], List.getElem?_eq_getElem hi, hj⟩, hal⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose f hf using hex
    refine ⟨(Finset.range φ.length).image fun i => (i, f i), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun i i' h => congrArg Prod.fst h),
        Finset.card_range]
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨l, hl, -⟩ := hf i (Finset.mem_range.mp hi)
      exact ⟨l, hl⟩
    · intro p hp q hq hconf
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hne, hsame | ⟨v, s, h1, h2⟩⟩ := hconf
      · have h' : i = i' := hsame
        subst h'
        exact hne rfl
      · obtain ⟨l, hl, hal⟩ := hf i (Finset.mem_range.mp hi)
        obtain ⟨l', hl', hal'⟩ := hf i' (Finset.mem_range.mp hi')
        rw [h1] at hl
        rw [h2] at hl'
        cases hl
        cases hl'
        have hs : s = !s := hal.symm.trans hal'
        cases s <;> simp at hs
  · rintro ⟨S, hcard, hvert, hindep⟩
    have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
      intro p hp q hq hpq
      by_contra hne
      exact hindep p hp q hq ⟨hne, Or.inl hpq⟩
    have hlt : ∀ p ∈ S, p.1 < φ.length := by
      intro p hp
      obtain ⟨l, hl⟩ := hvert p hp
      obtain ⟨c, hc, -⟩ := litAt_eq_some.mp hl
      exact lt_of_getElem?_eq_some hc
    have himg : S.image Prod.fst = Finset.range φ.length := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (hlt p hp)
      · rw [Finset.card_range, Finset.card_image_of_injOn hinj, hcard]
    refine ⟨fun v => decide (∃ p ∈ S, litAt φ p = some (v, true)), fun c hc => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    have hi' : i < φ.length := lt_of_getElem?_eq_some hi
    have hmem : i ∈ S.image Prod.fst := by
      rw [himg]
      exact Finset.mem_range.mpr hi'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨l, hl⟩ := hvert p hp
    obtain ⟨c', hc', hj⟩ := litAt_eq_some.mp hl
    rw [hi] at hc'
    cases hc'
    refine ⟨l, List.mem_of_getElem? hj, ?_⟩
    obtain ⟨v, s⟩ := l
    cases s
    · change decide (∃ q ∈ S, litAt φ q = some (v, true)) = false
      rw [decide_eq_false_iff_not]
      rintro ⟨q, hq, hql⟩
      refine hindep p hp q hq ⟨?_, Or.inr ⟨v, false, hl, hql⟩⟩
      rintro rfl
      rw [hl] at hql
      cases hql
    · change decide (∃ q ∈ S, litAt φ q = some (v, true)) = true
      exact decide_eq_true ⟨p, hp, hl⟩

end PvsNP.SAT

namespace PvsNP.OneTape

open PvsNP.SAT

variable {Q Γ : Type} (M : Machine Q Γ)

/-- **From a verifier to Independent Set.** Some witness of length `m` makes the machine
accept `x` within `T` steps exactly when the conflict graph of the three-literal form of
the Cook–Levin formula has an independent set with one vertex for every clause. -/
theorem verifier_iff_indep {b : ℕ} (code : Cell Q Γ → Fin b → Bool)
    (hcode : Function.Injective code) (x : List Bool) (m T : ℕ) :
    (∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (x ++ w)) T) ↔
      ∃ S : Finset (ℕ × ℕ), S.card = (to3 (cookLevin M code (initOf M x m) T)).length ∧
        (∀ p ∈ S, ∃ l, litAt (to3 (cookLevin M code (initOf M x m) T)) p = some l) ∧
        ∀ p ∈ S, ∀ q ∈ S, ¬ Conflict (to3 (cookLevin M code (initOf M x m) T)) p q := by
  rw [← sat_iff_indep, satisfiable_to3, cook_levin_verifier M code hcode]

/-- The three-literal Cook–Levin formula has at most
`(T + 1) (2 T + 3) 2 ^ (4 b) (4 b + 2)` clauses. -/
theorem length_to3_cookLevin {b : ℕ} (code : Cell Q Γ → Fin b → Bool) (Init : ℤ → Set Γ)
    (T : ℕ) :
    (to3 (cookLevin M code Init T)).length ≤
      (T + 1) * (2 * T + 3) * 2 ^ (4 * b) * (4 * b + 2) :=
  (length_to3_le _ _ (cookLevin_width M code Init T)).trans
    (Nat.mul_le_mul_right _ (cookLevin_length M code Init T))

end PvsNP.OneTape
