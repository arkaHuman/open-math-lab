import PvsNP.CSP

/-!
# Search reduces to decision for SAT

`search_correct`: given any procedure `D` that decides satisfiability of CNF formulas, the
function `search D φ vs` finds a satisfying assignment of a satisfiable `φ`. It calls `D`
once for each variable in the list `vs` (`length_search`), each time on `φ` with a few unit
clauses added.

So if satisfiability can be decided in polynomial time, satisfying assignments can be found
in polynomial time: for SAT, deciding and finding are equally hard.
-/

namespace PvsNP.SAT

variable {V : Type}

/-- Fix the variables one at a time, asking the decision procedure whether `true` works. -/
def search (D : CNF V → Bool) : CNF V → List V → List (Lit V)
  | _, [] => []
  | φ, v :: vs =>
    if D ([(v, true)] :: φ) then (v, true) :: search D ([(v, true)] :: φ) vs
    else (v, false) :: search D ([(v, false)] :: φ) vs

theorem search_cons_pos (D : CNF V → Bool) (φ : CNF V) (v : V) (vs : List V)
    (h : D ([(v, true)] :: φ) = true) :
    search D φ (v :: vs) = (v, true) :: search D ([(v, true)] :: φ) vs := by
  simp [search, h]

theorem search_cons_neg (D : CNF V → Bool) (φ : CNF V) (v : V) (vs : List V)
    (h : ¬ D ([(v, true)] :: φ) = true) :
    search D φ (v :: vs) = (v, false) :: search D ([(v, false)] :: φ) vs := by
  simp [search, h]

/-- One decision, hence one call of `D`, per variable. -/
theorem length_search (D : CNF V → Bool) :
    ∀ (vs : List V) (φ : CNF V), (search D φ vs).length = vs.length := by
  intro vs
  induction vs with
  | nil =>
    intro φ
    rfl
  | cons v vs ih =>
    intro φ
    by_cases h : D ([(v, true)] :: φ) = true
    · rw [search_cons_pos D φ v vs h, List.length_cons, ih, List.length_cons]
    · rw [search_cons_neg D φ v vs h, List.length_cons, ih, List.length_cons]

theorem satCNF_cons_unit (a : V → Bool) (φ : CNF V) (v : V) (b : Bool) :
    satCNF a ([(v, b)] :: φ) ↔ a v = b ∧ satCNF a φ := by
  unfold satCNF
  constructor
  · intro h
    refine ⟨?_, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨l, hl, hal⟩ := h [(v, b)] (by simp)
    rw [List.mem_singleton] at hl
    subst hl
    exact hal
  · rintro ⟨hv, h⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨(v, b), by simp, hv⟩
    · exact h c hc

theorem search_spec (D : CNF V → Bool) (hD : ∀ φ, D φ = true ↔ Satisfiable φ) :
    ∀ (vs : List V) (φ : CNF V), Satisfiable φ →
      ∃ a, satCNF a φ ∧ (∀ l ∈ search D φ vs, a l.1 = l.2) ∧
        ∀ v ∈ vs, ∃ b, (v, b) ∈ search D φ vs := by
  intro vs
  induction vs with
  | nil =>
    rintro φ ⟨a, ha⟩
    exact ⟨a, ha, fun l hl => by simp [search] at hl, fun v hv => by simp at hv⟩
  | cons v vs ih =>
    intro φ hsat
    by_cases hd : D ([(v, true)] :: φ) = true
    · obtain ⟨a, ha, hagree, hcov⟩ := ih _ ((hD _).mp hd)
      have ha' := (satCNF_cons_unit a φ v true).mp ha
      rw [search_cons_pos D φ v vs hd]
      refine ⟨a, ha'.2, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ha'.1
        · exact hagree l hl
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨true, by simp⟩
        · obtain ⟨b, hb⟩ := hcov w hw
          exact ⟨b, List.mem_cons_of_mem _ hb⟩
    · have hsat' : Satisfiable ([(v, false)] :: φ) := by
        obtain ⟨a0, ha0⟩ := hsat
        refine ⟨a0, (satCNF_cons_unit a0 φ v false).mpr ⟨?_, ha0⟩⟩
        by_contra hv
        have hv' : a0 v = true := by simpa using hv
        exact hd ((hD _).mpr ⟨a0, (satCNF_cons_unit a0 φ v true).mpr ⟨hv', ha0⟩⟩)
      obtain ⟨a, ha, hagree, hcov⟩ := ih _ hsat'
      have ha' := (satCNF_cons_unit a φ v false).mp ha
      rw [search_cons_neg D φ v vs hd]
      refine ⟨a, ha'.2, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ha'.1
        · exact hagree l hl
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨false, by simp⟩
        · obtain ⟨b, hb⟩ := hcov w hw
          exact ⟨b, List.mem_cons_of_mem _ hb⟩

open Classical in
/-- The assignment read off from a list of decisions. -/
noncomputable def asg (ls : List (Lit V)) : V → Bool := fun v => decide ((v, true) ∈ ls)

/-- **Search to decision.** If `D` decides satisfiability, `φ` is satisfiable and `vs` lists
all variables of `φ`, then the decisions made by `search` satisfy `φ`. -/
theorem search_correct (D : CNF V → Bool) (hD : ∀ φ, D φ = true ↔ Satisfiable φ) (φ : CNF V)
    (vs : List V) (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ vs) (hsat : Satisfiable φ) :
    satCNF (asg (search D φ vs)) φ := by
  classical
  obtain ⟨a, ha, hagree, hcov⟩ := search_spec D hD vs φ hsat
  have hab : ∀ v ∈ vs, asg (search D φ vs) v = a v := by
    intro v hv
    obtain ⟨b, hb⟩ := hcov v hv
    have hav : a v = b := hagree _ hb
    change decide ((v, true) ∈ search D φ vs) = a v
    by_cases ht : (v, true) ∈ search D φ vs
    · rw [decide_eq_true ht]
      exact (hagree _ ht).symm
    · rw [decide_eq_false ht]
      cases b
      · exact hav.symm
      · exact absurd hb ht
  intro c hc
  obtain ⟨l, hl, hal⟩ := ha c hc
  exact ⟨l, hl, by rw [hab l.1 (hvs c hc l hl)]; exact hal⟩

end PvsNP.SAT
