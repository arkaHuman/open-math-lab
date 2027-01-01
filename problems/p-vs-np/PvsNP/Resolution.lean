import PvsNP.CSP

/-!
# Resolution is sound and complete

`unsat_iff_res`: a CNF formula is unsatisfiable if and only if the empty clause can be
derived from it by resolution (with weakening).

So resolution refutations are proofs of unsatisfiability, and every unsatisfiable formula
has one. If every unsatisfiable formula had a refutation of polynomial size, NP would equal
coNP. `PHP.lean` shows that tree-like refutations of the pigeonhole principle need
exponential size.
-/

namespace PvsNP.SAT

variable {V : Type}

/-- Resolution derivations from the clauses of `φ`. -/
inductive Res (φ : CNF V) : Clause V → Prop
  | ax {c : Clause V} : c ∈ φ → Res φ c
  | weaken {c c' : Clause V} : Res φ c → (∀ l ∈ c, l ∈ c') → Res φ c'
  | res {c d : Clause V} (v : V) :
      Res φ ((v, true) :: c) → Res φ ((v, false) :: d) → Res φ (c ++ d)

/-- **Soundness.** Every assignment that satisfies `φ` satisfies every derived clause. -/
theorem Res.sound {φ : CNF V} {c : Clause V} (h : Res φ c) (a : V → Bool) (ha : satCNF a φ) :
    satClause a c := by
  induction h with
  | ax hc => exact ha _ hc
  | weaken _ hsub ih =>
    obtain ⟨l, hl, hal⟩ := ih
    exact ⟨l, hsub l hl, hal⟩
  | res v _ _ ih1 ih2 =>
    obtain ⟨l1, hl1, hal1⟩ := ih1
    obtain ⟨l2, hl2, hal2⟩ := ih2
    rcases List.mem_cons.mp hl1 with rfl | hl1
    · rcases List.mem_cons.mp hl2 with rfl | hl2
      · have h1 : a v = true := hal1
        have h2 : a v = false := hal2
        rw [h1] at h2
        cases h2
      · exact ⟨l2, List.mem_append_right _ hl2, hal2⟩
    · exact ⟨l1, List.mem_append_left _ hl1, hal1⟩

section Restrict

open Classical

/-- Set the variable `v` to `b`: drop the satisfied clauses and the falsified literals. -/
noncomputable def restrict (φ : CNF V) (v : V) (b : Bool) : CNF V :=
  (φ.filter fun c => (v, b) ∉ c).map fun c => c.filter fun l => l ≠ (v, !b)

theorem mem_restrict {φ : CNF V} {v : V} {b : Bool} {c : Clause V} :
    c ∈ restrict φ v b ↔ ∃ c0 ∈ φ, (v, b) ∉ c0 ∧ c = c0.filter fun l => l ≠ (v, !b) := by
  unfold restrict
  rw [List.mem_map]
  constructor
  · rintro ⟨c0, hc0, rfl⟩
    rw [List.mem_filter] at hc0
    exact ⟨c0, hc0.1, of_decide_eq_true hc0.2, rfl⟩
  · rintro ⟨c0, hc0, hnot, rfl⟩
    exact ⟨c0, List.mem_filter.mpr ⟨hc0, decide_eq_true hnot⟩, rfl⟩

theorem lit_cases {l : Lit V} {v : V} (b : Bool) (hv : l.1 = v) : l = (v, b) ∨ l = (v, !b) := by
  obtain ⟨w, s⟩ := l
  simp only at hv
  subst hv
  cases s <;> cases b <;> simp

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

theorem restrict_vars {φ : CNF V} {v : V} {b : Bool} {vs : List V}
    (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ v :: vs) : ∀ c ∈ restrict φ v b, ∀ l ∈ c, l.1 ∈ vs := by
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

/-- A derivation from the restricted formula lifts to the original one, at the price of the
literal that was removed. -/
theorem Res.lift {φ : CNF V} {v : V} {b : Bool} {c : Clause V} (h : Res (restrict φ v b) c) :
    Res φ ((v, !b) :: c) := by
  induction h with
  | ax hc =>
    obtain ⟨c0, hc0, -, rfl⟩ := mem_restrict.mp hc
    refine Res.weaken (Res.ax hc0) fun l hl => ?_
    by_cases hl' : l = (v, !b)
    · rw [hl']
      simp
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, decide_eq_true hl'⟩)
  | weaken _ hsub ih =>
    refine Res.weaken ih fun l hl => ?_
    rcases List.mem_cons.mp hl with rfl | hl
    · simp
    · exact List.mem_cons_of_mem _ (hsub l hl)
  | @res c d w _ _ ih1 ih2 =>
    have h1 : Res φ ((w, true) :: ((v, !b) :: c)) := Res.weaken ih1 fun l hl => by
      simp only [List.mem_cons] at hl ⊢
      tauto
    have h2 : Res φ ((w, false) :: ((v, !b) :: d)) := Res.weaken ih2 fun l hl => by
      simp only [List.mem_cons] at hl ⊢
      tauto
    refine Res.weaken (Res.res w h1 h2) fun l hl => ?_
    simp only [List.mem_cons, List.mem_append] at hl ⊢
    tauto

theorem res_complete_aux : ∀ (vs : List V) (φ : CNF V), (∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ vs) →
    ¬ Satisfiable φ → Res φ [] := by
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
      exact Res.ax hcl
    · exfalso
      exact hunsat ⟨fun _ => false, fun cl hcl => absurd ⟨cl, hcl⟩ hne⟩
  | cons v vs ih =>
    intro φ hvs hunsat
    have h1 := ih (restrict φ v true) (restrict_vars hvs) fun h => hunsat (restrict_sat h)
    have h2 := ih (restrict φ v false) (restrict_vars hvs) fun h => hunsat (restrict_sat h)
    have h1' : Res φ ((v, false) :: []) := h1.lift
    have h2' : Res φ ((v, true) :: []) := h2.lift
    exact Res.res v h2' h1'

end Restrict

/-- **Completeness.** An unsatisfiable formula has a resolution refutation. -/
theorem res_complete (φ : CNF V) (h : ¬ Satisfiable φ) : Res φ [] :=
  res_complete_aux (φ.flatMap fun cl => cl.map Prod.fst) φ
    (fun cl hcl l hl => List.mem_flatMap.mpr ⟨cl, hcl, List.mem_map.mpr ⟨l, hl, rfl⟩⟩) h

/-- **Resolution is sound and complete.** -/
theorem unsat_iff_res (φ : CNF V) : ¬ Satisfiable φ ↔ Res φ [] := by
  refine ⟨res_complete φ, fun h hsat => ?_⟩
  obtain ⟨a, ha⟩ := hsat
  obtain ⟨l, hl, -⟩ := h.sound a ha
  simp at hl

end PvsNP.SAT
