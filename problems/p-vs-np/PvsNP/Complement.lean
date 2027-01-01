import PvsNP.PSubsetNP

/-!
# P is closed under complement, and what that says about NP vs coNP

Given a decider, replace every `halt` by "look at the top of the output stack, push the
opposite verdict, halt". A step of a `TM2` machine runs a whole statement, so the new machine
takes exactly as many steps as the old one.

Consequences: `P ⊆ NP ∩ coNP`, and `P = NP` forces `NP = coNP`. So `NP ≠ coNP` would imply
`P ≠ NP` (`pNeNP_of_np_ne_coNP`). That statement is itself open and believed to be strictly
stronger.
-/

open Turing

namespace PvsNP

section Flip

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
variable (k₁ : K) (e : Γ k₁ ≃ Bool)

/-- The verdict currently shown on the output stack. -/
def verdict (S : ∀ k, List (Γ k)) : Bool := decide ((S k₁).head?.map e = some true)

/-- Replacement for `halt`: record the verdict, push its negation, halt. -/
def flipHalt : TM2.Stmt Γ Λ (σ × Bool) :=
  .peek k₁ (fun v o => (v.1, decide (o.map e = some true)))
    (.push k₁ (fun v => e.symm (!v.2)) .halt)

/-- The same statement acting on states with one extra bit, with every `halt` replaced. -/
def flipStmt : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ (σ × Bool)
  | .push k f q => .push k (fun v => f v.1) (flipStmt q)
  | .peek k f q => .peek k (fun v o => (f v.1 o, v.2)) (flipStmt q)
  | .pop k f q => .pop k (fun v o => (f v.1 o, v.2)) (flipStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (flipStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (flipStmt q₁) (flipStmt q₂)
  | .goto l => .goto (fun v => l v.1)
  | .halt => flipHalt k₁ e

/-- The configuration of the new machine matching a configuration of the old one: unchanged
while running, and with the negated verdict pushed once halted. -/
def flipCfg (b : Bool) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ (σ × Bool) :=
  match c.l with
  | none => ⟨none, (c.var, verdict k₁ e c.stk),
      Function.update c.stk k₁ (e.symm (!verdict k₁ e c.stk) :: c.stk k₁)⟩
  | some l => ⟨some l, (c.var, b), c.stk⟩

theorem stepAux_flip (q : TM2.Stmt Γ Λ σ) (v : σ) (b : Bool) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (flipStmt k₁ e q) (v, b) S = flipCfg k₁ e b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [flipStmt, TM2.stepAux]
    exact ih _ _
  | peek k f q ih =>
    simp only [flipStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [flipStmt, TM2.stepAux]
    exact ih _ _
  | load a q ih =>
    simp only [flipStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [flipStmt, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

theorem step_flip (m : Λ → TM2.Stmt Γ Λ σ) (b : Bool) (c : TM2.Cfg Γ Λ σ) :
    TM2.step (fun l => flipStmt k₁ e (m l)) (flipCfg k₁ e b c) =
      (TM2.step m c).map (flipCfg k₁ e b) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
    simp only [flipCfg, TM2.step, Option.map_some]
    exact congrArg some (stepAux_flip k₁ e (m l) v b S)

theorem flipCfg_l_of_halted (b : Bool) {c : TM2.Cfg Γ Λ σ} (h : c.l = none) :
    (flipCfg k₁ e b c).l = none := by
  obtain ⟨l, v, S⟩ := c
  subst h
  rfl

/-- Once halted, the new machine shows `true` exactly when the old one did not. -/
theorem flipCfg_head_of_halted (b : Bool) {c : TM2.Cfg Γ Λ σ} (h : c.l = none) :
    ((flipCfg k₁ e b c).stk k₁).head? = some (e.symm true) ↔
      ¬ (c.stk k₁).head? = some (e.symm true) := by
  obtain ⟨l, v, S⟩ := c
  subst h
  have hstk : (flipCfg k₁ e b (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)).stk k₁ =
      e.symm (!verdict k₁ e S) :: S k₁ := by
    change Function.update S k₁ (e.symm (!verdict k₁ e S) :: S k₁) k₁ = _
    exact Function.update_self _ _ _
  rw [hstk]
  have hv : verdict k₁ e S = true ↔ (S k₁).head? = some (e.symm true) := by
    unfold verdict
    rw [decide_eq_true_eq]
    cases (S k₁).head? with
    | none => simp
    | some a => simp [Equiv.eq_symm_apply]
  rw [← hv]
  cases verdict k₁ e S <;> simp

end Flip

/-- The machine of a decider with its verdict negated. -/
def flipTM (M : Decider) : FinTM2 :=
  letI := M.tm.σFin
  { K := M.tm.K
    kDecidableEq := M.tm.kDecidableEq
    kFin := M.tm.kFin
    k₀ := M.tm.k₀
    k₁ := M.tm.k₁
    Γ := M.tm.Γ
    Λ := M.tm.Λ
    main := M.tm.main
    ΛFin := M.tm.ΛFin
    σ := M.tm.σ × Bool
    initialState := (M.tm.initialState, false)
    Γk₀Fin := M.tm.Γk₀Fin
    m := fun l => flipStmt M.tm.k₁ M.outEquiv (M.tm.m l) }

/-- The decider with its verdict negated. -/
def Decider.compl (M : Decider) : Decider where
  tm := flipTM M
  inEquiv := M.inEquiv
  outEquiv := M.outEquiv

theorem run_flip (M : Decider) (c : Cfg M.tm) (n : ℕ) :
    run (flipTM M) (flipCfg M.tm.k₁ M.outEquiv false c) n =
      (run M.tm c n).map (flipCfg M.tm.k₁ M.outEquiv false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (flipTM M) _ n).bind _ = ((run M.tm c n).bind _).map _
    rw [ih]
    cases run M.tm c n with
    | none => rfl
    | some d => exact step_flip M.tm.k₁ M.outEquiv M.tm.m false d

/-- P is closed under complement. -/
theorem InP.compl {L : Lang} (h : InP L) : InP Lᶜ := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨M.compl, p, fun x => ?_⟩
  obtain ⟨n, hn, c, hrun, hhalt, hacc⟩ := hM x
  refine ⟨n, hn, flipCfg M.tm.k₁ M.outEquiv false c, ?_, ?_, ?_⟩
  · exact (run_flip M (M.init x) n).trans (by rw [hrun]; rfl)
  · exact flipCfg_l_of_halted M.tm.k₁ M.outEquiv false hhalt
  · rw [Set.mem_compl_iff, hacc]
    exact (flipCfg_head_of_halted M.tm.k₁ M.outEquiv false hhalt).symm

theorem inP_compl_iff {L : Lang} : InP Lᶜ ↔ InP L :=
  ⟨fun h => by simpa using h.compl, InP.compl⟩

/-- The class coNP: complements of NP languages. -/
def coNP : Set Lang := {L | Lᶜ ∈ NP}

/-- P ⊆ coNP. Together with `P_subset_NP` this gives `P ⊆ NP ∩ coNP`. -/
theorem P_subset_coNP : P ⊆ coNP := fun _ h => InP.inNP (InP.compl h)

/-- If `P = NP` then NP is closed under complement. -/
theorem np_eq_coNP_of_p_eq_np (h : P = NP) : NP = coNP := by
  ext L
  constructor
  · intro hL
    have hP : InP L := (h ▸ hL : L ∈ P)
    exact InP.inNP hP.compl
  · intro hL
    have hP : InP Lᶜ := (h ▸ hL : Lᶜ ∈ P)
    exact InP.inNP (inP_compl_iff.1 hP)

/-- `NP ≠ coNP` implies `P ≠ NP`. -/
theorem pNeNP_of_np_ne_coNP (h : NP ≠ coNP) : PNeNP :=
  fun heq => h (np_eq_coNP_of_p_eq_np heq)

end PvsNP
