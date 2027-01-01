import PvsNP.Basic

/-!
# P ⊆ NP

Given a decider, add one extra stack that the program never touches and supply the witness
there. The new machine runs in lockstep with the old one, so it accepts `(x, w)` exactly
when the decider accepts `x`, whatever `w` is.

Consequence: `P ≠ NP` is equivalent to the existence of a language in NP that is not in P.
-/

open Turing

namespace PvsNP

section Lift

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Stack alphabets after adding a new stack `none` with alphabet `Bool`. -/
def LiftΓ (Γ : K → Type) : Option K → Type
  | none => Bool
  | some k => Γ k

/-- Re-index a statement so that it acts on the old stacks inside the larger machine. -/
def liftStmt : TM2.Stmt Γ Λ σ → TM2.Stmt (LiftΓ Γ) Λ σ
  | .push k f q => .push (some k) f (liftStmt q)
  | .peek k f q => .peek (some k) f (liftStmt q)
  | .pop k f q => .pop (some k) f (liftStmt q)
  | .load a q => .load a (liftStmt q)
  | .branch f q₁ q₂ => .branch f (liftStmt q₁) (liftStmt q₂)
  | .goto l => .goto l
  | .halt => .halt

/-- Stacks of the larger machine: `w` on the new stack, the old stacks unchanged. -/
def liftStk (w : List Bool) (S : ∀ k, List (Γ k)) : ∀ k, List (LiftΓ Γ k)
  | none => w
  | some k => S k

/-- Configurations of the larger machine. -/
def liftCfg (w : List Bool) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (LiftΓ Γ) Λ σ :=
  ⟨c.l, c.var, liftStk w c.stk⟩

variable [DecidableEq K]

theorem liftStk_update (w : List Bool) (S : ∀ k, List (Γ k)) (k : K) (v : List (Γ k)) :
    Function.update (liftStk w S) (some k) v = liftStk w (Function.update S k v) := by
  funext k'
  cases k' with
  | none => rfl
  | some k' =>
    by_cases h : k' = k
    · subst h
      exact (Function.update_self (some k') v (liftStk w S)).trans
        (Function.update_self k' v S).symm
    · have h' : (some k' : Option K) ≠ some k := fun e => h (Option.some.inj e)
      exact (Function.update_of_ne h' v (liftStk w S)).trans
        (Function.update_of_ne h v S).symm

theorem stepAux_lift (w : List Bool) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (liftStmt q) v (liftStk w S) = liftCfg w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [← ih]
    congr 1
    exact liftStk_update w S k _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [← ih]
    congr 1
    exact liftStk_update w S k _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

theorem step_lift (w : List Bool) (m : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) :
    TM2.step (fun l => liftStmt (m l)) (liftCfg w c) = (TM2.step m c).map (liftCfg w) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
    simp only [liftCfg, TM2.step, Option.map_some]
    exact congrArg some (stepAux_lift w (m l) v S)

end Lift

/-- The machine `tm` with one extra, untouched stack. -/
def liftTM (tm : FinTM2) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  { K := Option tm.K
    k₀ := some tm.k₀
    k₁ := some tm.k₁
    Γ := LiftΓ tm.Γ
    Λ := tm.Λ
    main := tm.main
    ΛFin := tm.ΛFin
    σ := tm.σ
    initialState := tm.initialState
    σFin := tm.σFin
    Γk₀Fin := tm.Γk₀Fin
    m := fun l => liftStmt (tm.m l) }

/-- A decider seen as a verifier that ignores its witness. -/
def Decider.toVerifier (M : Decider) : Verifier where
  tm := liftTM M.tm
  kw := none
  kw_ne := by simp [liftTM]
  inEquiv := M.inEquiv
  witEquiv := Equiv.refl Bool
  outEquiv := M.outEquiv

theorem Decider.toVerifier_init (M : Decider) (x w : Word) :
    M.toVerifier.init x w = liftCfg w (M.init x) := by
  simp only [Verifier.init, Decider.init, liftCfg]
  congr 1
  funext k
  cases k with
  | none =>
    have h : (none : Option M.tm.K) ≠ some M.tm.k₀ := by simp
    refine (Function.update_of_ne h _ _).trans ((Function.update_self _ _ _).trans ?_)
    change List.map (⇑(Equiv.refl Bool).symm) w = w
    simp
  | some k =>
    by_cases h : k = M.tm.k₀
    · subst h
      exact (Function.update_self _ _ _).trans
        (Function.update_self M.tm.k₀ (x.map M.inEquiv.symm)
          (fun _ => [] : ∀ k, List (M.tm.Γ k))).symm
    · have h' : (some k : Option M.tm.K) ≠ some M.tm.k₀ := fun e => h (Option.some.inj e)
      have h'' : (some k : Option M.tm.K) ≠ none := by simp
      have e := Function.update_of_ne h (x.map M.inEquiv.symm)
        (fun _ => [] : ∀ k, List (M.tm.Γ k))
      exact (Function.update_of_ne h' _ _).trans ((Function.update_of_ne h'' _ _).trans e.symm)

theorem run_lift (tm : FinTM2) (w : List Bool) (c : Cfg tm) (n : ℕ) :
    run (liftTM tm) (liftCfg w c) n = (run tm c n).map (liftCfg w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (liftTM tm) (liftCfg w c) n).bind _ = ((run tm c n).bind _).map _
    rw [ih]
    cases run tm c n with
    | none => rfl
    | some d => exact step_lift (Γ := tm.Γ) w tm.m d

/-- Every language in P is in NP. -/
theorem InP.inNP {L : Lang} (h : InP L) : InNP L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨M.toVerifier, p, 0, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨n, hn, c, hrun, hhalt, hacc⟩ := hM x
    refine ⟨[], by simp, n, hn, liftCfg [] c, ?_, hhalt, hacc.1 hx⟩
    rw [Decider.toVerifier_init]
    exact (run_lift M.tm [] (M.init x) n).trans (by rw [hrun]; rfl)
  · rintro ⟨w, -, n', -, c', hrun', hhalt', hacc'⟩
    obtain ⟨n, -, c, hrun, hhalt, hacc⟩ := hM x
    have hlift : run M.toVerifier.tm (M.toVerifier.init x w) n = some (liftCfg w c) := by
      rw [Decider.toVerifier_init]
      exact (run_lift M.tm w (M.init x) n).trans (by rw [hrun]; rfl)
    obtain ⟨-, rfl⟩ := halted_unique hrun' hhalt' hlift hhalt
    exact hacc.2 hacc'

/-- P ⊆ NP. -/
theorem P_subset_NP : P ⊆ NP := fun _ h => InP.inNP h

/-- `P ≠ NP` holds exactly when some language in NP is not in P. -/
theorem pNeNP_iff : PNeNP ↔ ∃ L, L ∈ NP ∧ L ∉ P := by
  unfold PNeNP
  constructor
  · intro hne
    by_contra hcon
    push Not at hcon
    exact hne (Set.Subset.antisymm P_subset_NP hcon)
  · rintro ⟨L, hNP, hP⟩ heq
    exact hP (heq ▸ hNP)

/-- `P = NP` holds exactly when every language with a polynomial-time verifier has a
polynomial-time decider. -/
theorem p_eq_np_iff : P = NP ↔ ∀ L, InNP L → InP L :=
  ⟨fun h L hL => (h ▸ hL : L ∈ P), fun h => Set.Subset.antisymm P_subset_NP h⟩

end PvsNP
