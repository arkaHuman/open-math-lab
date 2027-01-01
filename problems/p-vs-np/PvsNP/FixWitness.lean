import PvsNP.Reduction

/-!
# Hardwiring a witness

A new initial label pushes a fixed finite word onto the witness stack
in reverse order, all within one TM2 statement. Every subsequent step
is an original verifier step, with labels renamed by `some`. The original
output stack can coincide with the witness stack.
-/

open Turing
namespace PvsNP.Verifier

section
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

private def rename : TM2.Stmt Γ Λ σ → TM2.Stmt Γ (Option Λ) σ
  | .push k f q => .push k f (rename q)
  | .peek k f q => .peek k f (rename q)
  | .pop k f q => .pop k f (rename q)
  | .load f q => .load f (rename q)
  | .branch f q r => .branch f (rename q) (rename r)
  | .goto f => .goto fun v => some (f v)
  | .halt => .halt

private def renamed (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ (Option Λ) σ :=
  ⟨c.l.map some, c.var, c.stk⟩

private def write (k : K) : List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | a :: xs, q => write k xs (.push k (fun _ => a) q)

variable [DecidableEq K]

private theorem write_step (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (write k xs q) v S =
      TM2.stepAux q v (Function.update S k (xs ++ S k)) := by
  induction xs generalizing q with
  | nil => simp [write]
  | cons a xs ih =>
    rw [write, ih, TM2.stepAux, Function.update_self, Function.update_idem]
    rfl

private theorem rename_step (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (rename q) v S = renamed (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih => exact ih _ _
  | branch f q r hq hr =>
    simp only [rename, TM2.stepAux]
    cases f v
    · exact hr _ _
    · exact hq _ _
  | goto f => rfl
  | halt => rfl

end

variable (V : Verifier)

/-- A decider that spends its first step installing w, then simulates V. -/
def fixWitness (w : Word) : Decider :=
  letI := V.tm.ΛFin
  { tm := {
      K := V.tm.K
      kDecidableEq := V.tm.kDecidableEq
      kFin := V.tm.kFin
      k₀ := V.tm.k₀
      k₁ := V.tm.k₁
      Γ := V.tm.Γ
      Γk₀Fin := V.tm.Γk₀Fin
      Λ := Option V.tm.Λ
      main := none
      σ := V.tm.σ
      σFin := V.tm.σFin
      initialState := V.tm.initialState
      m := fun
        | none => write V.kw (w.map V.witEquiv.symm) (.goto fun _ => some V.tm.main)
        | some l => rename (V.tm.m l) }
    inEquiv := V.inEquiv
    outEquiv := V.outEquiv }

private theorem fixed_init (x w : Word) :
    TM2.step (V.fixWitness w).tm.m ((V.fixWitness w).init x) =
      some (renamed (V.init x w)) := by
  let S : ∀ k, List (V.tm.Γ k) :=
    Function.update (fun _ => []) V.tm.k₀ (x.map V.inEquiv.symm)
  change some (TM2.stepAux (write V.kw (w.map V.witEquiv.symm)
    (.goto fun _ => some V.tm.main)) V.tm.initialState S) = _
  simp only [S, Verifier.init, renamed, write_step, TM2.stepAux, Option.map_some,
    Function.update_of_ne V.kw_ne, List.append_nil]
  rw [Function.update_comm V.kw_ne.symm]

private theorem fixed_step (w : Word) (c : Cfg V.tm) :
    TM2.step (V.fixWitness w).tm.m (renamed c) = (TM2.step V.tm.m c).map renamed := by
  obtain ⟨l,v,S⟩ := c
  cases l with
  | none => rfl
  | some l => exact congrArg some (rename_step (V.tm.m l) v S)

/-- The equality includes nonhalting and post-halting behavior. -/
private theorem fixed_sim (x w : Word) (t : ℕ) :
    run (V.fixWitness w).tm ((V.fixWitness w).init x) (t+1) =
      (run V.tm (V.init x w) t).map renamed := by
  induction t with
  | zero => exact fixed_init V x w
  | succ t ih =>
    change (run (V.fixWitness w).tm ((V.fixWitness w).init x) (t+1)).bind _ =
      ((run V.tm (V.init x w) t).bind (TM2.step V.tm.m)).map renamed
    rw [ih]
    cases run V.tm (V.init x w) t with
    | none => rfl
    | some c => exact fixed_step V w c

theorem fix_run (x w : Word) (t : ℕ) (c : Cfg V.tm)
    (hr : run V.tm (V.init x w) t = some c) (hl : c.l = none) :
    ∃ d, run (V.fixWitness w).tm ((V.fixWitness w).init x) (t+1) = some d ∧ d.l = none ∧
      ((d.stk (V.fixWitness w).tm.k₁).head? = some ((V.fixWitness w).outEquiv.symm true) ↔
       (c.stk V.tm.k₁).head? = some (V.outEquiv.symm true)) := by
  refine ⟨renamed c, ?_, ?_, Iff.rfl⟩
  · rw [fixed_sim, hr]; rfl
  · change c.l.map some = none
    rw [hl]; rfl

/-- The bounded acceptance equivalence also covers timeouts, without
claiming the fixed-witness machine itself checks a clock. -/
theorem fix_accepts (x w : Word) (B : ℕ) :
    V.AcceptsInTime x w B ↔ ∃ n ≤ B + 1, ∃ d,
      run (V.fixWitness w).tm ((V.fixWitness w).init x) n = some d ∧ d.l = none ∧
      (d.stk (V.fixWitness w).tm.k₁).head? = some ((V.fixWitness w).outEquiv.symm true) := by
  constructor
  · rintro ⟨t, ht, c, hr, hl, ho⟩
    obtain ⟨d, hd, hh, hv⟩ := fix_run V x w t c hr hl
    exact ⟨t+1, Nat.succ_le_succ ht, d, hd, hh, hv.mpr ho⟩
  · rintro ⟨_ | t, ht, d, hd, hh, ho⟩
    · rw [run] at hd
      cases hd
      cases hh
    · rw [fixed_sim] at hd
      cases hc : run V.tm (V.init x w) t with
      | none => rw [hc] at hd; cases hd
      | some c =>
        rw [hc] at hd
        have e : renamed c = d := Option.some.inj hd
        subst d
        refine ⟨t, Nat.le_of_succ_le_succ ht, c, hc, ?_, ho⟩
        change c.l.map some = none at hh
        simpa using hh

end PvsNP.Verifier
