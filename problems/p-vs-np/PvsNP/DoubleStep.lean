import PvsNP.UniformDiagonal

/-!
# Grouping a fixed number of TM2 steps

At a jump, the current register determines one of finitely many next labels.
A finite tree of branches can dispatch directly to the next statement. A halt
is left unchanged. Hence a fixed block of k statements costs a single TM2
step, even if execution stops partway through the block. The size of the
resulting program depends on k and the original verifier.

The case k = 2 is `Verifier.double_iff`. No slack in the deadline is required.
-/

open Turing
namespace PvsNP
namespace DoubleStep

open UniformDiagonal (acceptsBy acceptsBy_halt acceptsBy_succ)

noncomputable section
open scoped Classical

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable (m : Λ → TM2.Stmt Γ Λ σ)

/-- A finite switch over all possible targets of a computed jump. -/
def dispatch (f : σ → Λ) : List Λ → TM2.Stmt Γ Λ σ
  | [] => .halt
  | l :: ls => .branch (fun v => decide (f v = l)) (m l) (dispatch f ls)

variable [DecidableEq K]

theorem dispatch_correct (f : σ → Λ) (v : σ) (S : ∀ k, List (Γ k))
    (ls : List Λ) (h : f v ∈ ls) :
    TM2.stepAux (dispatch m f ls) v S = TM2.stepAux (m (f v)) v S := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    by_cases he : f v = l
    · simp [dispatch, he]
    · have h' : f v ∈ ls := (List.mem_cons.mp h).resolve_left he
      simp [dispatch, he, ih h']

/-- One step, leaving halted configurations fixed. -/
def advance (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  match c.l with
  | none => c
  | some l => TM2.stepAux (m l) c.var c.stk

theorem advance_iff (ko : K) (e : Γ ko ≃ Bool) (c : TM2.Cfg Γ Λ σ) (t : ℕ) :
    acceptsBy m ko e (advance m c) t ↔ acceptsBy m ko e c (t+1) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp only [advance, acceptsBy_halt]
  | some l => exact (acceptsBy_succ m ko e l v S t).symm

variable [Fintype Λ]

/-- Execute a continuation in the same step only if the statement jumps. -/
def follow : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | .push k f q => .push k f (follow q)
  | .peek k f q => .peek k f (follow q)
  | .pop k f q => .pop k f (follow q)
  | .load f q => .load f (follow q)
  | .branch f y n => .branch f (follow y) (follow n)
  | .goto f => dispatch m f Finset.univ.toList
  | .halt => .halt

theorem follow_correct (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (follow m q) v S = advance m (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [follow, TM2.stepAux]
    exact ih _ _
  | peek k f q ih =>
    simp only [follow, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [follow, TM2.stepAux]
    exact ih _ _
  | load f q ih =>
    simp only [follow, TM2.stepAux]
    exact ih _ _
  | branch f y n iy inn =>
    simp only [follow, TM2.stepAux]
    cases f v
    · exact inn _ _
    · exact iy _ _
  | goto f => exact dispatch_correct m f v S Finset.univ.toList (by simp)
  | halt => rfl

/-- A block of zero steps is a jump to the current label. -/
def block : ℕ → Λ → TM2.Stmt Γ Λ σ
  | 0, l => .goto (fun _ => l)
  | k+1, l => follow (block k) (m l)

theorem advance_block (k : ℕ) (c : TM2.Cfg Γ Λ σ) :
    advance (block m (k+1)) c = advance (block m k) (advance m c) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => exact follow_correct _ (m l) v S

theorem block_once (ko : K) (e : Γ ko ≃ Bool) (c : TM2.Cfg Γ Λ σ) (t k : ℕ) :
    acceptsBy m ko e (advance (block m k) c) t ↔ acceptsBy m ko e c (t+k) := by
  induction k generalizing c with
  | zero =>
    obtain ⟨_ | _, _, _⟩ := c <;> rfl
  | succ k ih => rw [advance_block, ih, advance_iff, Nat.add_assoc]

theorem block_iff (ko : K) (e : Γ ko ≃ Bool) (c : TM2.Cfg Γ Λ σ) (k n : ℕ) :
    acceptsBy (block m k) ko e c n ↔ acceptsBy m ko e c (k*n) := by
  induction n generalizing c with
  | zero => simp [acceptsBy, runP]
  | succ n ih => rw [← advance_iff, ih, block_once, Nat.mul_succ]

end
end DoubleStep

/-- The fixed program obtained by grouping k original steps at a time. -/
noncomputable def Verifier.group (V : Verifier) (k : ℕ) : Verifier :=
  letI := V.tm.ΛFin
  { V with tm := { V.tm with m := DoubleStep.block V.tm.m k } }

theorem Verifier.group_iff (V : Verifier) (k : ℕ) (x w : Word) (n : ℕ) :
    (V.group k).AcceptsInTime x w n ↔ V.AcceptsInTime x w (k*n) := by
  let _ := V.tm.ΛFin
  simp only [Verifier.AcceptsInTime, run_eq_runP]
  exact DoubleStep.block_iff V.tm.m V.tm.k₁ V.outEquiv (V.init x w) k n

noncomputable def Verifier.double (V : Verifier) : Verifier := V.group 2

theorem Verifier.double_iff (V : Verifier) (x w : Word) (n : ℕ) :
    V.double.AcceptsInTime x w n ↔ V.AcceptsInTime x w (2*n) :=
  V.group_iff 2 x w n

end PvsNP
