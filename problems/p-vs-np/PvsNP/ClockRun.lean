import PvsNP.Packing
import PvsNP.UniformDiagonal

/-!
# Exact execution of a verifier with a unary clock

Each simulated step consumes one clock symbol before executing the original
statement. If no symbol remains, the machine rejects without further simulation.
An outer deadline cannot grant the program extra simulated steps.
-/

open Turing

namespace PvsNP.Padding

private theorem active_zero {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (ko : K) (e : Γ ko ≃ Bool)
    (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    ¬ UniformDiagonal.acceptsBy m ko e ⟨some l, v, S⟩ 0 := by
  simp [UniformDiagonal.acceptsBy, runP]

variable (V : Verifier)

/-- Run an original statement only on the original stacks. The auxiliary
register has already been cleared by the clock check. -/
def liftCommand : TM2.Stmt V.tm.Γ V.tm.Λ V.tm.σ → Instr V
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftCommand q)
  | .peek k f q => .peek (.inl k) (fun v b => (f v.1 b, none)) (liftCommand q)
  | .pop k f q => .pop (.inl k) (fun v b => (f v.1 b, none)) (liftCommand q)
  | .load f q => .load (fun v => (f v.1, none)) (liftCommand q)
  | .branch f y n => .branch (fun v => f v.1) (liftCommand y) (liftCommand n)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

/-- A spent clock triggers rejection even when the current output stack
happens to contain a true bit. -/
def clock (l : V.tm.Λ) : Instr V :=
  .pop (.inr false) (fun v b => (v.1, b))
    (.branch (fun v => v.2.getD false)
      (.load (fun v => (v.1, none)) (liftCommand V (V.tm.m l)))
      (reject V))

private def store (a : ℕ) (S : ∀ k, List (V.tm.Γ k)) : ∀ k, List (Alphabet V k)
  | .inl k => S k
  | .inr false => List.replicate a true
  | .inr true => []

private theorem store_update (a : ℕ) (S : ∀ k, List (V.tm.Γ k))
    (k : V.tm.K) (xs : List (V.tm.Γ k)) :
    Function.update (store V a S) (.inl k) xs = store V a (Function.update S k xs) := by
  funext i
  cases i with
  | inr b => cases b <;> rfl
  | inl i =>
    by_cases h : i = k
    · subst i
      exact (Function.update_self (.inl k) xs (store V a S)).trans
        (Function.update_self k xs S).symm
    · have hi : (Sum.inl i : Key V) ≠ .inl k := fun e => h (Sum.inl.inj e)
      exact (Function.update_of_ne hi xs (store V a S)).trans
        (Function.update_of_ne h xs S).symm

private theorem tick (a : ℕ) (S : ∀ k, List (V.tm.Γ k)) :
    Function.update (store V (a+1) S) (.inr false) (List.replicate a true) =
      store V a S := by
  funext k
  rcases k with i | (_ | _) <;> rfl

private theorem liftCommand_step (a : ℕ) (q : TM2.Stmt V.tm.Γ V.tm.Λ V.tm.σ) (v : V.tm.σ)
    (S : ∀ k, List (V.tm.Γ k)) :
    TM2.stepAux (liftCommand V q) (v, none) (store V a S) =
      wrap V a (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftCommand, TM2.stepAux]
    rw [← ih]
    congr 1
    exact store_update V a S k _
  | peek k f q ih =>
    simp only [liftCommand, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftCommand, TM2.stepAux]
    rw [← ih]
    congr 1
    exact store_update V a S k _
  | load f q ih =>
    simp only [liftCommand, TM2.stepAux]
    exact ih _ _
  | branch f y n iy inn =>
    simp only [liftCommand, TM2.stepAux]
    cases f v
    · exact inn _ _
    · exact iy _ _
  | goto f => rfl
  | halt => rfl

theorem clock_step (a : ℕ) (l : V.tm.Λ) (v : V.tm.σ) (S : ∀ k, List (V.tm.Γ k)) :
    TM2.stepAux (clock V l) (v, none) (store V (a+1) S) =
      wrap V a (TM2.stepAux (V.tm.m l) v S) := by
  change TM2.stepAux (liftCommand V (V.tm.m l)) (v, none)
    (Function.update (store V (a+1) S) (.inr false) (List.replicate a true)) = _
  rw [tick, liftCommand_step]

open UniformDiagonal (acceptsBy acceptsBy_halt acceptsBy_succ)

private def liftedOut : Alphabet V (.inl V.tm.k₁) ≃ Bool := V.outEquiv

private theorem timeout (p : Fin 3 → Instr V) (l : V.tm.Λ) (v : V.tm.σ)
    (S : ∀ k, List (V.tm.Γ k)) (t : ℕ) :
    ¬ acceptsBy (program V p (clock V)) (.inl V.tm.k₁) (liftedOut V)
      (TM2.stepAux (clock V l) (v, none) (store V 0 S)) t := by
  let U := Function.update (store V 0 S) (.inr false) []
  let k : Key V := .inl V.tm.k₁
  let a : Alphabet V k := V.outEquiv.symm false
  change ¬ acceptsBy (program V p (clock V)) (.inl V.tm.k₁) (liftedOut V)
    ⟨none, (v, none), Function.update U k (a :: U k)⟩ t
  rw [acceptsBy_halt]
  have he : Function.update U k (a :: U k) k = a :: U k := Function.update_self _ _ _
  change ¬ (Function.update U k (a :: U k) k).head? = some (V.outEquiv.symm true)
  rw [he]
  exact fun h => Bool.false_ne_true (V.outEquiv.symm.injective (Option.some.inj h))

/-- For arbitrary raw starting configurations both deadlines are enforced,
independently of the prefix-reading code at the other labels. -/
theorem clock_min (p : Fin 3 → Instr V) (c : Cfg V.tm) (a t : ℕ) :
    Accept V p (clock V) (wrap V a c) t ↔
    acceptsBy V.tm.m V.tm.k₁ V.outEquiv c (min a t) := by
  change acceptsBy (program V p (clock V)) (.inl V.tm.k₁) (liftedOut V)
    (wrap V a c) t ↔ _
  induction a generalizing c t with
  | zero =>
    obtain ⟨l, v, S⟩ := c
    rw [Nat.zero_min]
    cases l with
    | none =>
      change acceptsBy _ _ _ ⟨none, (v, none), store V 0 S⟩ t ↔ _
      rw [acceptsBy_halt, acceptsBy_halt]
      rfl
    | some l =>
      change acceptsBy _ _ _ ⟨some (Sum.inl l), (v, none), store V 0 S⟩ t ↔ _
      apply iff_of_false _ (active_zero _ _ _ _ _ _)
      cases t with
      | zero => exact active_zero _ _ _ _ _ _
      | succ t =>
        rw [acceptsBy_succ]
        exact timeout V p l v S t
  | succ a ih =>
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      change acceptsBy _ _ _ ⟨none, (v, none), store V (a+1) S⟩ t ↔ _
      rw [acceptsBy_halt, acceptsBy_halt]
      rfl
    | some l =>
      change acceptsBy _ _ _ ⟨some (Sum.inl l), (v, none), store V (a+1) S⟩ t ↔ _
      cases t with
      | zero =>
        rw [Nat.min_zero]
        exact iff_of_false (active_zero _ _ _ _ _ _) (active_zero _ _ _ _ _ _)
      | succ t =>
        rw [Nat.succ_min_succ, acceptsBy_succ, acceptsBy_succ]
        change acceptsBy _ _ _ (TM2.stepAux (clock V l) (v, none) (store V (a+1) S)) t ↔ _
        rw [clock_step]
        exact ih _ t

theorem clock_iff (p : Fin 3 → Instr V) (x w : Word) (a t : ℕ) (ht : a ≤ t) :
    Accept V p (clock V) (wrap V a (V.init x w)) t ↔ V.AcceptsInTime x w a := by
  rw [clock_min, min_eq_left ht]
  simp only [acceptsBy, Verifier.AcceptsInTime, run_eq_runP]

end PvsNP.Padding
