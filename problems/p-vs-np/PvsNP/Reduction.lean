import PvsNP.PSubsetNP
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial-time reductions and NP-hardness

* `PolyTime f` : some machine computes `f : Word → Word` in polynomial time. Mathlib's
  `TM2ComputableInPolyTime` implies it (`polyTime_of_mathlib`).
* `L ≤ₚ L'` : a polynomial-time `f` with `x ∈ L ↔ f x ∈ L'`.
* `Reduces.inP` : if `L ≤ₚ L'` and `L' ∈ P` then `L ∈ P`.
* `NPComplete.pNeNP_iff` : for an NP-complete `L`, `P ≠ NP` holds exactly when `L ∉ P`.

The work is in `Reduces.inP`: the two machines are composed into one. The composite runs the
function machine, moves its output to the decider's input stack through a temporary stack
(two passes, because moving a stack reverses it), and then runs the decider. The running time
is polynomial because a machine can push only boundedly many symbols per step, so `|f x|` is
polynomially bounded.

Nothing here shows that an NP-complete language exists; that is the Cook–Levin theorem, which
needs a universal machine and is not formalized in this project.
-/

open Turing

namespace PvsNP

/-! ## Running a raw program -/

section RunP

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- `run` for a program that is not bundled into a `FinTM2`. -/
def runP (m : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : ℕ → Option (TM2.Cfg Γ Λ σ)
  | 0 => some c
  | n + 1 => (runP m c n).bind (TM2.step m)

theorem runP_succ' (m : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (n : ℕ) :
    runP m c (n + 1) = (TM2.step m c).bind (fun c' => runP m c' n) := by
  induction n with
  | zero => simp [runP]
  | succ n ih =>
    change (runP m c (n + 1)).bind _ = _
    rw [ih, Option.bind_assoc]
    rfl

theorem runP_add (m : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (a b : ℕ) :
    runP m c (a + b) = (runP m c a).bind (fun d => runP m d b) := by
  induction b with
  | zero => simp [runP]
  | succ b ih =>
    change (runP m c (a + b)).bind _ = _
    rw [ih, Option.bind_assoc]
    rfl

theorem runP_trans {m : Λ → TM2.Stmt Γ Λ σ} {c d e : TM2.Cfg Γ Λ σ} {a b : ℕ}
    (h₁ : runP m c a = some d) (h₂ : runP m d b = some e) : runP m c (a + b) = some e := by
  rw [runP_add, h₁]
  exact h₂

end RunP

theorem run_eq_runP (tm : FinTM2) (c : Cfg tm) (n : ℕ) : run tm c n = runP tm.m c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run tm c n).bind _ = (runP tm.m c n).bind _
    rw [ih]

/-! ## A machine pushes boundedly many symbols per step -/

section Push

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of `push`es a statement can perform in one execution. -/
def pushCount : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_length_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h := ih v (Function.update S k' (f v :: S k'))
    have h' : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self]
        simp
      · rw [Function.update_of_ne hk]
        omega
    omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h' : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self]
        simp
      · rw [Function.update_of_ne hk]
    omega
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto l => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

end Push

/-- A bound on the number of `push`es in one step of a machine. -/
def pushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => pushCount (tm.m l)

theorem pushCount_le_pushBound (tm : FinTM2) (l : tm.Λ) :
    pushCount (tm.m l) ≤ pushBound tm := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushCount (tm.m l)) (Finset.mem_univ l)

/-- In `n` steps a stack grows by at most `n * pushBound`. -/
theorem run_length_le (tm : FinTM2) (c : Cfg tm) (n : ℕ) (d : Cfg tm)
    (h : run tm c n = some d) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + n * pushBound tm := by
  induction n generalizing d with
  | zero =>
    simp only [run, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    change (run tm c n).bind _ = some d at h
    cases hrun : run tm c n with
    | none =>
      rw [hrun] at h
      cases h
    | some e =>
      rw [hrun] at h
      have he := ih e hrun
      obtain ⟨l, v, S⟩ := e
      cases l with
      | none => cases h
      | some l =>
        have h' : TM2.stepAux (tm.m l) v S = d := Option.some.inj h
        subst h'
        have h1 := stepAux_length_le (tm.m l) v S k
        have h2 := pushCount_le_pushBound tm l
        have h3 : (n + 1) * pushBound tm = n * pushBound tm + pushBound tm := by ring
        have he' : (S k).length ≤ (c.stk k).length + n * pushBound tm := he
        omega

/-! ## Polynomial-time computable functions -/

/-- `M` computes `f` in time `p`: on every input it halts within `p(|x|)` steps with exactly
`f x` on its output stack. (The structure `Decider` is just a machine with Boolean input and
output alphabets; here it is used as a transducer.) -/
def Decider.ComputesInTime (M : Decider) (f : Word → Word) (p : Polynomial ℕ) : Prop :=
  ∀ x : Word, ∃ n ≤ p.eval x.length, ∃ c : Cfg M.tm,
    run M.tm (M.init x) n = some c ∧ c.l = none ∧
      c.stk M.tm.k₁ = (f x).map M.outEquiv.symm

/-- `f` is computable in polynomial time. -/
def PolyTime (f : Word → Word) : Prop :=
  ∃ (M : Decider) (p : Polynomial ℕ), M.ComputesInTime f p

theorem iterate_eq_run (tm : FinTM2) (c : Cfg tm) (n : ℕ) :
    (flip bind tm.step)^[n] (some c) = run tm c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ : Cfg tm) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h
    simp
  · rw [Function.update_of_ne h]
    simp [h]

theorem haltList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- Mathlib's notion of polynomial-time computability implies `PolyTime`. -/
theorem polyTime_of_mathlib {f : Word → Word}
    (h : TM2ComputableInPolyTime (id : Word → Word) (id : Word → Word) f) : PolyTime f := by
  refine ⟨⟨h.tm, h.inputAlphabet, h.outputAlphabet⟩, h.time, fun x => ?_⟩
  have ho := h.outputsFun x
  refine ⟨ho.steps, ho.steps_le_m,
    haltList h.tm ((f x).map h.outputAlphabet.invFun), ?_, rfl, haltList_stk _ _⟩
  have e := ho.evals_in_steps
  exact (iterate_eq_run _ _ _).symm.trans
    ((congrArg (fun c => (flip bind h.tm.step)^[ho.steps] (some c))
      (initList_eq h.tm (List.map h.inputAlphabet.invFun x))).symm.trans e)

/-- The identity is computable in polynomial time. -/
theorem polyTime_id : PolyTime (id : Word → Word) :=
  polyTime_of_mathlib (idComputableInPolyTime (id : Word → List Bool))

theorem Decider.init_stk_length_le (M : Decider) (x : Word) (k : M.tm.K) :
    ((M.init x).stk k).length ≤ x.length := by
  change (Function.update (fun _ => []) M.tm.k₀ (x.map M.inEquiv.symm) k).length ≤ _
  by_cases hk : k = M.tm.k₀
  · subst hk
    rw [Function.update_self]
    simp
  · rw [Function.update_of_ne hk]
    simp

/-- The output of a polynomial-time machine is polynomially long. -/
theorem Decider.ComputesInTime.length_le {M : Decider} {f : Word → Word} {p : Polynomial ℕ}
    (h : M.ComputesInTime f p) (x : Word) :
    (f x).length ≤ x.length + pushBound M.tm * p.eval x.length := by
  obtain ⟨n, hn, c, hrun, -, hout⟩ := h x
  have h1 := run_length_le M.tm (M.init x) n c hrun M.tm.k₁
  have h2 := M.init_stk_length_le x M.tm.k₁
  have h3 : n * pushBound M.tm ≤ pushBound M.tm * p.eval x.length := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hn
  rw [hout, List.length_map] at h1
  omega

theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ## Composing two machines -/

section Compose

variable {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}

/-- Stacks of the composite: the stacks of both machines and one temporary stack `none`. -/
@[reducible] def CΓ (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : Option (K₁ ⊕ K₂) → Type
  | none => Bool
  | some (.inl k) => Γ₁ k
  | some (.inr k) => Γ₂ k

/-- Labels of the composite: the labels of both machines and two labels for the transfer
loops (`false`: output stack to temporary stack; `true`: temporary stack to input stack). -/
abbrev CΛ (Λ₁ Λ₂ : Type) := Λ₁ ⊕ (Λ₂ ⊕ Bool)

/-- States of the composite: both states and a one-symbol buffer for the transfer loops. -/
abbrev Cσ (σ₁ σ₂ : Type) := σ₁ × σ₂ × Option Bool

/-- A statement of the first machine inside the composite; `halt` becomes a jump to the
first transfer loop. -/
def lift₁ (Γ₂ : K₂ → Type) (Λ₂ σ₂ : Type) :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (CΓ Γ₁ Γ₂) (CΛ Λ₁ Λ₂) (Cσ σ₁ σ₂)
  | .push k f q => .push (some (.inl k)) (fun v => f v.1) (lift₁ Γ₂ Λ₂ σ₂ q)
  | .peek k f q => .peek (some (.inl k)) (fun v o => (f v.1 o, v.2)) (lift₁ Γ₂ Λ₂ σ₂ q)
  | .pop k f q => .pop (some (.inl k)) (fun v o => (f v.1 o, v.2)) (lift₁ Γ₂ Λ₂ σ₂ q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift₁ Γ₂ Λ₂ σ₂ q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (lift₁ Γ₂ Λ₂ σ₂ q₁) (lift₁ Γ₂ Λ₂ σ₂ q₂)
  | .goto l => .goto (fun v => .inl (l v.1))
  | .halt => .goto (fun _ => .inr (.inr false))

/-- A statement of the second machine inside the composite. -/
def lift₂ (Γ₁ : K₁ → Type) (Λ₁ σ₁ : Type) :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (CΓ Γ₁ Γ₂) (CΛ Λ₁ Λ₂) (Cσ σ₁ σ₂)
  | .push k f q => .push (some (.inr k)) (fun v => f v.2.1) (lift₂ Γ₁ Λ₁ σ₁ q)
  | .peek k f q =>
      .peek (some (.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift₂ Γ₁ Λ₁ σ₁ q)
  | .pop k f q =>
      .pop (some (.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift₂ Γ₁ Λ₁ σ₁ q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift₂ Γ₁ Λ₁ σ₁ q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (lift₂ Γ₁ Λ₁ σ₁ q₁) (lift₂ Γ₁ Λ₁ σ₁ q₂)
  | .goto l => .goto (fun v => .inr (.inl (l v.2.1)))
  | .halt => .halt

/-- Stacks of the composite, assembled from the stacks of the parts. -/
def pack (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool) :
    ∀ k, List (CΓ Γ₁ Γ₂ k)
  | none => z
  | some (.inl k) => S₁ k
  | some (.inr k) => S₂ k

variable [DecidableEq K₁] [DecidableEq K₂]

theorem update_pack_inl (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool)
    (k : K₁) (w : List (Γ₁ k)) :
    Function.update (pack S₁ S₂ z) (some (.inl k)) w = pack (Function.update S₁ k w) S₂ z := by
  funext k'
  rcases k' with _ | k' | k'
  · rfl
  · by_cases h : k' = k
    · subst h
      exact (Function.update_self (some (Sum.inl k')) w (pack S₁ S₂ z)).trans
        (Function.update_self k' w S₁).symm
    · have h' : (some (Sum.inl k') : Option (K₁ ⊕ K₂)) ≠ some (Sum.inl k) :=
        fun e => h (Sum.inl.inj (Option.some.inj e))
      exact (Function.update_of_ne h' w (pack S₁ S₂ z)).trans
        (Function.update_of_ne h w S₁).symm
  · rfl

theorem update_pack_inr (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool)
    (k : K₂) (w : List (Γ₂ k)) :
    Function.update (pack S₁ S₂ z) (some (.inr k)) w = pack S₁ (Function.update S₂ k w) z := by
  funext k'
  rcases k' with _ | k' | k'
  · rfl
  · rfl
  · by_cases h : k' = k
    · subst h
      exact (Function.update_self (some (Sum.inr k')) w (pack S₁ S₂ z)).trans
        (Function.update_self k' w S₂).symm
    · have h' : (some (Sum.inr k') : Option (K₁ ⊕ K₂)) ≠ some (Sum.inr k) :=
        fun e => h (Sum.inr.inj (Option.some.inj e))
      exact (Function.update_of_ne h' w (pack S₁ S₂ z)).trans
        (Function.update_of_ne h w S₂).symm

theorem update_pack_none (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z w : List Bool) :
    Function.update (pack S₁ S₂ z) none w = pack S₁ S₂ w := by
  funext k'
  rcases k' with _ | k' | k'
  · exact Function.update_self none w (pack S₁ S₂ z)
  · rfl
  · rfl

/-- First phase: a configuration of the first machine inside the composite. A halted
configuration sits at the entry of the first transfer loop. -/
def emb₁ (v₂ : σ₂) (o : Option Bool) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool)
    (c : TM2.Cfg Γ₁ Λ₁ σ₁) : TM2.Cfg (CΓ Γ₁ Γ₂) (CΛ Λ₁ Λ₂) (Cσ σ₁ σ₂) :=
  ⟨some (match c.l with
      | some l => .inl l
      | none => .inr (.inr false)), (c.var, v₂, o), pack c.stk S₂ z⟩

/-- Last phase: a configuration of the second machine inside the composite. -/
def emb₂ (v₁ : σ₁) (o : Option Bool) (S₁ : ∀ k, List (Γ₁ k)) (z : List Bool)
    (c : TM2.Cfg Γ₂ Λ₂ σ₂) : TM2.Cfg (CΓ Γ₁ Γ₂) (CΛ Λ₁ Λ₂) (Cσ σ₁ σ₂) :=
  ⟨c.l.map fun l => .inr (.inl l), (v₁, c.var, o), pack S₁ c.stk z⟩

theorem stepAux_lift₁ (q : TM2.Stmt Γ₁ Λ₁ σ₁) (v₁ : σ₁) (v₂ : σ₂) (o : Option Bool)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool) :
    TM2.stepAux (lift₁ Γ₂ Λ₂ σ₂ q) (v₁, v₂, o) (pack S₁ S₂ z) =
      emb₁ v₂ o S₂ z (TM2.stepAux q v₁ S₁) := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    simp only [lift₁, TM2.stepAux]
    rw [← ih]
    congr 1
    exact update_pack_inl S₁ S₂ z k _
  | peek k f q ih =>
    simp only [lift₁, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift₁, TM2.stepAux]
    rw [← ih]
    congr 1
    exact update_pack_inl S₁ S₂ z k _
  | load a q ih =>
    simp only [lift₁, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift₁, TM2.stepAux]
    cases f v₁
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

theorem stepAux_lift₂ (q : TM2.Stmt Γ₂ Λ₂ σ₂) (v₁ : σ₁) (v₂ : σ₂) (o : Option Bool)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool) :
    TM2.stepAux (lift₂ Γ₁ Λ₁ σ₁ q) (v₁, v₂, o) (pack S₁ S₂ z) =
      emb₂ v₁ o S₁ z (TM2.stepAux q v₂ S₂) := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    simp only [lift₂, TM2.stepAux]
    rw [← ih]
    congr 1
    exact update_pack_inr S₁ S₂ z k _
  | peek k f q ih =>
    simp only [lift₂, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift₂, TM2.stepAux]
    rw [← ih]
    congr 1
    exact update_pack_inr S₁ S₂ z k _
  | load a q ih =>
    simp only [lift₂, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift₂, TM2.stepAux]
    cases f v₂
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

variable (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂)
  (ko : K₁) (eo : Γ₁ ko ≃ Bool) (ki : K₂) (ei : Γ₂ ki ≃ Bool) (main₂ : Λ₂)

/-- The program of the composite machine. `ko` is the output stack of the first machine and
`ki` the input stack of the second. -/
def cprog : CΛ Λ₁ Λ₂ → TM2.Stmt (CΓ Γ₁ Γ₂) (CΛ Λ₁ Λ₂) (Cσ σ₁ σ₂)
  | .inl l => lift₁ Γ₂ Λ₂ σ₂ (m₁ l)
  | .inr (.inl l) => lift₂ Γ₁ Λ₁ σ₁ (m₂ l)
  | .inr (.inr false) =>
      .pop (some (.inl ko)) (fun v o => (v.1, v.2.1, o.map eo))
        (.branch (fun v => v.2.2.isSome)
          (.push none (fun v => v.2.2.getD false) (.goto fun _ => .inr (.inr false)))
          (.goto fun _ => .inr (.inr true)))
  | .inr (.inr true) =>
      .pop none (fun v o => (v.1, v.2.1, o))
        (.branch (fun v => v.2.2.isSome)
          (.push (some (.inr ki)) (fun v => ei.symm (v.2.2.getD false))
            (.goto fun _ => .inr (.inr true)))
          (.goto fun _ => .inr (.inl main₂)))

/-- First phase: the composite follows the first machine step for step. -/
theorem runP_lift₁ {c₀ c : TM2.Cfg Γ₁ Λ₁ σ₁} {n : ℕ} (h : runP m₁ c₀ n = some c)
    (v₂ : σ₂) (o : Option Bool) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool) :
    runP (cprog m₁ m₂ ko eo ki ei main₂) (emb₁ v₂ o S₂ z c₀) n = some (emb₁ v₂ o S₂ z c) := by
  induction n generalizing c with
  | zero =>
    simp only [runP, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    change (runP m₁ c₀ n).bind _ = some c at h
    cases hd : runP m₁ c₀ n with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      change (runP _ _ n).bind _ = _
      rw [ih hd]
      obtain ⟨l, v, S⟩ := d
      cases l with
      | none => cases h
      | some l =>
        have h' : TM2.stepAux (m₁ l) v S = c := Option.some.inj h
        subst h'
        exact congrArg some (stepAux_lift₁ (m₁ l) v v₂ o S S₂ z)

/-- Last phase: the composite follows the second machine step for step, and halts with it. -/
theorem runP_lift₂ (c₀ : TM2.Cfg Γ₂ Λ₂ σ₂) (n : ℕ)
    (v₁ : σ₁) (o : Option Bool) (S₁ : ∀ k, List (Γ₁ k)) (z : List Bool) :
    runP (cprog m₁ m₂ ko eo ki ei main₂) (emb₂ v₁ o S₁ z c₀) n =
      (runP m₂ c₀ n).map (emb₂ v₁ o S₁ z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (runP _ _ n).bind _ = ((runP m₂ c₀ n).bind _).map _
    rw [ih]
    cases runP m₂ c₀ n with
    | none => rfl
    | some d =>
      obtain ⟨l, v, S⟩ := d
      cases l with
      | none => rfl
      | some l => exact congrArg some (stepAux_lift₂ (m₂ l) v₁ v o S₁ S z)

/-- First transfer loop: move the output stack of the first machine, symbol by symbol, onto
the temporary stack. -/
theorem transfer₁ (y : List (Γ₁ ko)) (v₁ : σ₁) (v₂ : σ₂) (o : Option Bool)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (z : List Bool) (hy : S₁ ko = y) :
    runP (cprog m₁ m₂ ko eo ki ei main₂)
        ⟨some (.inr (.inr false)), (v₁, v₂, o), pack S₁ S₂ z⟩ (y.length + 1) =
      some ⟨some (.inr (.inr true)), (v₁, v₂, none),
        pack (Function.update S₁ ko []) S₂ ((y.map eo).reverse ++ z)⟩ := by
  induction y generalizing o S₁ z with
  | nil =>
    have hstep : TM2.step (cprog m₁ m₂ ko eo ki ei main₂)
        ⟨some (.inr (.inr false)), (v₁, v₂, o), pack S₁ S₂ z⟩ =
        some ⟨some (.inr (.inr true)), (v₁, v₂, none),
          pack (Function.update S₁ ko []) S₂ z⟩ := by
      have e : (pack S₁ S₂ z (some (Sum.inl ko)) : List (Γ₁ ko)) = [] := hy
      simp only [TM2.step, cprog, TM2.stepAux, e, List.head?_nil, Option.map_none,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      rw [update_pack_inl]
    change runP _ _ (0 + 1) = _
    rw [runP_succ', hstep]
    rfl
  | cons a y ih =>
    have hstep : TM2.step (cprog m₁ m₂ ko eo ki ei main₂)
        ⟨some (.inr (.inr false)), (v₁, v₂, o), pack S₁ S₂ z⟩ =
        some ⟨some (.inr (.inr false)), (v₁, v₂, some (eo a)),
          pack (Function.update S₁ ko y) S₂ (eo a :: z)⟩ := by
      have e : (pack S₁ S₂ z (some (Sum.inl ko)) : List (Γ₁ ko)) = a :: y := hy
      simp only [TM2.step, cprog, TM2.stepAux, e, List.head?_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
      rw [update_pack_inl, update_pack_none]
      rfl
    rw [List.length_cons, runP_succ', hstep]
    have h := ih (some (eo a)) (Function.update S₁ ko y) (eo a :: z)
      (Function.update_self ko y S₁)
    rw [Function.update_idem] at h
    simp only [Option.bind_some, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact h

/-- Second transfer loop: move the temporary stack onto the input stack of the second
machine. Two reversals restore the original order. -/
theorem transfer₂ (z : List Bool) (v₁ : σ₁) (v₂ : σ₂) (o : Option Bool)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    runP (cprog m₁ m₂ ko eo ki ei main₂)
        ⟨some (.inr (.inr true)), (v₁, v₂, o), pack S₁ S₂ z⟩ (z.length + 1) =
      some ⟨some (.inr (.inl main₂)), (v₁, v₂, none),
        pack S₁ (Function.update S₂ ki ((z.map ei.symm).reverse ++ S₂ ki)) []⟩ := by
  induction z generalizing o S₂ with
  | nil =>
    have hstep : TM2.step (cprog m₁ m₂ ko eo ki ei main₂)
        ⟨some (.inr (.inr true)), (v₁, v₂, o), pack S₁ S₂ []⟩ =
        some ⟨some (.inr (.inl main₂)), (v₁, v₂, none), pack S₁ S₂ []⟩ := by
      have e : (pack S₁ S₂ [] none : List Bool) = [] := rfl
      simp only [TM2.step, cprog, TM2.stepAux, e, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      rw [update_pack_none]
    change runP _ _ (0 + 1) = _
    rw [runP_succ', hstep]
    simp only [Option.bind_some, runP, List.map_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
  | cons b z ih =>
    have hstep : TM2.step (cprog m₁ m₂ ko eo ki ei main₂)
        ⟨some (.inr (.inr true)), (v₁, v₂, o), pack S₁ S₂ (b :: z)⟩ =
        some ⟨some (.inr (.inr true)), (v₁, v₂, some b),
          pack S₁ (Function.update S₂ ki (ei.symm b :: S₂ ki)) z⟩ := by
      have e : (pack S₁ S₂ (b :: z) none : List Bool) = b :: z := rfl
      simp only [TM2.step, cprog, TM2.stepAux, e, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some]
      rw [update_pack_none, update_pack_inr]
      rfl
    rw [List.length_cons, runP_succ', hstep]
    have h := ih (some b) (Function.update S₂ ki (ei.symm b :: S₂ ki))
    rw [Function.update_idem, Function.update_self] at h
    simp only [Option.bind_some, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact h

end Compose

/-! ## The composite decider -/

/-- Run `M₁` as a transducer, move its output across, then run `M₂` on it. -/
def composeTM (M₁ M₂ : Decider) : FinTM2 :=
  letI := M₁.tm.kFin
  letI := M₂.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₂.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₂.tm.σFin
  { K := Option (M₁.tm.K ⊕ M₂.tm.K)
    k₀ := some (.inl M₁.tm.k₀)
    k₁ := some (.inr M₂.tm.k₁)
    Γ := CΓ M₁.tm.Γ M₂.tm.Γ
    Λ := CΛ M₁.tm.Λ M₂.tm.Λ
    main := .inl M₁.tm.main
    σ := Cσ M₁.tm.σ M₂.tm.σ
    initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
    Γk₀Fin := M₁.tm.Γk₀Fin
    m := cprog M₁.tm.m M₂.tm.m M₁.tm.k₁ M₁.outEquiv M₂.tm.k₀ M₂.inEquiv M₂.tm.main }

/-- The composite as a decider: input alphabet of `M₁`, output alphabet of `M₂`. -/
def Decider.comp (M₁ M₂ : Decider) : Decider where
  tm := composeTM M₁ M₂
  inEquiv := M₁.inEquiv
  outEquiv := M₂.outEquiv

theorem pack_nil {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    pack (fun _ => []) (fun _ => []) [] = (fun _ => [] : ∀ k, List (CΓ Γ₁ Γ₂ k)) := by
  funext k
  rcases k with _ | k | k <;> rfl

theorem Decider.comp_init (M₁ M₂ : Decider) (x : Word) :
    (M₁.comp M₂).init x = emb₁ M₂.tm.initialState none (fun _ => []) [] (M₁.init x) := by
  have e : Function.update (fun _ => [] : ∀ k, List (CΓ M₁.tm.Γ M₂.tm.Γ k))
      (some (Sum.inl M₁.tm.k₀)) (x.map M₁.inEquiv.symm) =
      pack (Function.update (fun _ => []) M₁.tm.k₀ (x.map M₁.inEquiv.symm))
        (fun _ => []) [] := by
    rw [← update_pack_inl, pack_nil]
  exact congrArg (fun S => (⟨some (Sum.inl M₁.tm.main),
    (M₁.tm.initialState, M₂.tm.initialState, none), S⟩ :
      TM2.Cfg (CΓ M₁.tm.Γ M₂.tm.Γ) (CΛ M₁.tm.Λ M₂.tm.Λ) (Cσ M₁.tm.σ M₂.tm.σ))) e

/-- The run of the composite: once `M₁` has produced `f x`, whatever `M₂` does on `f x` in
`n₂` steps the composite does on `x`, after `|f x|`-dependent overhead. -/
theorem Decider.comp_run {M₁ : Decider} (M₂ : Decider) {f : Word → Word} {p₁ : Polynomial ℕ}
    (h₁ : M₁.ComputesInTime f p₁) (x : Word) {n₂ : ℕ} {c₂ : Cfg M₂.tm}
    (hrun₂ : run M₂.tm (M₂.init (f x)) n₂ = some c₂) :
    ∃ N ≤ p₁.eval x.length + 2 * ((f x).length + 1) + n₂,
      ∃ (v₁ : M₁.tm.σ) (S₁ : ∀ k, List (M₁.tm.Γ k)),
        run (M₁.comp M₂).tm ((M₁.comp M₂).init x) N = some (emb₂ v₁ none S₁ [] c₂) := by
  obtain ⟨n₁, hn₁, c₁, hrun₁, hhalt₁, hout₁⟩ := h₁ x
  obtain ⟨l₁, v₁, S₁⟩ := c₁
  have hl₁ : l₁ = none := hhalt₁
  subst hl₁
  have hout₁' : S₁ M₁.tm.k₁ = (f x).map M₁.outEquiv.symm := hout₁
  -- Phase 1: the function machine.
  have P1 := runP_lift₁ M₁.tm.m M₂.tm.m M₁.tm.k₁ M₁.outEquiv M₂.tm.k₀ M₂.inEquiv M₂.tm.main
    (c₀ := M₁.init x) (c := ⟨none, v₁, S₁⟩) (n := n₁) (by rw [← run_eq_runP]; exact hrun₁)
    M₂.tm.initialState none (fun _ => []) []
  -- Phase 2: output stack to temporary stack.
  have T1 := transfer₁ M₁.tm.m M₂.tm.m M₁.tm.k₁ M₁.outEquiv M₂.tm.k₀ M₂.inEquiv M₂.tm.main
    ((f x).map M₁.outEquiv.symm) v₁ M₂.tm.initialState none S₁ (fun _ => []) [] hout₁'
  rw [List.length_map] at T1
  -- Phase 3: temporary stack to the second machine's input stack.
  have T2 := transfer₂ M₁.tm.m M₂.tm.m M₁.tm.k₁ M₁.outEquiv M₂.tm.k₀ M₂.inEquiv M₂.tm.main
    ((((f x).map M₁.outEquiv.symm).map M₁.outEquiv).reverse ++ []) v₁ M₂.tm.initialState none
    (Function.update S₁ M₁.tm.k₁ []) (fun _ => [])
  have hz : ((((f x).map M₁.outEquiv.symm).map M₁.outEquiv).reverse ++ []).length =
      (f x).length := by simp
  have hw : (((((f x).map M₁.outEquiv.symm).map M₁.outEquiv).reverse ++ []).map
      M₂.inEquiv.symm).reverse ++ [] = (f x).map M₂.inEquiv.symm := by
    simp [Function.comp_def]
  rw [hz, hw] at T2
  -- Phase 4: the second machine.
  have P2 := runP_lift₂ M₁.tm.m M₂.tm.m M₁.tm.k₁ M₁.outEquiv M₂.tm.k₀ M₂.inEquiv M₂.tm.main
    (M₂.init (f x)) n₂ v₁ none (Function.update S₁ M₁.tm.k₁ []) []
  rw [← run_eq_runP, hrun₂] at P2
  have total := runP_trans (runP_trans (runP_trans P1 T1) T2) P2
  refine ⟨n₁ + ((f x).length + 1) + ((f x).length + 1) + n₂, by omega,
    v₁, Function.update S₁ M₁.tm.k₁ [], ?_⟩
  rw [run_eq_runP, Decider.comp_init]
  exact total

/-- The running time of the composite, as a polynomial. -/
noncomputable def compTime (M₁ : Decider) (p₁ p₂ : Polynomial ℕ) : Polynomial ℕ :=
  p₁ + Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound M₁.tm) * p₁ + 1) +
    p₂.comp (Polynomial.X + Polynomial.C (pushBound M₁.tm) * p₁)

theorem compTime_bound {M₁ : Decider} {f : Word → Word} {p₁ : Polynomial ℕ}
    (h₁ : M₁.ComputesInTime f p₁) (p₂ : Polynomial ℕ) (x : Word) {N n₂ : ℕ}
    (hN : N ≤ p₁.eval x.length + 2 * ((f x).length + 1) + n₂)
    (hn₂ : n₂ ≤ p₂.eval (f x).length) : N ≤ (compTime M₁ p₁ p₂).eval x.length := by
  have hlen := h₁.length_le x
  have h3 : p₂.eval (f x).length ≤
      p₂.eval (x.length + pushBound M₁.tm * p₁.eval x.length) := poly_eval_mono p₂ hlen
  simp only [compTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
  omega

/-- If `M₁` computes `f` and `M₂` decides `L`, both in polynomial time, the composite decides
`{x | f x ∈ L}` in polynomial time. -/
theorem Decider.comp_decides {M₁ M₂ : Decider} {f : Word → Word} {p₁ p₂ : Polynomial ℕ}
    {L : Lang} (h₁ : M₁.ComputesInTime f p₁) (h₂ : M₂.DecidesInTime L p₂) :
    (M₁.comp M₂).DecidesInTime {x | f x ∈ L} (compTime M₁ p₁ p₂) := by
  intro x
  obtain ⟨n₂, hn₂, c₂, hrun₂, hhalt₂, hacc₂⟩ := h₂ (f x)
  obtain ⟨N, hN, v₁, S₁, hrun⟩ := Decider.comp_run M₂ h₁ x hrun₂
  refine ⟨N, compTime_bound h₁ p₂ x hN hn₂, _, hrun, ?_, hacc₂⟩
  change Option.map _ c₂.l = none
  rw [hhalt₂]
  rfl

/-- If `M₁` computes `f` and `M₂` computes `g`, both in polynomial time, the composite
computes `g ∘ f` in polynomial time. -/
theorem Decider.comp_computes {M₁ M₂ : Decider} {f g : Word → Word} {p₁ p₂ : Polynomial ℕ}
    (h₁ : M₁.ComputesInTime f p₁) (h₂ : M₂.ComputesInTime g p₂) :
    (M₁.comp M₂).ComputesInTime (g ∘ f) (compTime M₁ p₁ p₂) := by
  intro x
  obtain ⟨n₂, hn₂, c₂, hrun₂, hhalt₂, hout₂⟩ := h₂ (f x)
  obtain ⟨N, hN, v₁, S₁, hrun⟩ := Decider.comp_run M₂ h₁ x hrun₂
  refine ⟨N, compTime_bound h₁ p₂ x hN hn₂, _, hrun, ?_, hout₂⟩
  change Option.map _ c₂.l = none
  rw [hhalt₂]
  rfl

/-- Polynomial-time computable functions are closed under composition. -/
theorem PolyTime.comp {f g : Word → Word} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime (g ∘ f) := by
  obtain ⟨M₁, p₁, h₁⟩ := hf
  obtain ⟨M₂, p₂, h₂⟩ := hg
  exact ⟨_, _, Decider.comp_computes h₁ h₂⟩

/-! ## Reductions and NP-hardness -/

/-- `L` reduces to `L'` by a polynomial-time many-one reduction. -/
def Reduces (L L' : Lang) : Prop :=
  ∃ f : Word → Word, PolyTime f ∧ ∀ x, x ∈ L ↔ f x ∈ L'

@[inherit_doc] infix:50 " ≤ₚ " => Reduces

theorem Reduces.refl (L : Lang) : L ≤ₚ L :=
  ⟨id, polyTime_id, fun _ => Iff.rfl⟩

theorem Reduces.trans {L₁ L₂ L₃ : Lang} (h₁ : L₁ ≤ₚ L₂) (h₂ : L₂ ≤ₚ L₃) : L₁ ≤ₚ L₃ := by
  obtain ⟨f, hf, hred₁⟩ := h₁
  obtain ⟨g, hg, hred₂⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun x => (hred₁ x).trans (hred₂ (f x))⟩

/-- P is closed downward under polynomial-time reductions. -/
theorem Reduces.inP {L L' : Lang} (h : L ≤ₚ L') (h' : InP L') : InP L := by
  obtain ⟨f, ⟨M₁, p₁, hf⟩, hred⟩ := h
  obtain ⟨M₂, p₂, hdec⟩ := h'
  have hL : L = {x | f x ∈ L'} := Set.ext hred
  rw [hL]
  exact ⟨_, _, Decider.comp_decides hf hdec⟩

/-- Every language in NP reduces to `L`. -/
def NPHard (L : Lang) : Prop := ∀ L' : Lang, InNP L' → L' ≤ₚ L

/-- `L` is in NP and every language in NP reduces to it. -/
def NPComplete (L : Lang) : Prop := InNP L ∧ NPHard L

/-- If one NP-hard language is in P, then `P = NP`. -/
theorem p_eq_np_of_npHard {L : Lang} (hL : NPHard L) (hP : InP L) : P = NP :=
  p_eq_np_iff.2 fun L' hL' => (hL L' hL').inP hP

/-- For an NP-complete language `L`, the conjecture is the single statement `L ∉ P`. -/
theorem NPComplete.pNeNP_iff {L : Lang} (hL : NPComplete L) : PNeNP ↔ ¬ InP L := by
  constructor
  · intro hne hP
    exact hne (p_eq_np_of_npHard hL.2 hP)
  · intro hnot heq
    exact hnot (heq ▸ hL.1 : L ∈ P)

/-- NP-hardness passes up along reductions. -/
theorem NPHard.of_reduces {L L' : Lang} (hL : NPHard L) (h : L ≤ₚ L') : NPHard L' :=
  fun L'' hL'' => (hL L'' hL'').trans h

/-- The usual way to show NP-completeness: reduce a known NP-complete language to a
language in NP. -/
theorem NPComplete.of_reduces {L L' : Lang} (hL : NPComplete L) (hNP : InNP L')
    (h : L ≤ₚ L') : NPComplete L' :=
  ⟨hNP, hL.2.of_reduces h⟩

/-- All NP-complete languages stand or fall together. -/
theorem NPComplete.inP_iff {L L' : Lang} (hL : NPComplete L) (hL' : NPComplete L') :
    InP L ↔ InP L' :=
  ⟨fun h => (hL.2 L' hL'.1).inP h, fun h => (hL'.2 L hL.1).inP h⟩

end PvsNP
