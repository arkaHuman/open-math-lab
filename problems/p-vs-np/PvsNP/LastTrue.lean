import PvsNP.LowerBound

/-!
# The matching upper bound

`lastTrue` is decided in exactly `n + 1` steps by a machine that pops its input one symbol
per step and remembers the last symbol it saw. With `lastTrue_lower_bound` this pins the
time complexity of `lastTrue` down to linear, with nothing assumed.
-/

open Turing

namespace PvsNP

/-- `run` unfolded at the first step instead of the last. -/
theorem run_succ' (tm : FinTM2) (c : Cfg tm) (n : ℕ) :
    run tm c (n + 1) = (TM2.step tm.m c).bind (fun c' => run tm c' n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    change (run tm c (n + 1)).bind _ = _
    rw [ih, Option.bind_assoc]
    rfl

/-- Pop the input one symbol per step, remembering the symbol; when the input is empty,
push the remembered symbol to the output and halt. -/
def scanTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (false, false)
  m := fun _ =>
    .pop false (fun v o => match o with
        | some b => (b, false)
        | none => (v.1, true))
      (.branch (fun v => v.2) (.push true (fun v => v.1) .halt) (.goto fun _ => ()))

theorem scan_update_true (S : ∀ k, List (scanTM.Γ k)) (w : List (scanTM.Γ false)) :
    Function.update S false w true = S true :=
  Function.update_of_ne (β := fun k => List (scanTM.Γ k)) (a := true) (a' := false)
    (by intro h; cases h) w S

/-- Loop invariant: started with `x` on the input stack, an empty output stack and `b`
remembered, the machine halts after `|x| + 1` steps with the last symbol of `x` (or `b`, if
`x` is empty) as its output. -/
theorem scan_run (x : List Bool) (b : Bool) (S : ∀ k, List (scanTM.Γ k))
    (hi : S false = x) (ho : S true = []) :
    ∃ c : Cfg scanTM, run scanTM ⟨some (), (b, false), S⟩ (x.length + 1) = some c ∧
      c.l = none ∧ (c.stk true : List Bool) = [x.getLastD b] := by
  induction x generalizing b S with
  | nil =>
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [scanTM, TM2.stepAux, hi]
    · simp [scanTM, TM2.stepAux, hi]
      exact (Function.update_self (β := fun k => List (scanTM.Γ k)) true _ _).trans
        (congrArg (b :: ·) ((scan_update_true S []).trans ho))
  | cons a x ih =>
    have hstep : TM2.step scanTM.m (⟨some (), (b, false), S⟩ : Cfg scanTM) =
        some ⟨some (), (a, false), Function.update S false x⟩ := by
      simp [scanTM, TM2.step, TM2.stepAux, hi]
    rw [List.length_cons, run_succ', hstep]
    obtain ⟨c, hrun, hhalt, hout⟩ := ih a (Function.update S false x)
      (Function.update_self (β := fun k => List (scanTM.Γ k)) false x S)
      ((scan_update_true S x).trans ho)
    exact ⟨c, hrun, hhalt, by rw [hout, List.getLastD_cons]⟩

/-- The scanning machine as a decider. -/
def scanDecider : Decider where
  tm := scanTM
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

/-- `lastTrue` is in P; the machine takes `n + 1` steps on inputs of length `n`. -/
theorem inP_lastTrue : InP lastTrue := by
  refine ⟨scanDecider, Polynomial.X + 1, fun x => ?_⟩
  have h0 : (scanDecider.init x).stk false = x :=
    (Function.update_self (β := fun k => List (scanTM.Γ k)) false
      (x.map (Equiv.refl Bool).symm) (fun _ => [])).trans (List.map_id x)
  have h1 : (scanDecider.init x).stk true = [] :=
    scan_update_true (fun _ => []) (x.map (Equiv.refl Bool).symm)
  obtain ⟨c, hrun, hhalt, hout⟩ := scan_run x false (scanDecider.init x).stk h0 h1
  refine ⟨x.length + 1, by simp, c, hrun, hhalt, ?_⟩
  have key : x.getLast? = some true ↔ x.getLastD false = true := by
    rw [List.getLastD_eq_getLast?]
    cases x.getLast? <;> simp
  change x.getLast? = some true ↔ List.head? (c.stk true : List Bool) = some true
  rw [hout, key]
  exact ⟨fun h => congrArg some h, fun h => Option.some.inj h⟩

end PvsNP
