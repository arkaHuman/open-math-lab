import PvsNP.Reduction

/-!
# Shared interfaces for linear-time verification with unary budgets

The first block gives the time allowance, the second the largest legal
witness length. Both are delimited by false. The rest is the original input.
-/

open Turing

namespace PvsNP.Padding

def pack (x : Word) (a b : ℕ) : Word :=
  List.replicate a true ++ [false] ++ List.replicate b true ++ [false] ++ x

@[simp] theorem length_pack (x : Word) (a b : ℕ) :
    (pack x a b).length = a + b + x.length + 2 := by
  simp [pack]
  omega

variable (V : Verifier)

abbrev Key := V.tm.K ⊕ Bool
abbrev Label := V.tm.Λ ⊕ Fin 3
abbrev Reg := V.tm.σ × Option Bool
abbrev Alphabet : Key V → Type := Sum.elim V.tm.Γ (fun _ => Bool)
abbrev Instr := TM2.Stmt (Alphabet V) (Label V) (Reg V)
abbrev Config := TM2.Cfg (Alphabet V) (Label V) (Reg V)

def program (p : Fin 3 → Instr V) (m : V.tm.Λ → Instr V) : Label V → Instr V :=
  Sum.elim m p

def reject : Instr V :=
  .push (.inl V.tm.k₁) (fun _ => V.outEquiv.symm false) .halt

def wrap (a : ℕ) (c : Cfg V.tm) : Config V :=
  { l := c.l.map Sum.inl
    var := (c.var, none)
    stk := fun
      | .inl k => c.stk k
      | .inr false => List.replicate a true
      | .inr true => [] }

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

def machine (p : Fin 3 → Instr V) (m : V.tm.Λ → Instr V) : Verifier where
  tm := {
    K := Key V
    k₀ := .inl V.tm.k₀
    k₁ := .inl V.tm.k₁
    Γ := Alphabet V
    Γk₀Fin := V.tm.Γk₀Fin
    Λ := Label V
    main := .inr 0
    σ := Reg V
    initialState := (V.tm.initialState, none)
    m := program V p m }
  kw := .inl V.kw
  kw_ne := fun h => V.kw_ne (Sum.inl.inj h)
  inEquiv := V.inEquiv
  witEquiv := V.witEquiv
  outEquiv := V.outEquiv

def Accept (p : Fin 3 → Instr V) (m : V.tm.Λ → Instr V) (c : Config V) (t : ℕ) : Prop :=
  ∃ i ≤ t, ∃ d, runP (program V p m) c i = some d ∧ d.l = none ∧
    (d.stk (.inl V.tm.k₁)).head? = some (V.outEquiv.symm true)

end PvsNP.Padding
