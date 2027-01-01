import Mathlib.Computability.TuringMachine.Computable

/-!
# P and NP, stated on top of Mathlib's Turing machines

Machines are Mathlib's `Turing.FinTM2`: finitely many stacks, finitely many labels and
internal states, and a program of `Turing.TM2.Stmt` statements. One `step` runs the whole
statement attached to the current label. This model is polynomially equivalent to the
usual multi-tape Turing machine.

* `InP L`  : some machine halts on every input `x` within `p(|x|)` steps and its answer
  says whether `x ∈ L`.
* `InNP L` : some machine with an extra witness stack and polynomials `p`, `q` such that
  `x ∈ L` iff there is a witness `w` with `|w| ≤ q(|x|)` that the machine accepts within
  `p(|x|)` steps.
* `PNeNP`  : the proposition `P ≠ NP`. It is only *stated* here, not proved.
-/

open Turing

namespace PvsNP

/-- Binary words. -/
abbrev Word := List Bool

/-- Languages over the binary alphabet. -/
abbrev Lang := Set Word

/-- Configurations of a machine, as a plain `TM2.Cfg`. -/
abbrev Cfg (tm : FinTM2) := TM2.Cfg tm.Γ tm.Λ tm.σ

/-- The configuration after exactly `n` steps (`none` if the machine halted earlier). -/
def run (tm : FinTM2) (c : Cfg tm) : ℕ → Option (Cfg tm)
  | 0 => some c
  | n + 1 => (run tm c n).bind (TM2.step tm.m)

/-- A halted configuration has no successor, so `run` is `none` from then on. -/
theorem run_eq_none_of_halted {tm : FinTM2} {c d : Cfg tm} {n : ℕ}
    (h : run tm c n = some d) (hd : d.l = none) (k : ℕ) : run tm c (n + k + 1) = none := by
  induction k with
  | zero =>
    obtain ⟨l, v, S⟩ := d
    subst hd
    simp [run, h]
  | succ k ih =>
    change (run tm c (n + k + 1)).bind _ = none
    rw [ih]
    rfl

/-- The halting time and halting configuration are unique. -/
theorem halted_unique {tm : FinTM2} {c d d' : Cfg tm} {n n' : ℕ}
    (h : run tm c n = some d) (hd : d.l = none)
    (h' : run tm c n' = some d') (hd' : d'.l = none) : n = n' ∧ d = d' := by
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [run_eq_none_of_halted h hd k] at h'
    cases h'
  · rw [h] at h'
    exact ⟨rfl, Option.some.inj h'⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [run_eq_none_of_halted h' hd' k] at h
    cases h

/-! ## Deterministic polynomial time -/

/-- A machine whose input and output alphabets are identified with `Bool`. -/
structure Decider where
  /-- the underlying machine -/
  tm : FinTM2
  /-- the input alphabet is `Bool` -/
  inEquiv : tm.Γ tm.k₀ ≃ Bool
  /-- the output alphabet is `Bool` -/
  outEquiv : tm.Γ tm.k₁ ≃ Bool

/-- Start configuration: `x` on the input stack, every other stack empty. -/
def Decider.init (M : Decider) (x : Word) : Cfg M.tm :=
  letI := M.tm.kDecidableEq
  { l := some M.tm.main
    var := M.tm.initialState
    stk := Function.update (fun _ => []) M.tm.k₀ (x.map M.inEquiv.symm) }

/-- `M` decides `L` in time `p`: on every input it halts within `p(|x|)` steps, and the top
of the output stack is `true` exactly when `x ∈ L`. -/
def Decider.DecidesInTime (M : Decider) (L : Lang) (p : Polynomial ℕ) : Prop :=
  ∀ x : Word, ∃ n ≤ p.eval x.length, ∃ c : Cfg M.tm,
    run M.tm (M.init x) n = some c ∧ c.l = none ∧
      (x ∈ L ↔ (c.stk M.tm.k₁).head? = some (M.outEquiv.symm true))

/-- `L` is decidable in deterministic polynomial time. -/
def InP (L : Lang) : Prop :=
  ∃ (M : Decider) (p : Polynomial ℕ), M.DecidesInTime L p

/-! ## Nondeterministic polynomial time, via verifiers -/

/-- A machine with a second read-in stack `kw` holding a witness. -/
structure Verifier where
  /-- the underlying machine -/
  tm : FinTM2
  /-- the stack on which the witness is supplied -/
  kw : tm.K
  /-- the witness stack is not the input stack -/
  kw_ne : kw ≠ tm.k₀
  /-- the input alphabet is `Bool` -/
  inEquiv : tm.Γ tm.k₀ ≃ Bool
  /-- the witness alphabet is `Bool` -/
  witEquiv : tm.Γ kw ≃ Bool
  /-- the output alphabet is `Bool` -/
  outEquiv : tm.Γ tm.k₁ ≃ Bool

/-- Start configuration: `x` on the input stack, `w` on the witness stack, the rest empty. -/
def Verifier.init (V : Verifier) (x w : Word) : Cfg V.tm :=
  letI := V.tm.kDecidableEq
  { l := some V.tm.main
    var := V.tm.initialState
    stk := Function.update (Function.update (fun _ => []) V.kw (w.map V.witEquiv.symm))
      V.tm.k₀ (x.map V.inEquiv.symm) }

/-- `V` accepts `(x, w)` within `T` steps: it halts by then with `true` on top of the
output stack. -/
def Verifier.AcceptsInTime (V : Verifier) (x w : Word) (T : ℕ) : Prop :=
  ∃ n ≤ T, ∃ c : Cfg V.tm,
    run V.tm (V.init x w) n = some c ∧ c.l = none ∧
      (c.stk V.tm.k₁).head? = some (V.outEquiv.symm true)

/-- `L` has a polynomial-time verifier with polynomially bounded witnesses. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Verifier) (p q : Polynomial ℕ), ∀ x : Word,
    x ∈ L ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧ V.AcceptsInTime x w (p.eval x.length)

/-- The class P. -/
def P : Set Lang := {L | InP L}

/-- The class NP. -/
def NP : Set Lang := {L | InNP L}

/-- The conjecture. This is a statement, not a theorem: nothing in this project proves it. -/
def PNeNP : Prop := P ≠ NP

end PvsNP
