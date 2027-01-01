import PvsNP.Tape
import PvsNP.Reduction

/-!
# A verifier for the tape language

A fixed TM2 statement reads one three-bit instruction and executes it in a single
step. A final step reports the answer. A partial instruction at EOF is rejected.
The clock is input length plus one, and the witness budget is input length.
-/

open Turing

namespace PvsNP.Tape

private theorem bounded_iff (V : Verifier) (x w : Word) {n t : ℕ} (hn : n ≤ t)
    {c : Cfg V.tm} (hr : run V.tm (V.init x w) n = some c) (hh : c.l = none) :
    V.AcceptsInTime x w t ↔ (c.stk V.tm.k₁).head? = some (V.outEquiv.symm true) := by
  constructor
  · rintro ⟨m, _, d, hd, hh', hout⟩
    obtain ⟨_, rfl⟩ := halted_unique hd hh' hr hh
    exact hout
  · exact fun hout => ⟨n, hn, c, hr, hh, hout⟩

namespace Runner

inductive Port | input | witness | left | right
  deriving DecidableEq, Fintype

abbrev Reg := Bool × Option Bool
abbrev Stmt := TM2.Stmt (fun _ : Port => Bool) Unit Reg
abbrev Config := TM2.Cfg (fun _ : Port => Bool) Unit Reg

/-- The second register is a temporary buffer. Clear it before fetching again. -/
def nextOp : Stmt := .load (fun v => (v.1, none)) (.goto fun _ => ())

def execute : Op → Stmt
  | .data b => .push .left (fun _ => b) nextOp
  | .guess => .pop .witness (fun v b => (v.1, b))
      (.push .left (fun v => v.2.getD false) nextOp)
  | .move => .pop .left (fun v b => (v.1, b))
      (.push .right (fun v => v.2.getD false) nextOp)
  | .back => .pop .right (fun v b => (v.1, b))
      (.push .left (fun v => v.2.getD false) nextOp)
  | .save => .peek .left (fun v b => (b.getD false, v.2)) nextOp
  | .nand => .peek .left (fun v b => (!(v.1 && b.getD false), v.2)) nextOp
  | .commit => .push .left (fun v => v.1) nextOp

def decode : Bool → Bool → Bool → Op
  | false, false, b => .data b
  | false, true, false => .guess
  | false, true, true => .move
  | true, false, false => .back
  | true, false, true => .save
  | true, true, false => .nand
  | true, true, true => .commit

def readBit (stop : Stmt) (cont : Bool → Stmt) : Stmt :=
  .pop .input (fun v b => (v.1, b))
    (.branch (fun v => v.2.isSome)
      (.branch (fun v => v.2.getD false) (cont true) (cont false)) stop)

def reject : Stmt := .push .left (fun _ => false) .halt

def report : Stmt :=
  .peek .left (fun v b => (v.1, b)) (.push .left (fun v => v.2.getD false) .halt)

def fetch : Stmt :=
  readBit report fun a => readBit reject fun b => readBit reject fun c => execute (decode a b c)

def store (x : Word) (s : State) : Port → Word
  | .input => x
  | .witness => s.wit
  | .left => s.left
  | .right => s.right

def running (x : Word) (s : State) : Config := ⟨some (), (s.reg, none), store x s⟩

theorem readBit_cons (stop : Stmt) (cont : Bool → Stmt) (a : Bool) (x : Word)
    (s : State) (buf : Option Bool) :
    TM2.stepAux (readBit stop cont) (s.reg, buf) (store (a :: x) s) =
      TM2.stepAux (cont a) (s.reg, some a) (store x s) := by
  have h : Function.update (store (a :: x) s) .input x = store x s := by
    funext k
    cases k <;> rfl
  cases a <;> exact congrArg _ h

theorem execute_correct (o : Op) (x : Word) (s : State) (buf : Option Bool) :
    TM2.stepAux (execute o) (s.reg, buf) (store x s) = running x (step s o) := by
  cases o <;> simp only [execute, nextOp, TM2.stepAux, running] <;>
    congr 1 <;> funext k <;> cases k <;> rfl

theorem fetch_correct (o : Op) (x : Word) (s : State) :
    TM2.stepAux fetch (s.reg, none) (store (o.bits ++ x) s) =
      running x (step s o) := by
  have triple (a b c : Bool) :
      TM2.stepAux fetch (s.reg, none) (store (a :: b :: c :: x) s) =
        running x (step s (decode a b c)) := by
    rw [fetch, readBit_cons, readBit_cons, readBit_cons, execute_correct]
  cases o with
  | data b => exact triple false false b
  | guess => exact triple false true false
  | move => exact triple false true true
  | back => exact triple true false false
  | save => exact triple true false true
  | nand => exact triple true true false
  | commit => exact triple true true true

def verifier : Verifier where
  tm := {
    K := Port
    Γ := fun _ => Bool
    k₀ := .input
    k₁ := .left
    Λ := Unit
    main := ()
    σ := Reg
    initialState := (false, none)
    m := fun _ => fetch }
  kw := .witness
  kw_ne := by intro h; cases h
  inEquiv := Equiv.refl Bool
  witEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

theorem initial (x w : Word) : verifier.init x w = running x (start w) := by
  unfold Verifier.init running
  congr 1
  funext k
  change Port at k
  cases k with
  | input => exact List.map_id x
  | witness => exact List.map_id w
  | left | right => rfl

def finished (s : State) : Config :=
  ⟨none, (s.reg, s.left.head?), store [] {s with left := top s :: s.left}⟩

theorem report_correct (s : State) :
    TM2.stepAux fetch (s.reg, none) (store [] s) = finished s := by
  change (⟨none, (s.reg, s.left.head?),
    Function.update (Function.update (store [] s) .input []) .left (top s :: s.left)⟩ :
      Config) = finished s
  unfold finished
  congr 1
  funext k
  cases k <;> rfl

theorem run_program (p : List Op) (s : State) :
    runP (fun _ : Unit => fetch) (running (encode p) s) (p.length + 1) =
      some (finished (runOps p s)) := by
  induction p generalizing s with
  | nil => exact congrArg some (report_correct s)
  | cons o p ih =>
    have hs : TM2.step (fun _ : Unit => fetch) (running (encode (o :: p)) s) =
        some (running (encode p) (step s o)) :=
      congrArg some (fetch_correct o (encode p) s)
    rw [List.length_cons, runP_succ', hs]
    exact ih (step s o)

/-- Reading all instructions and reporting the final answer takes exactly
one plus the number of instructions, including the empty program. -/
theorem exact_run (p : List Op) (w : Word) :
    run verifier.tm (verifier.init (encode p) w) (p.length + 1) =
      some (finished (runOps p (start w))) := by
  rw [run_eq_runP, initial]
  exact run_program p (start w)

theorem accepts_iff (p : List Op) (w : Word) :
    verifier.AcceptsInTime (encode p) w ((encode p).length + 1) ↔ result p w = true := by
  rw [bounded_iff verifier (encode p) w (by rw [length_encode]; omega) (exact_run p w) rfl]
  exact Option.some.injEq _ _ |>.to_iff

end Runner

/-- One fixed language on all binary words, with the witness budget equal to
the input length. The machine rejects a partial opcode at the end of a word. -/
def language : Lang := {x | ∃ w : Word, w.length ≤ x.length ∧
  Runner.verifier.AcceptsInTime x w (x.length + 1)}

theorem tape_inNP : InNP language := by
  refine ⟨Runner.verifier, Polynomial.X + 1, Polynomial.X, fun x => ?_⟩
  simp only [language, Set.mem_ofPred_eq, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_add]

theorem accepts_program (p : List Op) : encode p ∈ language ↔
    ∃ w : Word, w.length ≤ (encode p).length ∧ result p w = true := by
  simp only [language, Set.mem_ofPred_eq, Runner.accepts_iff]

end PvsNP.Tape
