import PvsNP.Packing
import PvsNP.UniformDiagonal
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Producing two unary polynomial clocks on a stack machine

Use Horner induction. Adding a fixed constant only prepends true bits.
Multiplying the first clock by the length of the original word uses a
fixed transducer with six binary stacks. It can skip an existing second
clock, so the same construction handles both polynomial evaluations.
-/

open Turing
namespace PvsNP.Padding
namespace Unary

def block (a : ℕ) (x : Word) := List.replicate a true ++ false :: x

/-- Treat end of input as a terminator on malformed words. -/
def cut : Word → ℕ × Word
  | [] => (0, [])
  | false :: x => (0, x)
  | true :: x => ((cut x).1+1, (cut x).2)

@[simp] theorem cut_block (a : ℕ) (x : Word) : cut (block a x) = (a,x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show block (a+1) x = true :: block a x by simp [block, List.replicate_succ]]
    simp [cut, ih]

theorem cut_le (x : Word) : (cut x).1 ≤ x.length ∧ (cut x).2.length ≤ x.length := by
  induction x with
  | nil => simp [cut]
  | cons z x ih => cases z <;> simp [cut]; omega

def lower (skip : Bool) (x : Word) : ℕ × Word := if skip then cut x else (0,x)
def restore (skip : Bool) (b : ℕ) (x : Word) : Word := if skip then block b x else x

def multiply (skip : Bool) (w : Word) : Word :=
  let a := (cut w).1
  let r := lower skip (cut w).2
  block (a * r.2.length) (restore skip r.1 r.2)

theorem multiply_block (skip : Bool) (a b : ℕ) (x : Word) :
    multiply skip (block a (restore skip b x)) = block (a * x.length) (restore skip b x) := by
  cases skip <;> simp [multiply, lower, restore]

inductive Bin
  | io | tmp | factor | saved | spare | product
  deriving DecidableEq, Fintype

inductive Phase
  | readA | readB | scan | copy | reset | putX | putB | putA
  deriving DecidableEq, Fintype

abbrev St := TM2.Stmt (fun _ : Bin => Bool) Phase (Option Bool)
abbrev Cfg := TM2.Cfg (fun _ : Bin => Bool) Phase (Option Bool)

def jump (l : Phase) : St := .load (fun _ => none) (.goto fun _ => l)
def send (k : Bin) (q : St) : St := .push k (fun _ => true) q
def delim (l : Phase) : St := .push .io (fun _ => false) (jump l)

def prog (skip : Bool) : Phase → St
  | .readA => .pop .io (fun _ z => z) (.branch (fun z => z.getD false)
      (send .factor (jump .readA)) (jump (if skip then .readB else .scan)))
  | .readB => .pop .io (fun _ z => z) (.branch (fun z => z.getD false)
      (send .saved (jump .readB)) (jump .scan))
  | .scan => .pop .io (fun _ z => z) (.branch Option.isSome
      (.push .tmp (fun z => z.getD false) (jump .copy)) (jump .putX))
  | .copy => .pop .factor (fun _ z => z) (.branch Option.isSome
      (send .spare (send .product (jump .copy))) (jump .reset))
  | .reset => .pop .spare (fun _ z => z) (.branch Option.isSome
      (send .factor (jump .reset)) (jump .scan))
  | .putX => .pop .tmp (fun _ z => z) (.branch Option.isSome
      (.push .io (fun z => z.getD false) (jump .putX))
      (delim (if skip then .putB else .putA)))
  | .putB => .pop .saved (fun _ z => z) (.branch Option.isSome
      (send .io (jump .putB)) (delim .putA))
  | .putA => .pop .product (fun _ z => z) (.branch Option.isSome
      (send .io (jump .putA)) .halt)

def state (l : Option Phase) (x y : Word) (a b t p : ℕ) : Cfg :=
  ⟨l, none, fun
    | .io => x
    | .tmp => y
    | .factor => List.replicate a true
    | .saved => List.replicate b true
    | .spare => List.replicate t true
    | .product => List.replicate p true⟩

variable (skip : Bool)

def mulMachine : Decider where
  tm := {
    K := Bin
    k₀ := .io
    k₁ := .io
    Γ := fun _ => Bool
    Λ := Phase
    main := .readA
    σ := Option Bool
    initialState := none
    m := prog skip }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

theorem mul_init (x : Word) :
    (mulMachine skip).init x = state (some .readA) x [] 0 0 0 0 := by
  simp only [Decider.init, mulMachine, state, Equiv.refl_symm]
  congr 1
  funext j
  cases j
  · exact List.map_id x
  all_goals rfl

local macro "tick_lemma" : tactic => `(tactic|
  (simp [runP, TM2.step, prog, TM2.stepAux, send, jump, delim, state, cut] <;>
    (funext j; cases j <;> simp [List.replicate_succ])))

theorem readA (x : Word) (a : ℕ) :
    runP (prog skip) (state (some .readA) x [] a 0 0 0) ((cut x).1+1) =
      some (state (some (if skip then .readB else .scan)) (cut x).2 []
        ((cut x).1+a) 0 0 0) := by
  induction x generalizing a with
  | nil => tick_lemma
  | cons z x ih =>
    cases z with
    | false => tick_lemma
    | true =>
      simp only [cut, Nat.add_assoc, Nat.add_comm 1 a]
      rw [← Nat.add_assoc, runP_succ']
      have h : TM2.step (prog skip) (state (some .readA) (true :: x) [] a 0 0 0) =
          some (state (some .readA) x [] (a+1) 0 0 0) := by
        tick_lemma
      rw [h]
      exact ih _

theorem readB (x : Word) (a b : ℕ) :
    runP (prog skip) (state (some .readB) x [] a b 0 0) ((cut x).1+1) =
      some (state (some .scan) (cut x).2 [] a ((cut x).1+b) 0 0) := by
  induction x generalizing b with
  | nil => tick_lemma
  | cons z x ih =>
    cases z with
    | false => tick_lemma
    | true =>
      simp only [cut, Nat.add_assoc, Nat.add_comm 1 b]
      rw [← Nat.add_assoc, runP_succ']
      have h : TM2.step (prog skip) (state (some .readB) (true :: x) [] a b 0 0) =
          some (state (some .readB) x [] a (b+1) 0 0) := by tick_lemma
      rw [h]
      exact ih _

theorem readBoth (x : Word) :
    let r := lower skip (cut x).2
    ∃ N ≤ 2 * (x.length + 1),
      runP (prog skip) (state (some .readA) x [] 0 0 0 0) N =
        some (state (some .scan) r.2 [] (cut x).1 r.1 0 0) := by
  have h := cut_le x
  have h' := cut_le (cut x).2
  cases skip
  · exact ⟨(cut x).1+1, by omega, readA false x 0⟩
  · exact ⟨(cut x).1+1 + ((cut (cut x).2).1+1), by omega,
      runP_trans (readA true x 0) (readB true _ _ 0)⟩

theorem copy (x y : Word) (a b t p : ℕ) :
    runP (prog skip) (state (some .copy) x y a b t p) (a+1) =
      some (state (some .reset) x y 0 b (t+a) (p+a)) := by
  induction a generalizing t p with
  | zero => tick_lemma
  | succ a ih =>
    have h : TM2.step (prog skip) (state (some .copy) x y (a+1) b t p) =
        some (state (some .copy) x y a b (t+1) (p+1)) := by tick_lemma
    rw [runP_succ', h]
    simpa only [Option.bind_some, Nat.add_right_comm t 1 a, Nat.add_right_comm p 1 a,
      Nat.add_assoc] using ih (t+1) (p+1)

theorem reset (x y : Word) (a b t p : ℕ) :
    runP (prog skip) (state (some .reset) x y a b t p) (t+1) =
      some (state (some .scan) x y (a+t) b 0 p) := by
  induction t generalizing a with
  | zero => tick_lemma
  | succ t ih =>
    have h : TM2.step (prog skip) (state (some .reset) x y a b (t+1) p) =
        some (state (some .reset) x y (a+1) b t p) := by tick_lemma
    rw [runP_succ', h]
    simpa only [Option.bind_some, Nat.add_right_comm a 1 t, Nat.add_assoc] using ih (a+1)

theorem scan (x y : Word) (a b p : ℕ) :
    runP (prog skip) (state (some .scan) x y a b 0 p) (x.length * (2*a+3)+1) =
      some (state (some .putX) [] (x.reverse ++ y) a b 0 (p + a*x.length)) := by
  induction x generalizing y p with
  | nil => tick_lemma
  | cons z x ih =>
    have h : runP (prog skip) (state (some .scan) (z::x) y a b 0 p) 1 =
        some (state (some .copy) x (z::y) a b 0 p) := by tick_lemma
    have hf := copy skip x (z::y) a b 0 p
    have hr := reset skip x (z::y) 0 b a (p+a)
    rw [zero_add] at hf hr
    have hall := runP_trans (runP_trans (runP_trans h hf) hr) (ih (z::y) (p+a))
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show (x.length + 1) * (2*a+3)+1 = 1+(a+1)+(a+1)+(x.length * (2*a+3)+1) by ring,
      show p + a*(x.length + 1) = p+a+a*x.length by ring]
    exact hall

theorem putX (x y : Word) (a b p : ℕ) :
    runP (prog skip) (state (some .putX) x y a b 0 p) (y.length+1) =
      some (state (some (if skip then .putB else .putA)) (false :: (y.reverse ++ x)) [] a b 0 p) := by
  induction y generalizing x with
  | nil => tick_lemma
  | cons z y ih =>
    have h : TM2.step (prog skip) (state (some .putX) x (z::y) a b 0 p) =
        some (state (some .putX) (z::x) y a b 0 p) := by tick_lemma
    rw [List.length_cons, runP_succ', h, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih _

theorem putB (x : Word) (a b p : ℕ) :
    runP (prog skip) (state (some .putB) x [] a b 0 p) (b+1) =
      some (state (some .putA) (false :: (List.replicate b true ++ x)) [] a 0 0 p) := by
  induction b generalizing x with
  | zero => tick_lemma
  | succ b ih =>
    have h : TM2.step (prog skip) (state (some .putB) x [] a (b+1) 0 p) =
        some (state (some .putB) (true::x) [] a b 0 p) := by tick_lemma
    rw [runP_succ', h, List.replicate_add, List.append_assoc]
    exact ih _

theorem putA (x : Word) (a p : ℕ) :
    runP (prog skip) (state (some .putA) x [] a 0 0 p) (p+1) =
      some (state none (List.replicate p true ++ x) [] a 0 0 0) := by
  induction p generalizing x with
  | zero => tick_lemma
  | succ p ih =>
    have h : TM2.step (prog skip) (state (some .putA) x [] a 0 0 (p+1)) =
        some (state (some .putA) (true::x) [] a 0 0 p) := by tick_lemma
    rw [runP_succ', h, List.replicate_add, List.append_assoc]
    exact ih _

theorem putBoth (x : Word) (a b p : ℕ) (hb : skip = false → b = 0) :
    ∃ N ≤ b+1+(p+1),
      runP (prog skip) (state (some (if skip then .putB else .putA)) (false :: x) [] a b 0 p) N =
        some (state none (block p (restore skip b x)) [] a 0 0 0) := by
  cases skip
  · rw [hb rfl]
    exact ⟨p+1, by omega, putA false (false :: x) a p⟩
  · exact ⟨_, le_rfl, runP_trans (putB true (false :: x) a b p) (putA true _ a p)⟩

/-- For each data bit, transfer the entire factor to a temporary stack
and restore it. Each transferred bit adds one true bit to the product. -/
theorem mul_poly : PolyTime (multiply skip) := by
  refine ⟨mulMachine skip, 3 * Polynomial.X ^ 2 + 7 * Polynomial.X + 6, fun w => ?_⟩
  let a := (cut w).1
  let r := lower skip (cut w).2
  let x := r.2
  let b := r.1
  have ha : a ≤ w.length := (cut_le w).1
  have hb : b ≤ w.length := by
    have hw := (cut_le w).2
    have h := (cut_le (cut w).2).1
    unfold b r lower
    split <;> simp
    omega
  have hx : x.length ≤ w.length := by
    have hw := (cut_le w).2
    have h := (cut_le (cut w).2).2
    unfold x r lower
    split <;> simp <;> omega
  have hzero : skip = false → b = 0 := by
    intro h
    simp [b, r, lower, h]
  obtain ⟨u, hu, hr⟩ := readBoth skip w
  have hs := scan skip x [] a b 0
  rw [List.append_nil, zero_add] at hs
  have ho := putX skip [] x.reverse a b (a*x.length)
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at ho
  obtain ⟨v, hv, hf⟩ := putBoth skip x a b (a*x.length) hzero
  have hm := runP_trans (runP_trans (runP_trans hr hs) ho) hf
  refine ⟨u + (x.length*(2*a+3)+1) + (x.length+1) + v, ?_,
    state none (multiply skip w) [] a 0 0 0, ?_, rfl, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]
    nlinarith [Nat.mul_le_mul ha hx]
  · rw [run_eq_runP, mul_init]
    exact hm
  · exact (List.map_id _).symm

open UniformDiagonal

theorem evaluate (p : Polynomial ℕ) (g : Word → ℕ)
    (hg : PolyTime (fun x => restore skip (g x) x)) :
    PolyTime (fun x => block (p.eval x.length) (restore skip (g x) x)) := by
  induction p using Polynomial.recOnHorner with
  | M0 =>
    simp only [Polynomial.eval_zero]
    exact (polyTime_prepend [false]).comp hg
  | MC p c _ _ ih =>
    have h := (polyTime_prepend (List.replicate c true)).comp ih
    convert h using 1
    funext x
    rw [Polynomial.eval_add, Polynomial.eval_C, Nat.add_comm]
    simp only [Function.comp_apply, block, List.replicate_add, List.append_assoc]
  | MX p _ ih =>
    have h := (mul_poly skip).comp ih
    convert h using 1
    funext x
    rw [Function.comp_apply, multiply_block, Polynomial.eval_mul, Polynomial.eval_X]

end Unary

/-- Compute both requested budgets, retaining the original input verbatim. -/
theorem compute (p q : Polynomial ℕ) :
    PolyTime (fun x => pack x (p.eval x.length) (q.eval x.length)) := by
  have hq := Unary.evaluate false q (fun _ => 0) polyTime_id
  have hp := Unary.evaluate true p (fun x => q.eval x.length) hq
  simpa [pack, Unary.block, Unary.restore, List.append_assoc] using hp

end PvsNP.Padding
