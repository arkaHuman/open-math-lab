import PvsNP.UnaryPadding

/-!
# Enumerating all binary strings by a unary index

The output stack holds a little-endian counter, omitting its leading one.
At index zero it is empty. To increment, replace the initial run of true
bits by false bits and flip the following bit. If no bit remains, append
a false bit in place of the implicit one. Each increment takes linear
time in the current output length.
-/

open Turing
namespace PvsNP.Advice
open Padding.Unary

namespace UnaryDecode

private def inc : Word → Word
  | [] => [false]
  | false :: w => true :: w
  | true :: w => false :: inc w

private theorem inc_length (w : Word) : (inc w).length ≤ w.length + 1 := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => cases b <;> simp [inc, ih]

private theorem odd (i : ℕ) :
    inc^[2*i+1] [] = false :: inc^[i] [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Function.iterate_succ_apply' inc i, inc, inc]

private theorem index (w : Word) :
    ∃ i : ℕ, i + 1 < 2^(w.length+1) ∧ inc^[i] [] = w := by
  induction w with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b w ih =>
    obtain ⟨i, hi, he⟩ := ih
    rw [List.length_cons, pow_succ]
    cases b
    · exact ⟨2*i+1, by omega, by rw [odd, he]⟩
    · exact ⟨2*i+1+1, by omega, by rw [Function.iterate_succ_apply', odd, he, inc]⟩

inductive Stack | input | output | tmp
  deriving DecidableEq, Fintype

inductive Phase | read | carry | restore
  deriving DecidableEq, Fintype

abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
abbrev Config := TM2.Cfg (fun _ : Stack => Bool) Phase (Option Bool)

private def go (p : Phase) : Stmt :=
  .load (fun _ => none) (.goto fun _ => p)

private def prog : Phase → Stmt
  | .read => .pop .input (fun _ o => o)
      (.branch (fun v => v.getD false) (go .carry) .halt)
  | .carry => .pop .output (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.push .tmp (fun _ => false) (go .carry))
        (.push .output Option.isSome (go .restore)))
  | .restore => .pop .tmp (fun _ o => o)
      (.branch Option.isSome (.push .output (fun _ => false) (go .restore)) (go .read))

private def machine : Decider where
  tm := {
    K := Stack
    Γ := fun _ => Bool
    k₀ := .input
    k₁ := .output
    Λ := Phase
    main := .read
    σ := Option Bool
    initialState := none
    m := prog }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private def cfg (p : Phase) (x y : Word) (k : ℕ) : Config :=
  ⟨some p, none, fun
    | .input => x
    | .output => y
    | .tmp => List.replicate k false⟩

private theorem initial (x : Word) : machine.init x = cfg .read x [] 0 := by
  unfold Decider.init cfg
  congr 1
  funext k
  change Stack at k
  cases k with
  | input => exact List.map_id _
  | _ => rfl

local macro "tick_decode" : tactic => `(tactic|
  (simp [runP, TM2.step, prog, cfg, TM2.stepAux, go, List.replicate_succ] <;>
    (funext k; cases k <;> simp [List.replicate_succ])))

private theorem restore (x y : Word) (k : ℕ) :
    runP prog (cfg .restore x y k) (k+1) =
      some (cfg .read x (List.replicate k false ++ y) 0) := by
  induction k generalizing y with
  | zero => tick_decode
  | succ k ih =>
    have hs : TM2.step prog (cfg .restore x y (k+1)) =
        some (cfg .restore x (false::y) k) := by tick_decode
    rw [runP_succ', hs, List.replicate_add, List.append_assoc]
    exact ih _

private theorem carry (x y : Word) (k : ℕ) :
    ∃ t ≤ 2*y.length + k + 2, runP prog (cfg .carry x y k) t =
      some (cfg .read x (List.replicate k false ++ inc y) 0) := by
  induction y generalizing k with
  | nil =>
    have hs : runP prog (cfg .carry x [] k) 1 = some (cfg .restore x [false] k) := by
      tick_decode
    exact ⟨1+(k+1), by simp; omega, runP_trans hs (restore x [false] k)⟩
  | cons b y ih =>
    cases b with
    | false =>
      have hs : runP prog (cfg .carry x (false::y) k) 1 =
          some (cfg .restore x (true::y) k) := by tick_decode
      exact ⟨1+(k+1), by omega, runP_trans hs (restore x (true::y) k)⟩
    | true =>
      have hs : runP prog (cfg .carry x (true::y) k) 1 =
          some (cfg .carry x y (k+1)) := by tick_decode
      obtain ⟨t, ht, hr⟩ := ih (k+1)
      rw [List.replicate_add, List.append_assoc] at hr
      exact ⟨1+t, by rw [List.length_cons]; omega, runP_trans hs hr⟩

private theorem read (x y : Word) (N : ℕ) (h : x.length + y.length ≤ N) :
    ∃ t ≤ x.length*(2*N+3)+1, ∃ d : Config,
      runP prog (cfg .read x y 0) t = some d ∧ d.l = none ∧
        d.stk .output = inc^[(cut x).1] y := by
  induction x generalizing y with
  | nil => exact ⟨1, by simp, _, rfl, rfl, rfl⟩
  | cons b x ih =>
    cases b with
    | false => exact ⟨1, by omega, _, rfl, rfl, rfl⟩
    | true =>
      have hs : runP prog (cfg .read (true::x) y 0) 1 =
          some (cfg .carry x y 0) := by tick_decode
      obtain ⟨a, ha, hr⟩ := carry x y 0
      rw [List.length_cons] at h
      obtain ⟨t, ht, d, hd, hl, ho⟩ := ih (inc y) (by have := inc_length y; omega)
      refine ⟨1+a+t, by rw [List.length_cons, Nat.succ_mul]; omega,
        d, runP_trans (runP_trans hs hr) hd, hl, ?_⟩
      exact ho

private theorem poly : PolyTime (fun x : Word => inc^[(cut x).1] []) := by
  refine ⟨machine, Polynomial.X * (2 * Polynomial.X + 3) + 1, fun x => ?_⟩
  obtain ⟨t, ht, d, hr, hl, ho⟩ := read x [] x.length (by simp)
  refine ⟨t, by simpa using ht, d, ?_, hl, ?_⟩
  · rw [run_eq_runP, initial]
    exact hr
  · exact ho.trans (List.map_id _).symm

end UnaryDecode

/-- Every binary witness of length n occurs at an index below 2^(n+1).
The same polynomial-time decoder works for all indices and all suffixes. -/
theorem unary_decode : ∃ f : Word → Word, PolyTime f ∧
    ∀ w : Word, ∃ i < 2^(w.length+1), ∀ x : Word, f (block i x) = w := by
  refine ⟨_, UnaryDecode.poly, fun w => ?_⟩
  obtain ⟨i, hi, he⟩ := UnaryDecode.index w
  exact ⟨i, by omega, fun x => by simpa only [cut_block] using he⟩

end PvsNP.Advice

#print axioms PvsNP.Advice.unary_decode
