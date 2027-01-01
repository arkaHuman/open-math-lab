import PvsNP.UnaryPadding
import PvsNP.PolyPair

/-!
# Removing and restoring a unary prefix in polynomial time

To prefix a computed value by the original count, first mark every
input bit and append the computed value. Count leading true payloads,
discard all remaining marked pairs, then restore the count in unary.
-/

open Turing

namespace PvsNP.Padding.Unary
open UniformDiagonal

private def cutStmt : OneStmt :=
  .pop () (fun _ o => o) (.branch (fun o => o.getD false) (.goto fun _ => ()) .halt)

private theorem cut_run (x : Word) (u : Option Bool) :
    ∃ b : Option Bool,
      runP (fun _ => cutStmt) ⟨some (), u, fun _ => x⟩ ((cut x).1+1) =
        some ⟨none, b, fun _ => (cut x).2⟩ := by
  induction x generalizing u with
  | nil => exact ⟨none, rfl⟩
  | cons b x ih =>
    cases b with
    | false => exact ⟨some false, rfl⟩
    | true =>
      obtain ⟨v,h⟩ := ih (some true)
      refine ⟨v, ?_⟩
      rw [cut, runP_succ']
      exact h

theorem cut_poly : PolyTime (fun x : Word => (cut x).2) := by
  refine ⟨transducer cutStmt, Polynomial.X + 1, fun x => ?_⟩
  obtain ⟨b,h⟩ := cut_run x none
  refine ⟨(cut x).1+1, ?_, ⟨none, b, fun _ => (cut x).2⟩, ?_, rfl, (List.map_id _).symm⟩
  · simpa using (cut_le x).1
  · rw [transducer_init, run_eq_runP]
    exact h

private def split : Word → Word × Word
  | [] => ([], [])
  | false :: x => ([], x)
  | [true] => ([], [])
  | true :: b :: x => (b :: (split x).1, (split x).2)

private theorem split_join (x y : Word) : split (joinWords x y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [show joinWords (b::x) y = true :: b :: joinWords x y by simp [joinWords], split, ih]

private def trimProg : Phase → St
  | .readA => .pop .io (fun _ z => z) (.branch (fun z => z.getD false)
      (.pop .io (fun _ z => z) (.branch (fun z => z.getD false)
        (send .product (jump .readA)) (jump .readB))) (jump .putA))
  | .readB => .pop .io (fun _ z => z) (.branch (fun z => z.getD false)
      (.pop .io (fun _ z => z) (jump .readB)) (jump .putA))
  | .putA => .pop .product (fun _ z => z) (.branch Option.isSome
      (send .io (jump .putA)) .halt)
  | _ => .halt

private def trimMachine : Decider where
  tm := {
    K := Bin
    k₀ := .io
    k₁ := .io
    Γ := fun _ => Bool
    Λ := Phase
    main := .readA
    σ := Option Bool
    initialState := none
    m := trimProg }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private theorem trim_init (x : Word) :
    trimMachine.init x = state (some .readA) x [] 0 0 0 0 :=
  mul_init false x

private def phase (q : Bool) : Phase := if q then .readA else .readB

private def count (q : Bool) (x : Word) : ℕ := if q then (cut (split x).1).1 else 0

local macro "trim_step" : tactic => `(tactic|
  (simp [runP, TM2.step, trimProg, TM2.stepAux, send, jump, state, phase, split, count, cut] <;>
    (funext j; cases j <;> simp [List.replicate_succ])))

private theorem trim_scan (x : Word) (p : ℕ) (q : Bool) :
    ∃ t, t + count q x ≤ x.length+1 ∧
      runP trimProg (state (some (phase q)) x [] 0 0 0 p) t =
        some (state (some .putA) (split x).2 [] 0 0 0 (count q x + p)) := by
  induction x using split.induct generalizing p q with
  | case1 =>
    refine ⟨1, ?_, ?_⟩ <;> cases q <;> trim_step
  | case2 x =>
    refine ⟨1, ?_, ?_⟩ <;> cases q <;> trim_step
  | case3 =>
    have h : TM2.step trimProg (state (some (phase q)) [true] [] 0 0 0 p) =
        some (state (some .readB) [] [] 0 0 0 p) := by cases q <;> trim_step
    refine ⟨2, by cases q <;> simp [count, split, cut], ?_⟩
    rw [runP_succ', h, Option.bind_some]
    cases q <;> trim_step
  | case4 b x ih =>
    let p' := if q && b then p+1 else p
    have h : TM2.step trimProg (state (some (phase q)) (true::b::x) [] 0 0 0 p) =
        some (state (some (phase (q && b))) x [] 0 0 0 p') := by
      unfold p'
      cases q <;> cases b <;> trim_step
    obtain ⟨t,ht,hr⟩ := ih p' (q && b)
    refine ⟨t+1, ?_, ?_⟩
    · cases q <;> cases b <;> simp [count, split, cut] at ht ⊢ <;> omega
    · rw [runP_succ', h, Option.bind_some, hr]
      unfold p'
      cases q <;> cases b <;> simp [count, split, cut, Nat.add_assoc, Nat.add_comm 1 p]

private theorem trim_restore (x : Word) (p : ℕ) :
    runP trimProg (state (some .putA) x [] 0 0 0 p) (p+1) =
      some (state none (List.replicate p true ++ x) [] 0 0 0 0) := by
  induction p generalizing x with
  | zero => trim_step
  | succ p ih =>
    have h : TM2.step trimProg (state (some .putA) x [] 0 0 0 (p+1)) =
        some (state (some .putA) (true::x) [] 0 0 0 p) := by trim_step
    rw [runP_succ', h, List.replicate_add, List.append_assoc]
    exact ih _

private theorem trim_poly : PolyTime (fun x : Word =>
    List.replicate (cut (split x).1).1 true ++ (split x).2) := by
  refine ⟨trimMachine, Polynomial.X+2, fun x => ?_⟩
  obtain ⟨t,ht,hr⟩ := trim_scan x 0 true
  have h := runP_trans hr (trim_restore (split x).2 (count true x))
  refine ⟨t+(count true x+1), ?_, state none
    (List.replicate (count true x) true ++ (split x).2) [] 0 0 0 0, ?_, rfl, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  · rw [run_eq_runP, trim_init]
    exact h
  · exact (List.map_id _).symm

/-- Retain the original unary count immediately before the new word. -/
theorem extend_poly {f : Word → Word} (h : PolyTime f) :
    PolyTime (fun x : Word => List.replicate (cut x).1 true ++ f x) := by
  simpa only [Function.comp_def, id_eq, split_join] using
    trim_poly.comp (polyTime_id.joinWords h)

/-- Retain the count and terminate it with a fresh false delimiter. -/
theorem restore_poly {f : Word → Word} (h : PolyTime f) :
    PolyTime (fun x : Word => block (cut x).1 (f x)) :=
  extend_poly ((polyTime_prepend [false]).comp h)

end PvsNP.Padding.Unary
