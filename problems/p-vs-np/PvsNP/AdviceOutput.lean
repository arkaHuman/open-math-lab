import PvsNP.AdviceQuery
import PvsNP.UnaryPadding

/-!
# Initial and final words in the witness search

The initial query has an empty suffix. The final query has no more
padding pairs and contains the complete coded witness. Extract the marked
bits, restore their order and remove the leading unary header.
-/

open Turing
namespace PvsNP.Advice

theorem start_query : PolyTime (fun x => query x []) := by
  have h := Padding.compute (2*(Polynomial.X+1)) 0
  simpa [Padding.pack,query,joinWords] using h

namespace Extract

inductive Stack | input | tmp | output
  deriving DecidableEq, Fintype

abbrev S := TM2.Stmt (fun _ : Stack => Bool) Bool (Option Bool)
abbrev C := TM2.Cfg (fun _ : Stack => Bool) Bool (Option Bool)

/-- Read pairs until the marker is false, then restore their original order. -/
def prog : Bool → S
  | false =>
    .pop .input (fun _ o => o)
      (.branch (fun o => o.getD false)
        (.pop .input (fun _ o => o)
          (.push .tmp (fun o => o.getD false) (.goto (fun _ => false))))
        (.goto (fun _ => true)))
  | true =>
    .pop .tmp (fun _ o => o)
      (.branch Option.isSome
        (.push .output (fun o => o.getD false) (.goto (fun _ => true))) .halt)

def machine : Decider where
  tm := {
    K := Stack
    k₀ := .input
    k₁ := .output
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Option Bool
    initialState := none
    m := prog }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def state (l v : Option Bool) (x z y : Word) : C :=
  ⟨l, v, fun
    | .input => x
    | .tmp => z
    | .output => y⟩

def parse : Word → Word
  | true :: b :: x => b :: parse x
  | [true] => [false]
  | _ => []

local macro "extract_tick" : tactic => `(tactic|
  (simp [runP, TM2.step, prog, TM2.stepAux, parse, state] <;>
    (funext j; cases j <;> simp)))

theorem read (x z : Word) (v : Option Bool) :
    ∃ t ≤ x.length+1, ∃ u r,
      runP prog (state (some false) v x z []) t =
        some (state (some true) u r ((parse x).reverse ++ z) []) := by
  induction x using parse.induct generalizing z v with
  | case1 b x ih =>
    obtain ⟨t,ht,u,r,h⟩ := ih (b::z) (some b)
    refine ⟨t+1, by simp; omega,u,r,?_⟩
    rw [runP_succ',parse,List.reverse_cons,List.append_assoc,List.singleton_append]
    have hstep : TM2.step prog (state (some false) v (true::b::x) z []) =
        some (state (some false) (some b) x (b::z) []) := by extract_tick
    rw [hstep]
    exact h
  | case2 => exact ⟨2, le_rfl,none,[],by extract_tick⟩
  | case3 x hx hx' =>
    cases x with
    | nil => exact ⟨1, le_rfl,none,[],by extract_tick⟩
    | cons b x =>
      cases b with
      | false => exact ⟨1, by simp,some false,x,by extract_tick⟩
      | true => cases x <;> simp_all

theorem restore (x z y : Word) (v : Option Bool) :
    runP prog (state (some true) v x z y) (z.length+1) =
      some (state none none x [] (z.reverse ++ y)) := by
  induction z generalizing y v with
  | nil => extract_tick
  | cons b z ih =>
    rw [List.length_cons,runP_succ',List.reverse_cons,List.append_assoc,List.singleton_append]
    have hstep : TM2.step prog (state (some true) v x (b::z) y) =
        some (state (some true) (some b) x z (b::y)) := by extract_tick
    rw [hstep]
    exact ih (b::y) (some b)

theorem parse_length (x : Word) : (parse x).length ≤ x.length := by
  induction x using parse.induct <;> simp_all [parse]
  omega

theorem poly : PolyTime parse := by
  refine ⟨machine,2*Polynomial.X+2,fun x => ?_⟩
  obtain ⟨t,ht,u,r,h⟩ := read x [] none
  rw [List.append_nil] at h
  have h' := restore r (parse x).reverse [] u
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h'
  refine ⟨t+((parse x).length+1), ?_, state none none r [] (parse x),?_,rfl,
    (List.map_id _).symm⟩
  · have := parse_length x
    simp
    omega
  · have hi : machine.init x = state (some false) none x [] [] := by
      simp only [Decider.init, machine, state, Equiv.refl_symm]
      congr 1
      funext j
      cases j
      · exact List.map_id x
      all_goals rfl
    rw [run_eq_runP,hi]
    exact runP_trans h h'

theorem parse_join (p x : Word) : parse (joinWords p x) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change parse (true :: b :: joinWords p x) = _
    rw [parse,ih]

end Extract

open UniformDiagonal

theorem finish_query :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x p : Word, p.length = x.length+1 →
      f (query x p) = strip p := by
  have ht : PolyTime List.tail := by
    refine ⟨transducer (.pop () (fun v _ => v) .halt),1,fun x => ?_⟩
    refine ⟨1,by simp,⟨none,none,fun _ => x.tail⟩,?_,rfl,(List.map_id _).symm⟩
    rw [transducer_init]
    rfl
  refine ⟨_, polyTime_strip.comp (Extract.poly.comp ht), fun x p hp => ?_⟩
  simp [Function.comp_apply, query, hp, Extract.parse_join]

end PvsNP.Advice
