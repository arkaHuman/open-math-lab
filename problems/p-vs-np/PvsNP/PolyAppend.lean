import PvsNP.UnaryTools

/-!
# Plain concatenation of two polynomial-time outputs

The pair transducer puts a marker before each bit of the first output.
Remove the markers with a second stack. Treat a truncated marker at the
end of malformed input as the end of the first output.
-/

open Turing
namespace PvsNP
namespace Plain
open Padding.Unary

private def unmark : Word → Word × Word
  | [] => ([],[])
  | false :: x => ([],x)
  | [true] => ([],[])
  | true :: b :: x => (b :: (unmark x).1, (unmark x).2)

private theorem join (x y : Word) : unmark (joinWords x y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [show joinWords (b::x) y = true :: b :: joinWords x y by simp [joinWords], unmark, ih]

private def code : Phase → St
  | .readA => .pop .io (fun _ z => z) (.branch (fun o => o.getD false)
      (.pop .io (fun _ z => z) (.branch Option.isSome
        (.push .tmp (fun z => z.getD false) (jump .readA)) (jump .putX)))
      (jump .putX))
  | .putX => .pop .tmp (fun _ z => z) (.branch Option.isSome
      (.push .io (fun z => z.getD false) (jump .putX)) .halt)
  | _ => .halt

private def machine : Decider where
  tm := {
    K := Bin
    k₀ := .io
    k₁ := .io
    Γ := fun _ => Bool
    Λ := Phase
    main := .readA
    σ := Option Bool
    initialState := none
    m := code }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private theorem initial (x : Word) :
    machine.init x = state (some .readA) x [] 0 0 0 0 := mul_init false x

local macro "plain_step" : tactic => `(tactic|
  (simp [runP, TM2.step, code, TM2.stepAux, jump, state, unmark] <;>
    (funext j; cases j <;> simp)))

private theorem read (x y : Word) :
    runP code (state (some .readA) x y 0 0 0 0) ((unmark x).1.length+1) =
      some (state (some .putX) (unmark x).2 ((unmark x).1.reverse ++ y) 0 0 0 0) ∧
    2 * (unmark x).1.length ≤ x.length := by
  induction x using unmark.induct generalizing y with
  | case1 | case2 | case3 => exact ⟨by plain_step, by simp [unmark]⟩
  | case4 b x ih =>
    have step : TM2.step code (state (some .readA) (true::b::x) y 0 0 0 0) =
        some (state (some .readA) x (b::y) 0 0 0 0) := by plain_step
    obtain ⟨h,hl⟩ := ih (b::y)
    constructor
    · rw [unmark,List.length_cons,runP_succ',step,Option.bind_some,h]
      simp
    · simp only [unmark,List.length_cons]
      omega

private theorem put (x y : Word) :
    runP code (state (some .putX) x y 0 0 0 0) (y.length+1) =
      some (state none (y.reverse ++ x) [] 0 0 0 0) := by
  induction y generalizing x with
  | nil => plain_step
  | cons b y ih =>
    have step : TM2.step code (state (some .putX) x (b::y) 0 0 0 0) =
        some (state (some .putX) (b::x) y 0 0 0 0) := by plain_step
    rw [List.length_cons,runP_succ',step,Option.bind_some,ih]
    simp

private theorem poly : PolyTime (fun x : Word => (unmark x).1 ++ (unmark x).2) := by
  refine ⟨machine,Polynomial.X+2,fun x => ?_⟩
  obtain ⟨hr,hl⟩ := read x []
  rw [List.append_nil] at hr
  have hh := runP_trans hr (put _ _)
  rw [List.length_reverse,List.reverse_reverse] at hh
  refine ⟨(unmark x).1.length+1+((unmark x).1.length+1),?_,
    state none ((unmark x).1 ++ (unmark x).2) [] 0 0 0 0,?_,rfl,?_⟩
  · simp; omega
  · rw [run_eq_runP,initial]
    exact hh
  · exact (List.map_id _).symm

end Plain

theorem PolyTime.append {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => f x ++ g x) := by
  simpa only [Function.comp_def,Plain.join] using Plain.poly.comp (hf.joinWords hg)

end PvsNP
