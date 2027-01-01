import PvsNP.PolyAppend
import PvsNP.RepeatTape

/-!
# Writing a bounded witness in the order queried by the search

On input 1^n 0 y, output the reverse of the first n bits of y
followed by a true terminator. Empty and shortened inputs are allowed.
-/

open Turing
namespace PvsNP.Advice
namespace Record
open Padding.Unary

private def progR : Phase → St
  | .readB => .push .tmp (fun _ => true) (jump .readA)
  | .readA => .pop .io (fun _ o => o) (.branch (fun o => o.getD false)
      (send .factor (jump .readA)) (jump .scan))
  | .scan => .pop .factor (fun _ o => o) (.branch Option.isSome
      (.pop .io (fun _ o => o) (.branch Option.isSome
        (.push .tmp (fun o => o.getD false) (jump .scan)) (jump .putX))) .halt)
  | _ => .halt

private def machine : Decider where
  tm := {
    K := Bin
    k₀ := .io
    k₁ := .tmp
    Γ := fun _ => Bool
    Λ := Phase
    main := .readB
    σ := Option Bool
    initialState := none
    m := progR }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

local macro "record_tick" : tactic => `(tactic|
  (simp [runP, TM2.step, progR, TM2.stepAux, jump, send, state,cut] <;>
    (funext j; cases j <;> simp [List.replicate_succ])))

private theorem start (x : Word) :
    runP progR (machine.init x) 1 = some (state (some .readA) x [true] 0 0 0 0) := by
  have h : machine.init x = state (some .readB) x [] 0 0 0 0 := by
    simp only [Decider.init,machine,state,Equiv.refl_symm]
    congr 1
    funext j
    cases j
    · exact List.map_id x
    all_goals rfl
  rw [h]
  record_tick

private theorem count (x : Word) (n : ℕ) :
    runP progR (state (some .readA) x [true] n 0 0 0) ((cut x).1 + 1) =
      some (state (some .scan) (cut x).2 [true] ((cut x).1+n) 0 0 0) := by
  induction x generalizing n with
  | nil => record_tick
  | cons b x ih =>
    cases b with
    | false => record_tick
    | true =>
      have h : TM2.step progR (state (some .readA) (true::x) [true] n 0 0 0) =
          some (state (some .readA) x [true] (n+1) 0 0 0) := by record_tick
      rw [cut,runP_succ',h,Option.bind_some,ih]
      rw [show (cut x).1+(n+1) = (cut x).1+1+n by omega]

private theorem scan (x y : Word) (n : ℕ) :
    ∃ t ≤ n+2, ∃ u v, runP progR (state (some .scan) x y n 0 0 0) t =
      some (state none u ((x.take n).reverse ++ y) v 0 0 0) := by
  induction n generalizing x y with
  | zero => exact ⟨1,by omega,x,0,by record_tick⟩
  | succ n ih =>
    cases x with
    | nil =>
      have h : TM2.step progR (state (some .scan) [] y (n+1) 0 0 0) =
          some (state (some .putX) [] y n 0 0 0) := by record_tick
      refine ⟨2,by omega,[],n,?_⟩
      rw [runP_succ',h,Option.bind_some]
      record_tick
    | cons b x =>
      have h : TM2.step progR (state (some .scan) (b::x) y (n+1) 0 0 0) =
          some (state (some .scan) x (b::y) n 0 0 0) := by record_tick
      obtain ⟨t,ht,u,v,he⟩ := ih x (b::y)
      refine ⟨t+1,by omega,u,v,?_⟩
      rw [runP_succ',h,Option.bind_some,he,List.take_succ_cons,List.reverse_cons]
      simp

private theorem poly : PolyTime (fun x : Word => ((cut x).2.take (cut x).1).reverse ++ [true]) := by
  refine ⟨machine,2*Polynomial.X+4,fun x => ?_⟩
  obtain ⟨t,ht,u,v,he⟩ := scan (cut x).2 [true] (cut x).1
  have hr := runP_trans (runP_trans (start x) (count x 0)) he
  refine ⟨1+((cut x).1+1)+t,?_,state none u (((cut x).2.take (cut x).1).reverse ++ [true]) v 0 0 0,?_,rfl,?_⟩
  · have := (cut_le x).1
    simp
    omega
  · rw [run_eq_runP]
    exact hr
  · exact (List.map_id _).symm

end Record

open Padding.Unary

theorem record_prefix {f : Word → Word} (hf : PolyTime f) :
    PolyTime (fun x : Word => ((f x).take x.length).reverse ++ [true]) := by
  have h : PolyTime (fun x : Word => List.replicate x.length true) := by
    have hr : ∀ w : Word, (w.flatMap fun _ => [true]) = List.replicate w.length true := by
      intro w
      induction w <;> simp_all [List.replicate_succ]
    simpa [hr] using repeatTape [] [] [] [] [] [] (fun _ => [true])
  have hb : PolyTime (fun x : Word => block x.length (f x)) :=
    h.append ((UniformDiagonal.polyTime_prepend [false]).comp hf)
  simpa only [Function.comp_def,cut_block] using Record.poly.comp hb

end PvsNP.Advice
