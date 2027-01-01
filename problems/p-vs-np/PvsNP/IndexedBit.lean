import PvsNP.UnaryPadding

/-!
# Reading a bit at a unary index

Count the initial true bits, discard the separator, and pop one data
bit for each count. The remaining input stack is the output. An index
past the end or a missing separator leaves an empty output stack.
-/

open Turing
namespace PvsNP.Padding.Unary

private def indexProgram : Phase → St
  | .readA => prog false .readA
  | .scan => .pop .factor (fun _ o => o) (.branch Option.isSome
      (.pop .io (fun _ _ => none) (jump .scan)) .halt)
  | _ => .halt

private def indexMachine : Decider where
  tm := { (mulMachine false).tm with m := indexProgram }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

local macro "index_tick" : tactic => `(tactic|
  (simp [runP, TM2.step, indexProgram, prog, TM2.stepAux, send, jump, state, cut] <;>
    (funext j; cases j <;> simp [List.replicate_succ])))

private theorem index_count (x : Word) (a : ℕ) :
    runP indexProgram (state (some .readA) x [] a 0 0 0) ((cut x).1+1) =
      some (state (some .scan) (cut x).2 [] (a+(cut x).1) 0 0 0) := by
  induction x generalizing a with
  | nil => index_tick
  | cons b x ih =>
    cases b
    · index_tick
    · have hs : TM2.step indexProgram (state (some .readA) (true::x) [] a 0 0 0) =
          some (state (some .readA) x [] (a+1) 0 0 0) := by index_tick
      rw [cut, runP_succ', hs, show a + ((cut x).1+1) = a+1+(cut x).1 by omega]
      exact ih (a+1)

private theorem index_skip (x : Word) (a : ℕ) :
    runP indexProgram (state (some .scan) x [] a 0 0 0) (a+1) =
      some (state none (x.drop a) [] 0 0 0 0) := by
  induction a generalizing x with
  | zero => index_tick
  | succ a ih =>
    have hs : TM2.step indexProgram (state (some .scan) x [] (a+1) 0 0 0) =
        some (state (some .scan) x.tail [] a 0 0 0) := by index_tick
    rw [runP_succ', hs, Option.bind_some]
    cases x with
    | nil => simpa using ih []
    | cons b x => exact ih x

private theorem index_computes :
    indexMachine.ComputesInTime (fun x => (cut x).2.drop (cut x).1) (2*Polynomial.X+2) := by
  intro x
  have hc := index_count x 0
  rw [zero_add] at hc
  have hs := index_skip (cut x).2 (cut x).1
  have he : indexMachine.init x = state (some .readA) x [] 0 0 0 0 := mul_init false x
  refine ⟨(cut x).1+1+((cut x).1+1), ?_,
    state none ((cut x).2.drop (cut x).1) [] 0 0 0 0, ?_, rfl, (List.map_id _).symm⟩
  · have := (cut_le x).1
    simp
    omega
  · rw [run_eq_runP, he]
    exact runP_trans hc hs

theorem indexed_tail : PolyTime (fun x : Word => (cut x).2.drop (cut x).1) :=
  ⟨_, _, index_computes⟩

theorem indexed_inP : InP {x : Word | ((cut x).2)[(cut x).1]? = some true} := by
  refine ⟨indexMachine, 2*Polynomial.X+2, fun x => ?_⟩
  obtain ⟨t, ht, d, hr, hl, ho⟩ := index_computes x
  refine ⟨t, ht, d, hr, hl, ?_⟩
  rw [ho, List.head?_map, List.head?_drop]
  exact (Option.map_injective indexMachine.outEquiv.symm.injective).eq_iff.symm

theorem indexed_default : InP {x : Word | ((cut x).2)[(cut x).1]?.getD false = true} := by
  convert indexed_inP using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  cases ((cut x).2)[(cut x).1]? <;> simp

end PvsNP.Padding.Unary

#print axioms PvsNP.Padding.Unary.indexed_inP
#print axioms PvsNP.Padding.Unary.indexed_default
