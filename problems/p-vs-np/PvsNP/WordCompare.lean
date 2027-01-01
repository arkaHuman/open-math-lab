import PvsNP.PolyPair

/-!
# Comparing the lengths of two polynomial-time outputs

Each marked bit of the first word contributes one token to a tally.
After the delimiter, discard one suffix bit per token. A remaining
suffix bit means that the second word was strictly longer.
-/

open Turing

namespace PvsNP
namespace WordCompare

private def read : Word → ℕ × Word
  | [] => (0, [])
  | false :: x => (0, x)
  | [true] => (1, [])
  | true :: _ :: x => ((read x).1 + 1, (read x).2)

private theorem read_join (x y : Word) : read (joinWords x y) = (x.length,y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [show joinWords (b::x) y = true :: b :: joinWords x y by simp [joinWords],
      read, ih, List.length_cons]

private abbrev St := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
private abbrev State := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)

private def jump (l : Bool) : St := .load (fun _ => none) (.goto fun _ => l)

private def prog : Bool → St
  | false => .pop false (fun _ z => z) (.branch (fun z => z.getD false)
      (.pop false (fun _ _ => none) (.push true (fun _ => true) (jump false)))
      (jump true))
  | true => .pop true (fun _ z => z) (.branch Option.isSome
      (.pop false (fun _ _ => none) (jump true))
      (.peek false (fun _ z => z) (.push false Option.isSome (.load (fun _ => none) .halt))))

private def machine : Decider where
  tm := {
    K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Option Bool
    initialState := none
    m := prog }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private def state (l : Option Bool) (x : Word) (n : ℕ) : State :=
  ⟨l, none, fun
    | false => x
    | true => List.replicate n true⟩

private theorem initial (x : Word) : machine.init x = state (some false) x 0 := by
  simp only [Decider.init, machine, state, Equiv.refl_symm]
  congr 1
  funext k
  cases k
  · exact List.map_id x
  · rfl

local macro "tick_compare" : tactic => `(tactic|
  (simp [runP, TM2.step, prog, TM2.stepAux, jump, state, read, List.replicate_succ] <;>
    (funext k; cases k <;> simp [List.replicate_succ])))

private theorem scan (x : Word) (n : ℕ) :
    2*(read x).1 ≤ x.length+1 ∧
    runP prog (state (some false) x n) ((read x).1+1) =
      some (state (some true) (read x).2 ((read x).1+n)) := by
  induction x using read.induct generalizing n with
  | case1 | case2 => constructor <;> tick_compare
  | case3 =>
    have h : TM2.step prog (state (some false) [true] n) =
        some (state (some false) [] (n+1)) := by tick_compare
    constructor
    · decide
    · rw [read, runP_succ', h, Option.bind_some, Nat.add_comm 1 n]
      tick_compare
  | case4 b x ih =>
    have h : TM2.step prog (state (some false) (true::b::x) n) =
        some (state (some false) x (n+1)) := by tick_compare
    obtain ⟨hb, hr⟩ := ih (n+1)
    constructor
    · simp only [read, List.length_cons]; omega
    · rw [read, runP_succ', h, Option.bind_some, Nat.add_assoc, Nat.add_comm 1 n]
      exact hr

private theorem compare_suffix (x : Word) (n : ℕ) :
    let rest := x.drop n
    runP prog (state (some true) x n) (n+1) =
      some (state none (rest.head?.isSome :: rest) 0) := by
  induction n generalizing x with
  | zero => cases x <;> tick_compare
  | succ n ih =>
    have h : TM2.step prog (state (some true) x (n+1)) =
        some (state (some true) x.tail n) := by cases x <;> tick_compare
    rw [runP_succ', h, Option.bind_some]
    cases x
    · simpa using ih []
    · exact ih _

private def longer : Lang := {x | (read x).1 < (read x).2.length}

private theorem longer_inP : InP longer := by
  refine ⟨machine, Polynomial.X+3, fun x => ?_⟩
  obtain ⟨hb,h⟩ := scan x 0
  have hr := runP_trans h (compare_suffix (read x).2 (read x).1)
  let rest := (read x).2.drop (read x).1
  refine ⟨(read x).1+1+((read x).1+1), ?_, state none (rest.head?.isSome :: rest) 0,
    ?_, rfl, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  · rw [run_eq_runP, initial]
    exact hr
  · change (read x).1 < (read x).2.length ↔ some rest.head?.isSome = some true
    simp [rest]

end WordCompare

open WordCompare in
theorem PolyTime.length_lt {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    InP {x | (f x).length < (g x).length} := by
  refine Reduces.inP ⟨_, hf.joinWords hg, fun x => ?_⟩ longer_inP
  simp only [longer, Set.mem_ofPred_eq, read_join]

theorem PolyTime.length_eq {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    InP {x | (f x).length = (g x).length} := by
  have h := (hf.length_lt hg).compl.inter (hg.length_lt hf).compl
  convert h using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  omega

end PvsNP
