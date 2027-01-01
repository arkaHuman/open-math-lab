import PvsNP.Reduction

/-!
# Generating repeated instruction tapes in linear time

The first two passes move the input to a temporary stack and back.
Each bit adds one copy of the current block to the output stack.
The last pass emits a word determined by each bit. Pushing to the front
automatically puts these words in reverse input order.
-/

open Turing

namespace PvsNP
namespace RepeatTape

inductive Bin
  | input | tmp | output
  deriving DecidableEq, Fintype

inductive Phase
  | beginTape | second | first | letters
  deriving DecidableEq, Fintype

abbrev St := TM2.Stmt (fun _ : Bin => Bool) Phase (Option Bool)
abbrev Cfg := TM2.Cfg (fun _ : Bin => Bool) Phase (Option Bool)

def prepend : Word → St → St
  | [], q => q
  | b :: w, q => prepend w (.push .output (fun _ => b) q)

theorem prepend_step (w : Word) (q : St) (v : Option Bool) (S : Bin → Word) :
    TM2.stepAux (prepend w q) v S =
      TM2.stepAux q v (Function.update S .output (w ++ S .output)) := by
  induction w generalizing q with
  | nil => simp [prepend]
  | cons b w ih =>
    rw [prepend, ih, TM2.stepAux]
    simp

def jump (l : Phase) : St := .load (fun _ => none) (.goto fun _ => l)

variable (start mid block1 sep block2 stop : Word) (letter : Bool → Word)

def prog : Phase → St
  | .beginTape => prepend stop (jump .second)
  | .second => .pop .input (fun _ z => z) (.branch Option.isSome
      (.push .tmp (fun z => z.getD false) (prepend block2 (jump .second)))
      (prepend sep (jump .first)))
  | .first => .pop .tmp (fun _ z => z) (.branch Option.isSome
      (.push .input (fun z => z.getD false) (prepend block1 (jump .first)))
      (prepend mid (jump .letters)))
  | .letters => .pop .input (fun _ z => z) (.branch Option.isSome
      (.branch (fun z => z.getD false)
        (prepend (letter true) (jump .letters)) (prepend (letter false) (jump .letters)))
      (prepend start .halt))

def state (l : Option Phase) (x y z : Word) : Cfg :=
  ⟨l, none, fun
    | .input => x
    | .tmp => y
    | .output => z⟩

local notation "P" => prog start mid block1 sep block2 stop letter

def machine : Decider where
  tm := {
    K := Bin
    k₀ := .input
    k₁ := .output
    Γ := fun _ => Bool
    Λ := Phase
    main := .beginTape
    σ := Option Bool
    initialState := none
    m := P }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

theorem init (x : Word) :
    (machine start mid block1 sep block2 stop letter).init x =
      state (some .beginTape) x [] [] := by
  simp only [Decider.init, machine, state, Equiv.refl_symm]
  congr 1
  funext j
  cases j
  · exact List.map_id x
  all_goals rfl

local macro "tick_tape" : tactic => `(tactic|
  (simp [runP, TM2.step, prog, TM2.stepAux, prepend_step, state, jump] <;>
    (funext j; cases j <;> simp)))

theorem beginTape (x : Word) :
    runP P (state (some .beginTape) x [] []) 1 = some (state (some .second) x [] stop) := by
  tick_tape

theorem second (x y z : Word) :
    runP P (state (some .second) x y z) (x.length + 1) =
      some (state (some .first) [] (x.reverse ++ y)
        (sep ++ (List.replicate x.length block2).flatten ++ z)) := by
  induction x generalizing y z with
  | nil => tick_tape
  | cons b x ih =>
    have h : TM2.step P (state (some .second) (b::x) y z) =
        some (state (some .second) x (b::y) (block2 ++ z)) := by tick_tape
    rw [List.length_cons, runP_succ', h, List.reverse_cons, List.replicate_add]
    simpa only [Option.bind_some, List.flatten_append, List.replicate_one,
      List.flatten_singleton, List.append_assoc, List.singleton_append] using
      ih (b::y) (block2 ++ z)

theorem first (x y z : Word) :
    runP P (state (some .first) x y z) (y.length + 1) =
      some (state (some .letters) (y.reverse ++ x) []
        (mid ++ (List.replicate y.length block1).flatten ++ z)) := by
  induction y generalizing x z with
  | nil => tick_tape
  | cons b y ih =>
    have h : TM2.step P (state (some .first) x (b::y) z) =
        some (state (some .first) (b::x) y (block1 ++ z)) := by tick_tape
    rw [List.length_cons, runP_succ', h, List.reverse_cons, List.replicate_add]
    simpa only [Option.bind_some, List.flatten_append, List.replicate_one,
      List.flatten_singleton, List.append_assoc, List.singleton_append] using
      ih (b::x) (block1 ++ z)

theorem letters (x z : Word) :
    runP P (state (some .letters) x [] z) (x.length + 1) =
      some (state none [] [] (start ++ x.reverse.flatMap letter ++ z)) := by
  induction x generalizing z with
  | nil => tick_tape
  | cons b x ih =>
    have h : TM2.step P (state (some .letters) (b::x) [] z) =
        some (state (some .letters) x [] (letter b ++ z)) := by
      cases b <;> tick_tape
    rw [List.length_cons, runP_succ', h, List.reverse_cons, List.flatMap_append]
    simpa only [Option.bind_some, List.flatMap_singleton, List.append_assoc] using
      ih (letter b ++ z)

theorem generate (x : Word) :
    runP P (state (some .beginTape) x [] []) (3*x.length+4) =
      some (state none [] [] (start ++ x.reverse.flatMap letter ++ mid ++
        (List.replicate x.length block1).flatten ++ sep ++
        (List.replicate x.length block2).flatten ++ stop)) := by
  have h₀ := beginTape start mid block1 sep block2 stop letter x
  have h₁ := second start mid block1 sep block2 stop letter x [] stop
  rw [List.append_nil] at h₁
  have h₂ := first start mid block1 sep block2 stop letter [] x.reverse
    (sep ++ (List.replicate x.length block2).flatten ++ stop)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
  have h₃ := letters start mid block1 sep block2 stop letter x
    (mid ++ (List.replicate x.length block1).flatten ++
      (sep ++ (List.replicate x.length block2).flatten ++ stop))
  rw [show 3*x.length+4 = 1+(x.length+1)+(x.length+1)+(x.length+1) by omega]
  simpa only [List.append_assoc] using
    runP_trans (runP_trans (runP_trans h₀ h₁) h₂) h₃

end RepeatTape

open RepeatTape in
/-- Generate the marked input and two separate length-indexed blocks.
The machine halts after exactly three passes and four extra steps. -/
theorem repeatTape (start mid block1 sep block2 stop : Word) (letter : Bool → Word) :
    PolyTime (fun x => start ++ (x.reverse.flatMap letter) ++ mid ++
      (List.replicate x.length block1).flatten ++ sep ++
      (List.replicate x.length block2).flatten ++ stop) := by
  refine ⟨machine start mid block1 sep block2 stop letter, 3 * Polynomial.X + 4,
    fun x => ⟨3*x.length+4, ?_, state none [] [] (start ++ x.reverse.flatMap letter ++ mid ++
      (List.replicate x.length block1).flatten ++ sep ++
      (List.replicate x.length block2).flatten ++ stop), ?_, rfl, ?_⟩⟩
  · simp
  · rw [run_eq_runP, init]
    exact generate start mid block1 sep block2 stop letter x
  · exact (List.map_id _).symm

end PvsNP
