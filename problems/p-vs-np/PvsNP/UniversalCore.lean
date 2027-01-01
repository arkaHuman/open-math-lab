import PvsNP.Reduction
import Mathlib.Tactic

/-!
# A binary instruction tape with conditionals and delimited stacks

The two work stacks contain bits and delimiters. A skip moves one
delimited block to the right. A home instruction restores all previously
skipped blocks. A separate stack records active enclosing conditionals.
-/

namespace PvsNP.Universal

abbrev Cell := Option Bool
abbrev Tape := List Cell

structure Data where
  left : Tape
  right : Tape
  wit : Word
  deriving DecidableEq, Repr

def start (w : Word) : Data := ⟨[], [], w⟩

def slide : Tape → Tape → Tape × Tape
  | [], r => ([], r)
  | none :: l, r => (l, none :: r)
  | some b :: l, r => slide l (some b :: r)

def top (d : Data) : Cell := d.left.head?.getD none

inductive Action where
  | push (b : Cell)
  | pop
  | guess
  | skip
  | home
  deriving DecidableEq, Repr

def act (d : Data) : Action → Data
  | .push b => {d with left := b :: d.left}
  | .pop => {d with left := d.left.tail}
  | .guess => match d.wit with
    | [] => d
    | b :: w => {d with left := some b :: d.left, wit := w}
  | .skip => ⟨(slide d.left d.right).1, (slide d.left d.right).2, d.wit⟩
  | .home => ⟨d.right.reverse ++ d.left, [], d.wit⟩

inductive Tree where
  | nil
  | action (a : Action)
  | seq (s t : Tree)
  | branch (b : Cell) (yes no : Tree)
  deriving Repr

def Tree.eval : Tree → Data → Data
  | .nil, d => d
  | .action a, d => act d a
  | .seq s t, d => t.eval (s.eval d)
  | .branch b y n, d => if top d = b then y.eval d else n.eval d

inductive Op where
  | action (a : Action)
  | guard (b : Cell)
  | alt
  | close
  deriving DecidableEq, Repr

structure State where
  data : Data
  active : Bool
  saved : Word
  deriving DecidableEq, Repr

def init (w : Word) : State := ⟨start w, true, []⟩

def step (s : State) : Op → State
  | .action a => if s.active then {s with data := act s.data a} else s
  | .guard b => ⟨s.data, s.active && decide (top s.data = b), s.active :: s.saved⟩
  | .alt => {s with active := !s.active && s.saved.head?.getD false}
  | .close => ⟨s.data, s.saved.head?.getD false, s.saved.tail⟩

def runOps (p : List Op) (s : State) : State := p.foldl step s

def result (p : List Op) (w : Word) : Bool := (top (runOps p (init w)).data).getD false

def Op.bits : Op → Word
  | .action (.push none) => [false,false,false,false]
  | .action (.push (some b)) => [false,false,true,b]
  | .action .pop => [false,false,false,true]
  | .action .guess => [false,true,false,false]
  | .action .skip => [false,true,false,true]
  | .action .home => [false,true,true,false]
  | .guard none => [true,false,false,false]
  | .guard (some b) => [true,false,true,b]
  | .alt => [true,true,false,false]
  | .close => [true,true,false,true]

def encode (p : List Op) := p.flatMap Op.bits

@[simp] theorem bits_length (o : Op) : o.bits.length = 4 := by
  rcases o with (a|(_|b)|_|_)
  · rcases a with ((_ | b)|_|_|_|_) <;> rfl
  all_goals rfl

@[simp] theorem length_encode (p : List Op) : (encode p).length = 4*p.length := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    change (o.bits ++ encode p).length = 4 * (p.length+1)
    rw [List.length_append, bits_length, ih]
    omega

theorem run_append (p q : List Op) (s : State) :
    runOps (p ++ q) s = runOps q (runOps p s) := List.foldl_append

@[simp] theorem encode_append (p q : List Op) : encode (p ++ q) = encode p ++ encode q :=
  List.flatMap_append

end PvsNP.Universal
