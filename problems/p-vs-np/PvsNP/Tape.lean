import PvsNP.Basic
import PvsNP.GateBudget

/-!
# An instruction set for existential projections of circuits

The instruction tape is binary, with three bits per instruction. The values
of wires already computed are stored in reverse order on the left stack.
Moving a prefix onto the right stack exposes a chosen wire. Reading an
empty stack returns false, which also handles unwritten wires.
-/

namespace PvsNP.Tape

inductive Op
  | data (b : Bool)
  | guess
  | move
  | back
  | save
  | nand
  | commit
  deriving DecidableEq, Repr

def Op.bits : Op → Word
  | .data b => [false, false, b]
  | .guess => [false, true, false]
  | .move => [false, true, true]
  | .back => [true, false, false]
  | .save => [true, false, true]
  | .nand => [true, true, false]
  | .commit => [true, true, true]

def encode (p : List Op) := p.flatMap Op.bits

@[simp] theorem length_encode (p : List Op) : (encode p).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [encode, Op.bits] at * <;> omega

structure State where
  left : Word
  right : Word
  reg : Bool
  wit : Word
  deriving DecidableEq, Repr

def top (s : State) : Bool := s.left.head?.getD false

def step (s : State) : Op → State
  | .data b => {s with left := b :: s.left}
  | .guess => {s with left := s.wit.head?.getD false :: s.left, wit := s.wit.tail}
  | .move => {s with left := s.left.tail, right := top s :: s.right}
  | .back => {s with left := s.right.head?.getD false :: s.left, right := s.right.tail}
  | .save => {s with reg := top s}
  | .nand => {s with reg := !(s.reg && top s)}
  | .commit => {s with left := s.reg :: s.left}

def runOps (p : List Op) (s : State) : State := p.foldl step s

def start (w : Word) : State := ⟨[], [], false, w⟩

def result (p : List Op) (w : Word) : Bool := top (runOps p (start w))

def pad (m : ℕ) (w : Word) : Simulation.Bits m := fun j => w[j.val]?.getD false

end PvsNP.Tape
