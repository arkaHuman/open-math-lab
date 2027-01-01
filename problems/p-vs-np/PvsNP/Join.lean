import PvsNP.Reduction

namespace PvsNP

/-- Put a marked copy of the first word in front of the second one. -/
def joinWords (w x : Word) : Word := (w.flatMap fun b => [true,b]) ++ [false] ++ x

@[simp] theorem joinWords_length (w x : Word) :
    (joinWords w x).length = 2*w.length + 1 + x.length := by
  induction w with
  | nil => simp [joinWords, Nat.add_comm]
  | cons b w ih =>
    simp [joinWords] at *
    omega

theorem joinWords_right_le (w x : Word) : x.length ≤ (joinWords w x).length := by
  rw [joinWords_length]
  omega

end PvsNP
