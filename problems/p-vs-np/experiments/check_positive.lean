import PvsNP.ShortScore

/-!
# Executable witness challenges

The first tape reads one witness bit. The second also restores the
work stack, which is already at its initial position. The third is an
unconditional yes tape. The first proposal succeeds on that tape.
-/

open PvsNP PvsNP.Universal PvsNP.Universal.Positive

def firstBit : List Op := [.action .guess]
def second : List Op := [.action .guess,.action .home]
def alwaysYes : List Op := [.action (.push (some true))]

#guard miss 1 firstBit [true]
#guard !(miss 1 firstBit [false])
#guard !(miss 2 firstBit [true])
#guard miss 2 second [true]
#guard !(miss 1 alwaysYes [])
#eval [miss 1 firstBit [true],miss 1 firstBit [false],miss 2 firstBit [true],
       miss 2 second [true],miss 1 alwaysYes []]

-- The second score only permits witnesses of length at most four.
def rows : List (Nat × Nat × Nat) := (List.range 6).map fun n => (n,high n,shortHigh n)
#guard !success 0 0
#guard rows == [(0,0,0),(1,1,1),(2,2,2),(3,3,3),(4,4,4),(5,5,5)]
#eval rows
