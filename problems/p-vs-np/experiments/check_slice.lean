import PvsNP.SliceDepth

/-!
# Small executable cases for the fixed interpreter

Run `lake env lean experiments/check_slice.lean` from the project root
after `lake build`. These are boundary checks for the sparse initial
enumeration. The general proof is `Slice.initial_iff`.
-/

open PvsNP.Universal.Slice

def casesToCheck : List (Nat × Nat × Nat × Bool) :=
  [(0,0,58,false), (1,1,59,true), (3,3,63,false), (3,3,64,true),
   (4,4,255,false), (4,4,256,true)]

#guard casesToCheck.all fun (k,d,m,expected) => hit k d m == expected
#eval casesToCheck.map fun (k,d,m,_) => (k,d,m,limit d m,hit k d m)

#guard [58,59,63,64,255,256].map depth == [0,2,2,3,3,4]
#eval [58,59,63,64,255,256].map fun m => (m,depth m)
