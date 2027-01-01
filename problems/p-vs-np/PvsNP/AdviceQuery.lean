import PvsNP.Join
import PvsNP.UniformDiagonal

/-! # Constant-length queries for witness search -/

namespace PvsNP.Advice

def query (x p : Word) : Word :=
  List.replicate (2*(x.length+1-p.length)) true ++ [false] ++ joinWords p x

theorem query_length (x p : Word) (hp : p.length ≤ x.length+1) :
    (query x p).length = 3*x.length+4 := by
  simp only [query, List.length_append, List.length_replicate, List.length_singleton, joinWords_length]
  omega

end PvsNP.Advice
