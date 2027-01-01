import PvsNP.PositiveDepth
import PvsNP.QueryChange

/-!
# Single-bit reply rules inside the unary prefix

The monitored bit starts true. The moving separator can turn it false
once. At the next step a true reply restores that position. Thus the
reply sequence contains at most one true, which the header consumes.
-/

namespace PvsNP.Universal.Positive
open Advice UniformDiagonal

private def flag (i : ℕ) (z : Word) := decide (z[i]? = some false)

private theorem separator (i : ℕ) (x : Word) (hi : i < 2*(x.length+1))
    (j : ℕ) (hj : j ≤ x.length) :
    flag i (query x (replySuffix (flag i) x j)) = true → i = 2*(x.length+1-j) := by
  induction j with
  | zero =>
    intro h
    have he := of_decide_eq_true h
    rw [replySuffix, query, List.append_assoc,
      List.getElem?_append_left (by simpa using hi)] at he
    simp [hi] at he
  | succ j ih =>
    let p := replySuffix (flag i) x j
    let b := flag i (query x p)
    have hp : p.length = j := replySuffix_length _ _ _
    have changeBit := changed_position_iff x p b (by omega) i
    intro h
    have hnew : (query x (b::p))[i]? = some false := of_decide_eq_true h
    by_cases he : (query x p)[i]? = (query x (b::p))[i]?
    · have hb : b = true := decide_eq_true (he.trans hnew)
      have hsep := ih (by omega) hb
      exact (changeBit.mpr (Or.inr ⟨by omega,hb⟩) he).elim
    · rcases changeBit.mp he with hsep | ⟨_,hb⟩
      · omega
      · exact (he ((of_decide_eq_true hb).trans hnew.symm)).elim

theorem no_true (i : ℕ) (x : Word) (hi : i < 2*(x.length+1)) :
    true ∉ Advice.seek (fun z : Word => decide (z[i]? = some false)) x := by
  have invariant (j : ℕ) (hj : j ≤ x.length+1) :
      (true ∈ replySuffix (flag i) x j → 2*(x.length+1-j) < i) ∧
      true ∉ strip (replySuffix (flag i) x j) := by
    induction j with
    | zero => simp [replySuffix, strip, parse]
    | succ j ih =>
      obtain ⟨hs,ht⟩ := ih (by omega)
      cases hb : flag i (query x (replySuffix (flag i) x j)) with
      | false =>
        simp only [replySuffix, hb, List.mem_cons, Bool.true_eq_false, false_or]
        exact ⟨fun h => by have := hs h; omega, ht⟩
      | true =>
        have he := separator i x hi j (by omega) hb
        simp only [replySuffix, hb]
        exact ⟨fun _ => by omega, fun h => (hs h).ne he.symm⟩
  exact (invariant _ le_rfl).2

theorem no_true_first (i : ℕ) (x : Word) (hi : i < 2*(x.length+1)) :
    (Advice.seek (fun z : Word => decide (z[i]? = some false)) x).head? ≠ some true :=
  fun h => no_true i x hi (List.mem_of_mem_head? (Option.mem_def.mpr h))

end PvsNP.Universal.Positive
