import PvsNP.StreamCount
import PvsNP.LockTape
import PvsNP.TapeSearch

/-!
# A lower bound for producing witnesses on the fixed instruction tapes

At the cut a generator can have written an arbitrary initial segment of
its output. It may retain a state and write the rest after seeing the
suffix. Both local computations are unrestricted. A small family of such
procedures cannot solve witness search, even though the requested
witness is fully determined by the program.

A stack machine with unrestricted work memory need not have a small
state space at the cut. This is the limitation of the argument.
-/

namespace PvsNP.Universal.Stream

/-- The cut falls after 4n opcodes or 16n input bits. -/
def SplitAt {I : Type} (S : Type) (n : ℕ) (f : I → Word → Word) : Prop :=
  ∃ (emit : I → Word → Word) (save : I → Word → S) (finish : I → S → Word → Word),
    ∀ i u v, u.length = 16*n → v.length = 32*n+4 →
      f i (u ++ v) = emit i u ++ finish i (save i u) v

theorem missed {I S : Type} [Fintype I] [Fintype S] {n : ℕ} {f : I → Word → Word}
    (h : SplitAt S n f) (hs : Fintype.card I * (1+n*Fintype.card S) < 2^n) :
    ∃ (t : List Op) (w : Word), t.length = 12*n+1 ∧ w.length = 2*n ∧ result t w = true ∧
      ∀ i, result t (f i (encode t)) = false := by
  obtain ⟨emit,save,finish,hf⟩ := h
  obtain ⟨left,right,hl,hr,ht⟩ := reversal_tapes n
  by_contra hno
  apply hs.not_ge
  apply count (fun i y => emit i (encode (left y))) (fun i y => save i (encode (left y)))
    (fun i s x => finish i s (encode (right x)))
  intro x y
  by_contra hn
  apply hno
  have hw : (List.ofFn x ++ List.ofFn y).length = 2*n := by simp; omega
  refine ⟨left y ++ right x, List.ofFn x ++ List.ofFn y,
    by rw [List.length_append,hl,hr]; omega,hw, (ht x y _).mpr (List.take_of_length_le hw.le),?_⟩
  intro i
  apply (Bool.not_eq_true _).mp
  intro ha
  have huv := (ht x y _).mp ha
  rw [encode_append,hf i _ _ (by rw [length_encode,hl]; omega)
    (by rw [length_encode,hr]; omega)] at huv
  exact hn ⟨i,huv⟩

private theorem square_le (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ (n := n)]; nlinarith

/-- No fixed finite family of bounded-state generators suffices, even if
the local algorithms at every cut can depend on n. -/
theorem arbitrarily_late {I S : Type} [Fintype I] [Fintype S]
    {f : I → Word → Word} (h : ∀ n, SplitAt S n f) (b : ℕ) :
    ∃ (t : List Op) (w : Word), b ≤ t.length ∧ w.length ≤ t.length ∧
      result t w = true ∧ ∀ i, result t (f i (encode t)) = false := by
  let a := Fintype.card I
  let s := Fintype.card S
  let n := a*(s+1)+b+4
  have hn : 4 ≤ n := by unfold n; omega
  have hlt : a*(s+1) < n := by unfold n; omega
  have he : a * (1+n*s) < 2^n := calc
    _ ≤ a * (n+n*s) := Nat.mul_le_mul_left _ (by omega)
    _ = n * (a*(s+1)) := by ring
    _ < n * n := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    _ ≤ 2^n := by simpa only [sq] using square_le n hn
  obtain ⟨t,w,ht,hw,ha,hf⟩ := missed (h n) he
  have hb : b ≤ n := by unfold n; omega
  exact ⟨t,w,by omega,by omega,ha,hf⟩

end PvsNP.Universal.Stream
