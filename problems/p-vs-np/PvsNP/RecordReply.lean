import PvsNP.DirectSearch

/-!
# Reading back a recorded witness through the query interface

Reply with the witness bits in reverse order, followed by a true
delimiter, then false padding. The search reverses these replies and
removes the unary header, recovering the original witness.
-/

namespace PvsNP.Advice
open UniformDiagonal

theorem record_reply (f : Word → Bool) (x w : Word) (hw : w.length ≤ x.length)
    (h : ∀ p : Word, f (query x p) = ((w.reverse ++ [true])[p.length]?).getD false) :
    seek f x = w := by
  let data := w.reverse ++ [true]
  let replies := data ++ List.replicate (x.length - w.length) false
  have hl : replies.length = x.length+1 := by
    simp only [replies, data, List.length_append, List.length_reverse, List.length_singleton,
      List.length_replicate]
    omega
  have read (i : ℕ) (hi : i < replies.length) :
      (data[i]?).getD false = replies[i] := by
    unfold replies
    rcases lt_or_ge i data.length with hi | hi
    · rw [List.getElem?_eq_getElem hi, List.getElem_append_left hi]
      rfl
    · rw [List.getElem?_eq_none hi, List.getElem_append_right hi, List.getElem_replicate]
      rfl
  have record (i : ℕ) (hi : i ≤ replies.length) :
      replySuffix f x i = (replies.take i).reverse := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < replies.length := hi
      rw [replySuffix, List.take_succ_eq_append_getElem hlt, List.reverse_append]
      simp only [h, replySuffix_length, List.reverse_singleton, List.singleton_append]
      rw [ih hlt.le, read i hlt]
  have he : replies.reverse = header (x.length - w.length) w := by
    simp [replies, data, header]
  rw [seek, record _ hl.ge, ← hl, List.take_length, he, strip_header]

end PvsNP.Advice
