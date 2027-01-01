import PvsNP.LockTape

/-!
# Forcing an alternating witness prefix

A reversal tape can force any even-length prefix. Taking the two
halves by position handles odd block lengths as well as even ones.
-/

namespace PvsNP.Universal.Positive

def alternating : ℕ → Word
  | 0 => []
  | n+1 => true :: false :: alternating n

@[simp] theorem alternating_length (n : ℕ) : (alternating n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alternating, List.length_cons, List.length_cons, ih]
    omega

private theorem as_block {n : ℕ} (w : Word) (h : w.length = n) :
    ∃ x : Fin n → Bool, List.ofFn x = w := by
  subst n
  exact ⟨w.get, List.ofFn_get w⟩

/-- The guard bits in reverse order recover the entire forced prefix. -/
theorem prefix_tape' (n : ℕ) (p : Word) (hp : p.length = 2*n) :
    ∃ t : List Op, t.length = 12*n+1 ∧
      (∀ w, result t w = true ↔ w.take (2*n) = p) ∧ (t.filterMap guardBit).reverse = p := by
  obtain ⟨left,right,hl,hr,ht,hg⟩ := reversal_tapes' n
  obtain ⟨x,hx⟩ := as_block (n := n) (p.take n) (by rw [List.length_take, hp]; omega)
  obtain ⟨y,hy⟩ := as_block (n := n) (p.drop n) (by rw [List.length_drop, hp]; omega)
  refine ⟨left y ++ right x, ?_, fun w => ?_, ?_⟩
  · rw [List.length_append, hl, hr]
    omega
  · rw [ht, hx, hy, List.take_append_drop]
  · rw [hg, hx, hy, List.take_append_drop]

theorem prefix_tape (n : ℕ) (p : Word) (hp : p.length = 2*n) :
    ∃ t : List Op, t.length = 12*n+1 ∧ ∀ w, result t w = true ↔ w.take (2*n) = p := by
  obtain ⟨t, hl, he, _⟩ := prefix_tape' n p hp
  exact ⟨t, hl, he⟩

theorem alternating_tape (n : ℕ) :
    ∃ t : List Op, t.length = 12*n+1 ∧ ∀ w, result t w = true ↔
      w.take (2*n) = alternating n :=
  prefix_tape n (alternating n) (alternating_length n)

end PvsNP.Universal.Positive
