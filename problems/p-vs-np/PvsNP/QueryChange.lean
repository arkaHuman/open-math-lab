import PvsNP.DirectSearch

/-!
# Positions changed by a single reply

Advancing the query moves the separator two positions to the left.
The former separator changes only when the new payload bit is true.
-/

namespace PvsNP.Advice

theorem changed_position_iff (x p : Word) (b : Bool) (hp : p.length ≤ x.length) (i : ℕ) :
    (query x p)[i]? ≠ (query x (b :: p))[i]? ↔
      i = 2*(x.length-p.length) ∨ (i = 2*(x.length-p.length)+2 ∧ b = true) := by
  let n := 2*(x.length-p.length)
  have old : query x p =
      List.replicate n true ++ true :: true :: false :: joinWords p x := by
    have he : 2*(x.length+1-p.length) = n + 2 := by unfold n; omega
    rw [query, he, List.replicate_add, List.append_assoc, List.append_assoc]
    rfl
  have new : query x (b :: p) =
      List.replicate n true ++ false :: true :: b :: joinWords p x := by
    rw [query, List.length_cons, Nat.add_sub_add_right, List.append_assoc]
    rfl
  rw [old, new]
  change _ ↔ i = n ∨ (i = n+2 ∧ b = true)
  rcases lt_or_ge i (List.replicate n true).length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
    rw [List.length_replicate] at h
    simp
    omega
  · rw [List.getElem?_append_right h, List.getElem?_append_right h]
    rw [List.length_replicate] at h ⊢
    generalize he : i - n = j
    rcases j with _ | (_ | (_ | j)) <;> cases b <;> simp <;> omega

theorem changed_position (x p : Word) (b : Bool) (hp : p.length < x.length) (i : ℕ)
    (hi : (query x p)[i]? ≠ (query x (b :: p))[i]?) :
    i = 2*(x.length-p.length) ∨ i = 2*(x.length-p.length)+2 :=
  ((changed_position_iff x p b hp.le i).mp hi).imp_right And.left

theorem unchanged_outside (x p : Word) (b : Bool) (hp : p.length ≤ x.length) (i : ℕ)
    (h₁ : i ≠ 2*(x.length-p.length)) (h₂ : i ≠ 2*(x.length-p.length)+2) :
    (query x p)[i]? = (query x (b :: p))[i]? := by
  by_contra hi
  exact ((changed_position_iff x p b hp i).mp hi).elim h₁ (fun h => h₂ h.1)

end PvsNP.Advice
