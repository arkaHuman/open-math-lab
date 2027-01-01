import PvsNP.CountingGap
import PvsNP.Reduction

/-!
# Length of binary tags for polynomially many choices

A tag has room for all indices from zero through r(m). The unary
enumeration cost is still polynomial in m, and every fixed polynomial
in the tag length eventually fits within m.
-/

namespace PvsNP.Universal.Slice

open Polynomial

def tagLength (r : Polynomial ℕ) (m : ℕ) := Nat.log 2 (r.eval m + 1) + 1

theorem many_tags (r : Polynomial ℕ) (m : ℕ) : r.eval m < 2^tagLength r m :=
  (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem unary_cost (r : Polynomial ℕ) (m : ℕ) : 2^(tagLength r m + 1) ≤ 4*(r.eval m + 1) := by
  have h : 2^Nat.log 2 (r.eval m+1) ≤ r.eval m+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  rw [tagLength, pow_succ, pow_succ]
  omega

/-- If m were smaller than q evaluated at the tag length then
r(m)+1 would be bounded by a polynomial in its own binary logarithm. -/
theorem poly_tag_fits (r q : Polynomial ℕ) :
    ∃ b : ℕ, ∀ m ≥ b, q.eval (tagLength r m) ≤ m := by
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp
    (CountingGap.polynomial_lt_pow ((r.comp (q.comp (X + 1))) + 1))
  refine ⟨q.eval (a+1), fun m hm => ?_⟩
  let i := Nat.log 2 (r.eval m + 1)
  change q.eval (i+1) ≤ m
  rcases le_total i a with h | h
  · exact (poly_eval_mono q (Nat.succ_le_succ h)).trans hm
  · have hlt := ha i h
    simp only [eval_add, eval_one, eval_comp, eval_X] at hlt
    have hle : 2^i ≤ r.eval m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    by_contra! bad
    exact (hlt.trans_le hle).not_ge (Nat.succ_le_succ (poly_eval_mono r bad.le))

theorem tag_fits (r : Polynomial ℕ) (d : ℕ) :
    ∃ b : ℕ, ∀ m ≥ b, (16 * tagLength r m + 16)^d ≤ m := by
  obtain ⟨b,hb⟩ := poly_tag_fits r ((16 * X + 16)^d)
  refine ⟨b, fun m hm => ?_⟩
  have h := hb m hm
  rw [Polynomial.eval_pow, eval_add, eval_mul, eval_X, eval_ofNat] at h
  exact h

end PvsNP.Universal.Slice
