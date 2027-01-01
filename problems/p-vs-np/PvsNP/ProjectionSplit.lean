import PvsNP.ProjectionMaximum
import PvsNP.VisibleSupport
import PvsNP.HiddenSupport

/-!
# Tradeoff between visible inputs and witness bits

Trace the output back through each used gate, replacing one dependent
wire by at most two. This leaves at most s+1 distinct input wires.
Partition them into visible bits and witness bits.
-/

namespace PvsNP.Projection
open Simulation

variable {n m s : ℕ}

theorem split_support (C : Circuit (n+m) s) :
    ∃ A B : Finset ℕ, A.card + B.card ≤ s+1 ∧
      (∀ x y : Bits n, (∀ i : Fin n, i.val ∈ A → x i = y i) → (accepts C x ↔ accepts C y)) ∧
      (∀ (x : Bits n) (u v : Bits m), (∀ i : Fin m, n+i.val ∈ B → u i = v i) →
        C.eval (Fin.append x u) = C.eval (Fin.append x v)) := by
  obtain ⟨S,_,hS,h⟩ := input_bound C
  refine ⟨S.filter (· < n), S.filter (fun i => ¬ i < n), ?_, ?_, ?_⟩
  · rwa [Finset.card_filter_add_card_filter_not (· < n)]
  · intro x y hxy
    refine exists_congr fun w => iff_of_eq (congrArg (· = true) (h _ _ ?_))
    intro i
    induction i using Fin.addCases with
    | left j =>
      intro hj
      rw [Fin.append_left, Fin.append_left]
      exact hxy j (Finset.mem_filter.mpr ⟨hj,j.isLt⟩)
    | right j => simp
  · intro x u v huv
    apply h
    intro i
    induction i using Fin.addCases with
    | left j => simp
    | right j =>
      intro hj
      rw [Fin.append_right, Fin.append_right]
      exact huv j (Finset.mem_filter.mpr ⟨hj,by omega⟩)

private theorem min_square {a b : ℕ} (hab : a+b ≤ s+1) :
    (min (5 * 2^a+2) (2^b * (s+5)+1) - 2)^2 ≤ 5 * (s+5) * 2^(s+1) := by
  have ha : min (5 * 2^a+2) (2^b * (s+5)+1) - 2 ≤ 5 * 2^a := by omega
  have hb : min (5 * 2^a+2) (2^b * (s+5)+1) - 2 ≤ 2^b * (s+5) := by omega
  rw [sq]
  refine (Nat.mul_le_mul ha hb).trans ?_
  calc
    _ = 5 * (s+5) * 2^(a+b) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab)

theorem split_upper (C : Circuit (n+m) s) :
    ∃ a b : ℕ, a+b ≤ s+1 ∧
    ∃ t ≤ min (5 * 2^a+2) (2^b * (s+5)+1), ∃ D : Circuit n t,
      ∀ x, accepts C x ↔ D.eval x = true := by
  obtain ⟨A,B,hab,ha,hb⟩ := split_support C
  refine ⟨A.card,B.card,hab,?_⟩
  rcases le_total (5*2^A.card+2) (2^B.card*(s+5)+1) with hl | hr
  · rw [min_eq_left hl]
    exact visible_upper C A ha
  · rw [min_eq_right hr]
    exact hidden_upper C B hb

/-- A bound in terms of s only, with no dependence on the length of
the visible input or the number of declared witness bits. -/
theorem maximum_sqrt (s : ℕ) :
    maxCost s ≤ Nat.sqrt (5 * (s+5) * 2^(s+1)) + 2 := by
  apply maximum_min (by omega)
  intro n m u hu C
  obtain ⟨a,b,hab,t,ht,D,hd⟩ := split_upper C
  refine ⟨t,?_,D,hd⟩
  have bound : (t-2)^2 ≤ 5 * (s+5) * 2^(s+1) := by
    refine (Nat.pow_le_pow_left (Nat.sub_le_sub_right ht 2) 2).trans ?_
    exact (min_square hab).trans (by gcongr)
  rw [sq] at bound
  have := Nat.le_sqrt.mpr bound
  omega

open CountingGap

/-- The original counting table is hard deterministically. A small
existential circuit for it would need both many relevant visible inputs
and many relevant hidden inputs. -/
theorem hard_tradeoff (hn : 1 ≤ n) (C : Circuit (n+m) s)
    (hc : ∀ x, List.ofFn x ∈ hardLanguage ↔ accepts C x) :
    2^(2*n) ≤ 14 * (s+6) * (2*n+1)^2 * 2^s := by
  obtain ⟨a,b,hab,t,ht,D,hd⟩ := split_upper C
  have hlow : 2^n ≤ t * (2*n+1) := by
    by_contra! h
    have hbud : t ≤ budget n :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2*n+1)).mpr (by omega)
    exact finite_lower_bound n hn t hbud D (fun x => (hc x).trans (hd x))
  have ht₁ := ht.trans (min_le_left _ _)
  have ht₂ := ht.trans (min_le_right _ _)
  have ha : t ≤ 7 * 2^a := by
    have : 0 < 2^a := by positivity
    omega
  have hb : t ≤ (s+6) * 2^b := by
    have : 0 < 2^b := by positivity
    rw [add_mul, mul_comm s]
    rw [mul_add] at ht₂
    omega
  calc
    2^(2*n) = 2^n * 2^n := by rw [two_mul,pow_add]
    _ ≤ (7 * 2^a * (2*n+1)) * ((s+6)*2^b*(2*n+1)) :=
      Nat.mul_le_mul (hlow.trans (Nat.mul_le_mul_right _ ha))
        (hlow.trans (Nat.mul_le_mul_right _ hb))
    _ = 7 * (s+6) * (2*n+1)^2 * 2^(a+b) := by rw [pow_add]; ring
    _ ≤ 7 * (s+6) * (2*n+1)^2 * 2^(s+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab)
    _ = _ := by rw [pow_succ]; ring

/-- Unconditional, even when m is unrestricted. This is only a linear
lower bound on the existential size of the original counting table. -/
theorem hard_projection_lower (hn : 1 ≤ n) (C : Circuit (n+m) s)
    (hc : ∀ x, List.ofFn x ∈ hardLanguage ↔ accepts C x) :
    2*n < s + 3*n.log2 + 13 := by
  by_cases h : 2*n < s
  · omega
  have ht := hard_tradeoff hn C hc
  have hsmall : 14 * (s+6) * (2*n+1)^2 < 2^(3*n.log2+13) := by
    calc
      _ ≤ 14 * (8*n) * (3*n)^2 := by gcongr <;> omega
      _ = 1008*n^3 := by ring
      _ < 1024 * (2^(n.log2+1))^3 :=
        Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left Nat.lt_log2_self.le 3)
          (by positivity)
      _ = _ := by
        rw [show 1024 = 2^10 by decide, ← pow_mul, ← pow_add]
        ring_nf
  have hx := ht.trans_lt (Nat.mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2^s))
  rw [← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hx
  omega

end PvsNP.Projection
