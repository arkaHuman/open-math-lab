import PvsNP.DirectSearch
import PvsNP.AlternatingTape

/-!
# A periodic reply rule generates alternating witness bits

The final query has a unary prefix of length two. Its true reply
terminates the header. In reverse order the preceding prefix lengths
are 4, 6, 8, 10, and so on, producing alternating true and false bits.
-/

namespace PvsNP.Universal.Positive

open Advice Padding.Unary

theorem periodic_prefix (f : Word → Bool)
    (hf : ∀ z : Word, f z = true ↔ (cut z).1 = 2 ∨ (cut z).1 % 4 = 0)
    (x : Word) (n : ℕ) (hn : 2*n ≤ x.length) :
    (seek f x).take (2*n) = alternating n := by
  have reply (i : ℕ) : f (query x (replySuffix f x i)) = true ↔
      2*(x.length+1-i) = 2 ∨ (2*(x.length+1-i)) % 4 = 0 := by
    have hq (p : Word) : query x p = block (2*(x.length+1-p.length)) (joinWords p x) := by
      simp [query, block]
    rw [hf, hq, cut_block, replySuffix_length]
  have finish : seek f x = replySuffix f x x.length := by
    have h := (reply x.length).mpr (by omega)
    simp only [seek, replySuffix, h]
    rfl
  have pairs (k i : ℕ) (hki : 2*k ≤ i) (hi : i ≤ x.length)
      (hp : i % 2 = x.length % 2) :
      (replySuffix f x i).take (2*k) = alternating k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
      have h₁ := (reply (j+1)).mpr (by omega)
      have h₂ : f (query x (replySuffix f x j)) = false :=
        (Bool.not_eq_true _).mp (mt (reply j).mp (by omega))
      rw [replySuffix]
      simp only [h₁]
      rw [replySuffix]
      simp only [h₂, show 2*(k+1) = 2*k+1+1 by omega, List.take_succ_cons, alternating]
      rw [ih j (by omega) (by omega) (by omega)]
  rw [finish]
  exact pairs n _ hn le_rfl rfl

end PvsNP.Universal.Positive
