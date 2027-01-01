import PvsNP.QuerySupport
import PvsNP.PeriodicReply
import PvsNP.PeriodicSeek

/-!
# A linear-time rule defeats the alternating example

Every extension question begins with an even unary number. Reading
just this number modulo four, with a special case at two, generates
the entire alternating prefix independently of the instruction tape.
-/

namespace PvsNP.Universal.Positive
open Advice Padding.Unary

theorem periodic_index :
    ∃ j, ∀ x : Word, ∀ n, 2*n ≤ (input x).length →
      (guess j x).take (2*n) = alternating n := by
  obtain ⟨j,hj⟩ := reply_complete periodic_inP
  refine ⟨j,fun x n hn => periodic_prefix _ ?_ _ _ hn⟩
  intro y
  rw [hj]
  simp only [Set.mem_ofPred_eq,periodic,decide_eq_true_eq]

theorem alternating_limit :
    ∃ K, ∀ k ≥ K, ∀ n : ℕ, ∀ t : List Op, 2*n ≤ (input (encode t)).length →
      (∀ u, u.take (2*n) = alternating n → result t u = true) →
      ∀ w, miss k t w = false := by
  obtain ⟨j,hj⟩ := periodic_index
  refine ⟨j+1,fun k hk n t hlen ht w => (Bool.not_eq_true _).mp fun h => ?_⟩
  obtain ⟨_,_,_,hf⟩ := (miss_iff _ _ _).mp h
  exact Bool.false_ne_true ((hf j hk).symm.trans (ht _ (hj _ n hlen)))

end PvsNP.Universal.Positive
