import PvsNP.PairToMiss
import PvsNP.MissToPair
import PvsNP.BoundedChallenge
import PvsNP.BoundedPositive

/-!
# Comparing the two finite searches

The length budget in the pair search limits both endpoints and
the check for invalid programs. The positive search bounds the number
of instructions. Neither implication assumes that one of the searches
is successful at every depth. The change in depth is not quantified
effectively. The comparison is between certificate lengths, not
between times taken by exhaustive searches.
-/

namespace PvsNP.Universal.Positive
open Polynomial FiniteChallenge PairSearch

/-- Going from a pair to a positive certificate always uses the same
affine size bound. Only the required depth depends on j. -/
theorem bounded_to_success :
    ∃ a b : ℕ, 2 ≤ a ∧ ∀ j, ∃ K, ∀ k ≥ K, ∀ N,
      bounded fixed k N = true → success j (a*N+b) = true := by
  obtain ⟨T,a,b,ha,_,hl,hm⟩ := uniform_pair_to_miss
  refine ⟨a,b,ha,fun j => ?_⟩
  obtain ⟨K,hK⟩ := hm j
  refine ⟨max j K,fun k hk N h => ?_⟩
  obtain ⟨x,y,hlen,_,hc⟩ := (bounded_iff_check _ _ _).mp h
  obtain ⟨hx,hy,hle,_⟩ := verdicts hc
  rw [proposal_encode] at hx hy hle
  have hprof : profile fixed k x = profile fixed k y := by
    have hgood := of_decide_eq_true hc
    unfold Good at hgood
    rw [proposal_encode] at hgood
    funext i
    rcases hgood.2.2.2.2 i.val with he | ⟨t,ht⟩
    · exact he
    · exact (Bool.false_ne_true (ht.symm.trans (i.property t))).elim
  change x ∈ FixedClocks.language fixed at hx
  rw [← fixedVerifier_lang] at hx
  simp only [UniformDiagonal.witnessLang,Set.mem_ofPred_eq,eval_X] at hx
  obtain ⟨w,hw,he⟩ := hx
  refine (success_iff _ _).mpr ⟨T x,w.reverse,?_,hK k (by omega) x y w
    ((le_max_left _ _).trans (hk.trans hle)) hw he hy hprof⟩
  rw [hl]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _

/-- The reverse implication uses a polynomial that may depend on
the desired target depth k. It includes the validity budget. -/
theorem success_to_bounded (k : ℕ) :
    ∃ (K : ℕ) (P : Polynomial ℕ), ∀ j ≥ K, ∀ N,
      success j N = true → bounded fixed k (P.eval N) = true := by
  obtain ⟨K,Q,hQ⟩ := miss_to_check k
  refine ⟨K,Q.comp (4*X) + C (2^k),fun j hj N h => ?_⟩
  obtain ⟨t,w,hl,hm⟩ := (success_iff _ _).mp h
  obtain ⟨hk,ha,_⟩ := hQ j hj t w hm
  apply bounded_mono (bounded_of_window hk ha)
  rw [eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,eval_C,length_encode]
  exact Nat.add_le_add_right (poly_eval_mono Q (Nat.mul_le_mul_left _ hl)) _

/-- These implications alone recover the all-depth equivalence. -/
theorem finite_equivalence :
    (∀ k, ∃ N, bounded fixed k N = true) ↔ ∀ j, ∃ N, success j N = true := by
  constructor
  · intro h j
    obtain ⟨a,b,_,hs⟩ := bounded_to_success
    obtain ⟨K,hK⟩ := hs j
    obtain ⟨N,hN⟩ := h K
    exact ⟨_,hK K le_rfl N hN⟩
  · intro h k
    obtain ⟨K,P,hK⟩ := success_to_bounded k
    obtain ⟨N,hN⟩ := h K
    exact ⟨_,hK K le_rfl N hN⟩

end PvsNP.Universal.Positive
