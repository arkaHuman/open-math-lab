import PvsNP.PositiveDepth
import PvsNP.RecordReply
import PvsNP.RecordPrefix
import PvsNP.QueryIndex
import PvsNP.IndexedBit
import PvsNP.StreamLimit

/-!
# Every deterministic polynomial-time proposal has a fixed index

A reply function can read the original tape from its question. Compute
the proposed witness, truncate it to the number of input bits, and read
the appropriate bit of the reversed witness with a true terminator.
Additional replies are false. The search will return exactly the
truncated proposal. The interpreter cannot inspect the discarded bits.

For a polynomial list of proposals, search for a successful index
before recording the proposal. This still gives one fixed index.
-/

namespace PvsNP.Universal.Positive
open Advice Padding.Unary Polynomial

private def unpad (x : Word) : Word := (cut (cut x).2).2

private theorem unpad_input (x : Word) : unpad (input x) = x := by
  have e : input x = block ((x.length+3)^2) (block x.length x) := by
    simp [input,Padding.pack,block]
  simp only [e,unpad,cut_block]

theorem represents {f : Word → Word} (hf : PolyTime f) :
    ∃ j, ∀ x, guess j x = (f x).take x.length := by
  have hu : PolyTime unpad := cut_poly.comp cut_poly
  obtain ⟨g,hg,hquery⟩ := place ((record_prefix hf).comp hu)
  let L : Lang := {x : Word | ((cut (g x)).2)[(cut (g x)).1]?.getD false = true}
  have hl : InP L := Reduces.inP ⟨g,hg,fun _ => Iff.rfl⟩ indexed_default
  obtain ⟨j,hj⟩ := reply_complete hl
  refine ⟨j,fun x => record_reply (reply j) (input x) _ ?_ ?_⟩
  · simp only [input,Padding.length_pack,List.length_take]
    omega
  · intro p
    apply Bool.eq_iff_iff.mpr
    rw [hj]
    simp only [L, Set.mem_ofPred_eq,hquery,Function.comp_apply,unpad_input,cut_block]

theorem same_result {f : Word → Word} (hf : PolyTime f) :
    ∃ j, ∀ t : List Op, result t (guess j (encode t)) = result t (f (encode t)) := by
  obtain ⟨j,hj⟩ := represents hf
  refine ⟨j,fun t => ?_⟩
  rw [hj,result_take _ _ _ (by rw [length_encode]; omega)]

theorem eventually_misses {f : Word → Word} (hf : PolyTime f) :
    ∃ K, ∀ k ≥ K, ∀ t w, miss k t w = true → result t (f (encode t)) = false := by
  obtain ⟨j,hj⟩ := same_result hf
  refine ⟨j+1,fun k hk t w h => ?_⟩
  rw [← hj]
  exact ((miss_iff _ _ _).mp h).2.2.2 j hk

/-- One index wins on every tape for which any member of a list wins.
The list is defined by a polynomial-time function and a unary index. -/
theorem dominates_list {f : Word → Word} (hf : PolyTime f) (r : Polynomial ℕ) :
    ∃ j, ∀ t : List Op, ∀ i ≤ r.eval (encode t).length,
      result t (f (block i (encode t))) = true → result t (guess j (encode t)) = true := by
  obtain ⟨M,p,hM⟩ := hf
  let b := r + 1 + X
  let q := b + C (pushBound M.tm) * p.comp b
  have hp : PolyTime f := ⟨M,p,hM⟩
  let L : Lang := {x | (cut x).2 ∈ Runner.verifier.atWord ((X+3)^2) q (f x)}
  have hL : InP L := Runner.verifier.inP_proposed_on _ _ cut_poly hp
  have ok (i : ℕ) (t : List Op) (hi : i ≤ r.eval (encode t).length) :
      block i (encode t) ∈ L ↔ result t (f (block i (encode t))) = true := by
    have hb : (f (block i (encode t))).length ≤ q.eval (encode t).length := by
      have le : (block i (encode t)).length ≤ b.eval (encode t).length := by
        simp only [b,eval_add,eval_X,eval_one,block,List.length_append,List.length_replicate,
          List.length_cons]
        omega
      simp only [q,eval_add,eval_mul,eval_C,eval_comp]
      exact (hM.length_le _).trans (Nat.add_le_add le (Nat.mul_le_mul_left _ (poly_eval_mono p le)))
    simp only [L,Set.mem_ofPred_eq,cut_block,Verifier.atWord,hb,true_and,eval_pow,
      eval_add,eval_X,eval_ofNat,Runner.accepts_iff]
  obtain ⟨g,hg,hs⟩ := hL.search_unary r
  obtain ⟨j,hj⟩ := same_result (hp.comp hg)
  refine ⟨j,fun t i hi he => ?_⟩
  obtain ⟨a,ha',ha,hyes,hmax⟩ := hs (encode t)
  rw [hj,Function.comp_apply,ha,← ok a t ha']
  have hx := (ok i t hi).mpr he
  by_cases hn : a = 0
  · rwa [← show i = a by have := hmax i hi hx; omega]
  · exact hyes hn

theorem eventually_misses_list {f : Word → Word} (hf : PolyTime f) (r : Polynomial ℕ) :
    ∃ K, ∀ k ≥ K, ∀ t w, miss k t w = true → ∀ i ≤ r.eval (encode t).length,
      result t (f (block i (encode t))) = false := by
  obtain ⟨j,hj⟩ := dominates_list hf r
  refine ⟨j+1,fun k hk t w h i hi => (Bool.not_eq_true _).mp fun he => ?_⟩
  exact Bool.false_ne_true ((((miss_iff _ _ _).mp h).2.2.2 j hk).symm.trans (hj t i hi he))

/-- Every sufficiently deep certificate defeats reading the guards
in reverse order. The threshold is independent of the length. -/
theorem guard_limit :
    ∃ K, ∀ k ≥ K, ∀ t w, miss k t w = true → result t (t.filterMap guardBit).reverse = false := by
  obtain ⟨f,hf,he⟩ := extract_ops guardBit
  obtain ⟨K,hK⟩ := eventually_misses hf
  refine ⟨K,fun k hk t w h => ?_⟩
  rw [← he]
  exact hK k hk t w h

end PvsNP.Universal.Positive
