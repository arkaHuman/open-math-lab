import PvsNP.AdviceInvariant
import PvsNP.AdviceStep
import PvsNP.PolyIterate

/-!
# Running a deterministic witness proposal for each possible decider

The algorithm is polynomial even on inputs where its branch answers
are wrong. Only the correctness assertion requires accurate answers.
-/

namespace PvsNP.Advice

theorem search (V : Verifier) {A : Lang} (h : InP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x : Word,
      (∀ p : Word, p.length ≤ x.length → (query x p ∈ A ↔ Extends V x p)) →
      (∃ w : Word, w.length ≤ x.length ∧ V.AcceptsInTime x w (2*x.length)) →
      V.AcceptsInTime x (f x) (2*x.length) := by
  classical
  let reply : Word → Bool := fun y => decide (y ∈ A)
  have hp : InP {y | reply y = true} := by simpa [reply] using h
  obtain ⟨g,hg,hlen,hstep,hdone⟩ := make_step reply hp
  obtain ⟨out,hout,hend⟩ := finish_query
  have hg' := hg.iterate_length hlen
  refine ⟨_, hout.comp (hg'.comp start_query),fun x hpred hx => ?_⟩
  obtain ⟨w,hw,ha⟩ := hx
  have hr (p : Word) (hpx : p.length ≤ x.length) :
      reply (query x p) = true ↔ Extends V x p := by
    simpa [reply] using hpred p hpx
  obtain ⟨p,hl,hs,hf⟩ := iterate_search V x reply g (hstep x) (hdone x) hr
    (initial hw ha) (query x []).length
  have he : p.length = x.length+1 := by
    rw [hl,query_length x [] (by simp)]
    omega
  simp only [Function.comp_apply,hs,hend x p he]
  exact feasible_end he hf

end PvsNP.Advice
