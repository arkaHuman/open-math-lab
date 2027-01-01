import PvsNP.AdviceInvariant
import PvsNP.AdviceStep
import PvsNP.PolyIterate
import PvsNP.UnaryTools

/-!
# A single numeric hint shared by all witness queries

Keep a unary number outside the changing search word. All questions
during a single search use that same number, correct or not. The search
always terminates within a polynomial bound.
-/

namespace PvsNP.Advice
open Padding.Unary WriteBit

private theorem cut_size (x : Word) : (cut x).1 + (cut x).2.length ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons b x ih => cases b <;> simp [cut]; omega

private def carry (reply : Word → Bool) (w : Word) : Word :=
  block (cut w).1 (update (reply w) (cut w).2)

private theorem carry_length (reply : Word → Bool) (w : Word) (i : ℕ) :
    ((carry reply)^[i] w).length ≤ w.length+i := by
  have h (t : Word) : (carry reply t).length ≤ t.length+1 := by
    simp only [carry,block,List.length_append,List.length_replicate,List.length_cons,update_length]
    have := cut_size t
    omega
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans (Nat.succ_le_succ ih)

private theorem carry_poly (reply : Word → Bool) (h : InP {y | reply y = true}) :
    PolyTime (fun t : Word => (carry reply)^[t.length] t) := by
  have hc : PolyTime (carry reply) :=
    restore_poly (fromPair_poly.comp ((bit_poly reply h).joinWords cut_poly))
  simpa only [Polynomial.eval_X] using
    hc.iterate_bounded Polynomial.X Polynomial.X
      (fun w i => by simpa only [Polynomial.eval_X] using carry_length reply w i)

theorem hinted_search (V : Verifier) {A : Lang} (h : InP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ (x : Word) (i : ℕ),
      (∀ p : Word, p.length ≤ x.length → (block i (query x p) ∈ A ↔ Extends V x p)) →
      (∃ w : Word, w.length ≤ x.length ∧ V.AcceptsInTime x w (2*x.length)) →
      V.AcceptsInTime x (f (block i x)) (2*x.length) := by
  classical
  let reply : Word → Bool := fun y => decide (y ∈ A)
  have hp : InP {y | reply y = true} := by simpa [reply] using h
  obtain ⟨out,hout,hend⟩ := finish_query
  have run := (carry_poly reply hp).comp (restore_poly (start_query.comp cut_poly))
  refine ⟨_,(hout.comp cut_poly).comp run,fun x i hpred hx => ?_⟩
  obtain ⟨w,hw,ha⟩ := hx
  let ask := reply ∘ block i
  let g := fun y => update (ask y) y
  have hr (p : Word) (hpx : p.length ≤ x.length) :
      ask (query x p) = true ↔ Extends V x p := by
    simpa [ask,reply] using hpred p hpx
  have sem : Function.Semiconj (block i) g (carry reply) := by
    intro t
    simp only [carry,cut_block,g,ask,Function.comp_apply]
  let r := (block i (query x [])).length
  obtain ⟨p,hl,hs,hf⟩ := iterate_search V x ask g
    (fun p => update_query _ x p) (fun p => update_done _ x p) hr (initial hw ha) r
  have he : p.length = x.length+1 := by
    rw [hl]
    simp only [r,block,List.length_append,List.length_replicate,List.length_cons,
      query_length x [] (by simp)]
    omega
  simp only [Function.comp_apply,cut_block]
  rw [← sem.iterate_right r (query x []), hs, cut_block]
  simpa only [hend x p he] using feasible_end he hf

end PvsNP.Advice
