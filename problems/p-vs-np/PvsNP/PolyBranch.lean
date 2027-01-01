import PvsNP.PolyPair
import PvsNP.AdviceStep
import PvsNP.AdviceOutput

/-!
# Branching between two polynomial-time functions

Pair the decision bit with two marked output words. If the bit is true,
keep both words. Otherwise skip the first one. In either case the usual
marked-word parser recovers the desired output.
-/

open Turing
namespace PvsNP
namespace PolyBranch

private def skip : Word → Word
  | [] | [true] => []
  | false :: x => x
  | true :: _ :: x => skip x

private theorem skip_join (x y : Word) : skip (joinWords x y) = y := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

private def select (x : Word) : Word :=
  if x.tail.head?.getD false then x.tail.tail.tail else skip x.tail.tail.tail

private def prog : Bool → TM2.Stmt (fun _ : Unit => Bool) Bool Bool
  | false =>
    .pop () (fun v _ => v)
      (.pop () (fun _ o => o.getD false)
        (.pop () (fun v _ => v)
          (.branch id (.load (fun _ => false) .halt)
            (.load (fun _ => false) (.goto (fun _ => true))))))
  | true =>
    .pop () (fun _ o => o.getD false)
      (.branch id (.pop () (fun _ _ => false) (.goto (fun _ => true))) .halt)

private def machine : Decider where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Bool
    initialState := false
    m := prog }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private def cfg (p : Option Bool) (x : Word) : TM2.Cfg (fun _ : Unit => Bool) Bool Bool :=
  ⟨p, false, fun _ => x⟩

private theorem run_skip (x : Word) :
    ∃ t ≤ x.length + 1, runP prog (cfg (some true) x) t = some (cfg none (skip x)) := by
  induction x using skip.induct with
  | case1 => exact ⟨1, le_rfl, rfl⟩
  | case2 => exact ⟨2, le_rfl, rfl⟩
  | case3 x => exact ⟨1, by omega, rfl⟩
  | case4 b x ih =>
    obtain ⟨t, ht, hr⟩ := ih
    refine ⟨t+1, by simp; omega, ?_⟩
    rw [runP_succ']
    exact hr

private theorem run_select (x : Word) :
    ∃ t ≤ x.length + 2, runP prog (cfg (some false) x) t = some (cfg none (select x)) := by
  have hs : TM2.step prog (cfg (some false) x) =
      some (cfg (if x.tail.head?.getD false then none else some true) x.tail.tail.tail) := by
    change some (bif x.tail.head?.getD false then cfg none x.tail.tail.tail
      else cfg (some true) x.tail.tail.tail) = _
    cases x.tail.head?.getD false <;> rfl
  unfold select
  split <;> rename_i h
  · rw [ite_eq_left h] at hs
    exact ⟨1, by omega, hs⟩
  · rw [ite_eq_right h] at hs
    obtain ⟨t, ht, hr⟩ := run_skip x.tail.tail.tail
    refine ⟨t+1, by simp only [List.length_tail] at ht; omega, ?_⟩
    rw [runP_succ', hs]
    exact hr

private theorem select_poly : PolyTime select := by
  refine ⟨machine, Polynomial.X + 2, fun x => ?_⟩
  obtain ⟨t, ht, hr⟩ := run_select x
  have he : machine.init x = cfg (some false) x := by
    unfold Decider.init cfg
    congr 1
    funext k
    change Unit at k
    cases k
    exact List.map_id x
  refine ⟨t, by simpa using ht, cfg none (select x), ?_, rfl, (List.map_id _).symm⟩
  rw [run_eq_runP, he]
  exact hr

private theorem select_pair (b : Bool) (x y z : Word) :
    Advice.Extract.parse (select (joinWords [b] (joinWords x (joinWords y z)))) =
      if b then x else y := by
  change Advice.Extract.parse (if b then joinWords x (joinWords y z)
    else skip (joinWords x (joinWords y z))) = _
  cases b <;> simp [skip_join, Advice.Extract.parse_join]

end PolyBranch

/-- Polynomial-time functions are closed under a polynomial-time condition. -/
theorem InP.branch {A : Lang} (h : InP A) {f g : Word → Word}
    (hf : PolyTime f) (hg : PolyTime g) [DecidablePred (· ∈ A)] :
    PolyTime (fun x => if x ∈ A then f x else g x) := by
  have hb := Advice.WriteBit.bit_poly (fun x => decide (x ∈ A)) (by simpa using h)
  have hp := hb.joinWords (hf.joinWords (hg.joinWords polyTime_id))
  simpa only [Function.comp_def, PolyBranch.select_pair, decide_eq_true_eq] using
    Advice.Extract.poly.comp (PolyBranch.select_poly.comp hp)

end PvsNP

#print axioms PvsNP.InP.branch
