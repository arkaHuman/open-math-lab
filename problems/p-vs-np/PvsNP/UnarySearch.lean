import PvsNP.AdviceStep
import PvsNP.PolyIterate
import PvsNP.Complement

/-!
# Searching a polynomial range of unary prefixes

Start with the longest allowed prefix. On rejection, remove one true
bit from the front if present. An accepted word or a word starting at
the separator is fixed. This finds the largest accepting index if one
exists and leaves the zero-index candidate otherwise.
-/

open Turing
namespace PvsNP
open Padding.Unary

namespace UnarySearch

private def advance (b : Bool) (x : Word) : Word :=
  if b then x else if x.head?.getD false then x.tail else x

/-- On `joinWords [b] x` the second bit is b and the first three bits
precede x. The machine also halts on shorter inputs. -/
private def machine : Decider where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Bool
    initialState := false
    m := fun _ =>
      .pop () (fun v _ => v)
        (.pop () (fun _ o => o.getD false)
          (.pop () (fun v _ => v)
            (.branch id .halt
              (.peek () (fun _ o => o.getD false)
                (.branch id (.pop () (fun v _ => v) .halt) .halt))))) }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private theorem read_poly :
    PolyTime (fun y : Word => advance (y.tail.head?.getD false) y.tail.tail.tail) := by
  refine ⟨machine, 1, fun y => ?_⟩
  match y with
  | [] | [_] | [_, true] | _ :: true :: _ :: _ | [_, false] | [_, false, _] |
      _ :: false :: _ :: false :: _ | _ :: false :: _ :: true :: _ =>
    exact ⟨1, by simp, _, rfl, rfl, rfl⟩

private theorem advance_length (b : Bool) (x : Word) : (advance b x).length ≤ x.length := by
  unfold advance
  split_ifs <;> simp

private theorem descend (f : Word → Bool) (x : Word) (n t : ℕ) (ht : n ≤ t) :
    ∃ i ≤ n, (fun y => advance (f y) y)^[t] (block n x) = block i x ∧
      (i ≠ 0 → f (block i x) = true) ∧
      ∀ j ≤ n, f (block j x) = true → j ≤ i := by
  let step := fun y => advance (f y) y
  induction n generalizing t with
  | zero =>
    have h : step (block 0 x) = block 0 x := by simp [step, advance, block]
    exact ⟨0, le_rfl, Function.iterate_fixed h t, by simp, fun _ hj _ => hj⟩
  | succ n ih =>
    by_cases ha : f (block (n+1) x) = true
    · have h : step (block (n+1) x) = block (n+1) x := by simp [step, advance, ha]
      exact ⟨n+1, le_rfl, Function.iterate_fixed h t, fun _ => ha, fun _ hj _ => hj⟩
    · cases t with
      | zero => omega
      | succ t =>
        have h : step (block (n+1) x) = block n x := by
          simp only [step, advance, ite_eq_right ha]
          simp [block, List.replicate_succ]
        obtain ⟨i, hi, he, hx, hm⟩ := ih t (by omega)
        refine ⟨i, by omega, ?_, hx, ?_⟩
        · exact (Function.iterate_succ_apply step t _).trans
            ((congrArg (step^[t]) h).trans he)
        · intro j hj hyes
          by_cases e : j = n+1
          · exact (ha (e ▸ hyes)).elim
          · exact hm j (by omega) hyes

end UnarySearch

open UnarySearch

/-- Produce the largest accepting candidate, defaulting to index zero. -/
theorem InP.search_unary {L : Lang} (h : InP L) (p : Polynomial ℕ) :
    ∃ g : Word → Word, PolyTime g ∧ ∀ x : Word, ∃ i ≤ p.eval x.length,
      g x = block i x ∧ (i ≠ 0 → block i x ∈ L) ∧
        ∀ j ≤ p.eval x.length, block j x ∈ L → j ≤ i := by
  classical
  let f : Word → Bool := fun x => decide (x ∈ L)
  have hb := Advice.WriteBit.bit_poly f (by simpa [f] using h)
  have hs : PolyTime (fun y => advance (f y) y) :=
    read_poly.comp (hb.joinWords polyTime_id)
  have hi := hs.iterate_poly (fun y => advance_length _ y) Polynomial.X
  have hp : PolyTime (fun x : Word => block (p.eval x.length) x) :=
    evaluate false p (fun _ => 0) polyTime_id
  refine ⟨_, hi.comp hp, fun x => ?_⟩
  simp only [Function.comp_apply, Polynomial.eval_X]
  simpa only [f, decide_eq_true_eq] using
    descend f x (p.eval x.length) (block (p.eval x.length) x).length (by simp [block])

/-- P is closed under existential search over a polynomial unary range. -/
theorem InP.exists_unary {L : Lang} (h : InP L) (p : Polynomial ℕ) :
    InP {x | ∃ i ≤ p.eval x.length, block i x ∈ L} := by
  obtain ⟨g, hg, hs⟩ := h.search_unary p
  refine Reduces.inP ⟨g, hg, fun x => ?_⟩ h
  obtain ⟨i, hi, he, ha, hm⟩ := hs x
  rw [he]
  constructor
  · rintro ⟨j, hj, hy⟩
    have := hm j hj hy
    by_cases e : j = i
    · exact e ▸ hy
    · exact ha (by omega)
  · exact fun hy => ⟨i, hi, hy⟩

/-- The dual universal search follows by complement. -/
theorem InP.forall_unary {L : Lang} (h : InP L) (p : Polynomial ℕ) :
    InP {x | ∀ i ≤ p.eval x.length, block i x ∈ L} := by
  convert (h.compl.exists_unary p).compl using 1
  ext x
  simp

end PvsNP

#print axioms PvsNP.InP.search_unary
#print axioms PvsNP.InP.exists_unary
#print axioms PvsNP.InP.forall_unary
