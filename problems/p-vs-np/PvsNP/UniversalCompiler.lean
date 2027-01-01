import PvsNP.UniversalAccess
import PvsNP.UniformDiagonal

/-!
# From verifier statements to instruction trees

One iteration reads a fixed-width control word and executes the statement
at that label. A halted configuration is left in place. The final test
only examines the output stack of halted configurations.
-/

open Turing
namespace PvsNP.Universal
open UniformDiagonal

attribute [local instance] FinTM2.σFin FinTM2.kFin FinTM2.ΛFin

abbrev Control (V : Verifier) := Option V.tm.Λ × V.tm.σ

def view (V : Verifier) (L : Layout V.tm.Γ) (c : Control V → Word)
    (u : Cfg V.tm) (z : Word) : Data :=
  (pushWord (c (u.l,u.var))).eval (L.data u.stk z)

def advance (V : Verifier) (u : Cfg V.tm) : Cfg V.tm :=
  match u.l with
  | none => u
  | some l => TM2.stepAux (V.tm.m l) u.var u.stk

def outBit (V : Verifier) (o : Option (V.tm.Γ V.tm.k₁)) : Bool :=
  (o.map V.outEquiv).getD false

def verdict (V : Verifier) (u : Cfg V.tm) : Bool :=
  u.l.isNone && outBit V (u.stk V.tm.k₁).head?

theorem command (V : Verifier) (L : Layout V.tm.Γ) (c : Control V → Word)
    (hL : ∀ k (a b : V.tm.Γ k), L.bits k a = L.bits k b →
      ∀ r ∈ allReaders V.tm.m, ∀ v, r k a v = r k b v)
    (q : TM2.Stmt V.tm.Γ V.tm.Λ V.tm.σ) (hq : readers q ⊆ allReaders V.tm.m)
    (v : V.tm.σ) :
    ∃ t : Tree, ∀ S : Store V.tm.Γ, ∀ z : Word,
      t.eval (L.data S z) = view V L c (TM2.stepAux q v S) z := by
  induction q generalizing v with
  | push k f q ih =>
    obtain ⟨s,hs⟩ := L.write k (f v)
    obtain ⟨t,ht⟩ := ih hq v
    refine ⟨.seq s t, fun S z => ?_⟩
    rw [Tree.eval,hs,ht]
    rfl
  | peek k f q ih =>
    have h' := List.cons_subset.mp hq
    choose cont hc using ih h'.2
    have eqv : ∀ a b, L.bits k a = L.bits k b → f v (some a) = f v (some b) :=
      fun a b he => by simpa [observe] using hL k a b he (observe k f) h'.1 v
    obtain ⟨t,ht⟩ := L.read k false (f v) eqv cont
    refine ⟨t, fun S z => ?_⟩
    rw [ht,hc]
    rfl
  | pop k f q ih =>
    have h' := List.cons_subset.mp hq
    choose cont hc using ih h'.2
    have eqv : ∀ a b, L.bits k a = L.bits k b → f v (some a) = f v (some b) :=
      fun a b he => by simpa [observe] using hL k a b he (observe k f) h'.1 v
    obtain ⟨t,ht⟩ := L.read k true (f v) eqv cont
    refine ⟨t, fun S z => ?_⟩
    rw [ht,hc]
    rfl
  | load f q ih => exact ih hq (f v)
  | branch f y n iy inn =>
    have h' := List.append_subset.mp hq
    simp only [TM2.stepAux]
    cases f v
    · exact inn h'.2 v
    · exact iy h'.1 v
  | goto f => exact ⟨pushWord (c (some (f v),v)), fun _ _ => rfl⟩
  | halt => exact ⟨pushWord (c (none,v)), fun _ _ => rfl⟩

theorem tick_exists (V : Verifier) (L : Layout V.tm.Γ) (c : Control V → Word)
    (n : ℕ) (hi : Function.Injective c) (hl : ∀ a, (c a).length = n)
    (hL : ∀ k (a b : V.tm.Γ k), L.bits k a = L.bits k b →
      ∀ r ∈ allReaders V.tm.m, ∀ v, r k a v = r k b v) :
    ∃ tick : Tree, ∀ u z,
      tick.eval (view V L c u z) = view V L c (advance V u) z := by
  have aux (a : Control V) : ∃ t : Tree, ∀ S : Store V.tm.Γ, ∀ z,
      t.eval (L.data S z) = view V L c (advance V ⟨a.1,a.2,S⟩) z := by
    obtain ⟨_|l,v⟩ := a
    · exact ⟨pushWord (c (none,v)),fun _ _ => rfl⟩
    · exact command V L c hL (V.tm.m l) (readers_subset _ _) v
  choose body hb using aux
  refine ⟨readCode c n body, ?_⟩
  rintro ⟨l,v,S⟩ z
  rw [view,eval_pushWord,eval_readCode c n body hi hl (l,v) (L.data S z)]
  exact hb (l,v) S z

theorem post_exists (V : Verifier) (L : Layout V.tm.Γ) (c : Control V → Word)
    (n : ℕ) (hi : Function.Injective c) (hl : ∀ a, (c a).length = n)
    (hOut : ∀ a b : V.tm.Γ V.tm.k₁, L.bits _ a = L.bits _ b → a = b) :
    ∃ post : Tree, ∀ u z, (top (post.eval (view V L c u z))).getD false = verdict V u := by
  obtain ⟨s,hs⟩ := L.read V.tm.k₁ false (outBit V)
    (fun a b he => by rw [hOut a b he]) (fun b => .action (.push (some b)))
  let finish := fun a : Control V => if a.1.isNone then s else Tree.action (.push (some false))
  refine ⟨readCode c n finish, ?_⟩
  rintro ⟨l,v,S⟩ z
  rw [view,eval_pushWord,eval_readCode c n finish hi hl (l,v) (L.data S z)]
  cases l
  · change (top (s.eval _)).getD false = _
    rw [hs]
    rfl
  · rfl


theorem verdict_iff (V : Verifier) (u : Cfg V.tm) (n : ℕ) :
    verdict V ((advance V)^[n] u) = true ↔ acceptsBy V.tm.m V.tm.k₁ V.outEquiv u n := by
  have final (o : Option (V.tm.Γ V.tm.k₁)) :
      outBit V o = true ↔ o = some (V.outEquiv.symm true) := by
    cases o <;> simp [outBit, Equiv.eq_symm_apply]
  induction n generalizing u with
  | zero =>
    obtain ⟨_|l,v,S⟩ := u
    · rw [acceptsBy_halt]
      exact final _
    · simp [verdict,acceptsBy,runP]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (advance V u)).trans ?_
    obtain ⟨_|l,v,S⟩ := u
    · change acceptsBy _ _ _ ⟨none,v,S⟩ n ↔ _
      rw [acceptsBy_halt,acceptsBy_halt]
    · exact (acceptsBy_succ _ _ _ l v S n).symm

theorem verdict_init (V : Verifier) (x w : Word) (n : ℕ) :
    verdict V ((advance V)^[n] (V.init x w)) = true ↔ V.AcceptsInTime x w n := by
  rw [verdict_iff]
  simp only [Verifier.AcceptsInTime,run_eq_runP,acceptsBy]

end PvsNP.Universal
