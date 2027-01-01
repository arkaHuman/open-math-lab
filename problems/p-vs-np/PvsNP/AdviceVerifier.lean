import PvsNP.AdviceQuery
import PvsNP.ClockRun
import PvsNP.VerifierPrecomp

/-!
# Verification with a supplied witness suffix

The initial unary block makes room for exactly the missing witness bits.
The parser moves them onto a scratch stack, rejects overlong witnesses,
then pushes the delimiter and the supplied suffix. After reversing the
scratch stack it strips the unary header and enters the given verifier.

The language is defined on all words. The simulation theorem is needed
only on well-formed queries satisfying the stipulated time promise.
-/

open Turing
namespace PvsNP.Advice

open UniformDiagonal Padding

namespace Parser

variable (V : Verifier)

private def jump (l : Label V) (u : Option Bool := none) : Instr V :=
  .load (fun _ => (V.tm.initialState, u)) (.goto (fun _ => l))

private def read (yes no : Instr V) : Instr V :=
  .pop (.inl V.tm.k₀) (fun v z => (v.1, z.map V.inEquiv))
    (.branch (fun v => v.2.getD false) yes no)

private def discard (q : Instr V) : Instr V :=
  .pop (.inl V.tm.k₀) (fun v _ => v) q

private def collect : Instr V :=
  read V
    (discard V (.pop (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
      (.branch (fun v => v.2.isSome)
        (.push (.inr true) (fun v => v.2.getD false) (jump V (.inr 0) (some true)))
        (jump V (.inr 0) (some true)))))
    (.peek (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
      (.branch (fun v => v.2.isSome) (reject V)
        (.push (.inr true) (fun _ => true) (jump V (.inr 1)))))

private def phases : Fin 3 → Instr V
  | 0 => .branch (fun v => v.2.isSome) (collect V)
    (discard V (discard V (jump V (.inr 0) (some true))))
  | 1 => read V
    (read V
      (.push (.inr true) (fun _ => true) (jump V (.inr 1)))
      (.push (.inr true) (fun _ => false) (jump V (.inr 1))))
    (jump V (.inr 2))
  | 2 => .branch (fun v => v.2.isSome)
    (.pop (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
      (.branch (fun v => v.2.getD true) (jump V (.inl V.tm.main))
        (jump V (.inr 2) (some true))))
    (.pop (.inr true) (fun v z => (v.1, z))
      (.branch (fun v => v.2.isSome)
        (.push (.inl V.kw) (fun v => V.witEquiv.symm (v.2.getD false)) (jump V (.inr 2)))
        (jump V (.inr 2) (some true))))

private def verifier := machine V (phases V) (fun l => liftCommand V (V.tm.m l))
private def code := program V (phases V) (fun l => liftCommand V (V.tm.m l))

private def store (x w : Word) (c : ℕ) (z : Word) : ∀ k, List (Alphabet V k)
  | .inl k => (V.init x w).stk k
  | .inr false => List.replicate c true
  | .inr true => z

private def stage (l : Fin 3) (u : Option Bool) (x w : Word) (c : ℕ) (z : Word) : Config V :=
  ⟨some (.inr l), (V.tm.initialState, u), store V x w c z⟩

variable (x w : Word) (c : ℕ) (z : Word)

private theorem store_in : store V x w c z (.inl V.tm.k₀) = x.map V.inEquiv.symm := by
  simp [store, Verifier.init]

private theorem store_wit : store V x w c z (.inl V.kw) = w.map V.witEquiv.symm := by
  simp [store, Verifier.init, V.kw_ne]

private theorem set_in (y : Word) :
    Function.update (store V x w c z) (.inl V.tm.k₀) (y.map V.inEquiv.symm) =
      store V y w c z := by
  funext k
  rcases k with k | b
  · by_cases h : k = V.tm.k₀
    · subst k; rw [Function.update_self, store_in]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.tm.k₀ := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne hd]
      simp only [store, Verifier.init, Function.update_of_ne h]; rfl
  · cases b <;> rfl

private theorem set_wit (y : Word) :
    Function.update (store V x w c z) (.inl V.kw) (y.map V.witEquiv.symm) =
      store V x y c z := by
  funext k
  rcases k with k | b
  · by_cases h : k = V.kw
    · subst k; rw [Function.update_self, store_wit]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.kw := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne hd]
      by_cases h' : k = V.tm.k₀
      · subst k; rw [store_in, store_in]
      · simp only [store, Verifier.init, Function.update_of_ne h', Function.update_of_ne h]; rfl
  · cases b <;> rfl

private theorem set_scratch (y : Word) :
    Function.update (store V x w c z) (.inr true) y = store V x w c y := by
  funext k
  rcases k with k | (_ | _) <;> rfl

private theorem read_cons (u : Option Bool) (yes no : Instr V) (b : Bool) :
    TM2.stepAux (read V yes no) (V.tm.initialState, u) (store V (b :: x) w c z) =
      TM2.stepAux (cond b yes no) (V.tm.initialState, some b) (store V x w c z) := by
  rw [read, TM2.stepAux, store_in]
  change TM2.stepAux _ (V.tm.initialState, some (V.inEquiv (V.inEquiv.symm b)))
    (Function.update (store V (b :: x) w c z) (.inl V.tm.k₀) (x.map V.inEquiv.symm)) = _
  rw [Equiv.apply_symm_apply, set_in]
  cases b <;> rfl

private theorem initial :
    (verifier V).init x w = stage V 0 none x w 0 [] := by
  unfold Verifier.init stage
  congr 1
  change Function.update (Function.update
    (fun _ => [] : ∀ k, List (Alphabet V k)) (.inl V.kw) (w.map V.witEquiv.symm))
    (.inl V.tm.k₀) (x.map V.inEquiv.symm) = store V x w 0 []
  funext k
  rcases k with k | (_ | _)
  · by_cases hk : k = V.tm.k₀
    · subst k; rw [Function.update_self, store_in]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.tm.k₀ := fun e => hk (Sum.inl.inj e)
      by_cases hw : k = V.kw
      · subst k; rw [Function.update_of_ne hd, Function.update_self, store_wit]; rfl
      · have he : (Sum.inl k : Key V) ≠ .inl V.kw := fun e => hw (Sum.inl.inj e)
        rw [Function.update_of_ne hd, Function.update_of_ne he]
        simp only [store, Verifier.init, Function.update_of_ne hk, Function.update_of_ne hw]
        rfl
  · rfl
  · rfl

private theorem discard_cons (u : Option Bool) (q : Instr V) (b : Bool) :
    TM2.stepAux (discard V q) (V.tm.initialState, u) (store V (b :: x) w c z) =
      TM2.stepAux q (V.tm.initialState, u) (store V x w c z) := by
  rw [discard, TM2.stepAux, store_in]
  exact congrArg (TM2.stepAux q (V.tm.initialState, u)) (set_in V (b::x) w c z x)

private theorem start_step :
    TM2.step (code V) (stage V 0 none (true :: true :: x) w 0 []) =
      some (stage V 0 (some true) x w 0 []) := by
  change some (TM2.stepAux (discard V (discard V (jump V (.inr 0) (some true))))
    (V.tm.initialState, none) (store V (true :: true :: x) w 0 [])) = _
  rw [discard_cons, discard_cons]
  rfl

private theorem collect_step :
    TM2.step (code V) (stage V 0 (some true) x w c z) =
      some (TM2.stepAux (collect V) (V.tm.initialState, some true) (store V x w c z)) := rfl

private theorem witness_step (b : Bool) :
    TM2.step (code V) (stage V 0 (some true) (true :: true :: x) (b :: w) c z) =
      some (stage V 0 (some true) x w c (b :: z)) := by
  simp only [collect_step, collect, read_cons, Bool.cond_true, discard_cons]
  rw [TM2.stepAux, store_wit]
  change some (TM2.stepAux _ (V.tm.initialState, some (V.witEquiv (V.witEquiv.symm b)))
    (Function.update (store V x (b :: w) c z) (.inl V.kw) (w.map V.witEquiv.symm))) = _
  rw [Equiv.apply_symm_apply, set_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_scratch V x w c z (b :: z))

private theorem witness_empty :
    TM2.step (code V) (stage V 0 (some true) (true :: true :: x) [] c z) =
      some (stage V 0 (some true) x [] c z) := by
  simp only [collect_step, collect, read_cons, Bool.cond_true, discard_cons]
  rw [TM2.stepAux, store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_wit V x [] c z [])

private theorem witness_done :
    TM2.step (code V) (stage V 0 (some true) (false :: x) [] c z) =
      some (stage V 1 none x [] c (true :: z)) := by
  simp only [collect_step, collect, read_cons, Bool.cond_false]
  rw [TM2.stepAux, store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_scratch V x [] c z (true :: z))

private theorem witness_reject (b : Bool) :
    ∃ d : Config V, TM2.step (code V) (stage V 0 (some true) (false :: x) (b :: w) c z) =
        some d ∧ d.l = none ∧ (d.stk (.inl V.tm.k₁)).head? ≠ some (V.outEquiv.symm true) := by
  simp only [collect_step, collect, read_cons, Bool.cond_false]
  rw [TM2.stepAux, store_wit]
  refine ⟨_, rfl, rfl, ?_⟩
  change (Function.update (store V x (b :: w) c z) (.inl V.tm.k₁)
    (V.outEquiv.symm false :: store V x (b :: w) c z (.inl V.tm.k₁)) (.inl V.tm.k₁)).head? ≠ _
  rw [Function.update_self]
  intro h
  exact Bool.false_ne_true (V.outEquiv.symm.injective (Option.some.inj h))

private theorem restore_step (b : Bool) :
    TM2.step (code V) (stage V 2 none x w c (b :: z)) =
      some (stage V 2 none x (b :: w) c z) := by
  change some (TM2.stepAux _ (V.tm.initialState, some b)
    (Function.update (store V x w c (b :: z)) (.inr true) z)) = _
  rw [set_scratch]
  change some (TM2.Cfg.mk _ _ (Function.update (store V x w c z) (.inl V.kw)
    (V.witEquiv.symm b :: store V x w c z (.inl V.kw)))) = _
  rw [store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_wit V x w c z (b :: w))

private theorem restore_done :
    TM2.step (code V) (stage V 2 none x w c []) =
      some (stage V 2 (some true) x w c []) := by
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_scratch V x w c [] [])

private theorem pair_step (b : Bool) :
    TM2.step (code V) (stage V 1 none (true :: b :: x) [] c z) =
      some (stage V 1 none x [] c (b :: z)) := by
  simp only [stage, TM2.step, code, program, Sum.elim_inr, phases, read_cons, Bool.cond_true]
  cases b <;> exact congrArg (fun S => some (TM2.Cfg.mk _ _ S))
    (set_scratch V x [] c z (_ :: z))

private theorem pair_done :
    TM2.step (code V) (stage V 1 none (false :: x) [] c z) =
      some (stage V 2 none x [] c z) := by
  simp only [stage, TM2.step, code, program, Sum.elim_inr, phases, read_cons, Bool.cond_false]
  rfl

private theorem strip_step (b : Bool) :
    TM2.step (code V) (stage V 2 (some true) x (b::w) c []) =
      some (if b then wrap V c (V.init x w) else stage V 2 (some true) x w c []) := by
  change some (TM2.stepAux (.pop (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
    (.branch (fun v => v.2.getD true) (jump V (.inl V.tm.main))
      (jump V (.inr 2) (some true)))) (V.tm.initialState, some true)
    (store V x (b::w) c [])) = _
  rw [TM2.stepAux, store_wit]
  change some (TM2.stepAux _ (V.tm.initialState, some (V.witEquiv (V.witEquiv.symm b)))
    (Function.update (store V x (b :: w) c []) (.inl V.kw) (w.map V.witEquiv.symm))) = _
  rw [Equiv.apply_symm_apply, set_wit]
  cases b <;> rfl

private theorem strip_done :
    TM2.step (code V) (stage V 2 (some true) x [] c []) =
      some (wrap V c (V.init x [])) := by
  change some (TM2.stepAux (.pop (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
    (.branch (fun v => v.2.getD true) (jump V (.inl V.tm.main))
      (jump V (.inr 2) (some true)))) (V.tm.initialState, some true)
    (store V x [] c [])) = _
  rw [TM2.stepAux, store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_wit V x [] c [] [])

private theorem witness_block (b : ℕ) :
    runP (code V)
      (stage V 0 (some true) (List.replicate (2*b) true ++ false :: x) w c z) b =
        some (stage V 0 (some true) (false :: x) (w.drop b) c ((w.take b).reverse ++ z)) := by
  induction b generalizing w z with
  | zero => simp [runP]
  | succ b ih =>
    rw [show 2*(b+1) = 2*b+1+1 by omega, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, runP_succ']
    cases w with
    | nil =>
      rw [witness_empty, Option.bind_some]
      simpa using ih [] z
    | cons u w =>
      rw [witness_step, Option.bind_some]
      simpa using ih w (u :: z)

private theorem restore_block :
    runP (code V) (stage V 2 none x w c z) (z.length + 1) =
      some (stage V 2 (some true) x (z.reverse ++ w) c []) := by
  induction z generalizing w with
  | nil => exact restore_done V x w c
  | cons u z ih =>
    rw [List.length_cons, runP_succ', restore_step, Option.bind_some]
    simpa using ih (u :: w)

private theorem pair_block :
    runP (code V) (stage V 1 none (joinWords w x) [] c z) (w.length + 1) =
      some (stage V 2 none x [] c (w.reverse ++ z)) := by
  induction w generalizing z with
  | nil => exact pair_done V x c z
  | cons b w ih =>
    have he : joinWords (b :: w) x = true :: b :: joinWords w x := by simp [joinWords]
    rw [he, List.length_cons, runP_succ', pair_step, Option.bind_some]
    simpa using ih (b :: z)

private theorem strip_block :
    ∃ i ≤ w.length+1, runP (code V) (stage V 2 (some true) x w c []) i =
      some (wrap V c (V.init x (strip w))) := by
  induction w with
  | nil => exact ⟨1, le_rfl, strip_done V x c⟩
  | cons b w ih =>
    cases b with
    | true => exact ⟨1, by omega, strip_step V x w c true⟩
    | false =>
      obtain ⟨i, hi, hr⟩ := ih
      refine ⟨i+1, by simp; omega, ?_⟩
      rw [runP_succ', strip_step]
      exact hr

private theorem prepare (x p w : Word) (hp : p.length ≤ x.length) :
    ∃ i ≤ 3*x.length+7, ∃ d : Config V,
      runP (code V) ((verifier V).init (query x p) w) i = some d ∧
        ((w.length + p.length ≤ x.length ∧
          d = wrap V 0 (V.init x (strip (w ++ true :: p)))) ∨
         (x.length < w.length + p.length ∧ d.l = none ∧
          (d.stk (.inl V.tm.k₁)).head? ≠ some (V.outEquiv.symm true))) := by
  let b := x.length - p.length
  have hb : 2*(x.length+1-p.length) = 2*b+1+1 := by unfold b; omega
  have h₁ : runP (code V) ((verifier V).init (query x p) w) 1 =
      some (stage V 0 (some true) (List.replicate (2*b) true ++ false :: joinWords p x)
        w 0 []) := by
    rw [initial, query, hb, List.replicate_succ, List.replicate_succ,
      List.append_assoc, List.cons_append, List.cons_append]
    exact start_step _ _ _
  have h₂ := runP_trans h₁ (witness_block V (joinWords p x) w 0 [] b)
  rw [List.append_nil] at h₂
  rcases le_or_gt w.length b with h | h
  · rw [List.drop_eq_nil_of_le h, List.take_of_length_le h] at h₂
    have h₃ := runP_trans h₂ (b := 1) (witness_done V (joinWords p x) 0 w.reverse)
    have h₄ := runP_trans h₃ (pair_block V x p 0 (true :: w.reverse))
    have h₅ := restore_block V x [] 0 (p.reverse ++ true :: w.reverse)
    rw [List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.reverse_reverse, List.append_assoc, List.singleton_append] at h₅
    obtain ⟨i,hi,h₆⟩ := strip_block V x (w ++ true :: p) 0
    have hr := runP_trans (runP_trans h₄ h₅) h₆
    simp only [List.length_append, List.length_reverse, List.length_cons] at hr hi
    refine ⟨_, ?_, _, hr, Or.inl ⟨?_, rfl⟩⟩ <;> unfold b at * <;> omega
  · cases hw : w.drop b with
    | nil =>
      have he := congrArg List.length hw
      rw [List.length_drop, List.length_nil] at he
      omega
    | cons u v =>
      rw [hw] at h₂
      obtain ⟨d, hd, hl, ho⟩ := witness_reject V (joinWords p x) v 0 (w.take b).reverse u
      refine ⟨_, ?_, d, runP_trans h₂ (b := 1) hd, Or.inr ⟨?_, hl, ho⟩⟩ <;>
        unfold b at * <;> omega

/-- Consuming a single dummy clock tick in the existing simulation
proves correctness of the same lifted instruction without a clock. -/
private theorem unclocked_step (l : V.tm.Λ) (v : V.tm.σ) (S : ∀ k, List (V.tm.Γ k)) :
    TM2.step (code V) (wrap V 0 ⟨some l, v, S⟩) =
      some (wrap V 0 (TM2.stepAux (V.tm.m l) v S)) := by
  let d : Cfg V.tm := ⟨some l, v, S⟩
  have h := clock_step V 0 l v S
  change TM2.stepAux (liftCommand V (V.tm.m l)) (v, none)
    (Function.update (wrap V 1 d).stk (.inr false) ([] : Word)) = _ at h
  have he : Function.update (wrap V 1 d).stk (.inr false) ([] : Word) = (wrap V 0 d).stk := by
    funext k
    rcases k with k | (_ | _) <;> rfl
  rw [he] at h
  exact congrArg some h

private theorem unclocked_run (d : Cfg V.tm) (t : ℕ) :
    runP (code V) (wrap V 0 d) t = (run V.tm d t).map (wrap V 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runP, ih, run]
    cases run V.tm d t with
    | none => rfl
    | some e =>
      obtain ⟨l,v,S⟩ := e
      cases l with
      | none => rfl
      | some l => exact unclocked_step V l v S

private theorem from_iff (d : Cfg V.tm) (t : ℕ) :
    (verifier V).From (wrap V 0 d) t ↔ V.From d t := by
  unfold Verifier.From
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have hr : run (verifier V).tm (wrap V 0 d) i = (run V.tm d i).map (wrap V 0) := by
    exact (run_eq_runP (verifier V).tm _ _).trans (unclocked_run V d i)
  rw [hr]
  cases run V.tm d i with
  | none => simp
  | some e =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    obtain ⟨l,v,S⟩ := e
    constructor
    · rintro ⟨d, hd, hl, ho⟩
      have he : wrap V 0 ⟨l,v,S⟩ = d := Option.some.inj hd
      subst d
      refine ⟨?_,ho⟩
      cases l <;> first | rfl | cases hl
    · rintro ⟨hl,ho⟩
      refine ⟨_,rfl,?_,ho⟩
      cases l <;> first | rfl | cases hl

private theorem accepted (x p w : Word) (hp : p.length ≤ x.length)
    (ht : ∀ w : Word, ∀ t, V.AcceptsInTime x w t → V.AcceptsInTime x w (2*x.length)) :
    (verifier V).AcceptsInTime (query x p) w (2*(query x p).length) ↔
      w.length + p.length ≤ x.length ∧
        V.AcceptsInTime x (strip (w ++ true :: p)) (2*x.length) := by
  obtain ⟨i,hi,d,hd,hcase⟩ := prepare V x p w hp
  have hr : run (verifier V).tm ((verifier V).init (query x p) w) i = some d := by
    rw [run_eq_runP]
    exact hd
  have hlen := query_length x p (by omega)
  let r := 2*(query x p).length - i
  have hb : 2*x.length ≤ r := by unfold r; omega
  have he := Verifier.shift (V := verifier V) hr r
  rw [show i+r = 2*(query x p).length by unfold r; omega] at he
  change (verifier V).From ((verifier V).init (query x p) w) _ ↔ _
  rw [he]
  rcases hcase with ⟨hw,rfl⟩ | ⟨hw,hl,ho⟩
  · rw [from_iff, and_iff_right hw]
    exact ⟨ht _ _, Verifier.mono hb⟩
  · refine iff_of_false ?_ (fun h => hw.not_ge h.1)
    rintro ⟨j,_,e,he',hh,ha⟩
    have hd0 : run (verifier V).tm d 0 = some d := rfl
    obtain ⟨_,rfl⟩ := halted_unique hd0 hl he' hh
    exact ho ha

end Parser

/-- A single NP language implements extension queries for a verifier on
all promised inputs. Its behavior on malformed queries is unrestricted. -/
theorem extension (V : Verifier) :
    ∃ L : Lang, InNP L ∧ ∀ x p : Word, p.length ≤ x.length →
      (∀ w : Word, ∀ t, V.AcceptsInTime x w t → V.AcceptsInTime x w (2*x.length)) →
      (query x p ∈ L ↔ ∃ z : Word, z.length + p.length ≤ x.length ∧
        V.AcceptsInTime x (strip (z ++ (true :: p))) (2*x.length)) := by
  let L : Lang := {y | ∃ z : Word, z.length ≤ y.length ∧
    (Parser.verifier V).AcceptsInTime y z (2*y.length)}
  refine ⟨L, ⟨Parser.verifier V, 2*Polynomial.X, Polynomial.X, fun y => ?_⟩, ?_⟩
  · simp only [L, Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
  · intro x p hp ht
    constructor
    · rintro ⟨z, _, ha⟩
      exact ⟨z, (Parser.accepted V x p z hp ht).mp ha⟩
    · rintro ⟨z, hz, ha⟩
      exact ⟨z, by rw [query_length x p (by omega)]; omega,
        (Parser.accepted V x p z hp ht).mpr ⟨hz,ha⟩⟩

end PvsNP.Advice
