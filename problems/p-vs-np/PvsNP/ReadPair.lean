import PvsNP.Join
import PvsNP.ClockRun

/-!
# Reading a supplied witness and input with a deterministic machine

A pair is encoded by marking each witness bit with true, then writing
false followed by the input. Two parser labels read the marked bits
into temporary storage. The third restores the witness in the original
order. From there the verifier runs one step per step, without a timeout.

The simulation theorem concerns well-formed pairs for which the original
computation halts. It makes no termination assertion on malformed words.
-/

open Turing
namespace PvsNP.Verifier
open Padding

variable (V : Verifier)

private def jump (l : Label V) : Instr V :=
  .load (fun _ => (V.tm.initialState, none)) (.goto (fun _ => l))

private def read (yes no : Instr V) : Instr V :=
  .pop (.inl V.tm.k₀) (fun v z => (v.1, z.map V.inEquiv))
    (.branch (fun v => v.2.getD false) yes no)

private def pairParser : Fin 3 → Instr V
  | 0 => read V (jump V (.inr 1)) (jump V (.inr 2))
  | 1 => read V
    (.push (.inr true) (fun _ => true) (jump V (.inr 0)))
    (.push (.inr true) (fun _ => false) (jump V (.inr 0)))
  | 2 => .pop (.inr true) (fun v z => (v.1, z))
    (.branch (fun v => v.2.isSome)
      (.push (.inl V.kw) (fun v => V.witEquiv.symm (v.2.getD false)) (jump V (.inr 2)))
      (jump V (.inl V.tm.main)))

private def paired := machine V (pairParser V) (fun l => liftCommand V (V.tm.m l))

/-- Run a verifier with its witness supplied in the input word. -/
def readPair : Decider where
  tm := (paired V).tm
  inEquiv := V.inEquiv
  outEquiv := V.outEquiv

private def code := program V (pairParser V) (fun l => liftCommand V (V.tm.m l))

private def store (x w : Word) (c : ℕ) (z : Word) : ∀ k, List (Alphabet V k)
  | .inl k => (V.init x w).stk k
  | .inr false => List.replicate c true
  | .inr true => z

private def stage (l : Fin 3) (x w : Word) (c : ℕ) (z : Word) : Config V :=
  ⟨some (.inr l), (V.tm.initialState, none), store V x w c z⟩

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

private theorem read_cons (yes no : Instr V) (b : Bool) :
    TM2.stepAux (read V yes no) (V.tm.initialState, none) (store V (b :: x) w c z) =
      TM2.stepAux (cond b yes no) (V.tm.initialState, some b) (store V x w c z) := by
  rw [read, TM2.stepAux, store_in]
  change TM2.stepAux _ (V.tm.initialState, some (V.inEquiv (V.inEquiv.symm b)))
    (Function.update (store V (b :: x) w c z) (.inl V.tm.k₀) (x.map V.inEquiv.symm)) = _
  rw [Equiv.apply_symm_apply, set_in]
  cases b <;> rfl

private theorem initial :
    V.readPair.init x = stage V 0 x [] 0 [] := by
  unfold Decider.init stage
  congr 1
  change Function.update (fun _ => [] : ∀ k, List (Alphabet V k))
    (.inl V.tm.k₀) (x.map V.inEquiv.symm) = store V x [] 0 []
  funext k
  rcases k with k | (_ | _)
  · by_cases hk : k = V.tm.k₀
    · subst k; rw [Function.update_self, store_in]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.tm.k₀ := fun e => hk (Sum.inl.inj e)
      rw [Function.update_of_ne hd]
      by_cases hw : k = V.kw
      · subst k; rw [store_wit]; rfl
      · simp only [store, Verifier.init, Function.update_of_ne hk, Function.update_of_ne hw]
        rfl
  · rfl
  · rfl

private theorem marker (b : Bool) :
    TM2.step (code V) (stage V 0 (b :: x) [] 0 z) =
      some (stage V (if b then 1 else 2) x [] 0 z) := by
  cases b <;>
    simp only [stage, TM2.step, code, program, Sum.elim_inr, pairParser, read_cons,
      Bool.cond_true, Bool.cond_false, jump, TM2.stepAux] <;> rfl

private theorem payload (b : Bool) :
    TM2.step (code V) (stage V 1 (b :: x) [] 0 z) =
      some (stage V 0 x [] 0 (b :: z)) := by
  simp only [stage, TM2.step, code, program, Sum.elim_inr, pairParser, read_cons]
  cases b <;> exact congrArg (fun S => some (TM2.Cfg.mk _ _ S))
    (set_scratch V x [] 0 z (_ :: z))

private theorem restore_step (b : Bool) :
    TM2.step (code V) (stage V 2 x w c (b :: z)) =
      some (stage V 2 x (b :: w) c z) := by
  change some (TM2.stepAux _ (V.tm.initialState, some b)
    (Function.update (store V x w c (b :: z)) (.inr true) z)) = _
  rw [set_scratch]
  change some (TM2.Cfg.mk _ _ (Function.update (store V x w c z) (.inl V.kw)
    (V.witEquiv.symm b :: store V x w c z (.inl V.kw)))) = _
  rw [store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_wit V x w c z (b :: w))

private theorem restore_done :
    TM2.step (code V) (stage V 2 x w c []) =
      some (wrap V c (V.init x w)) := by
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_scratch V x w c [] [])

private theorem restore_block :
    runP (code V) (stage V 2 x w c z) (z.length + 1) =
      some (wrap V c (V.init x (z.reverse ++ w))) := by
  induction z generalizing w with
  | nil => exact restore_done V x w c
  | cons u z ih =>
    rw [List.length_cons, runP_succ', restore_step, Option.bind_some]
    simpa using ih (u :: w)


private theorem copy_block :
    runP (code V) (stage V 0 (joinWords w x) [] 0 z) (2 * w.length + 1) =
      some (stage V 2 x [] 0 (w.reverse ++ z)) := by
  induction w generalizing z with
  | nil => exact marker V x z false
  | cons b w ih =>
    have he : joinWords (b :: w) x = true :: b :: joinWords w x := by simp [joinWords]
    rw [he, List.length_cons, show 2 * (w.length + 1) + 1 = 2 * w.length + 1 + 1 + 1 by omega,
      runP_succ', marker, Option.bind_some, ite_eq_left rfl, runP_succ', payload, Option.bind_some]
    simpa using ih (b :: z)

private theorem prepare :
    runP (code V) (V.readPair.init (joinWords w x)) (3 * w.length + 2) =
      some (wrap V 0 (V.init x w)) := by
  have h₁ := copy_block V x w []
  have h₂ := restore_block V x [] 0 w.reverse
  rw [List.append_nil] at h₁
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
  rw [initial, show 3 * w.length + 2 = 2 * w.length + 1 + (w.length + 1) by omega]
  exact runP_trans h₁ h₂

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

private theorem unclocked_run (d : Cfg V.tm) {t : ℕ} {e : Cfg V.tm}
    (hr : run V.tm d t = some e) :
    runP (code V) (wrap V 0 d) t = some (wrap V 0 e) := by
  induction t generalizing e with
  | zero =>
    have he : d = e := Option.some.inj hr
    rw [he]
    rfl
  | succ t ih =>
    obtain ⟨u, hu, hstep⟩ := Option.bind_eq_some_iff.mp hr
    rw [runP, ih hu, Option.bind_some]
    obtain ⟨l, v, S⟩ := u
    cases l with
    | none => cases hstep
    | some l =>
      have he : TM2.stepAux (V.tm.m l) v S = e := Option.some.inj hstep
      rw [← he]
      exact unclocked_step V l v S

/-- Reading a pair costs exactly 3|w|+2 extra steps. -/
theorem readPair_run (V : Verifier) (x w : Word) (t : ℕ) (c : Cfg V.tm)
    (hr : run V.tm (V.init x w) t = some c) (hl : c.l = none) :
    ∃ i ≤ 3 * (joinWords w x).length + 3 + t, ∃ d,
      run V.readPair.tm (V.readPair.init (joinWords w x)) i = some d ∧ d.l = none ∧
      ((d.stk V.readPair.tm.k₁).head? = some (V.readPair.outEquiv.symm true) ↔
        (c.stk V.tm.k₁).head? = some (V.outEquiv.symm true)) := by
  refine ⟨3 * w.length + 2 + t, by rw [joinWords_length]; omega, wrap V 0 c, ?_, ?_, Iff.rfl⟩
  · rw [run_eq_runP]
    exact runP_trans (prepare V x w) (unclocked_run V _ hr)
  · change c.l.map Sum.inl = (none : Option (Label V))
    rw [hl]
    rfl

end PvsNP.Verifier

#print axioms PvsNP.Verifier.readPair_run
