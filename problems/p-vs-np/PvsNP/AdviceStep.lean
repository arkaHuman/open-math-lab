import PvsNP.AdviceQuery
import PvsNP.PolyPair

/-!
# One length-preserving step of witness search

Turn a decision procedure into a one-bit transducer. Pair that bit with
the original input and spend two padding symbols to mark the new bit.
Length is preserved on all inputs, including malformed ones.
-/

open Turing
namespace PvsNP.Advice

namespace WriteBit

def headMachine : Decider where
  tm := {
    K := Bool
    Γ := fun _ => Bool
    k₀ := false
    k₁ := true
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Unit
    main := ()
    σ := Bool
    initialState := false
    m := fun _ => .peek false (fun _ o => o.getD false) (.push true id .halt) }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

theorem head_poly : PolyTime (fun x : Word => [x.head?.getD false]) := by
  refine ⟨headMachine, 1, fun x => ?_⟩
  cases x <;> exact ⟨1, by simp, _, rfl, rfl, rfl⟩

/-- Take all the output symbols of a decider, then keep just the bit
specified by the acceptance convention, using false on an empty stack. -/
theorem bit_poly (f : Word → Bool) (h : InP {y | f y = true}) :
    PolyTime (fun y => [f y]) := by
  obtain ⟨M, p, hM⟩ := h
  choose n hn c hr hh hout using hM
  let full (y : Word) := ((c y).stk M.tm.k₁).map M.outEquiv
  have hf : PolyTime full := by
    refine ⟨M, p, fun y => ⟨n y, hn y, c y, hr y, hh y, ?_⟩⟩
    simp [full]
  have he : (fun y => [f y]) = (fun x : Word => [x.head?.getD false]) ∘ full := by
    funext y
    have ho := hout y
    change f y = true ↔ ((c y).stk M.tm.k₁).head? = some (M.outEquiv.symm true) at ho
    change [f y] = [(full y).head?.getD false]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [ho]
    unfold full
    cases ((c y).stk M.tm.k₁) <;> simp [Equiv.eq_symm_apply]
  rw [he]
  exact head_poly.comp hf

/-- Insert a marked bit after the first separator. If none exists,
append the marked bit at the end. -/
def insertBit (b : Bool) : Word → Word
  | [] => [true, b]
  | false :: y => false :: true :: b :: y
  | true :: y => true :: insertBit b y

def update (b : Bool) : Word → Word
  | true :: _ :: y => insertBit b y
  | y => y

theorem insertBit_length (b : Bool) (y : Word) : (insertBit b y).length = y.length + 2 := by
  induction y with
  | nil => rfl
  | cons c y ih => cases c <;> simp [insertBit, ih]

theorem update_length (b : Bool) (y : Word) : (update b y).length = y.length := by
  match y with
  | [] | false :: _ | [true] => rfl
  | true :: _ :: t => exact insertBit_length b t

theorem insertBit_padding (b : Bool) (n : ℕ) (y : Word) :
    insertBit b (List.replicate n true ++ false :: y) =
      List.replicate n true ++ false :: true :: b :: y := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, insertBit, ih]

theorem update_query (b : Bool) (x p : Word) (hp : p.length < x.length + 1) :
    update b (query x p) = query x (b :: p) := by
  have h : 2 * (x.length + 1 - p.length) = 2 * (x.length + 1 - (p.length + 1)) + 2 := by
    omega
  simp only [query, h, List.length_cons, List.replicate_succ, List.append_assoc,
    List.cons_append, List.nil_append, update, insertBit_padding]
  simp [joinWords]

theorem update_done (b : Bool) (x p : Word) (hp : p.length = x.length + 1) :
    update b (query x p) = query x p := by
  simp [query, hp, update]


/-- Work in place on the first stack. The second stack stores the unary
prefix while the machine looks for the separator. -/
inductive Phase | read | start | scan | restore
  deriving DecidableEq, Fintype

abbrev Reg := Bool × Option Bool
abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Phase Reg
abbrev Config := TM2.Cfg (fun _ : Bool => Bool) Phase Reg

def go (p : Phase) : Stmt :=
  .load (fun v => (v.1, none)) (.goto fun _ => p)

def insertHere : Stmt :=
  .push false Prod.fst (.push false (fun _ => true)
    (.branch (fun v => v.2.isSome)
      (.push false (fun _ => false) (go .restore)) (go .restore)))

def program : Phase → Stmt
  | .read =>
    .pop false (fun v _ => v)
      (.pop false (fun _ o => (o.getD false, none))
        (.pop false (fun v _ => v) (go .start)))
  | .start =>
    .peek false (fun v o => (v.1,o))
      (.branch (fun v => v.2.getD false)
        (.pop false (fun v _ => v)
          (.pop false (fun v o => (v.1,o))
            (.branch (fun v => v.2.isSome) (go .scan)
              (.push false (fun _ => true) .halt))))
        .halt)
  | .scan =>
    .pop false (fun v o => (v.1,o))
      (.branch (fun v => v.2.getD false)
        (.push true (fun _ => true) (go .scan)) insertHere)
  | .restore =>
    .pop true (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.push false (fun _ => true) (go .restore)) .halt)

def machine : Decider where
  tm := {
    K := Bool
    Γ := fun _ => Bool
    k₀ := false
    k₁ := false
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Phase
    main := .read
    σ := Reg
    initialState := (false, none)
    m := program }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def store (x : Word) (k : ℕ) : Bool → Word
  | false => x
  | true => List.replicate k true

def cfg (p : Phase) (b : Bool) (x : Word) (k : ℕ) : Config :=
  ⟨some p, (b, none), store x k⟩

def Ends (c : Config) (t : ℕ) (y : Word) : Prop :=
  ∃ n ≤ t, ∃ d, runP program c n = some d ∧ d.l = none ∧ d.stk false = y

theorem Ends.prev {c d : Config} {t u : ℕ} {y z : Word}
    (h : Ends d t y) (hs : TM2.step program c = some d) (ht : t + 1 ≤ u)
    (he : y = z) : Ends c u z := by
  obtain ⟨n, hn, e, hr, hh, hout⟩ := h
  refine ⟨n + 1, by omega, e, ?_, hh, hout.trans he⟩
  rw [runP_succ', hs]
  exact hr

theorem restore (b : Bool) (x : Word) (k : ℕ) :
    Ends (cfg .restore b x k) (k + 1) (List.replicate k true ++ x) := by
  induction k generalizing x with
  | zero => exact ⟨1, le_rfl, _, rfl, rfl, rfl⟩
  | succ k ih =>
    refine (ih (true :: x)).prev ?_ le_rfl ?_
    · have hs : Function.update (Function.update (store x (k+1)) true
          (List.replicate k true)) false (true :: x) = store (true :: x) k := by
        funext a
        cases a <;> rfl
      exact congrArg (fun S => some (⟨some .restore, (b,none), S⟩ : Config)) hs
    · rw [List.replicate_add, List.append_assoc]
      rfl

theorem scan (b : Bool) (x : Word) (k : ℕ) :
    Ends (cfg .scan b x k) (2 * x.length + k + 2) (List.replicate k true ++ insertBit b x) := by
  induction x generalizing k with
  | nil =>
    refine (restore b [true,b] k).prev ?_ (by simp) rfl
    have hs : Function.update (Function.update (Function.update (store [] k)
        false []) false [b]) false [true,b] = store [true,b] k := by
      funext a
      cases a <;> rfl
    exact congrArg (fun S => some (⟨some .restore, (b,none), S⟩ : Config)) hs
  | cons a x ih =>
    cases a with
    | false =>
      refine (restore b (false :: true :: b :: x) k).prev ?_ (by omega) rfl
      have hs : Function.update (Function.update (Function.update (Function.update
          (store (false :: x) k) false x) false (b :: x)) false (true :: b :: x))
          false (false :: true :: b :: x) = store (false :: true :: b :: x) k := by
        funext a
        cases a <;> rfl
      exact congrArg (fun S => some (⟨some .restore, (b,none), S⟩ : Config)) hs
    | true =>
      refine (ih (k+1)).prev ?_ (by simp only [List.length_cons]; omega) ?_
      · have hs : Function.update (Function.update (store (true :: x) k)
            false x) true (true :: List.replicate k true) = store x (k+1) := by
          funext a
          cases a <;> rfl
        exact congrArg (fun S => some (⟨some .scan, (b,none), S⟩ : Config)) hs
      · rw [List.replicate_add, List.append_assoc]
        rfl

theorem start (b : Bool) (x : Word) :
    Ends (cfg .start b x 0) (2 * x.length + 3) (update b x) := by
  match x with
  | [] | false :: _ | [true] => exact ⟨1, by omega, _, rfl, rfl, rfl⟩
  | true :: c :: t =>
    refine (scan b t 0).prev ?_ (by simp only [List.length_cons]; omega) rfl
    have hs : Function.update (Function.update (store (true :: c :: t) 0)
        false (c :: t)) false t = store t 0 := by
      funext a
      cases a <;> rfl
    exact congrArg (fun S => some (⟨some .scan, (b,none), S⟩ : Config)) hs


def fromPair (y : Word) : Word :=
  update (y.tail.head?.getD false) y.tail.tail.tail

theorem initial (y : Word) : machine.init y = cfg .read false y 0 := by
  unfold Decider.init cfg
  congr 1
  funext k
  change Bool at k
  cases k with
  | false => exact List.map_id y
  | true => rfl

theorem read (y : Word) :
    Ends (cfg .read false y 0) (2 * y.length + 4) (fromPair y) := by
  refine (start (y.tail.head?.getD false) y.tail.tail.tail).prev ?_
    (by simp only [List.length_tail]; omega) rfl
  have hs : Function.update (Function.update (Function.update (store y 0)
      false y.tail) false y.tail.tail) false y.tail.tail.tail = store y.tail.tail.tail 0 := by
    funext a
    cases a <;> rfl
  exact congrArg (fun S =>
    some (⟨some .start, (y.tail.head?.getD false,none), S⟩ : Config)) hs

open Polynomial in
theorem fromPair_poly : PolyTime fromPair := by
  refine ⟨machine, 2 * X + 4, fun y => ?_⟩
  obtain ⟨n, hn, d, hr, hh, hout⟩ := read y
  refine ⟨n, by simpa using hn, d, ?_, hh, ?_⟩
  · rw [run_eq_runP, initial]
    exact hr
  · change d.stk false = (fromPair y).map id
    rw [List.map_id, hout]

end WriteBit

open WriteBit

/-- Extend a partial answer by one bit, stopping on a full answer.
The same polynomial-time function works at every length. -/
theorem make_step (f : Word → Bool) (h : InP {y | f y = true}) :
    ∃ g : Word → Word, PolyTime g ∧ (∀ y : Word, (g y).length = y.length) ∧
      (∀ x p : Word, p.length < x.length+1 →
        g (query x p) = query x (f (query x p) :: p)) ∧
      (∀ x p : Word, p.length = x.length+1 → g (query x p) = query x p) := by
  refine ⟨fun y => WriteBit.update (f y) y, ?_, fun y => update_length _ _,
    fun x p => update_query _ x p, fun x p => update_done _ x p⟩
  exact fromPair_poly.comp ((bit_poly f h).joinWords polyTime_id)

end PvsNP.Advice
