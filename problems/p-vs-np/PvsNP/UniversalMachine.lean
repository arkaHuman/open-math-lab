import PvsNP.UniversalCore

/-!
# A fixed verifier for the universal instruction tape

The interpreter fetches a fixed-width opcode and executes a simple instruction
as one machine step. Two auxiliary labels perform longer transfers. At each
instruction boundary the combined size of the two work stacks is at most
the number of instructions already consumed. This gives a quadratic bound.
-/

open Turing
namespace PvsNP.Universal

private theorem bounded_iff (V : Verifier) (x w : Word) {n t : ℕ} (hn : n ≤ t)
    {c : Cfg V.tm} (hr : run V.tm (V.init x w) n = some c) (hh : c.l = none) :
    V.AcceptsInTime x w t ↔ (c.stk V.tm.k₁).head? = some (V.outEquiv.symm true) := by
  constructor
  · rintro ⟨m, _, d, hd, hh', hout⟩
    obtain ⟨_, rfl⟩ := halted_unique hd hh' hr hh
    exact hout
  · exact fun hout => ⟨n, hn, c, hr, hh, hout⟩

namespace Runner

inductive Phase | fetch | skip | home
  deriving DecidableEq, Fintype

inductive Port | input | witness | left | right | saved | output
  deriving DecidableEq, Fintype

@[reducible] def alphabet : Port → Type
  | .left | .right => Cell
  | _ => Bool

/-- The activity flag and a one-symbol buffer. The buffer distinguishes
an exhausted tape from a delimiter on the tape. -/
abbrev Reg := Bool × Option Cell
abbrev Stmt := TM2.Stmt alphabet Phase Reg
abbrev Config := TM2.Cfg alphabet Phase Reg

def go (phase : Phase) : Stmt :=
  .load (fun v => (v.1, none)) (.goto fun _ => phase)

def action : Action → Stmt
  | .push b => .push .left (fun _ => b) (go .fetch)
  | .pop => .pop .left (fun v _ => v) (go .fetch)
  | .guess => .pop .witness (fun v o => (v.1, some o))
      (.branch (fun v => (v.2.getD none).isSome)
        (.push .left (fun v => v.2.getD none) (go .fetch)) (go .fetch))
  | .skip => go .skip
  | .home => go .home

def execute : Op → Stmt
  | .action a => .branch Prod.fst (action a) (go .fetch)
  | .guard b =>
    .push .saved Prod.fst (.peek .left
      (fun v o => (v.1 && decide (o.getD none = b), none)) (go .fetch))
  | .alt => .peek .saved (fun v o => (!v.1 && o.getD false, none)) (go .fetch)
  | .close => .pop .saved (fun _ o => (o.getD false, none)) (go .fetch)

def decode : Bool → Bool → Bool → Bool → Op
  | false, false, false, false => .action (.push none)
  | false, false, false, true => .action .pop
  | false, false, true, b => .action (.push (some b))
  | false, true, false, false => .action .guess
  | false, true, false, true => .action .skip
  | false, true, true, false => .action .home
  | true, false, false, false => .guard none
  | true, false, true, b => .guard (some b)
  | true, true, false, false => .alt
  | true, true, false, true => .close
  | _, _, _, _ => .close

def readBit (stop : Stmt) (cont : Bool → Stmt) : Stmt :=
  .pop .input (fun v b => (v.1, some b))
    (.branch (fun v => (v.2.getD none).isSome)
      (.branch (fun v => (v.2.getD none).getD false) (cont true) (cont false)) stop)

def reject : Stmt := .push .output (fun _ => false) .halt

def report : Stmt :=
  .peek .left (fun v b => (v.1, b))
    (.push .output (fun v => (v.2.getD none).getD false) .halt)

def fetch : Stmt :=
  readBit report fun a => readBit reject fun b =>
    readBit reject fun c => readBit reject fun d => execute (decode a b c d)

/-- Move one cell in each loop step. A delimiter is moved and then ends
a skip, whereas the home loop ends only on an empty right stack. -/
def program : Phase → Stmt
  | .fetch => fetch
  | .skip =>
    .pop .left (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push .right (fun v => v.2.getD none)
          (.branch (fun v => (v.2.getD none).isSome) (go .skip) (go .fetch)))
        (go .fetch))
  | .home =>
    .pop .right (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push .left (fun v => v.2.getD none) (go .home))
        (go .fetch))

def verifier : Verifier where
  tm := {
    K := Port
    Γ := alphabet
    k₀ := .input
    k₁ := .output
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Phase
    main := .fetch
    σ := Reg
    initialState := (true, none)
    m := program }
  kw := .witness
  kw_ne := by intro h; cases h
  inEquiv := Equiv.refl Bool
  witEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def store (x : Word) (s : State) : ∀ k, List (alphabet k)
  | .input => x
  | .witness => s.data.wit
  | .left => s.data.left
  | .right => s.data.right
  | .saved => s.saved
  | .output => []

def atPhase (phase : Phase) (x : Word) (s : State) : Config :=
  ⟨some phase, (s.active, none), store x s⟩

theorem initial (x w : Word) : verifier.init x w = atPhase .fetch x (init w) := by
  unfold Verifier.init atPhase
  congr 1
  funext k
  change Port at k
  cases k with
  | input => exact List.map_id x
  | witness => exact List.map_id w
  | left | right | saved | output => rfl

theorem readBit_cons (stop : Stmt) (cont : Bool → Stmt) (a : Bool) (x : Word)
    (s : State) (buf : Option Cell) :
    TM2.stepAux (readBit stop cont) (s.active, buf) (store (a :: x) s) =
      TM2.stepAux (cont a) (s.active, some (some a)) (store x s) := by
  have h : Function.update (store (a :: x) s) .input x = store x s := by
    funext k
    cases k <;> rfl
  cases a <;> exact congrArg _ h

/-- After the fetch step only an enabled skip or home has work remaining. -/
def launch (x : Word) (s : State) : Op → Config
  | .action .skip => if s.active then atPhase .skip x s else atPhase .fetch x s
  | .action .home => if s.active then atPhase .home x s else atPhase .fetch x s
  | o => atPhase .fetch x (step s o)

theorem execute_correct (o : Op) (x : Word) (s : State) (buf : Option Cell) :
    TM2.stepAux (execute o) (s.active, buf) (store x s) = launch x s o := by
  obtain ⟨⟨l, r, w⟩, a, g⟩ := s
  cases o with
  | action op =>
    cases a
    · cases op <;> rfl
    cases op with
    | push b =>
      simp only [execute, action, go, TM2.stepAux, Bool.cond_true, launch, atPhase]
      congr 1
      funext k
      cases k <;> rfl
    | pop =>
      simp only [execute, action, go, TM2.stepAux, Bool.cond_true, launch, atPhase]
      congr 1
      funext k
      cases k <;> rfl
    | guess =>
      cases w with
      | nil =>
        change (⟨some .fetch, (true, none),
          Function.update (store x ⟨⟨l,r,[]⟩,true,g⟩) .witness []⟩ : Config) =
          atPhase .fetch x ⟨⟨l,r,[]⟩,true,g⟩
        unfold atPhase
        congr 1
        funext k
        cases k <;> rfl
      | cons b w =>
        change (⟨some .fetch, (true, none),
          Function.update (Function.update (store x ⟨⟨l,r,b::w⟩,true,g⟩) .witness w)
            .left (some b :: l)⟩ : Config) = atPhase .fetch x ⟨⟨some b::l,r,w⟩,true,g⟩
        unfold atPhase
        congr 1
        funext k
        cases k <;> rfl
    | skip | home => rfl
  | guard b | close =>
    simp only [execute, go, TM2.stepAux, launch, atPhase]
    congr 1
    funext k
    cases k <;> rfl
  | alt => rfl

theorem fetch_correct (o : Op) (x : Word) (s : State) :
    runP program (atPhase .fetch (o.bits ++ x) s) 1 = some (launch x s o) := by
  have quad (a b c d : Bool) :
      TM2.stepAux fetch (s.active, none) (store (a :: b :: c :: d :: x) s) =
        launch x s (decode a b c d) := by
    rw [fetch, readBit_cons, readBit_cons, readBit_cons, readBit_cons, execute_correct]
  refine congrArg some (show TM2.stepAux fetch (s.active, none) (store (o.bits ++ x) s) =
      launch x s o from ?_)
  cases o with
  | action a =>
    cases a with
    | push b =>
      cases b with
      | none => exact quad false false false false
      | some b => exact quad false false true b
    | pop => exact quad false false false true
    | guess => exact quad false true false false
    | skip => exact quad false true false true
    | home => exact quad false true true false
  | guard b =>
    cases b with
    | none => exact quad true false false false
    | some b => exact quad true false true b
  | alt => exact quad true true false false
  | close => exact quad true true false true

theorem skip_empty (x w g : Word) (r : Tape) :
    TM2.step program (atPhase .skip x ⟨⟨[],r,w⟩,true,g⟩) =
      some (atPhase .fetch x ⟨⟨[],r,w⟩,true,g⟩) := by
  change some (⟨some .fetch, (true, none),
    Function.update (store x ⟨⟨[],r,w⟩,true,g⟩) .left []⟩ : Config) = _
  unfold atPhase
  congr 2
  funext k
  cases k <;> rfl

theorem skip_cons (x w g : Word) (l r : Tape) (b : Cell) :
    TM2.step program (atPhase .skip x ⟨⟨b::l,r,w⟩,true,g⟩) =
      some (atPhase (if b.isSome then .skip else .fetch) x ⟨⟨l,b::r,w⟩,true,g⟩) := by
  have he : Function.update (Function.update (store x ⟨⟨b::l,r,w⟩,true,g⟩) .left l)
      .right (b::r) = store x ⟨⟨l,b::r,w⟩,true,g⟩ := by
    funext k
    cases k <;> rfl
  cases b <;> exact congrArg some (congrArg (fun S => (⟨_, (true, none), S⟩ : Config)) he)

theorem skip_run (x w g : Word) (l r : Tape) :
    ∃ t ≤ l.length + 1, runP program (atPhase .skip x ⟨⟨l,r,w⟩,true,g⟩) t =
      some (atPhase .fetch x ⟨⟨(slide l r).1,(slide l r).2,w⟩,true,g⟩) := by
  induction l generalizing r with
  | nil => exact ⟨1, by simp, skip_empty x w g r⟩
  | cons b l ih =>
    cases b with
    | none => exact ⟨1, by simp, skip_cons x w g l r none⟩
    | some b =>
      obtain ⟨t, ht, hr⟩ := ih (some b :: r)
      refine ⟨t+1, by simp; omega, ?_⟩
      rw [runP_succ', skip_cons]
      exact hr

theorem home_empty (x w g : Word) (l : Tape) :
    TM2.step program (atPhase .home x ⟨⟨l,[],w⟩,true,g⟩) =
      some (atPhase .fetch x ⟨⟨l,[],w⟩,true,g⟩) := by
  change some (⟨some .fetch, (true, none),
    Function.update (store x ⟨⟨l,[],w⟩,true,g⟩) .right []⟩ : Config) = _
  unfold atPhase
  congr 2
  funext k
  cases k <;> rfl

theorem home_cons (x w g : Word) (l r : Tape) (b : Cell) :
    TM2.step program (atPhase .home x ⟨⟨l,b::r,w⟩,true,g⟩) =
      some (atPhase .home x ⟨⟨b::l,r,w⟩,true,g⟩) := by
  have he : Function.update (Function.update (store x ⟨⟨l,b::r,w⟩,true,g⟩) .right r)
      .left (b::l) = store x ⟨⟨b::l,r,w⟩,true,g⟩ := by
    funext k
    cases k <;> rfl
  exact congrArg some (congrArg (fun S => (⟨some .home, (true, none), S⟩ : Config)) he)

theorem home_run (x w g : Word) (l r : Tape) :
    runP program (atPhase .home x ⟨⟨l,r,w⟩,true,g⟩) (r.length+1) =
      some (atPhase .fetch x ⟨⟨r.reverse ++ l,[],w⟩,true,g⟩) := by
  induction r generalizing l with
  | nil => exact home_empty x w g l
  | cons b r ih =>
    rw [List.length_cons, runP_succ', home_cons]
    simp only [Option.bind_some, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: l)

def mass (s : State) := s.data.left.length + s.data.right.length

theorem slide_length (l r : Tape) :
    (slide l r).1.length + (slide l r).2.length = l.length + r.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp [slide]; omega
    | some b =>
      rw [slide, ih]
      simp
      omega

theorem mass_step (s : State) (o : Op) : mass (step s o) ≤ mass s + 1 := by
  obtain ⟨⟨l,r,w⟩, active, g⟩ := s
  cases o with
  | action a =>
    cases active
    · simp [step]
    cases a with
    | guess => cases w <;> simp [mass, step, act]; omega
    | push => simp [mass, step, act]; omega
    | pop => simp [mass, step, act]; omega
    | skip => simp [mass, step, act, slide_length]
    | home => simp [mass, step, act]; omega
  | guard | alt | close => simp [mass, step]

theorem after_launch (o : Op) (x : Word) (s : State) :
    ∃ t ≤ mass s + 1, runP program (launch x s o) t = some (atPhase .fetch x (step s o)) := by
  obtain ⟨⟨l,r,w⟩, active, g⟩ := s
  cases o with
  | guard | alt | close => exact ⟨0, Nat.zero_le _, rfl⟩
  | action a =>
    cases active
    · cases a <;> exact ⟨0, Nat.zero_le _, rfl⟩
    cases a with
    | skip =>
      obtain ⟨t, ht, h⟩ := skip_run x w g l r
      exact ⟨t, by unfold mass; dsimp; omega, h⟩
    | home => exact ⟨_, by simp [mass], home_run x w g l r⟩
    | push | pop | guess => exact ⟨0, Nat.zero_le _, rfl⟩

/-- A full instruction, including any transfer loop, costs at most the
current number of work cells plus two steps. -/
theorem full_step (o : Op) (x : Word) (s : State) :
    ∃ t ≤ mass s + 2,
      runP program (atPhase .fetch (o.bits ++ x) s) t = some (atPhase .fetch x (step s o)) := by
  obtain ⟨t, ht, h⟩ := after_launch o x s
  exact ⟨1+t, by omega, runP_trans (fetch_correct o x s) h⟩

theorem run_program (p : List Op) (s : State) (N : ℕ) (h : mass s + p.length ≤ N) :
    ∃ t ≤ p.length * (N+2), runP program (atPhase .fetch (encode p) s) t =
      some (atPhase .fetch [] (runOps p s)) := by
  induction p generalizing s with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | cons o p ih =>
    rw [List.length_cons] at h
    obtain ⟨k, hk, he⟩ := full_step o (encode p) s
    obtain ⟨t, ht, hr⟩ := ih (step s o) (by have := mass_step s o; omega)
    exact ⟨k+t, by rw [List.length_cons, Nat.succ_mul]; omega, runP_trans he hr⟩

def finished (s : State) : Config :=
  ⟨none, (s.active, s.data.left.head?),
    Function.update (Function.update (store [] s) .input [])
      .output [(top s.data).getD false]⟩

theorem output (s : State) : ((finished s).stk .output).head? = some ((top s.data).getD false) := rfl

theorem report_step (s : State) :
    runP program (atPhase .fetch [] s) 1 = some (finished s) := rfl

/-- The empty program also has enough time to report its result. -/
theorem bounded_run (p : List Op) (w : Word) :
    ∃ t ≤ ((encode p).length + 3)^2,
      run verifier.tm (verifier.init (encode p) w) t = some (finished (runOps p (init w))) := by
  obtain ⟨t, ht, h⟩ := run_program p (init w) p.length (by simp [mass, init, start])
  refine ⟨t+1, ?_, ?_⟩
  · rw [length_encode]
    nlinarith
  · rw [run_eq_runP, initial]
    exact runP_trans h (report_step _)

theorem accepts_iff (p : List Op) (w : Word) :
    verifier.AcceptsInTime (encode p) w (((encode p).length+3)^2) ↔ result p w = true := by
  obtain ⟨t, ht, hr⟩ := bounded_run p w
  rw [bounded_iff verifier (encode p) w ht hr rfl]
  exact Option.some.injEq _ _ |>.to_iff

end Runner

/-- A single language over all binary words. The verifier and both polynomials
are independent of the program being interpreted. -/
def language : Lang := {x | ∃ w : Word, w.length ≤ x.length ∧
  Runner.verifier.AcceptsInTime x w ((x.length + 3)^2)}

theorem inNP : InNP language := by
  refine ⟨Runner.verifier, (Polynomial.X + 3)^2, Polynomial.X, fun x => ?_⟩
  simp only [language, Set.mem_ofPred_eq, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_pow]

theorem accepts_program (p : List Op) : encode p ∈ language ↔
    ∃ w : Word, w.length ≤ (encode p).length ∧ result p w = true := by
  simp only [language, Set.mem_ofPred_eq, Runner.accepts_iff]

end PvsNP.Universal
