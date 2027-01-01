import PvsNP.Reduction
import PvsNP.Complement
import PvsNP.LowerBound
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Data.Fintype.EquivFin

/-!
# Uniform diagonalization for the project's actual machine classes

We give finite data for a bounded interpreter and show that it covers every machine
appearing in `InP` and `InNP`. This needs a little care because `FinTM2` only requires a
finite input alphabet. We store a symbol's answers to all the program's possible reads,
plus one output bit. The interpreter deals exclusively with finite tables.

The compiler is a mathematical existence proof. The bounded interpreter and diagonals
are executable Lean definitions. This distinction matters when asking for a polynomial
time bound on a single verifier across all codes.

* `det_slices` and `signed_slices` prove diagonal disagreements on entire input lengths.
* `separation_iff_uniform_verifier` and `separation_iff_bounded_batches` are two
  equivalent formulations of the open separation.
* `finite_verifier` meets every finite batch with a changing one-step verifier.
* `constant_time_collapse` and `constant_time_obstruction` show exactly why a common
  description bound cannot hold for these constant-time verifiers.
-/

open Turing

namespace PvsNP.UniformDiagonal

/-! ## The interpreter -/

/-- The first component is the test for acceptance. Each row in the second component
is a transition table for one possible use of `peek` or `pop` on this symbol. -/
abbrev Cell := Bool × List (List ℕ)

/-- The code of one statement, with finite tables in place of functions. -/
inductive Cmd
  | push (k : ℕ) (symbols : List Cell) (next : Cmd)
  | read (remove : Bool) (k i : ℕ) (empty : List ℕ) (next : Cmd)
  | load (table : List ℕ) (next : Cmd)
  | branch (table : List Bool) (yes no : Cmd)
  | goto (table : List ℕ)
  | halt
  deriving Encodable

abbrev Memory := ℕ → List Cell

structure State where
  label : Option ℕ
  reg : ℕ
  mem : Memory

def lookup {α : Type} (xs : List α) (i : ℕ) (d : α) : α := xs[i]?.getD d

def readReg (i : ℕ) (empty : List ℕ) (v : ℕ) (stk : List Cell) : ℕ :=
  let table := match stk with
    | [] => empty
    | s :: _ => lookup s.2 i []
  lookup table v 0

def Cmd.exec : Cmd → ℕ → Memory → State
  | .push k xs q, v, S =>
    q.exec v (Function.update S k (lookup xs v (false, []) :: S k))
  | .read rm k i empty q, v, S =>
    q.exec (readReg i empty v (S k)) (if rm then Function.update S k (S k).tail else S)
  | .load xs q, v, S => q.exec (lookup xs v 0) S
  | .branch xs y n, v, S => if lookup xs v false then y.exec v S else n.exec v S
  | .goto xs, v, S => ⟨some (lookup xs v 0), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩

structure Program where
  cmds : List Cmd
  main : ℕ
  start : ℕ
  input : ℕ
  witness : ℕ
  output : ℕ
  inputBits : Cell × Cell
  witnessBits : Cell × Cell
  deriving Encodable

def bit (table : Cell × Cell) (b : Bool) : Cell := if b then table.2 else table.1

def Program.init (p : Program) (x w : Word) : State :=
  ⟨some p.main, p.start, Function.update (Function.update (fun _ => []) p.witness
    (w.map (bit p.witnessBits))) p.input (x.map (bit p.inputBits))⟩

def Program.result (p : Program) (s : State) : Bool :=
  ((s.mem p.output).head?.map Prod.fst).getD false

/-- Acceptance by a clock. Invalid instructions have total default behavior. -/
def Program.run (p : Program) : ℕ → State → Bool
  | 0, s => s.label.isNone && p.result s
  | t + 1, s => match s.label with
    | none => p.result s
    | some l => p.run t ((lookup p.cmds l .halt).exec s.reg s.mem)

def Program.accepts (p : Program) (x w : Word) (t : ℕ) : Bool :=
  p.run t (p.init x w)

/-! ## Representing finite control and arbitrary stack alphabets -/

noncomputable section
open scoped Classical

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def index {α : Type} [Fintype α] (x : α) : ℕ := (Fintype.equivFin α x).val

theorem index_injective {α : Type} [Fintype α] :
    Function.Injective (index : α → ℕ) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

def tab {α β : Type} [Fintype α] (f : α → β) : List β :=
  List.ofFn fun i => f ((Fintype.equivFin α).symm i)

@[simp] theorem lookup_tab {α β : Type} [Fintype α] (f : α → β) (a : α) (d : β) :
    lookup (tab f) (index a) d = f a := by
  unfold lookup tab index
  rw [List.getElem?_ofFn, dite_eq_left (Fintype.equivFin α a).isLt]
  simp

abbrev Reader (Γ : K → Type) (σ : Type) := ∀ k, Γ k → σ → σ

def observe (k : K) (f : σ → Option (Γ k) → σ) : Reader Γ σ :=
  Function.update (fun _ _ v => v) k (fun a v => f v (some a))

def readers : TM2.Stmt Γ Λ σ → List (Reader Γ σ)
  | .push _ _ q => readers q
  | .peek k f q | .pop k f q => observe k f :: readers q
  | .load _ q => readers q
  | .branch _ y n => readers y ++ readers n
  | .goto _ | .halt => []

variable [Fintype K] [Fintype σ]
variable (R : List (Reader Γ σ)) (tag : ∀ k, Γ k → Bool)

def pack (k : K) (a : Γ k) : Cell :=
  (tag k a, R.map fun u => tab fun v => index (u k a v))

def emit [Fintype Λ] : TM2.Stmt Γ Λ σ → Cmd
  | .push k f q => .push (index k) (tab fun v => pack R tag k (f v)) (emit q)
  | .peek k f q => .read false (index k) (R.idxOf (observe k f))
      (tab fun v => index (f v none)) (emit q)
  | .pop k f q => .read true (index k) (R.idxOf (observe k f))
      (tab fun v => index (f v none)) (emit q)
  | .load f q => .load (tab fun v => index (f v)) (emit q)
  | .branch f y n => .branch (tab f) (emit y) (emit n)
  | .goto f => .goto (tab fun v => index (f v))
  | .halt => .halt

theorem read_eq (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (s : List (Γ k))
    (h : observe k f ∈ R) :
    readReg (R.idxOf (observe k f)) (tab fun y => index (f y none)) (index v)
      (s.map (pack R tag k)) = index (f v s.head?) := by
  cases s with
  | nil => simp [readReg]
  | cons a s =>
    simp only [List.map_cons, readReg, pack, List.head?_cons]
    have hr := List.getElem?_idxOf h
    simp only [lookup, List.getElem?_map, hr, Option.map_some, Option.getD_some]
    exact (lookup_tab _ v 0).trans (by simp [observe])

def Matches (S : ∀ k, List (Γ k)) (T : Memory) : Prop :=
  ∀ k, T (index k) = (S k).map (pack R tag k)

theorem Matches.update {S : ∀ k, List (Γ k)} {T : Memory} (h : Matches R tag S T)
    (k : K) (xs : List (Γ k)) :
    Matches R tag (Function.update S k xs)
      (Function.update T (index k) (xs.map (pack R tag k))) := by
  intro j
  by_cases hj : j = k
  · subst j
    simp
  rw [Function.update_of_ne (index_injective.ne hj), Function.update_of_ne hj, h j]

def Sim [Fintype Λ] (c : TM2.Cfg Γ Λ σ) (s : State) : Prop :=
  s.label = c.l.map index ∧ s.reg = index c.var ∧ Matches R tag c.stk s.mem

theorem emit_correct [Fintype Λ] (q : TM2.Stmt Γ Λ σ) (hq : readers q ⊆ R)
    (v : σ) (S : ∀ k, List (Γ k)) (T : Memory) (h : Matches R tag S T) :
    Sim R tag (TM2.stepAux q v S) ((emit R tag q).exec (index v) T) := by
  induction q generalizing v S T with
  | push k f q ih =>
    simp only [TM2.stepAux, emit, Cmd.exec, lookup_tab, h k]
    exact ih hq _ _ _ (Matches.update R tag h k (f v :: S k))
  | peek k f q ih =>
    have h' := List.cons_subset.mp hq
    simp only [TM2.stepAux, emit, Cmd.exec, h k, read_eq R tag k f v _ h'.1, Bool.false_eq_true,
      ↓reduceIte]
    exact ih h'.2 _ _ _ h
  | pop k f q ih =>
    have h' := List.cons_subset.mp hq
    simp only [TM2.stepAux, emit, Cmd.exec, h k, read_eq R tag k f v _ h'.1, ↓reduceIte]
    have ht : ((S k).map (pack R tag k)).tail = (S k).tail.map (pack R tag k) := by
      cases S k <;> rfl
    rw [ht]
    exact ih h'.2 _ _ _ (Matches.update R tag h k (S k).tail)
  | load f q ih =>
    simp only [TM2.stepAux, emit, Cmd.exec, lookup_tab]
    exact ih hq _ _ _ h
  | branch f y n iy inn =>
    have h' := List.append_subset.mp hq
    simp only [TM2.stepAux, emit, Cmd.exec, lookup_tab]
    cases f v
    · exact inn h'.2 _ _ _ h
    · exact iy h'.1 _ _ _ h
  | goto f =>
    simp only [TM2.stepAux, emit, Cmd.exec, lookup_tab]
    exact ⟨rfl, rfl, h⟩
  | halt => exact ⟨rfl, rfl, h⟩

/-! ## Bounded acceptance is preserved, including the handling of timeouts -/

variable [Fintype Λ] (m : Λ → TM2.Stmt Γ Λ σ)
variable (ko : K) (e : Γ ko ≃ Bool)

def allReaders : List (Reader Γ σ) :=
  Finset.univ.toList.flatMap fun l => readers (m l)

omit [Fintype K] [Fintype σ] in
theorem readers_subset (l : Λ) : readers (m l) ⊆ allReaders m := by
  intro a ha
  exact List.mem_flatMap.mpr ⟨l, by simp, ha⟩

def outTag : ∀ k, Γ k → Bool :=
  Function.update (fun _ _ => false) ko e

def acceptsBy (c : TM2.Cfg Γ Λ σ) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ d, runP m c n = some d ∧ d.l = none ∧ (d.stk ko).head? = some (e.symm true)

omit [Fintype K] [Fintype σ] [Fintype Λ] in
theorem acceptsBy_halt (v : σ) (S : ∀ k, List (Γ k)) (t : ℕ) :
    acceptsBy m ko e ⟨none, v, S⟩ t ↔ (S ko).head? = some (e.symm true) := by
  constructor
  · rintro ⟨_ | n, _, d, hd, _, hout⟩
    · rw [runP] at hd
      cases hd
      exact hout
    · rw [runP_succ'] at hd
      cases hd
  · exact fun h => ⟨0, Nat.zero_le _, _, rfl, rfl, h⟩

omit [Fintype K] [Fintype σ] [Fintype Λ] in
theorem acceptsBy_succ (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) (t : ℕ) :
    acceptsBy m ko e ⟨some l, v, S⟩ (t+1) ↔ acceptsBy m ko e (TM2.stepAux (m l) v S) t := by
  constructor
  · rintro ⟨_ | n, hn, d, hd, hh, hout⟩
    · rw [runP] at hd
      cases hd
      cases hh
    · rw [runP_succ'] at hd
      exact ⟨n, Nat.le_of_succ_le_succ hn, d, hd, hh, hout⟩
  · rintro ⟨n, hn, d, hd, hh, hout⟩
    refine ⟨n+1, Nat.succ_le_succ hn, d, ?_, hh, hout⟩
    rw [runP_succ']
    exact hd

theorem run_correct (p : Program)
    (hcode : p.cmds = tab fun l => emit (allReaders m) (outTag ko e) (m l))
    (hout : p.output = index ko) (c : TM2.Cfg Γ Λ σ) (s : State)
    (hs : Sim (allReaders m) (outTag ko e) c s) (t : ℕ) :
    p.run t s = true ↔ acceptsBy m ko e c t := by
  have result (c : TM2.Cfg Γ Λ σ) (s : State) (hs : Sim (allReaders m) (outTag ko e) c s) :
      p.result s = true ↔ (c.stk ko).head? = some (e.symm true) := by
    rw [Program.result, hout, hs.2.2 ko]
    cases c.stk ko with
    | nil => simp
    | cons a xs => simp [pack, outTag, Equiv.eq_symm_apply]
  induction t generalizing c s with
  | zero =>
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      rw [acceptsBy_halt, Program.run, hs.1]
      exact result _ _ hs
    | some l =>
      simp [Program.run, hs.1, acceptsBy, runP]
  | succ t ih =>
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      rw [acceptsBy_halt, Program.run, hs.1]
      exact result _ _ hs
    | some l =>
      rw [acceptsBy_succ]
      simp only [Program.run, hs.1, hs.2.1, Option.map_some, hcode, lookup_tab]
      exact ih _ _ (emit_correct _ _ _ (readers_subset m l) _ _ _ hs.2.2)

def inputPair (k : K) (b : Γ k ≃ Bool) : Cell × Cell :=
  (pack R tag k (b.symm false), pack R tag k (b.symm true))

omit [DecidableEq K] [Fintype K] in
theorem inputPair_map (k : K) (b : Γ k ≃ Bool) (x : Word) :
    x.map (bit (inputPair R tag k b)) = (x.map b.symm).map (pack R tag k) := by
  rw [List.map_map]
  congr 1
  funext t
  cases t <;> rfl

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

def compile (V : Verifier) : Program :=
  let rs := allReaders V.tm.m
  let tg := outTag V.tm.k₁ V.outEquiv
  { cmds := tab fun l => emit rs tg (V.tm.m l)
    main := index V.tm.main
    start := index V.tm.initialState
    input := index V.tm.k₀
    witness := index V.kw
    output := index V.tm.k₁
    inputBits := inputPair rs tg V.tm.k₀ V.inEquiv
    witnessBits := inputPair rs tg V.kw V.witEquiv }

theorem init_correct (V : Verifier) (x w : Word) :
    Sim (allReaders V.tm.m) (outTag V.tm.k₁ V.outEquiv) (V.init x w) ((compile V).init x w) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [Program.init, compile, inputPair_map, Verifier.init]
  apply Matches.update
  apply Matches.update
  intro k
  rfl

/-- Bounded universal simulation, without assuming every internal alphabet is finite. -/
theorem compile_correct (V : Verifier) (x w : Word) (t : ℕ) :
    (compile V).accepts x w t = true ↔ V.AcceptsInTime x w t := by
  rw [Program.accepts, run_correct V.tm.m V.tm.k₁ V.outEquiv (compile V) rfl rfl
    _ _ (init_correct V x w)]
  simp only [acceptsBy, Verifier.AcceptsInTime, run_eq_runP]

end

/-! ## Coding the two polynomial bounds and covering the two classes -/

abbrev Clock := List ℕ

def ticks (c : Clock) (n : ℕ) : ℕ := ∑ i ∈ Finset.range c.length, lookup c i 0 * n ^ i

noncomputable def coeffs (p : Polynomial ℕ) : Clock :=
  List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i

@[simp] theorem ticks_coeffs (p : Polynomial ℕ) (n : ℕ) :
    ticks (coeffs p) n = p.eval n := by
  rw [ticks, Polynomial.eval_eq_sum_range]
  unfold coeffs
  rw [List.length_ofFn]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [lookup, List.getElem?_ofFn, dite_eq_left (Finset.mem_range.mp hi),
    Option.getD_some]

/-- All binary words up to a given length, including the empty word. -/
def witnesses : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((witnesses n).map (false :: ·) ++ (witnesses n).map (true :: ·))

@[simp] theorem mem_witnesses (w : Word) (n : ℕ) : w ∈ witnesses n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [witnesses]
  | succ n ih =>
    cases w with
    | nil => simp [witnesses]
    | cons b w => cases b <;> simp [witnesses, ih]

/-- A program and its polynomial clock. -/
abbrev DCode := Program × Clock

/-- A program, polynomial clock and polynomial witness bound. -/
abbrev NCode := DCode × Clock

def testD (d : DCode) (x : Word) : Bool :=
  d.1.accepts x [] (ticks d.2 x.length)

def testN (d : NCode) (x : Word) : Bool :=
  (witnesses (ticks d.2 x.length)).any fun w => d.1.1.accepts x w (ticks d.1.2 x.length)

theorem lift_accepts_iff {M : Decider} {p : Polynomial ℕ} {L : Lang}
    (hM : M.DecidesInTime L p) (x : Word) :
    M.toVerifier.AcceptsInTime x [] (p.eval x.length) ↔ x ∈ L := by
  obtain ⟨t, ht, c, hc, hh, ha⟩ := hM x
  have hrun : run M.toVerifier.tm (M.toVerifier.init x []) t = some (liftCfg [] c) := by
    rw [M.toVerifier_init]
    exact (run_lift M.tm [] (M.init x) t).trans (by rw [hc]; rfl)
  constructor
  · rintro ⟨_, _, d, hd, hh', hout⟩
    obtain ⟨_, rfl⟩ := halted_unique hd hh' hrun hh
    exact ha.mpr hout
  · exact fun hx => ⟨t, ht, _, hrun, hh, ha.mp hx⟩

/-- One code per language suffices at *every* length. No code varies with the input. -/
theorem coverP {L : Lang} (h : InP L) : ∃ d, ∀ x, testD d x = true ↔ x ∈ L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨(compile M.toVerifier, coeffs p), fun x => ?_⟩
  simp only [testD, ticks_coeffs, compile_correct]
  exact lift_accepts_iff hM x

theorem coverNP {L : Lang} (h : InNP L) : ∃ d, ∀ x, testN d x = true ↔ x ∈ L := by
  obtain ⟨V, p, q, hV⟩ := h
  refine ⟨((compile V, coeffs p), coeffs q), fun x => ?_⟩
  simp only [testN, ticks_coeffs, List.any_eq_true, mem_witnesses, compile_correct, hV]

/-! ## Whole-length disagreement with the classes

Code number `i` gets every input length of the form `Nat.pair i j`. At each such
length we can flip the candidate's answer on **every** word, including the very
word on which the candidate is being simulated.
-/

/-- Run the indexed candidate, using false if the number is not a code. -/
def dispatch {α : Type} [Encodable α] (test : α → Word → Bool) (i : ℕ) (x : Word) : Bool :=
  ((Encodable.decode i).map (fun a => test a x)).getD false

@[simp] theorem dispatch_encode {α : Type} [Encodable α] (test : α → Word → Bool)
    (a : α) (x : Word) : dispatch test (Encodable.encode a) x = test a x := by
  simp [dispatch]

def flipOnLengths {α : Type} [Encodable α] (test : α → Word → Bool) (x : Word) : Bool :=
  !dispatch test x.length.unpair.1 x

def OppositeSlices (D L : Lang) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ x : Word, x.length = n → (x ∈ D ↔ x ∉ L)

theorem diagonal_slices {α : Type} [Encodable α] (test : α → Word → Bool)
    {L : Lang} (h : ∃ a, ∀ x, test a x = true ↔ x ∈ L) :
    OppositeSlices {x | flipOnLengths test x = true} L := by
  obtain ⟨a, ha⟩ := h
  intro N
  refine ⟨Nat.pair (Encodable.encode a) N, Nat.right_le_pair _ _, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, flipOnLengths, hx, Nat.unpair_pair, dispatch_encode, ← ha]
  cases test a x <;> simp

theorem OppositeSlices.ne {D L : Lang} (h : OppositeSlices D L) : D ≠ L := by
  rintro rfl
  obtain ⟨n, _, hn⟩ := h 0
  exact iff_not_self (hn (List.replicate n false) (by simp))

/-- A decidable language disagreeing everywhere at arbitrarily long lengths with
each language in P. There is no known uniform NP upper bound for this construction. -/
def detDiagonal : Lang := {x | flipOnLengths testD x = true}

theorem det_slices {L : Lang} (h : InP L) : OppositeSlices detDiagonal L :=
  diagonal_slices testD (coverP h)

theorem det_not_inP : ¬ InP detDiagonal := fun h => (det_slices h).ne rfl

/-- The sign lets us diagonalize simultaneously against NP and coNP. -/
def testSigned (d : NCode × Bool) (x : Word) : Bool :=
  if d.2 then !testN d.1 x else testN d.1 x

def signedDiagonal : Lang := {x | flipOnLengths testSigned x = true}

theorem signed_slices {L : Lang} (h : L ∈ NP ∪ coNP) :
    OppositeSlices signedDiagonal L := by
  apply diagonal_slices testSigned
  rcases h with h | h
  · obtain ⟨d, hd⟩ := coverNP h
    exact ⟨(d, false), hd⟩
  · obtain ⟨d, hd⟩ := coverNP (L := Lᶜ) h
    refine ⟨(d, true), fun x => ?_⟩
    have hx := hd x
    rw [Set.mem_compl_iff] at hx
    simp only [testSigned, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true, hx, not_not]

theorem signed_not_in_np_or_conp : signedDiagonal ∉ NP ∪ coNP :=
  fun h => (signed_slices h).ne rfl

/-! ## A prefix that can be both inserted and removed in the project's machine model -/

/-- Write a natural number in unary, terminated by a one, then the given suffix. -/
def header (i : ℕ) (x : Word) : Word := List.replicate i false ++ true :: x

def parse : Word → ℕ × Word
  | [] => (0, [])
  | true :: x => (0, x)
  | false :: x => ((parse x).1 + 1, (parse x).2)

@[simp] theorem parse_header (i : ℕ) (x : Word) : parse (header i x) = (i, x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show header (i+1) x = false :: header i x by simp [header, List.replicate_succ]]
    simp [parse, ih]

def strip (x : Word) : Word := (parse x).2

@[simp] theorem strip_header (i : ℕ) (x : Word) : strip (header i x) = x := by
  simp [strip]

section Transducers

abbrev OneStmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)

def transducer (q : OneStmt) : Decider where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Option Bool
    initialState := none
    m := fun _ => q }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

theorem transducer_init (q : OneStmt) (x : Word) :
    (transducer q).init x = ⟨some (), none, fun _ => x⟩ := by
  unfold Decider.init
  congr 1
  funext k
  cases k
  exact (Function.update_self (β := fun _ : Unit => Word) () (x.map id)
      (fun _ => [])).trans (List.map_id x)

theorem only_stack (x y : Word) :
    Function.update (fun _ : Unit => x) () y = fun _ => y := by
  funext u
  cases u
  exact Function.update_self (β := fun _ : Unit => Word) () _ _

/-- A fixed string can be pushed by one finite statement in reverse order. -/
def prependStmt : Word → OneStmt → OneStmt
  | [], q => q
  | b :: bs, q => prependStmt bs (.push () (fun _ => b) q)

theorem prepend_step (a x : Word) (q : OneStmt) :
    TM2.stepAux (prependStmt a q) none (fun _ => x) =
      TM2.stepAux q none (fun _ => a ++ x) := by
  induction a generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [prependStmt, ih, TM2.stepAux, only_stack]
    rfl

theorem polyTime_prepend (a : Word) : PolyTime (fun x => a ++ x) := by
  refine ⟨transducer (prependStmt a .halt), 1, fun x => ?_⟩
  refine ⟨1, by simp, ⟨none, none, fun _ => a ++ x⟩, ?_, rfl, (List.map_id _).symm⟩
  rw [transducer_init]
  exact congrArg some (prepend_step a x .halt)

theorem polyTime_header (i : ℕ) : PolyTime (header i) := by
  unfold header
  simpa only [List.append_assoc, List.singleton_append] using
    polyTime_prepend (List.replicate i false ++ [true])

def stripStmt : OneStmt :=
  .pop () (fun _ o => o) (.branch (fun o => decide (o = some false)) (.goto fun _ => ()) .halt)

theorem strip_run (x : Word) (v : Option Bool) :
    ∃ n ≤ x.length + 1, ∃ b : Option Bool,
      runP (fun _ => stripStmt) ⟨some (), v, fun _ => x⟩ n =
        some ⟨none, b, fun _ => strip x⟩ := by
  induction x generalizing v with
  | nil => exact ⟨1, by simp, none, rfl⟩
  | cons a x ih =>
    cases a
    · obtain ⟨n, hn, b, h⟩ := ih (some false)
      refine ⟨n+1, by simp; omega, b, ?_⟩
      rw [runP_succ']
      exact h
    · exact ⟨1, by simp, some true, rfl⟩

theorem polyTime_strip : PolyTime strip := by
  refine ⟨transducer stripStmt, Polynomial.X + 1, fun x => ?_⟩
  obtain ⟨n, hn, b, h⟩ := strip_run x none
  refine ⟨n, by simpa using hn, ⟨none, b, fun _ => strip x⟩, ?_, rfl, (List.map_id _).symm⟩
  rw [transducer_init, run_eq_runP]
  exact h

end Transducers

/-! ## An exact uniform diagonal criterion

Testing a language on suffixes removes a subtle circularity. We can turn a hypothetical
P solver for a language on suffixes into one P solver for **every** prefixed copy at once.
Conversely, fitting even one prefixed copy perfectly by a P solver puts the suffix
language in P. Thus the criterion below is necessary and sufficient.

We quantify over the codes representing P languages. Only the forward simulation into
finite tables was required above. No converse assertion about every possible malformed
table being implemented by a project machine is needed.
-/

def codeLang (d : DCode) : Lang := {x | testD d x = true}

def prefixDiagonal : Lang :=
  {y | dispatch testD (parse y).1 y = false}

def row (d : DCode) : Word → Word := header (Encodable.encode d)

@[simp] theorem row_iff (d : DCode) (x : Word) :
    row d x ∈ prefixDiagonal ↔ row d x ∉ codeLang d := by
  simp [prefixDiagonal, row, codeLang]

theorem exists_code {L : Lang} (h : InP L) : ∃ d, codeLang d = L := by
  obtain ⟨d, hd⟩ := coverP h
  exact ⟨d, Set.ext hd⟩

theorem prefix_not_inP : ¬ InP prefixDiagonal := by
  intro h
  obtain ⟨d, hd⟩ := exists_code h
  have hh := row_iff d []
  rw [hd] at hh
  exact iff_not_self hh

/-- One agreement per row, tested on the *suffix*. This definition makes no claim
that a satisfying language can be constructed efficiently. -/
def Hits (L : Lang) : Prop :=
  ∀ d, InP (codeLang d) → ∃ x, x ∈ L ↔ row d x ∈ prefixDiagonal

theorem hits_iff (L : Lang) : Hits L ↔ ¬ InP L := by
  constructor
  · intro hits hL
    have hp : InP {y | strip y ∈ L} :=
      Reduces.inP ⟨strip, polyTime_strip, fun _ => Iff.rfl⟩ hL
    obtain ⟨d, hd⟩ := exists_code hp
    obtain ⟨x, hx⟩ := hits d (hd.symm ▸ hp)
    rw [row_iff, hd] at hx
    simp only [Set.mem_ofPred_eq, row, strip_header] at hx
    exact iff_not_self hx
  · intro hL d hd
    by_contra h
    apply hL
    refine Reduces.inP ⟨row d, polyTime_header _, fun x => ?_⟩ hd
    have hx : ¬ (x ∈ L ↔ row d x ∈ prefixDiagonal) := fun hx => h ⟨x, hx⟩
    rw [row_iff] at hx
    tauto

/-- No single NP verifier satisfying this criterion is constructed here. -/
theorem separation_iff_hits : PNeNP ↔ ∃ L, InNP L ∧ Hits L := by
  simp only [pNeNP_iff, hits_iff, P, NP, Set.mem_ofPred_eq]

/-- A single verifier and one pair of polynomials must work for all rows. -/
theorem separation_iff_uniform_verifier :
    PNeNP ↔ ∃ (V : Verifier) (p q : Polynomial ℕ), ∀ d, InP (codeLang d) →
      ∃ x : Word, (∃ w : Word, w.length ≤ q.eval x.length ∧
        V.AcceptsInTime x w (p.eval x.length)) ↔ row d x ∈ prefixDiagonal := by
  rw [separation_iff_hits]
  constructor
  · rintro ⟨L, ⟨V, p, q, hV⟩, hits⟩
    refine ⟨V, p, q, fun d hd => ?_⟩
    obtain ⟨x, hx⟩ := hits d hd
    exact ⟨x, (hV x).symm.trans hx⟩
  · rintro ⟨V, p, q, hits⟩
    exact ⟨{x | ∃ w : Word, w.length ≤ q.eval x.length ∧ V.AcceptsInTime x w (p.eval x.length)},
      ⟨V, p, q, fun _ => Iff.rfl⟩, hits⟩

/-! ## Finite success does not establish uniformity

A single TM2 step may execute a long, but finite, statement. For any finite
collection of rows, one such statement can look up the desired output, using
the number of initial zeroes in the suffix as its table index. The statement
itself depends on the finite collection.
-/

def tableStmt : ℕ → (ℕ → Bool) → OneStmt
  | 0, f => .push () (fun _ => f 0) .halt
  | n+1, f => .pop () (fun _ o => o)
      (.branch (fun o => decide (o = some false))
        (tableStmt n (fun i => f (i+1))) (.push () (fun _ => f 0) .halt))

theorem table_step (n : ℕ) (f : ℕ → Bool) (x : Word) (v : Option Bool) :
    let c := TM2.stepAux (tableStmt n f) v (fun _ => x)
    c.l = none ∧ (c.stk ()).head? = some (f (min n (parse x).1)) := by
  induction n generalizing f x v with
  | zero => simp [tableStmt]
  | succ n ih =>
    cases x with
    | nil => simp [tableStmt, parse]
    | cons b x =>
      cases b
      · rw [show min (n+1) (parse (false :: x)).1 = min n (parse x).1 + 1 by
          simp [parse, min_add_add_right]]
        exact ih (fun i => f (i+1)) x (some false)
      · simp [tableStmt, parse]

def tableLang (n : ℕ) (f : ℕ → Bool) : Lang := {x | f (min n (parse x).1) = true}

theorem table_decides (n : ℕ) (f : ℕ → Bool) :
    (transducer (tableStmt n f)).DecidesInTime (tableLang n f) 1 := by
  intro x
  have h := table_step n f x none
  refine ⟨1, by simp, TM2.stepAux (tableStmt n f) none (fun _ => x), ?_, h.1, ?_⟩
  · rw [transducer_init]
    rfl
  · change _ ↔ ((TM2.stepAux (tableStmt n f) none (fun _ => x)).stk ()).head? = some true
    rw [h.2, Option.some.injEq]
    rfl

@[simp] theorem parse_zeroes (i : ℕ) : parse (List.replicate i false) = (i, []) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ, parse, ih]

def rowBit (i : ℕ) : Bool := !dispatch testD i (header i (List.replicate i false))

theorem table_hits {n : ℕ} (d : DCode) (hd : Encodable.encode d ≤ n) :
    ∃ x, x ∈ tableLang n rowBit ↔ row d x ∈ prefixDiagonal := by
  refine ⟨List.replicate (Encodable.encode d) false, ?_⟩
  simp [tableLang, row, prefixDiagonal, rowBit, min_eq_right hd]

/-- Any finite list of rows admits a one-step deterministic solution, even if some
of the codes do not correspond to certified P machines. -/
theorem finite_hits (F : Finset DCode) :
    ∃ (M : Decider) (L : Lang), M.DecidesInTime L 1 ∧
      ∀ d ∈ F, ∃ x, x ∈ L ↔ row d x ∈ prefixDiagonal := by
  refine ⟨_, _, table_decides (F.sup Encodable.encode) rowBit, ?_⟩
  exact fun d hd => table_hits d (Finset.le_sup (f := Encodable.encode) hd)

/-- The finite version uses a fixed time bound of one and a witness bound of zero.
There is no bound here on the description size of the changing verifier. -/
theorem finite_verifier (F : Finset DCode) :
    ∃ V : Verifier, ∀ d ∈ F, ∃ x : Word,
      (∃ w : Word, w.length ≤ 0 ∧ V.AcceptsInTime x w 1) ↔ row d x ∈ prefixDiagonal := by
  obtain ⟨M, L, hM, hits⟩ := finite_hits F
  refine ⟨M.toVerifier, fun d hd => ?_⟩
  obtain ⟨x, hx⟩ := hits d hd
  have h := (lift_accepts_iff hM x).trans hx
  refine ⟨x, ?_⟩
  simpa using h

/-! ## Where a compactness argument stops

For a fixed bound on the encoded program *including both clocks*, there are only
finitely many possible languages. They can fit every finite batch of rows exactly
when one of them works simultaneously on every row.
-/

def Batch (F : Finset DCode) (L : Lang) : Prop :=
  ∀ d ∈ F, InP (codeLang d) → ∃ x, x ∈ L ↔ row d x ∈ prefixDiagonal

theorem Hits.batch {L : Lang} (h : Hits L) (F : Finset DCode) : Batch F L :=
  fun d _ hd => h d hd

theorem finite_pool (S : Finset Lang) :
    (∀ F, ∃ L ∈ S, Batch F L) ↔ ∃ L ∈ S, Hits L := by
  classical
  constructor
  · intro h
    by_contra no
    have bad : ∀ L : {L // L ∈ S}, ∃ d, InP (codeLang d) ∧
        ¬ ∃ x, x ∈ L.val ↔ row d x ∈ prefixDiagonal := by
      intro L
      have hL : ¬ Hits L.val := fun h' => no ⟨L.val, L.property, h'⟩
      unfold Hits at hL
      obtain ⟨d, hd⟩ := not_forall.mp hL
      exact ⟨d, not_imp.mp hd⟩
    choose fail hf using bad
    obtain ⟨L, hL, good⟩ := h (Finset.univ.image fail)
    let a : {L // L ∈ S} := ⟨L, hL⟩
    exact (hf a).2 (good (fail a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) (hf a).1)
  · rintro ⟨L, hL, h⟩ F
    exact ⟨L, hL, h.batch F⟩

/-- All languages in a given class that have a representation of code number at
most B. Filtering by the class avoids a reverse simulation assumption. -/
noncomputable def pool {α : Type} [Encodable α] (test : α → Word → Bool)
    (C : Set Lang) (B : ℕ) : Finset Lang := by
  classical
  exact ((Finset.range (B + 1)).image (fun i => {x | dispatch test i x = true})).filter (· ∈ C)

theorem pool_mem {α : Type} [Encodable α] (test : α → Word → Bool)
    {C : Set Lang} {B : ℕ} {L : Lang} (hL : L ∈ C)
    (a : α) (ha : Encodable.encode a ≤ B) (hl : ∀ x, test a x = true ↔ x ∈ L) :
    L ∈ pool test C B := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨Encodable.encode a, Finset.mem_range.mpr (by omega), ?_⟩, hL⟩
  exact Set.ext fun x => by simpa only [Set.mem_ofPred_eq, dispatch_encode] using hl x

theorem mem_class {α : Type} [Encodable α] {test : α → Word → Bool}
    {C : Set Lang} {B : ℕ} {L : Lang} (h : L ∈ pool test C B) : L ∈ C := by
  classical
  exact (Finset.mem_filter.mp h).2

/-- For any bound on deterministic code size, a finite batch already defeats
every represented P language within that bound. -/
theorem deterministic_obstruction (B : ℕ) :
    ∃ F : Finset DCode, ∀ d : DCode, Encodable.encode d ≤ B →
      InP (codeLang d) → ¬ Batch F (codeLang d) := by
  by_contra! h
  have allBatches : ∀ F, ∃ L ∈ pool testD P B, Batch F L := by
    intro F
    obtain ⟨d, hd, hp, hb⟩ := h F
    exact ⟨codeLang d, pool_mem testD hp d hd (fun _ => Iff.rfl), hb⟩
  obtain ⟨L, hl, hits⟩ := (finite_pool _).mp allBatches
  exact (hits_iff _).mp hits (mem_class hl)

def witnessLang (V : Verifier) (p q : Polynomial ℕ) : Lang :=
  {x | ∃ w : Word, w.length ≤ q.eval x.length ∧ V.AcceptsInTime x w (p.eval x.length)}

noncomputable def verifierCode (V : Verifier) (p q : Polynomial ℕ) : NCode :=
  ((compile V, coeffs p), coeffs q)

theorem verifier_represents (V : Verifier) (p q : Polynomial ℕ) (x : Word) :
    testN (verifierCode V p q) x = true ↔ x ∈ witnessLang V p q := by
  simp only [verifierCode, testN, ticks_coeffs, List.any_eq_true, mem_witnesses,
    compile_correct, witnessLang, Set.mem_ofPred_eq]

/-- A bounded version of the finite fitting question. The bound uses the Gödel
number of a complete finite description, including the two polynomial clocks. -/
def BoundedBatches : Prop :=
  ∃ B : ℕ, ∀ F : Finset DCode, ∃ (V : Verifier) (p q : Polynomial ℕ),
    Encodable.encode (verifierCode V p q) ≤ B ∧ Batch F (witnessLang V p q)

/-- This is an equivalence, not a proof of its right-hand side. In particular,
`finite_verifier` cannot simply move its existential quantifier through the
universal quantifier over batches. -/
theorem separation_iff_bounded_batches : PNeNP ↔ BoundedBatches := by
  rw [separation_iff_hits]
  constructor
  · rintro ⟨L, ⟨V, p, q, hV⟩, hits⟩
    have he : L = witnessLang V p q := Set.ext hV
    refine ⟨Encodable.encode (verifierCode V p q), fun F => ⟨V, p, q, le_rfl, ?_⟩⟩
    rw [← he]
    exact hits.batch F
  · rintro ⟨B, h⟩
    have allBatches : ∀ F, ∃ L ∈ pool testN NP B, Batch F L := by
      intro F
      obtain ⟨V, p, q, hb, hv⟩ := h F
      have hnp : witnessLang V p q ∈ NP := ⟨V, p, q, fun _ => Iff.rfl⟩
      exact ⟨_, pool_mem testN hnp _ hb (verifier_represents V p q), hv⟩
    obtain ⟨L, hl, hits⟩ := (finite_pool _).mp allBatches
    exact ⟨L, mem_class hl, hits⟩

/-! ## Why time-one solutions cannot be made uniform

For a fixed time bound T, sufficiently long equal prefixes give identical
verification behavior for each individual witness. The witness bound still
changes with input length. On each sufficiently long prefix, monotonicity of
that bound means that after the first accepting extension, every longer
extension is accepted. A finite decision tree can hard-code the cutoffs.
-/

def Visible (L : Lang) (n : ℕ) : Prop :=
  ∀ x : Word, x ∈ L ↔ x.take n ∈ L

theorem Visible.mono {L : Lang} {n m : ℕ} (hn : Visible L n) (h : n ≤ m) :
    Visible L m := by
  intro x
  have hm := hn (x.take m)
  rw [List.take_take, min_eq_left h] at hm
  exact (hn x).trans hm.symm

/-- A finite binary decision tree, with a separate test for end of input. -/
noncomputable def cutStmt : ℕ → Lang → OneStmt := by
  classical
  exact Nat.rec (fun L => .push () (fun _ => decide ([] ∈ L)) .halt)
    (fun _ rec L => .pop () (fun _ o => o)
      (.branch Option.isNone (.push () (fun _ => decide ([] ∈ L)) .halt)
         (.branch (fun o => o.getD false) (rec {x | true :: x ∈ L}) (rec {x | false :: x ∈ L}))))

theorem cut_step (n : ℕ) (L : Lang) (x : Word) (v : Option Bool) :
    let c := TM2.stepAux (cutStmt n L) v (fun _ => x)
    c.l = none ∧ ((c.stk ()).head? = some true ↔ x.take n ∈ L) := by
  classical
  induction n generalizing L x v with
  | zero =>
    change none = (none : Option Unit) ∧ (some (decide ([] ∈ L)) = some true ↔ x.take 0 ∈ L)
    simp
  | succ n ih =>
    cases x with
    | nil =>
      change none = (none : Option Unit) ∧ (some (decide ([] ∈ L)) = some true ↔ [] ∈ L)
      simp
    | cons b x =>
      cases b
      · exact ih {z | false :: z ∈ L} x (some false)
      · exact ih {z | true :: z ∈ L} x (some true)

theorem Visible.oneStep {L : Lang} {n : ℕ} (h : Visible L n) :
    ∃ M : Decider, M.DecidesInTime L 1 := by
  refine ⟨transducer (cutStmt n L), fun x => ?_⟩
  have hs := cut_step n L x none
  refine ⟨1, by simp, TM2.stepAux (cutStmt n L) none (fun _ => x), ?_, hs.1,
    (h x).trans hs.2.symm⟩
  rw [transducer_init]
  rfl

theorem constant_visible (V : Verifier) (T : ℕ) (q : Polynomial ℕ) :
    ∃ n, Visible (witnessLang V (Polynomial.C T) q) n := by
  let L := witnessLang V (Polynomial.C T) q
  let cost := T * popBound V.tm
  have extend (a r s : Word) (ha : cost < a.length) (hr : r.length ≤ s.length)
      (h : a ++ r ∈ L) : a ++ s ∈ L := by
    simp only [L, witnessLang, Set.mem_ofPred_eq, Polynomial.eval_C] at h ⊢
    obtain ⟨w, hw, hV⟩ := h
    refine ⟨w, hw.trans (poly_eval_mono q ?_), V.accepts_of_common_prefix a r s w T ha hV⟩
    simpa only [List.length_append] using Nat.add_le_add_left hr a.length
  have tree (k : ℕ) (a : Word) (ha : cost < a.length + k) :
      ∃ n, Visible {x | a ++ x ∈ L} n := by
    induction k generalizing a with
    | zero =>
      by_cases h : ∃ r, a ++ r ∈ L
      · obtain ⟨r, hr⟩ := h
        refine ⟨r.length, fun x => ?_⟩
        rcases le_total x.length r.length with hx | hx
        · rw [List.take_of_length_le hx]
        · exact iff_of_true (extend a r x ha hx hr)
            (extend a r (x.take r.length) ha (by simp [hx]) hr)
      · exact ⟨0, fun x => iff_of_false (fun h' => h ⟨_, h'⟩) (fun h' => h ⟨_, h'⟩)⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih (a ++ [false]) (by simp; omega)
      obtain ⟨m, hm⟩ := ih (a ++ [true]) (by simp; omega)
      refine ⟨max n m + 1, fun x => ?_⟩
      cases x with
      | nil => rfl
      | cons b x =>
        cases b
        · simpa using hn.mono (le_max_left n m) x
        · simpa using hm.mono (le_max_right n m) x
  simpa [L] using tree (cost+1) [] (by simp)

/-- No constant-time verifier, even with a polynomially growing witness budget,
can recognize a language outside P in this model. -/
theorem constant_time_collapse (V : Verifier) (T : ℕ) (q : Polynomial ℕ) :
    ∃ M : Decider, M.DecidesInTime (witnessLang V (Polynomial.C T) q) 1 := by
  obtain ⟨_, hv⟩ := constant_visible V T q
  exact hv.oneStep

/-- This also rules out a common description bound for the finite solutions
even if each is allowed its own constant time and arbitrary polynomial witness bound. -/
theorem constant_time_obstruction (B : ℕ) :
    ∃ F : Finset DCode, ∀ (V : Verifier) (T : ℕ) (q : Polynomial ℕ),
      Batch F (witnessLang V (Polynomial.C T) q) →
        B < Encodable.encode (verifierCode V (Polynomial.C T) q) := by
  by_contra! h
  have allBatches : ∀ F, ∃ L ∈ pool testN P B, Batch F L := by
    intro F
    obtain ⟨V, T, q, hfit, hsize⟩ := h F
    obtain ⟨M, hM⟩ := constant_time_collapse V T q
    have hp : witnessLang V (Polynomial.C T) q ∈ P := ⟨M, 1, hM⟩
    exact ⟨_, pool_mem testN hp _ hsize (verifier_represents V _ q), hfit⟩
  obtain ⟨L, hl, hits⟩ := (finite_pool _).mp allBatches
  exact (hits_iff _).mp hits (mem_class hl)

end PvsNP.UniformDiagonal
