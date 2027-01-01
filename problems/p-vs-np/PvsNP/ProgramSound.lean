import PvsNP.UniformDiagonal

/-!
# A decidable local check for deterministic codes

The check tests a finite-control realization of the table program against
the specified answer and clock on one word. Requiring the check on every
word gives exactly P. For a deterministic code the witness stack is unused,
so its index stores a bound for realizing the finite control. The check
does not need to certify that an arbitrary malformed table is well formed.
-/

open Turing
namespace PvsNP.ProgramSound
open UniformDiagonal

abbrev I (b : ℕ) := Fin (b + 1)
abbrev K (b : ℕ) := Bool ⊕ I b
abbrev A {b : ℕ} : K b → Type
  | .inl _ => Bool
  | .inr _ => Cell
abbrev Labels (b : ℕ) := Option Bool ⊕ I b
abbrev Reg (b : ℕ) := I b × Option Bool
abbrev Stacks (b : ℕ) := ∀ k : K b, List (A k)
abbrev Conf (b : ℕ) := TM2.Cfg (A (b := b)) (Labels b) (Reg b)
abbrev Stmt (b : ℕ) := TM2.Stmt (A (b := b)) (Labels b) (Reg b)

/-- Default to zero on a malformed index. -/
def clip (b i : ℕ) : I b := if h : i ≤ b then ⟨i, by omega⟩ else 0

def decodeCmd (b : ℕ) : Cmd → Stmt b
  | .push k xs q => .push (.inr (clip b k))
      (fun v => lookup xs v.1.val (false, [])) (decodeCmd b q)
  | .read rm k i empty q =>
    let f : Reg b → Option Cell → Reg b :=
      fun v a => (clip b (readReg i empty v.1.val a.toList), none)
    if rm then .pop (.inr (clip b k)) f (decodeCmd b q)
    else .peek (.inr (clip b k)) f (decodeCmd b q)
  | .load xs q => .load (fun v => (clip b (lookup xs v.1.val 0), none)) (decodeCmd b q)
  | .branch xs y n => .branch (fun v => lookup xs v.1.val false)
      (decodeCmd b y) (decodeCmd b n)
  | .goto xs => .goto fun v => .inr (clip b (lookup xs v.1.val 0))
  | .halt => .goto fun _ => .inl (some true)

def steps (p : Program) (b : ℕ) : Labels b → Stmt b
  | .inl none => .pop (.inl false) (fun v z => (v.1, z))
      (.branch (fun v => v.2.isNone) (.goto fun _ => .inl (some false))
        (.push (.inl true) (fun v => v.2.getD false) (.goto fun _ => .inl none)))
  | .inl (some false) => .pop (.inl true) (fun v z => (v.1, z))
      (.branch (fun v => v.2.isNone) (.goto fun _ => .inr (clip b p.main))
        (.push (.inr (clip b p.input)) (fun v => bit p.inputBits (v.2.getD false))
          (.goto fun _ => .inl (some false))))
  | .inl (some true) => .peek (.inr (clip b p.output)) (fun v z => (v.1, z.map Prod.fst))
      (.push (.inl false) (fun v => v.2.getD false) .halt)
  | .inr l => decodeCmd b (lookup p.cmds l.val .halt)

def machine (p : Program) (b : ℕ) : Decider where
  tm := {
    K := K b
    k₀ := .inl false
    k₁ := .inl false
    Γ := A
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Labels b
    main := .inl none
    σ := Reg b
    initialState := (clip b p.start, none)
    m := steps p b }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def storeAt (b : ℕ) (i : I b) (x y : Word) (z : List Cell) : Stacks b
  | .inl false => x
  | .inl true => y
  | .inr j => if j = i then z else []

variable (p : Program) (b : ℕ)

def stage (r : Option Bool) (u : Option Bool) (x y : Word) (z : List Cell) : Conf b :=
  ⟨some (.inl r), (clip b p.start, u), storeAt b (clip b p.input) x y z⟩

theorem machine_init (x : Word) : (machine p b).init x = stage p b none none x [] [] := by
  change (⟨_, _, Function.update (fun _ => []) (.inl false) (x.map id)⟩ : Conf b) = _
  simp only [stage]
  congr 1
  funext k
  rcases k with ((_ | _) | j) <;> simp [storeAt, A, Function.update]

theorem phase1 (x y : Word) (u : Option Bool) :
    runP (steps p b) (stage p b none u x y []) (x.length + 1) =
      some (stage p b (some false) none [] (x.reverse ++ y) []) := by
  induction x generalizing y u with
  | nil =>
    simp [runP, stage, TM2.step, steps, TM2.stepAux, storeAt, A]
  | cons a x ih =>
    rw [List.length_cons, runP_succ', List.reverse_cons, List.append_assoc, List.singleton_append]
    have h : TM2.step (steps p b) (stage p b none u (a :: x) y []) =
        some (stage p b none (some a) x (a :: y) []) := by
      simp [stage, TM2.step, steps, TM2.stepAux, storeAt, A]
      funext k
      rcases k with ((_ | _) | j) <;> simp [storeAt, A, Function.update]
    rw [h]
    exact ih _ _

theorem phase2 (x : Word) (z : List Cell) (u : Option Bool) :
    runP (steps p b) (stage p b (some false) u [] x z) (x.length + 1) =
      some (⟨some (.inr (clip b p.main)), (clip b p.start, none),
        storeAt b (clip b p.input) [] [] (x.reverse.map (bit p.inputBits) ++ z)⟩ : Conf b) := by
  induction x generalizing z u with
  | nil =>
    simp [runP, stage, TM2.step, steps, TM2.stepAux, storeAt, A]
  | cons a x ih =>
    rw [List.length_cons, runP_succ', List.reverse_cons, List.map_append, List.append_assoc,
      List.map_singleton, List.singleton_append]
    have h : TM2.step (steps p b) (stage p b (some false) u [] (a :: x) z) =
        some (stage p b (some false) (some a) [] x (bit p.inputBits a :: z)) := by
      simp [stage, TM2.step, steps, TM2.stepAux, storeAt, A]
      funext k
      rcases k with ((_ | _) | j)
      · rfl
      · rfl
      · by_cases he : j = clip b p.input
        · subst j; simp [storeAt, Function.update]
        · simp [storeAt, A, Function.update, he]
    rw [h]
    exact ih _ _

def check (M : Decider) (x : Word) (answer : Bool) (n : ℕ) : Bool :=
  match run M.tm (M.init x) n with
  | none => false
  | some c => c.l.isNone && (((c.stk M.tm.k₁).head?.map M.outEquiv).getD false == answer)

theorem check_iff (M : Decider) (x : Word) (answer : Bool) (n : ℕ) :
    check M x answer n = true ↔ ∃ c : Cfg M.tm, run M.tm (M.init x) n = some c ∧
      c.l = none ∧ (answer = true ↔ (c.stk M.tm.k₁).head? = some (M.outEquiv.symm true)) := by
  unfold check
  cases run M.tm (M.init x) n with
  | none => simp
  | some c =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, Option.some.injEq,
      exists_eq_left']
    apply and_congr_right
    intro _
    cases (c.stk M.tm.k₁).head? with
    | none => cases answer <;> simp
    | some a =>
      rw [Option.map_some, Option.getD_some, Option.some.injEq, Equiv.eq_symm_apply]
      cases answer <;> cases M.outEquiv a <;> simp

def deadline (d : DCode) (n : ℕ) : ℕ := 2 * n + 3 + ticks d.2 n

def ValidAt (d : DCode) (x : Word) : Bool :=
  (List.range (deadline d x.length + 1)).any
    (check (machine d.1 d.1.witness) x (testD d x))

theorem valid_iff (d : DCode) (x : Word) :
    ValidAt d x = true ↔
      ∃ n ≤ deadline d x.length, check (machine d.1 d.1.witness) x (testD d x) n = true := by
  simp [ValidAt, List.any_eq_true]

noncomputable def clockPoly (c : Clock) : Polynomial ℕ :=
  ∑ i ∈ Finset.range c.length, Polynomial.C (lookup c i 0) * Polynomial.X ^ i

theorem eval_clockPoly (c : Clock) (n : ℕ) : (clockPoly c).eval n = ticks c n := by
  simp [clockPoly, ticks, Polynomial.eval_finsetSum]

theorem sound {d : DCode} (h : ∀ x, ValidAt d x = true) : InP (codeLang d) := by
  refine ⟨machine d.1 d.1.witness, 2 * Polynomial.X + 3 + clockPoly d.2, fun x => ?_⟩
  obtain ⟨n, hn, hc⟩ := (valid_iff d x).mp (h x)
  exact ⟨n, by simpa [deadline, eval_clockPoly] using hn, (check_iff _ _ _ _).mp hc⟩

noncomputable section
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

variable (V : Verifier)

def cap : ℕ := Fintype.card V.tm.K + Fintype.card V.tm.Λ + Fintype.card V.tm.σ

def program : Program := {compile V with witness := cap V}

theorem clip_index {α : Type} [Fintype α] (x : α) (h : Fintype.card α ≤ b) :
    (clip b (index x)).val = index x := by
  have hi : index x < Fintype.card α := (Fintype.equivFin α x).isLt
  simp [clip, hi.le.trans h]

@[simp] theorem clip_k (k : V.tm.K) :
    (clip (cap V) (index k)).val = index k :=
  clip_index _ _ (by unfold cap; omega)

@[simp] theorem clip_l (l : V.tm.Λ) :
    (clip (cap V) (index l)).val = index l :=
  clip_index _ _ (by unfold cap; omega)

@[simp] theorem clip_v (v : V.tm.σ) :
    (clip (cap V) (index v)).val = index v :=
  clip_index _ _ (by unfold cap; omega)

theorem clip_k_inj : Function.Injective (fun k : V.tm.K => clip (cap V) (index k)) := by
  intro i j h
  apply index_injective
  simpa using congrArg Fin.val h

abbrev rawStacks := ∀ k, List (V.tm.Γ k)
abbrev cellPack : ∀ k, V.tm.Γ k → Cell := UniformDiagonal.pack (allReaders V.tm.m) (outTag V.tm.k₁ V.outEquiv)
abbrev asCmd : V.tm.Stmt → Cmd := emit (allReaders V.tm.m) (outTag V.tm.k₁ V.outEquiv)

def Rel (S : rawStacks V) (U : Stacks (cap V)) : Prop :=
  ∀ k, U (.inr (clip (cap V) (index k))) = (S k).map (cellPack V k)

theorem rel_update {S : rawStacks V} {U : Stacks (cap V)} (h : Rel V S U)
    (k : V.tm.K) (ys : List (V.tm.Γ k)) : Rel V (Function.update S k ys)
    (Function.update U (.inr (clip (cap V) (index k))) (ys.map (cellPack V k))) := by
  intro j
  by_cases he : j = k
  · subst j
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (Sum.inr_injective.ne ((clip_k_inj V).ne he)),
      Function.update_of_ne he]
    exact h j

def seenLabel (l : Option V.tm.Λ) : Labels (cap V) :=
  match l with
  | none => .inl (some true)
  | some a => .inr (clip (cap V) (index a))

def imageCfg (c : Cfg V.tm) (U : Stacks (cap V)) : Conf (cap V) :=
  ⟨some (seenLabel V c.l), (clip (cap V) (index c.var), none), U⟩

theorem read_head (i : ℕ) (empty : List ℕ) (v : ℕ) (xs : List Cell) :
    readReg i empty v xs.head?.toList = readReg i empty v xs := by
  cases xs <;> rfl

theorem cmd_correct (q : V.tm.Stmt) (hq : readers q ⊆ allReaders V.tm.m)
    (v : V.tm.σ) (S : rawStacks V) (U : Stacks (cap V)) (hu : Rel V S U) :
    ∃ T, TM2.stepAux (decodeCmd (cap V) (asCmd V q)) (clip (cap V) (index v), none) U =
      imageCfg V (TM2.stepAux q v S) T ∧ Rel V (TM2.stepAux q v S).stk T := by
  induction q generalizing v S U with
  | push k f q ih =>
    simp only [asCmd, emit, decodeCmd, TM2.stepAux, clip_v, lookup_tab, hu k]
    exact ih hq _ _ _ (rel_update V hu k (f v :: S k))
  | peek k f q ih =>
    have hq' := List.cons_subset.mp hq
    simp only [asCmd, emit, decodeCmd, TM2.stepAux, clip_v, hu k, Bool.false_eq_true,
      ↓reduceIte, read_head, cellPack, read_eq _ _ k f v _ hq'.1]
    exact ih hq'.2 _ _ _ hu
  | pop k f q ih =>
    have hq' := List.cons_subset.mp hq
    simp only [asCmd, emit, decodeCmd, TM2.stepAux, clip_v, hu k, ↓reduceIte,
      read_head, cellPack, read_eq _ _ k f v _ hq'.1]
    have ht : ((S k).map (cellPack V k)).tail = (S k).tail.map (cellPack V k) := by
      cases S k <;> rfl
    unfold cellPack at ht
    rw [ht]
    exact ih hq'.2 _ _ _ (rel_update V hu k (S k).tail)
  | load f q ih =>
    simp only [asCmd, emit, decodeCmd, TM2.stepAux, clip_v, lookup_tab]
    exact ih hq _ _ _ hu
  | branch f y n iy inn =>
    have hq' := List.append_subset.mp hq
    simp only [asCmd, emit, decodeCmd, TM2.stepAux, clip_v, lookup_tab]
    cases f v
    · exact inn hq'.2 _ _ _ hu
    · exact iy hq'.1 _ _ _ hu
  | goto f =>
    simp only [asCmd, emit, decodeCmd, TM2.stepAux, clip_v, lookup_tab]
    exact ⟨U, rfl, hu⟩
  | halt => exact ⟨U, rfl, hu⟩

theorem run_correct {c d : Cfg V.tm} {t : ℕ} (h : runP V.tm.m c t = some d)
    (U : Stacks (cap V)) (hu : Rel V c.stk U) :
    ∃ T, runP (steps (program V) (cap V)) (imageCfg V c U) t =
      some (imageCfg V d T) ∧ Rel V d.stk T := by
  induction t generalizing c U with
  | zero =>
    have hcd : c = d := Option.some.inj h
    subst d
    exact ⟨U, rfl, hu⟩
  | succ t ih =>
    obtain ⟨l, v, S⟩ := c
    rw [runP_succ'] at h ⊢
    cases l with
    | none => cases h
    | some l =>
      obtain ⟨T, ht, hr⟩ := cmd_correct V (V.tm.m l) (readers_subset V.tm.m l) v S U hu
      have hstep : TM2.step (steps (program V) (cap V)) (imageCfg V ⟨some l,v,S⟩ U) =
          some (imageCfg V (TM2.stepAux (V.tm.m l) v S) T) := by
        simp only [imageCfg, seenLabel, TM2.step, steps, program, compile, clip_l, lookup_tab]
        exact congrArg some ht
      rw [hstep]
      exact ih (c := TM2.stepAux (V.tm.m l) v S) h T hr

theorem prepare (x : Word) :
    ∃ U, runP (steps (program V) (cap V)) ((machine (program V) (cap V)).init x)
      (x.length + 1 + (x.length + 1)) = some (imageCfg V (V.init x []) U) ∧
      Rel V (V.init x []).stk U := by
  rw [machine_init]
  have h₁ := phase1 (program V) (cap V) x [] none
  rw [List.append_nil] at h₁
  have h₂ := phase2 (program V) (cap V) x.reverse [] none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  refine ⟨_, runP_trans h₁ h₂, ?_⟩
  intro k
  simp only [Verifier.init, program, compile, storeAt, inputPair_map, cellPack, List.map_nil]
  by_cases h : k = V.tm.k₀
  · subst k
    simp
  · rw [Function.update_of_ne h, ite_eq_right ((clip_k_inj V).ne h)]
    by_cases h' : k = V.kw
    · subst k
      simp
    · simp [h']

theorem report (c : Cfg V.tm) (hc : c.l = none) (T : Stacks (cap V)) (ht : Rel V c.stk T) :
    ∃ e, runP (steps (program V) (cap V)) (imageCfg V c T) 1 = some e ∧ e.l = none ∧
      ((c.stk V.tm.k₁).head? = some (V.outEquiv.symm true) ↔
       (e.stk (.inl false)).head? = some true) := by
  rw [imageCfg, hc]
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [seenLabel, steps, program, compile, TM2.stepAux, Function.update_self,
    List.head?_cons, Option.some.injEq, ht V.tm.k₁]
  cases c.stk V.tm.k₁ with
  | nil => simp
  | cons a xs => simp [cellPack, UniformDiagonal.pack, outTag, Equiv.eq_symm_apply]

theorem represents (x : Word) (t : ℕ) :
    (program V).accepts x [] t = true ↔ V.AcceptsInTime x [] t := by
  have hi : (program V).init x [] = (compile V).init x [] := by
    simp [program, Program.init, Function.update_eq_self]
  rw [Program.accepts, hi, UniformDiagonal.run_correct V.tm.m V.tm.k₁ V.outEquiv
    (program V) rfl rfl _ _ (init_correct V x [])]
  simp only [acceptsBy, Verifier.AcceptsInTime, run_eq_runP]

theorem complete {L : Lang} (h : InP L) :
    ∃ d, codeLang d = L ∧ ∀ x, ValidAt d x = true := by
  obtain ⟨M, q, hM⟩ := h
  let V := M.toVerifier
  let d : DCode := (program V, coeffs q)
  have he (x : Word) : testD d x = true ↔ x ∈ L := by
    simp only [testD, d, ticks_coeffs, represents]
    exact lift_accepts_iff hM x
  refine ⟨d, Set.ext he, fun x => (valid_iff d x).mpr ?_⟩
  obtain ⟨t, ht, c, hr, hh, ha⟩ := hM x
  have hrun : runP V.tm.m (V.init x []) t = some (liftCfg [] c) := by
    rw [← run_eq_runP]
    unfold V
    rw [M.toVerifier_init]
    exact (run_lift M.tm [] (M.init x) t).trans (by rw [hr]; rfl)
  obtain ⟨U, hu, ru⟩ := prepare V x
  obtain ⟨T, ht', rt⟩ := run_correct V hrun U ru
  obtain ⟨e, he', eh, eo⟩ := report V (liftCfg [] c) hh T rt
  refine ⟨x.length + 1 + (x.length + 1) + t + 1, ?_, (check_iff _ _ _ _).mpr ⟨e, ?_, eh, ?_⟩⟩
  · simp only [deadline, d, ticks_coeffs]
    omega
  · rw [run_eq_runP]
    exact runP_trans (runP_trans hu ht') he'
  · exact (he x).trans (ha.trans eo)

end

end PvsNP.ProgramSound
