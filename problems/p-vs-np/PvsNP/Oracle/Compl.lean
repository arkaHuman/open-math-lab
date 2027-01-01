import PvsNP.Oracle.CoNP

/-!
# Complement, relative to an oracle

`P^O` is closed under complement for every oracle `O`: run the decider, then invert the
symbol on top of its output stack. Consequently `P^O = NP^O` implies `NP^O = coNP^O`, and the
oracle of `CoNP.lean` separates P from NP as well.

The machine needs to remember one bit while it inverts its verdict, so it gets two extra
states.
-/

open Turing

namespace PvsNP

section Flip

variable {a b c s : ℕ}

/-- An old state, as a state of the flipped machine. -/
def stUp (v : Fin c) : Fin (c + 2) := Fin.castAdd 2 v

/-- A state of the flipped machine, read as an old state (`d` for the two new ones). -/
def stDown (d : Fin c) (v : Fin (c + 2)) : Fin c := if h : v.val < c then ⟨v.val, h⟩ else d

/-- New state: "the verdict was not `1`". -/
def stNo : Fin (c + 2) := ⟨c, by omega⟩

/-- New state: "the verdict was `1`". -/
def stYes : Fin (c + 2) := ⟨c + 1, by omega⟩

@[simp] theorem stDown_stUp (d v : Fin c) : stDown d (stUp v) = v := by
  simp [stDown, stUp]

theorem stNo_ne_stYes : (stNo : Fin (c + 2)) ≠ stYes := by
  simp [stNo, stYes, Fin.ext_iff]

/-- Instead of halting: look at the verdict, write its negation, halt. -/
def oFlipHalt (ko : Fin (a + 2)) :
    TM2.Stmt (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin (c + 2)) :=
  .peek ko (fun _ t => if t = some 1 then stYes else stNo)
    (.branch (fun v => decide (v = stYes))
      (.push ko (fun _ => 0) .halt)
      (.push ko (fun _ => 1) .halt))

/-- A statement of the flipped machine. -/
def oFlipStmt (d : Fin c) (ko : Fin (a + 2)) :
    TM2.Stmt (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin c) →
      TM2.Stmt (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin (c + 2))
  | .push k f q => .push k (fun v => f (stDown d v)) (oFlipStmt d ko q)
  | .peek k f q => .peek k (fun v t => stUp (f (stDown d v) t)) (oFlipStmt d ko q)
  | .pop k f q => .pop k (fun v t => stUp (f (stDown d v) t)) (oFlipStmt d ko q)
  | .load f q => .load (fun v => stUp (f (stDown d v))) (oFlipStmt d ko q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f (stDown d v)) (oFlipStmt d ko q₁) (oFlipStmt d ko q₂)
  | .goto f => .goto (fun v => f (stDown d v))
  | .halt => oFlipHalt ko

/-- What the flipped machine has where the old machine has `cfg`: the same thing while
running, and the inverted verdict once halted. -/
def oFlipCfg (ko : Fin (a + 2))
    (cfg : TM2.Cfg (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin c)) :
    TM2.Cfg (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin (c + 2)) :=
  if cfg.l = none then
    ⟨none, if (cfg.stk ko).head? = some 1 then stYes else stNo,
      Function.update cfg.stk ko
        ((if (cfg.stk ko).head? = some 1 then 0 else 1) :: cfg.stk ko)⟩
  else ⟨cfg.l, stUp cfg.var, cfg.stk⟩

theorem stepAux_oFlip (d : Fin c) (ko : Fin (a + 2))
    (q : TM2.Stmt (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin c)) (v : Fin c)
    (S : Fin (a + 2) → List (Fin (s + 2))) :
    TM2.stepAux (oFlipStmt d ko q) (stUp v) S = oFlipCfg ko (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    change TM2.stepAux (oFlipStmt d ko q) (stUp v)
      (Function.update S k (f (stDown d (stUp v)) :: S k)) = _
    rw [ih, stDown_stUp]
    rfl
  | peek k f q ih =>
    change TM2.stepAux (oFlipStmt d ko q) (stUp (f (stDown d (stUp v)) (S k).head?)) S = _
    rw [ih, stDown_stUp]
    rfl
  | pop k f q ih =>
    change TM2.stepAux (oFlipStmt d ko q) (stUp (f (stDown d (stUp v)) (S k).head?))
      (Function.update S k (S k).tail) = _
    rw [ih, stDown_stUp]
    rfl
  | load f q ih =>
    change TM2.stepAux (oFlipStmt d ko q) (stUp (f (stDown d (stUp v)))) S = _
    rw [ih, stDown_stUp]
    rfl
  | branch f q₁ q₂ ih₁ ih₂ =>
    change cond (f (stDown d (stUp v))) (TM2.stepAux (oFlipStmt d ko q₁) (stUp v) S)
      (TM2.stepAux (oFlipStmt d ko q₂) (stUp v) S) = _
    rw [ih₁, ih₂, stDown_stUp]
    change _ = oFlipCfg ko (cond (f v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S))
    cases f v <;> rfl
  | goto f =>
    change (⟨some (f (stDown d (stUp v))), stUp v, S⟩ :
      TM2.Cfg (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin (c + 2))) = _
    rw [stDown_stUp]
    rfl
  | halt =>
    change TM2.stepAux (oFlipHalt ko) (stUp v) S = oFlipCfg ko ⟨none, v, S⟩
    by_cases h : (S ko).head? = some 1
    · simp [oFlipHalt, TM2.stepAux, oFlipCfg, h]
    · simp [oFlipHalt, TM2.stepAux, oFlipCfg, h, stNo_ne_stYes]

theorem oFlipCfg_of_halted (ko : Fin (a + 2))
    {cfg : TM2.Cfg (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin c)} (h : cfg.l = none) :
    oFlipCfg ko cfg =
      ⟨none, if (cfg.stk ko).head? = some 1 then stYes else stNo,
        Function.update cfg.stk ko
          ((if (cfg.stk ko).head? = some 1 then 0 else 1) :: cfg.stk ko)⟩ := by
  unfold oFlipCfg
  split
  · rfl
  · contradiction

end Flip

namespace OMachine

variable (M : OMachine)

/-- The machine with inverted verdict. -/
@[reducible] def flip : OMachine where
  a := M.a
  b := M.b
  c := M.c + 2
  s := M.s
  m := fun l => oFlipStmt M.init M.kout (M.m l)
  main := M.main
  init := stUp M.init
  kout := M.kout
  kq₁ := M.kq₁
  kq₂ := M.kq₂
  ans := fun v b => stUp (M.ans (stDown M.init v) b)

/-- The running configuration of the flipped machine matching `cfg`. -/
def flipLift (cfg : M.Cfg) : M.flip.Cfg := ⟨cfg.l, stUp cfg.var, cfg.stk⟩

theorem flip_step (O : Oracle) (l : Fin M.b) (v : Fin M.c)
    (S : Fin (M.a + 2) → List (Fin (M.s + 2))) :
    M.flip.step O (M.flipLift ⟨some l, v, S⟩) =
      (M.step O ⟨some l, v, S⟩).map (oFlipCfg M.kout) := by
  change some (TM2.stepAux (oFlipStmt M.init M.kout (M.m l))
    (stUp (M.ans (stDown M.init (stUp v))
      (O (M.q₁ ⟨some l, v, S⟩) (M.q₂ ⟨some l, v, S⟩)))) S) = _
  rw [stDown_stUp, stepAux_oFlip]
  rfl

theorem oFlipCfg_of_running {cfg : M.Cfg} (h : cfg.l ≠ none) :
    oFlipCfg M.kout cfg = M.flipLift cfg := by
  unfold oFlipCfg
  split
  · contradiction
  · rfl

/-- The flipped machine follows the old one step for step. -/
theorem flip_run (O : Oracle) :
    ∀ (n : ℕ) (cfg d : M.Cfg), cfg.l ≠ none → M.run O cfg n = some d →
      M.flip.run O (M.flipLift cfg) n = some (oFlipCfg M.kout d) := by
  intro n
  induction n with
  | zero =>
    intro cfg d hc h
    have hd : cfg = d := Option.some.inj h
    subst hd
    rw [M.oFlipCfg_of_running hc]
    rfl
  | succ n ih =>
    intro cfg d hc h
    obtain ⟨l, v, S⟩ := cfg
    cases l with
    | none => exact absurd rfl hc
    | some l =>
      unfold run at h ⊢
      rw [iter_succ'] at h ⊢
      rw [M.flip_step O l v S]
      cases hstep : M.step O ⟨some l, v, S⟩ with
      | none =>
        rw [hstep] at h
        cases h
      | some c' =>
        rw [hstep] at h
        change iter (M.step O) c' n = some d at h
        change iter (M.flip.step O) (oFlipCfg M.kout c') n = some (oFlipCfg M.kout d)
        by_cases hc' : c'.l = none
        · -- the old machine has halted, so no further steps happen
          cases n with
          | zero =>
            have hd : c' = d := Option.some.inj h
            subst hd
            rfl
          | succ n =>
            rw [iter_succ', M.step_of_halted O hc'] at h
            cases h
        · exact (congrArg (fun z => iter (M.flip.step O) z n)
            (M.oFlipCfg_of_running hc')).trans (ih c' d hc' h)

variable {M}

/-- The flipped machine decides the complement, in the same time. -/
theorem DecidesIn.flip {O : Oracle} {L : Lang} {T : ℕ → ℕ} (h : M.DecidesIn O L T) :
    M.flip.DecidesIn O Lᶜ T := by
  intro x
  obtain ⟨n, hn, cfg, hrun, hc, hiff⟩ := h x
  have hrun' : M.flip.run O (M.flip.initD x) n =
      some (⟨none, if (cfg.stk M.kout).head? = some 1 then stYes else stNo,
        Function.update cfg.stk M.kout
          ((if (cfg.stk M.kout).head? = some 1 then 0 else 1) :: cfg.stk M.kout)⟩ :
        M.flip.Cfg) :=
    (M.flip_run O n (M.initD x) cfg (by simp [initD]) hrun).trans
      (congrArg some (oFlipCfg_of_halted M.kout hc))
  refine ⟨n, hn, _, hrun', rfl, ?_⟩
  rw [Set.mem_compl_iff, hiff]
  change _ ↔ (Function.update cfg.stk M.kout
    ((if (cfg.stk M.kout).head? = some 1 then 0 else 1) :: cfg.stk M.kout) M.kout).head? =
      some 1
  rw [Function.update_self]
  by_cases hh : (cfg.stk M.kout).head? = some 1 <;> simp [hh]

end OMachine

/-- **`P^O` is closed under complement.** -/
theorem InPO.compl {O : Oracle} {L : Lang} (h : InPO O L) : InPO O Lᶜ := by
  obtain ⟨M, p, hM⟩ := h
  exact ⟨M.flip, p, hM.flip⟩

theorem inPO_compl_iff {O : Oracle} {L : Lang} : InPO O Lᶜ ↔ InPO O L :=
  ⟨fun h => by simpa using h.compl, InPO.compl⟩

/-- `P^O ⊆ coNP^O`. -/
theorem PO_subset_coNPO (O : Oracle) : PO O ⊆ coNPO O :=
  fun _ h => InPO.inNPO (InPO.compl h)

/-- If `P^O = NP^O` then `NP^O = coNP^O`. -/
theorem NPO_eq_coNPO_of_PO_eq_NPO {O : Oracle} (h : PO O = NPO O) : NPO O = coNPO O := by
  ext L
  constructor
  · intro hL
    have h1 : L ∈ PO O := h ▸ hL
    exact PO_subset_coNPO O h1
  · intro hL
    have h1 : Lᶜ ∈ PO O := h ▸ (show Lᶜ ∈ NPO O from hL)
    exact InPO.inNPO (inPO_compl_iff.mp h1)

/-- So `NP^O ≠ coNP^O` implies `P^O ≠ NP^O`. -/
theorem PO_ne_NPO_of_NPO_ne_coNPO {O : Oracle} (h : NPO O ≠ coNPO O) : PO O ≠ NPO O :=
  fun e => h (NPO_eq_coNPO_of_PO_eq_NPO e)

/-- Relative to `coO`, NP differs from coNP. -/
theorem coO_NP_ne_coNP : NPO coO ≠ coNPO coO := by
  intro h
  have hmem : sepLang coO ∈ NPO coO := sepLang_inNPO coO
  rw [h] at hmem
  exact sepLang_compl_not_inNPO hmem

/-- Relative to `coO`, P differs from NP as well. -/
theorem coO_P_ne_NP : PO coO ≠ NPO coO := PO_ne_NPO_of_NPO_ne_coNPO coO_NP_ne_coNP

/-- Relative to the collapsing oracle, NP equals coNP. -/
theorem colO_NP_eq_coNP : NPO colO = coNPO colO :=
  NPO_eq_coNPO_of_PO_eq_NPO
    (Set.Subset.antisymm (PO_subset_NPO colO) fun _ h => inPO_of_inNPO_colO h)

end PvsNP
