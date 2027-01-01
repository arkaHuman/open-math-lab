import PvsNP.Reduction

/-!
# Precomposing a verifier with a polynomial-time transducer

Composition takes a known number of preliminary steps for each input.
An equivalence for every remaining deadline allows the second machine
to reject late acceptances correctly when it enforces its own clock.
-/

open Turing

namespace PvsNP.Verifier

def From (V : Verifier) (c : Cfg V.tm) (t : ℕ) : Prop :=
  ∃ i ≤ t, ∃ d, run V.tm c i = some d ∧ d.l = none ∧
    (d.stk V.tm.k₁).head? = some (V.outEquiv.symm true)

theorem shift {V : Verifier} {c d : Cfg V.tm} {a : ℕ} (hr : run V.tm c a = some d)
    (t : ℕ) : V.From c (a+t) ↔ V.From d t := by
  constructor
  · rintro ⟨j,hj,e,he,hl,ho⟩
    have hle : a ≤ j := by
      by_contra! h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [run_eq_none_of_halted he hl] at hr
      cases hr
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_eq_runP, runP_add, ← run_eq_runP, hr, Option.bind_some, ← run_eq_runP] at he
    exact ⟨b,by omega,e,he,hl,ho⟩
  · rintro ⟨j,hj,e,he,hl,ho⟩
    refine ⟨a+j, by omega, e, ?_, hl, ho⟩
    rw [run_eq_runP, runP_add, ← run_eq_runP, hr, Option.bind_some, ← run_eq_runP, he]

theorem mono {V : Verifier} {x w : Word} {a b : ℕ} (hab : a ≤ b)
    (ha : V.AcceptsInTime x w a) : V.AcceptsInTime x w b := by
  obtain ⟨i,hi,d,h⟩ := ha
  exact ⟨i, hi.trans hab, d, h⟩

def pre (V : Verifier) (M : Decider) : Verifier where
  tm := composeTM M ⟨V.tm, V.inEquiv, V.outEquiv⟩
  kw := some (.inr V.kw)
  kw_ne := by intro h; cases h
  inEquiv := M.inEquiv
  outEquiv := V.outEquiv
  witEquiv := V.witEquiv

def loaded (V : Verifier) (w : Word) : ∀ k, List (V.tm.Γ k) :=
  letI := V.tm.kDecidableEq
  Function.update (fun _ => []) V.kw (w.map V.witEquiv.symm)

theorem pre_init (V : Verifier) (M : Decider) (x w : Word) :
    (V.pre M).init x w = emb₁ V.tm.initialState none (V.loaded w) [] (M.init x) := by
  have e : Function.update
      (Function.update (fun _ => [] : ∀ k, List (CΓ M.tm.Γ V.tm.Γ k))
        (some (Sum.inr V.kw)) (w.map V.witEquiv.symm))
      (some (Sum.inl M.tm.k₀)) (x.map M.inEquiv.symm) =
      pack (Function.update (fun _ => []) M.tm.k₀ (x.map M.inEquiv.symm))
        (V.loaded w) [] := by
    unfold loaded
    rw [← update_pack_inl, ← update_pack_inr, pack_nil]
  exact congrArg (fun S => (⟨some (Sum.inl M.tm.main),
    (M.tm.initialState, V.tm.initialState, none), S⟩ :
      TM2.Cfg (CΓ M.tm.Γ V.tm.Γ) (CΛ M.tm.Λ V.tm.Λ) (Cσ M.tm.σ V.tm.σ))) e

theorem lift_from (V : Verifier) (M : Decider) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k))
    (c : Cfg V.tm) (t : ℕ) :
    (V.pre M).From (emb₂ v none S [] c) t ↔ V.From c t := by
  unfold From
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have hr : run (V.pre M).tm (emb₂ v none S [] c) i =
      (run V.tm c i).map (emb₂ v none S []) := by
    refine (run_eq_runP (V.pre M).tm (emb₂ v none S [] c) i).trans ?_
    rw [run_eq_runP]
    exact runP_lift₂ M.tm.m V.tm.m M.tm.k₁ M.outEquiv V.tm.k₀ V.inEquiv V.tm.main
      c i v none S []
  rw [hr]
  cases run V.tm c i with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨e,he,hl,ho⟩
      have hh : (emb₂ v none S [] d : Cfg (V.pre M).tm) = e := Option.some.inj he
      subst e
      refine ⟨?_,ho⟩
      cases d with
      | mk l _ _ => cases l <;> first | rfl | cases hl
    · rintro ⟨hl,ho⟩
      refine ⟨emb₂ v none S [] d,rfl, ?_,ho⟩
      cases d with
      | mk l _ _ => cases l <;> first | rfl | cases hl

theorem pre_delay (V : Verifier) {M : Decider} {f : Word → Word} {p : Polynomial ℕ}
    (h : M.ComputesInTime f p) (x w : Word) :
    ∃ a ≤ p.eval x.length + 2 * ((f x).length + 1), ∀ t : ℕ,
      (V.pre M).AcceptsInTime x w (a+t) ↔ V.AcceptsInTime (f x) w t := by
  obtain ⟨i, hi, ⟨l,v,S⟩, hr, hl, ho⟩ := h x
  change l = none at hl
  subst l
  have h₁ := runP_lift₁ M.tm.m V.tm.m M.tm.k₁ M.outEquiv V.tm.k₀ V.inEquiv V.tm.main
    (c₀ := M.init x) (c := ⟨none,v,S⟩) (n := i) (by rw [← run_eq_runP]; exact hr)
    V.tm.initialState none (V.loaded w) []
  have h₂ := transfer₁ M.tm.m V.tm.m M.tm.k₁ M.outEquiv V.tm.k₀ V.inEquiv V.tm.main
    ((f x).map M.outEquiv.symm) v V.tm.initialState none S (V.loaded w) [] ho
  rw [List.length_map] at h₂
  have h₃ := transfer₂ M.tm.m V.tm.m M.tm.k₁ M.outEquiv V.tm.k₀ V.inEquiv V.tm.main
    ((((f x).map M.outEquiv.symm).map M.outEquiv).reverse ++ []) v V.tm.initialState none
    (Function.update S M.tm.k₁ []) (V.loaded w)
  have hz : ((((f x).map M.outEquiv.symm).map M.outEquiv).reverse ++ []).length =
      (f x).length := by simp
  have hw : (((((f x).map M.outEquiv.symm).map M.outEquiv).reverse ++ []).map
      V.inEquiv.symm).reverse ++ V.loaded w V.tm.k₀ = (f x).map V.inEquiv.symm := by
    simp [Function.comp_def, loaded, Ne.symm V.kw_ne]
  rw [hz, hw] at h₃
  let delay := i + ((f x).length + 1) + ((f x).length + 1)
  have hd : run (V.pre M).tm ((V.pre M).init x w) delay =
      some (emb₂ v none (Function.update S M.tm.k₁ []) [] (V.init (f x) w)) := by
    rw [run_eq_runP, pre_init]
    exact runP_trans (runP_trans h₁ h₂) h₃
  exact ⟨delay, by unfold delay; omega,
    fun t => (shift (V := V.pre M) hd t).trans (lift_from V M _ _ _ _)⟩

end PvsNP.Verifier

namespace PvsNP

/-- A verifier for the output of a reduction is safe to precompose when
all acceptances, including late ones and ones using longer witnesses, are
sound on the image. Only completeness needs a resource bound. -/
theorem PolyTime.verifier_preimage {L : Lang} {f : Word → Word} (hf : PolyTime f)
    (V : Verifier) (p q : Polynomial ℕ)
    (complete : ∀ x ∈ L, ∃ w : Word, w.length ≤ q.eval (f x).length ∧
      V.AcceptsInTime (f x) w (p.eval (f x).length))
    (sound : ∀ x w t, V.AcceptsInTime (f x) w t → x ∈ L) : InNP L := by
  obtain ⟨M,r,h⟩ := hf
  refine ⟨V.pre M, compTime M r p, q.comp (Polynomial.X +
    Polynomial.C (pushBound M.tm) * r), fun x => ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  constructor
  · intro hx
    obtain ⟨w,hw,ha⟩ := complete x hx
    obtain ⟨a,ha',he⟩ := V.pre_delay h x w
    exact ⟨w,hw.trans (poly_eval_mono q (h.length_le x)),
      Verifier.mono (compTime_bound h p x (Nat.add_le_add_right ha' _) le_rfl) ((he _).mpr ha)⟩
  · rintro ⟨w,_,hw⟩
    obtain ⟨a,_,he⟩ := V.pre_delay h x w
    exact sound x w _ ((he _).mp (Verifier.mono (Nat.le_add_left _ a) hw))

end PvsNP
