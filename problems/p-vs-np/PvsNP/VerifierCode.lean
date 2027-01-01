import PvsNP.ProgramSound
import PvsNP.Sanity

/-!
# A total enumeration of NP languages

Realize every description as a genuine verifier with finite control. Raw
descriptions need not be well formed. For a compiled description, the two
binary stacks are represented directly, using the packed symbol tables to
translate reads and writes. One extra step reports the final output bit,
independently of witness length. The bounded interpreter enumerates exactly
the languages recognized by these actual verifiers.
-/

open Turing
namespace PvsNP.VerifierCode
open UniformDiagonal ProgramSound

def key (p : Program) (b k : ℕ) : K b :=
  if k = p.input then .inl false
  else if k = p.witness then .inl true
  else .inr (clip b k)

def unpack (p : Program) {b : ℕ} : ∀ k : K b, A k → Cell
  | .inl false => bit p.inputBits
  | .inl true => bit p.witnessBits
  | .inr _ => id

def repack (p : Program) {b : ℕ} : ∀ k : K b, Cell → A k
  | .inl false => fun c => decide (c = p.inputBits.2)
  | .inl true => fun c => decide (c = p.witnessBits.2)
  | .inr _ => id

def translate (p : Program) (b : ℕ) : Cmd → Stmt b
  | .push k xs q => .push (key p b k)
      (fun v => repack p _ (lookup xs v.1.val (false, []))) (translate p b q)
  | .read rm k i empty q =>
    let f : Reg b → Option (A (key p b k)) → Reg b :=
      fun v a => (clip b (readReg i empty v.1.val (a.map (unpack p _)).toList), none)
    if rm then .pop (key p b k) f (translate p b q)
    else .peek (key p b k) f (translate p b q)
  | .load xs q => .load (fun v => (clip b (lookup xs v.1.val 0), none)) (translate p b q)
  | .branch xs y n => .branch (fun v => lookup xs v.1.val false)
      (translate p b y) (translate p b n)
  | .goto xs => .goto fun v => .inr (clip b (lookup xs v.1.val 0))
  | .halt => .goto fun _ => .inl (some true)

def execute (p : Program) (b : ℕ) : Labels b → Stmt b
  | .inl _ => .peek (key p b p.output)
      (fun v z => (v.1, (z.map (unpack p _)).map Prod.fst))
      (.push (.inl false) (fun v => v.2.getD false) .halt)
  | .inr l => translate p b (lookup p.cmds l.val .halt)

def realize (p : Program) (b : ℕ) : Verifier where
  tm := {
    K := K b
    k₀ := .inl false
    k₁ := .inl false
    Γ := A
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Labels b
    main := .inr (clip b p.main)
    σ := Reg b
    initialState := (clip b p.start, none)
    m := execute p b }
  kw := .inl true
  kw_ne := by intro h; cases h
  inEquiv := Equiv.refl Bool
  witEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def accepts (V : Verifier) (x w : Word) (t : ℕ) : Bool :=
  (List.range (t + 1)).any fun i =>
    match run V.tm (V.init x w) i with
    | none => false
    | some c => c.l.isNone && ((c.stk V.tm.k₁).head?.map V.outEquiv).getD false

theorem accepts_iff (V : Verifier) (x w : Word) (t : ℕ) :
    accepts V x w t = true ↔ V.AcceptsInTime x w t := by
  simp only [accepts, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, Verifier.AcceptsInTime]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases run V.tm (V.init x w) i with
  | none => simp
  | some c =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.some.injEq, exists_eq_left']
    apply and_congr_right
    intro _
    cases (c.stk V.tm.k₁).head? <;> simp [Equiv.eq_symm_apply]

abbrev Code := NCode × ℕ

def test (d : Code) (x : Word) : Bool :=
  (witnesses (ticks d.1.2 x.length)).any fun w =>
    accepts (realize d.1.1.1 d.2) x w (ticks d.1.1.2 x.length + 1)

def langTest (i : ℕ) (x : Word) : Bool :=
  ((Encodable.decode i).map (fun d => test d x)).getD false

theorem test_spec (d : Code) (x : Word) : test d x = true ↔
    ∃ w : Word, w.length ≤ ticks d.1.2 x.length ∧
      (realize d.1.1.1 d.2).AcceptsInTime x w (ticks d.1.1.2 x.length + 1) := by
  simp only [test, List.any_eq_true, mem_witnesses, accepts_iff]

theorem sound (i : ℕ) : InNP {x | langTest i x = true} := by
  unfold langTest
  cases (Encodable.decode i : Option Code) with
  | none => simpa using inP_empty.inNP
  | some d =>
    refine ⟨realize d.1.1.1 d.2, clockPoly d.1.1.2 + 1, clockPoly d.1.2, fun x => ?_⟩
    simpa only [Polynomial.eval_add, Polynomial.eval_one, eval_clockPoly,
      Set.mem_ofPred_eq, Option.map_some, Option.getD_some] using test_spec d x

noncomputable section
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin
variable (V : Verifier)

def site (k : V.tm.K) := key (compile V) (cap V) (index k)

@[simp] theorem site_input : site V V.tm.k₀ = .inl false := by
  simp [site, key, compile]

@[simp] theorem site_witness : site V V.kw = .inl true := by
  simp [site, key, compile, index_injective.eq_iff, V.kw_ne]

theorem site_other {k : V.tm.K} (hi : k ≠ V.tm.k₀) (hw : k ≠ V.kw) :
    site V k = .inr (clip (cap V) (index k)) := by
  simp [site, key, compile, index_injective.eq_iff, hi, hw]

theorem site_injective : Function.Injective (site V) := by
  intro i j h
  by_cases hi : i = V.tm.k₀ <;> by_cases hw : i = V.kw <;>
    by_cases hj : j = V.tm.k₀ <;> by_cases hk : j = V.kw <;>
      simp_all [site, key, compile, index_injective.eq_iff, (clip_k_inj V).eq_iff, V.kw_ne]

theorem roundtrip (k : V.tm.K) (a : V.tm.Γ k) :
    unpack (compile V) (site V k) (repack (compile V) (site V k) (cellPack V k a)) =
      cellPack V k a := by
  by_cases hi : k = V.tm.k₀
  · subst k
    rw [site_input]
    generalize he : cellPack V V.tm.k₀ a = c
    have h : c = (compile V).inputBits.1 ∨ c = (compile V).inputBits.2 := by
      rw [← he]
      have heq := V.inEquiv.symm_apply_apply a
      rw [← heq]
      cases V.inEquiv a <;> simp [compile, inputPair, cellPack]
    change bit (compile V).inputBits (decide (c = (compile V).inputBits.2)) = c
    by_cases hc : c = (compile V).inputBits.2 <;> simp [bit, hc]
    exact (h.resolve_right hc).symm
  by_cases hw : k = V.kw
  · subst k
    rw [site_witness]
    generalize he : cellPack V V.kw a = c
    have h : c = (compile V).witnessBits.1 ∨ c = (compile V).witnessBits.2 := by
      rw [← he]
      have heq := V.witEquiv.symm_apply_apply a
      rw [← heq]
      cases V.witEquiv a <;> simp [compile, inputPair, cellPack]
    change bit (compile V).witnessBits (decide (c = (compile V).witnessBits.2)) = c
    by_cases hc : c = (compile V).witnessBits.2 <;> simp [bit, hc]
    exact (h.resolve_right hc).symm
  rw [site_other V hi hw]
  rfl

def Same (S : rawStacks V) (U : Stacks (cap V)) : Prop :=
  ∀ k, (U (site V k)).map (unpack (compile V) _) = (S k).map (cellPack V k)

theorem update {S : rawStacks V} {U : Stacks (cap V)} (hu : Same V S U)
    (k : V.tm.K) (ys : List (V.tm.Γ k)) (zs : List (A (site V k)))
    (hz : zs.map (unpack (compile V) _) = ys.map (cellPack V k)) :
    Same V (Function.update S k ys) (Function.update U (site V k) zs) := by
  intro j
  by_cases he : j = k
  · subst j
    rw [Function.update_self, Function.update_self]
    exact hz
  · rw [Function.update_of_ne ((site_injective V).ne he), Function.update_of_ne he]
    exact hu j

theorem heads {S : rawStacks V} {U : Stacks (cap V)} (hu : Same V S U) (k : V.tm.K) :
    (U (site V k)).head?.map (unpack (compile V) _) =
      ((S k).map (cellPack V k)).head? := by
  rw [← List.head?_map, hu k]

theorem command (q : V.tm.Stmt) (hq : readers q ⊆ allReaders V.tm.m)
    (v : V.tm.σ) (S : rawStacks V) (U : Stacks (cap V)) (hu : Same V S U) :
    ∃ T, TM2.stepAux (translate (compile V) (cap V) (asCmd V q))
        (clip (cap V) (index v), none) U = imageCfg V (TM2.stepAux q v S) T ∧
      Same V (TM2.stepAux q v S).stk T := by
  induction q generalizing v S U with
  | push k f q ih =>
    simp only [asCmd, emit, translate, TM2.stepAux, clip_v, lookup_tab]
    apply ih hq
    apply update V hu k
    change (repack (compile V) (site V k) (cellPack V k (f v)) :: U (site V k)).map _ = _
    rw [List.map_cons, roundtrip, hu k, List.map_cons]
  | peek k f q ih =>
    have hq' := List.cons_subset.mp hq
    have he := heads V hu k
    unfold site at he
    simp only [asCmd, emit, translate, TM2.stepAux, clip_v, he, Bool.false_eq_true,
      ↓reduceIte, read_head, cellPack, read_eq _ _ k f v _ hq'.1]
    exact ih hq'.2 _ _ _ hu
  | pop k f q ih =>
    have hq' := List.cons_subset.mp hq
    have he := heads V hu k
    unfold site at he
    simp only [asCmd, emit, translate, TM2.stepAux, clip_v, he, ↓reduceIte,
      read_head, cellPack, read_eq _ _ k f v _ hq'.1]
    apply ih hq'.2
    apply update V hu k
    simpa only [site, List.map_tail] using congrArg List.tail (hu k)
  | load f q ih =>
    simp only [asCmd, emit, translate, TM2.stepAux, clip_v, lookup_tab]
    exact ih hq _ _ _ hu
  | branch f y n iy inn =>
    have hq' := List.append_subset.mp hq
    simp only [asCmd, emit, translate, TM2.stepAux, clip_v, lookup_tab]
    cases f v
    · exact inn hq'.2 _ _ _ hu
    · exact iy hq'.1 _ _ _ hu
  | goto f =>
    simp only [asCmd, emit, translate, TM2.stepAux, clip_v, lookup_tab]
    exact ⟨U, rfl, hu⟩
  | halt => exact ⟨U, rfl, hu⟩

theorem initial (x w : Word) :
    Same V (V.init x w).stk ((realize (compile V) (cap V)).init x w).stk := by
  intro k
  by_cases hi : k = V.tm.k₀
  · subst k
    rw [site_input]
    simp [Verifier.init, realize, Function.update, A, unpack, compile, inputPair, bit, cellPack]
    constructor <;> intro _ h <;> cases h
  by_cases hw : k = V.kw
  · subst k
    rw [site_witness]
    simp [Verifier.init, realize, Function.update, A, unpack, compile, inputPair, bit, cellPack, V.kw_ne]
    constructor <;> intro _ h <;> cases h
  rw [site_other V hi hw]
  simp [Verifier.init, realize, Function.update, A, hi, hw]

theorem simulation (c : Cfg V.tm) (U : Stacks (cap V)) (hu : Same V c.stk U) (t : ℕ) :
    acceptsBy (execute (compile V) (cap V)) (.inl false) (Equiv.refl Bool)
      (imageCfg V c U) (t + 1) ↔ acceptsBy V.tm.m V.tm.k₁ V.outEquiv c t := by
  induction t generalizing c U with
  | _ =>
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      rw [imageCfg, acceptsBy_succ, acceptsBy_halt]
      simp only [seenLabel, execute, TM2.stepAux, acceptsBy_halt, Function.update_self,
        List.head?_cons, Option.some.injEq]
      have h := heads V hu V.tm.k₁
      unfold site at h
      rw [show (compile V).output = index V.tm.k₁ by rfl, h]
      change (((S V.tm.k₁).map (cellPack V V.tm.k₁)).head?.map Prod.fst).getD false = true ↔ _
      cases S V.tm.k₁ with
      | nil => simp
      | cons a xs => simp [cellPack, UniformDiagonal.pack, outTag, Equiv.eq_symm_apply]
    | some l =>
      obtain ⟨T, ht, hr⟩ := command V (V.tm.m l) (readers_subset V.tm.m l) v S U hu
      rw [imageCfg, acceptsBy_succ]
      simp only [seenLabel, execute, compile, clip_l, lookup_tab]
      unfold asCmd at ht
      unfold compile at ht
      rw [ht]
      first
      | solve | simp [acceptsBy, imageCfg, runP]
      | rw [acceptsBy_succ]; rename_i t ih; exact ih _ _ hr

theorem realize_iff (x w : Word) (t : ℕ) :
    (realize (compile V) (cap V)).AcceptsInTime x w (t + 1) ↔
      V.AcceptsInTime x w t := by
  simp only [Verifier.AcceptsInTime, run_eq_runP]
  exact simulation V (V.init x w) _ (initial V x w) t

theorem complete {L : Lang} (h : InNP L) :
    ∃ i, ∀ x, langTest i x = true ↔ x ∈ L := by
  obtain ⟨V, p, q, hv⟩ := h
  let d : Code := (verifierCode V p q, cap V)
  refine ⟨Encodable.encode d, fun x => ?_⟩
  simpa only [langTest, Encodable.encodek, Option.map_some, Option.getD_some,
    test_spec, d, verifierCode, ticks_coeffs, realize_iff] using (hv x).symm

end
end PvsNP.VerifierCode
