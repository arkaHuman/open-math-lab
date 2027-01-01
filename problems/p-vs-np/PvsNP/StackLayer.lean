import PvsNP.GateBudget
import PvsNP.LowerBound

/-!
# Simulating one step of a stack machine by a circuit layer

Only the input alphabet of a `FinTM2` is explicitly finite. For each peek or
pop we record the Boolean tests on symbols obtained by fixing the incoming
state and testing the outgoing state. These suffice even if the alphabet type
is infinite. We include one more test for the final output.
-/

open Turing
namespace PvsNP.Simulation

open scoped Classical
noncomputable section

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {n s a b d : ℕ} {C : Circuit n s}

structure Test (Γ : K → Type) where
  k : K
  p : Option (Γ k) → Bool

abbrev Stacks (Γ : K → Type) := ∀ k, List (Γ k)

def Cells (C : Circuit n s) (T : Finset (Test Γ)) (b d : ℕ) (S : Bits n → Stacks Γ) : Prop :=
  ∀ t ∈ T, ∀ j ≤ d, Cost C b (fun x => t.p (S x t.k)[j]?)

abbrev Probe (Λ σ : Type) (T : Finset (Test Γ)) (d : ℕ) :=
  (Option Λ → Bool) ⊕ (σ → Bool) ⊕ (↥T × Fin (d + 1))

def see {T : Finset (Test Γ)} : Probe Λ σ T d → TM2.Cfg Γ Λ σ → Bool
  | .inl p, c => p c.l
  | .inr (.inl p), c => p c.var
  | .inr (.inr (t, i)), c => t.val.p (c.stk t.val.k)[i.val]?

def View (C : Circuit n s) (T : Finset (Test Γ)) (b d : ℕ) (F : Bits n → TM2.Cfg Γ Λ σ) :
    Prop := ∀ i : Probe Λ σ T d, Cost C b (fun x => see i (F x))

variable {T : Finset (Test Γ)} {F : Bits n → TM2.Cfg Γ Λ σ}
  {v : Bits n → σ} {S : Bits n → Stacks Γ}

theorem View.mk (hl : Known C b (fun x => (F x).l))
    (hv : Known C b (fun x => (F x).var)) (hs : Cells C T b d (fun x => (F x).stk)) :
    View C T b d F := by
  rintro (p | p | ⟨t, i⟩)
  · exact hl p
  · exact hv p
  · exact hs t t.property i (by omega)

theorem View.label (H : View C T b d F) : Known C b (fun x => (F x).l) :=
  fun p => H (.inl p)

theorem View.state (H : View C T b d F) : Known C b (fun x => (F x).var) :=
  fun p => H (.inr (.inl p))

theorem View.cells (H : View C T b d F) : Cells C T b d (fun x => (F x).stk) :=
  fun t ht j hj => H (.inr (.inr (⟨t, ht⟩, ⟨j, by omega⟩)))

theorem Cells.shrink (hs : Cells C T b d S) {e : ℕ} (he : e ≤ d) :
    Cells C T b e S := fun t ht j hj => hs t ht j (hj.trans he)

theorem Cells.weaken (hs : Cells C T a d S) (hab : a ≤ b) :
    Cells C T b d S := fun t ht j hj => (hs t ht j hj).weaken hab

variable [DecidableEq K]

theorem Cells.push (hs : Cells C T b d S) (hv : Known C b v)
    (k : K) (f : σ → Γ k) :
    Cells C T b d (fun x => Function.update (S x) k (f (v x) :: S x k)) := by
  rintro ⟨l, p⟩ ht j hj
  by_cases hl : l = k
  · subst l
    cases j with
    | zero =>
      simp only [Function.update_self, List.getElem?_cons_zero]
      exact hv (fun z => p (some (f z)))
    | succ j =>
      simp only [Function.update_self, List.getElem?_cons_succ]
      exact hs ⟨k, p⟩ ht j (by omega)
  · simp only [Function.update_of_ne hl]
    exact hs ⟨l, p⟩ ht j hj

theorem Cells.pop (hs : Cells C T b (d + 1) S) (k : K) :
    Cells C T b d (fun x => Function.update (S x) k (S x k).tail) := by
  rintro ⟨l, p⟩ ht j hj
  by_cases hl : l = k
  · subst l
    simp only [Function.update_self, List.getElem?_tail]
    exact hs ⟨k, p⟩ ht (j + 1) (by omega)
  · simp only [Function.update_of_ne hl]
    exact hs ⟨l, p⟩ ht j (by omega)

variable [Fintype σ]

def readTests (k : K) (f : σ → Option (Γ k) → σ) : Finset (Test Γ) :=
  Finset.univ.image (fun yp : σ × (σ → Bool) => ⟨k, fun a => yp.2 (f yp.1 a)⟩)

def tests : TM2.Stmt Γ Λ σ → Finset (Test Γ)
  | .push _ _ q | .load _ q => tests q
  | .peek k f q | .pop k f q => readTests k f ∪ tests q
  | .branch _ q r => tests q ∪ tests r
  | .goto _ | .halt => ∅

omit [DecidableEq K] in
theorem Cells.read (hs : Cells C T b d S) (hv : Known C b v)
    {k : K} {f : σ → Option (Γ k) → σ} (h : readTests k f ⊆ T) :
    Known C (selectCost σ b b) (fun x => f (v x) (S x k).head?) := by
  intro p
  apply hv.select (fun y x => p (f y (S x k).head?))
  intro y
  have ht : Test.mk (Γ := Γ) k (fun a => p (f y a)) ∈ T :=
    h (Finset.mem_image.mpr ⟨(y, p), Finset.mem_univ _, rfl⟩)
  simpa [List.head?_eq_getElem?] using hs _ ht 0 (Nat.zero_le d)

/-- A bound per output bit of a single statement. The program size and
state space are constants independent of the input and the time bound. -/
def auxCost : TM2.Stmt Γ Λ σ → ℕ → ℕ
  | .push _ _ q, b | .load _ q, b => auxCost q b
  | .peek _ _ q, b | .pop _ _ q, b => auxCost q (b + selectCost σ b b)
  | .branch _ q r, b => 3 * b + auxCost q b + auxCost r b + 4
  | .goto _, b | .halt, b => b

theorem aux_view (q : TM2.Stmt Γ Λ σ) (ht : tests q ⊆ T) (hv : Known C b v)
    (hs : Cells C T b (d + popCount q) S) :
    View C T (auxCost q b) d (fun x => TM2.stepAux q (v x) (S x)) := by
  induction q generalizing b v S with
  | push k f q ih =>
    simp only [popCount] at hs
    simp only [tests] at ht
    simp only [auxCost, TM2.stepAux]
    exact ih ht hv (hs.push hv k f)
  | load f q ih =>
    simp only [popCount] at hs
    simp only [tests] at ht
    simp only [auxCost, TM2.stepAux]
    exact ih ht (hv.map f) hs
  | peek k f q ih =>
    simp only [popCount] at hs
    simp only [tests, Finset.union_subset_iff] at ht
    simp only [auxCost, TM2.stepAux]
    exact ih ht.2 ((hs.read hv ht.1).weaken (Nat.le_add_left _ _))
      (hs.weaken (Nat.le_add_right _ _))
  | pop k f q ih =>
    simp only [popCount, ← Nat.add_assoc] at hs
    simp only [tests, Finset.union_subset_iff] at ht
    simp only [auxCost, TM2.stepAux]
    exact ih ht.2 ((hs.read hv ht.1).weaken (Nat.le_add_left _ _))
      ((hs.pop k).weaken (Nat.le_add_right _ _))
  | branch f q r iq ir =>
    simp only [popCount] at hs
    simp only [tests, Finset.union_subset_iff] at ht
    simp only [auxCost, TM2.stepAux]
    have hq := iq ht.1 hv (hs.shrink (Nat.add_le_add_left (le_max_left _ _) _))
    have hr := ir ht.2 hv (hs.shrink (Nat.add_le_add_left (le_max_right _ _) _))
    intro i
    have H := (hv f).mux (hq i) (hr i)
    convert H using 1
    funext x
    dsimp only
    cases f (v x) <;> rfl
  | goto f =>
    simp only [popCount, Nat.add_zero] at hs
    simp only [auxCost, TM2.stepAux]
    exact View.mk (hv.map fun y => some (f y)) hv hs
  | halt =>
    simp only [popCount, Nat.add_zero] at hs
    simp only [auxCost, TM2.stepAux]
    exact View.mk (hv.map fun _ => none) hv hs

attribute [local instance] FinTM2.ΛFin FinTM2.σFin

variable (tm : FinTM2)

/-- A halted computation keeps its output while the circuit runs the rest of its layers. -/
def dispatch (l : Option tm.Λ) (c : Cfg tm) : Cfg tm :=
  match l with
  | none => c
  | some l => TM2.stepAux (tm.m l) c.var c.stk

def tick (c : Cfg tm) : Cfg tm := dispatch tm c.l c

def allTests : Finset (Test tm.Γ) := Finset.univ.biUnion (fun l => tests (tm.m l))

def maxAux : ℕ := 6 + Finset.univ.sup (fun l => auxCost (tm.m l) 6)

def stepCost : ℕ := selectCost (Option tm.Λ) 6 (maxAux tm)

theorem step_view {U : Finset (Test tm.Γ)} (hu : allTests tm ⊆ U)
    {G : Bits n → Cfg tm} (hg : View C U 6 (d + popBound tm) G) :
    View C U (stepCost tm) d (fun x => tick tm (G x)) := by
  intro i
  apply hg.label.select (fun l x => see i (dispatch tm l (G x)))
  rintro (_ | l)
  · have h : View C U 6 d G :=
      View.mk hg.label hg.state (hg.cells.shrink (Nat.le_add_right _ _))
    exact (h i).weaken (Nat.le_add_right _ _)
  · have ht : tests (tm.m l) ⊆ U := fun _ he =>
      hu (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, he⟩)
    have h := aux_view (tm.m l) ht hg.state
      (hg.cells.shrink (Nat.add_le_add_left (popCount_le_popBound tm l) d))
    exact (h i).weaken (le_trans (Finset.le_sup
      (f := fun l => auxCost (tm.m l) 6) (Finset.mem_univ l)) (Nat.le_add_left _ _))

/-- The number of gates for a layer is bounded by an affine function of the
number of stack positions that might still be inspected. -/
def width (U : Finset (Test tm.Γ)) (d : ℕ) : ℕ :=
  (Fintype.card (Option tm.Λ → Bool) +
    (Fintype.card (tm.σ → Bool) + U.card * (d + 1))) * stepCost tm

theorem step_layer {U : Finset (Test tm.Γ)} (hu : allTests tm ⊆ U)
    {G : Bits n → Cfg tm} (hg : View C U 6 (d + popBound tm) G) :
    ∃ t ≤ s + width tm U d, ∃ D : Circuit n t,
      Extends C D ∧ View D U 6 d (fun x => tick tm (G x)) := by
  have h := step_view tm hu hg
  obtain ⟨t, ht, D, hD, hd⟩ := layer _ h
  refine ⟨t, ?_, D, hD, fun i => (hd i).free.weaken (by decide)⟩
  simpa only [Probe, width, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin] using ht

theorem width_mono (U : Finset (Test tm.Γ)) : Monotone (width tm U) := by
  intro i j hij
  unfold width
  gcongr

/-- Run a fixed number of steps, keeping halted configurations unchanged. -/
def traceAt (c : Cfg tm) : ℕ → Cfg tm
  | 0 => c
  | t + 1 => tick tm (traceAt c t)

theorem trace_of_run {c e : Cfg tm} {t : ℕ} (he : run tm c t = some e) :
    traceAt tm c t = e := by
  induction t generalizing e with
  | zero => exact Option.some.inj he
  | succ t ih =>
    obtain ⟨u, hu, hstep⟩ := Option.bind_eq_some_iff.mp he
    rw [traceAt, ih hu]
    obtain ⟨l, v, S⟩ := u
    cases l with
    | none => cases hstep
    | some l => exact Option.some.inj hstep

theorem trace_of_halt {c e : Cfg tm} {t B : ℕ} (he : run tm c t = some e)
    (hl : e.l = none) (ht : t ≤ B) : traceAt tm c B = e := by
  induction B, ht using Nat.le_induction with
  | base => exact trace_of_run tm he
  | succ B _ ih => rw [traceAt, ih, tick, hl]; rfl

theorem trace_layer {U : Finset (Test tm.Γ)} (hu : allTests tm ⊆ U)
    {G : Bits n → Cfg tm} (t : ℕ) (hg : View C U 6 (d + t * popBound tm) G) :
    ∃ r ≤ s + t * width tm U (d + t * popBound tm),
      ∃ D : Circuit n r, Extends C D ∧ View D U 6 d (fun x => traceAt tm (G x) t) := by
  induction t generalizing d with
  | zero =>
    simp only [zero_mul, add_zero] at hg
    exact ⟨s, Nat.le_add_right _ _, C, Extends.refl _, hg⟩
  | succ t ih =>
    have e : d + (t + 1) * popBound tm = d + popBound tm + t * popBound tm := by ring
    rw [e] at hg ⊢
    obtain ⟨r, hr, D, ed, hD⟩ := ih hg
    obtain ⟨u, hu', E, ee, hE⟩ := step_layer tm hu hD
    refine ⟨u, ?_, E, ed.trans ee, hE⟩
    rw [Nat.succ_mul, ← add_assoc]
    exact hu'.trans (Nat.add_le_add hr (width_mono tm U (by omega)))

end
end PvsNP.Simulation
