import PvsNP.StackLayer
import PvsNP.PSubsetNP

/-!
# A polynomial circuit bound for the project's actual machines

For every verifier and deadline t we construct a NAND computation of acceptance
using at most a machine-dependent quadratic in t gates. In particular every
language in P has a polynomial-size family of the circuits from `Shannon.lean`.
The converse would require a uniformity condition.
-/

open Turing
namespace PvsNP
namespace Simulation
noncomputable section
open scoped Classical
attribute [local instance] FinTM2.ΛFin FinTM2.σFin

variable {n s d : ℕ} {C : Circuit n s}

/-- We can test each position of this word at constant cost, including
positions past its end. -/
def Presented (C : Circuit n s) (y : Bits n → Word) : Prop :=
  ∀ (j : ℕ) (p : Option Bool → Bool), Cost C 6 (fun x => p (y x)[j]?)

theorem presented_ofFn {m : ℕ} (C : Circuit n s) (index : Fin m → Fin n) :
    Presented C (fun x => List.ofFn (fun i => x (index i))) := by
  intro j p
  by_cases hj : j < m
  · simpa [List.getElem?_ofFn, hj] using
      cost_input_test C (index ⟨j, hj⟩) (fun y => p (some y))
  · simpa [List.getElem?_ofFn, hj] using (cost_const C (p none)).weaken (b := 6) (by decide)

theorem presented_const (C : Circuit n s) (w : Word) : Presented C (fun _ => w) :=
  fun j p => (cost_const C (p w[j]?)).weaken (by decide)

theorem Cells.place {K : Type} [DecidableEq K] {Γ : K → Type}
    {T : Finset (Test Γ)} {S : Bits n → Stacks Γ} (hs : Cells C T 6 d S)
    (k : K) (e : Bool → Γ k) {y : Bits n → Word} (hy : Presented C y) :
    Cells C T 6 d (fun x => Function.update (S x) k ((y x).map e)) := by
  rintro ⟨l, p⟩ ht j hj
  by_cases hl : l = k
  · subst l
    simp only [Function.update_self, List.getElem?_map]
    exact hy j (fun z => p (z.map e))
  · simp only [Function.update_of_ne hl]
    exact hs ⟨l, p⟩ ht j hj

variable (V : Verifier) {y w : Bits n → Word}

theorem init_view (T : Finset (Test V.tm.Γ)) (hy : Presented C y) (hw : Presented C w) :
    View C T 6 d (fun x => V.init (y x) (w x)) := by
  have hs : Cells C T 6 d (fun _ _ => []) :=
    fun _ _ _ _ => (cost_const _ _).weaken (by decide)
  apply View.mk
  · exact fun p => (cost_const C (p (some V.tm.main))).weaken (by decide)
  · exact fun p => (cost_const C (p V.tm.initialState)).weaken (by decide)
  · exact (hs.place V.kw V.witEquiv.symm hw).place V.tm.k₀ V.inEquiv.symm hy

/-- An exact run reaches the configuration of the padded trace by the
deadline. If it finishes early, the trace is halted. -/
theorem trace_reached (tm : FinTM2) (c : Cfg tm) (B : ℕ) :
    ∃ t ≤ B, run tm c t = some (traceAt tm c B) ∧
      (t = B ∨ (traceAt tm c B).l = none) := by
  induction B with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl⟩
  | succ B ih =>
    obtain ⟨t, ht, hr, he⟩ := ih
    rw [traceAt]
    cases h : traceAt tm c B with
    | mk l v S =>
      rw [h] at hr he
      cases l with
      | none => exact ⟨t, by omega, hr, Or.inr rfl⟩
      | some l =>
        rcases he with rfl | he
        · refine ⟨_, le_rfl, ?_, Or.inl rfl⟩
          rw [run, hr]
          rfl
        · cases he

def outTest : Test V.tm.Γ :=
  ⟨V.tm.k₁, fun a => decide (a = some (V.outEquiv.symm true))⟩

def probes := insert (outTest V) (allTests V.tm)

def verdict (c : Cfg V.tm) : Bool :=
  cond c.l.isNone ((outTest V).p (c.stk V.tm.k₁).head?) false

def bit (y w : Word) (B : ℕ) : Bool := verdict V (traceAt V.tm (V.init y w) B)

theorem bit_spec (x z : Word) (B : ℕ) : bit V x z B = true ↔ V.AcceptsInTime x z B := by
  have spec (c : Cfg V.tm) : verdict V c = true ↔ c.l = none ∧
      (c.stk V.tm.k₁).head? = some (V.outEquiv.symm true) := by
    cases h : c.l <;> simp [verdict, outTest, h]
  rw [bit, spec]
  constructor
  · rintro ⟨hl, hout⟩
    obtain ⟨t, ht, hr, _⟩ := trace_reached V.tm (V.init x z) B
    exact ⟨t, ht, _, hr, hl, hout⟩
  · rintro ⟨t, ht, c, hr, hl, hout⟩
    rw [trace_of_halt _ hr hl ht]
    exact ⟨hl, hout⟩

def costBound (B : ℕ) := B * width V.tm (probes V) (B * popBound V.tm) + 28

theorem bit_cost (hy : ∀ {r} (D : Circuit n r), Presented D y)
    (hw : ∀ {r} (D : Circuit n r), Presented D w) (B : ℕ) :
    Cost C (costBound V B) (fun x => bit V (y x) (w x) B) := by
  intro t D _
  have hp : allTests V.tm ⊆ probes V := Finset.subset_insert _ _
  obtain ⟨u, hu, E, he, H⟩ := trace_layer V.tm hp B
    (init_view (d := 0 + B * popBound V.tm) V (probes V) (hy D) (hw D))
  have top := H.cells (outTest V) (Finset.mem_insert_self _ _) 0 le_rfl
  have last := (H.label Option.isNone).mux top (avail_false E).free
  obtain ⟨r, hr, F, hf, ha⟩ := last E (Extends.refl _)
  refine ⟨r, ?_, F, he.trans hf, ?_⟩
  · simp only [zero_add] at hu
    unfold costBound
    omega
  · unfold bit verdict
    simp only [List.head?_eq_getElem?]
    exact ha

open Polynomial in
def sizePoly (p : Polynomial ℕ) : Polynomial ℕ :=
  p * ((Polynomial.C (Fintype.card (Option V.tm.Λ → Bool)) +
    (Polynomial.C (Fintype.card (V.tm.σ → Bool)) +
      Polynomial.C (probes V).card * (p * Polynomial.C (popBound V.tm) + 1))) *
        Polynomial.C (stepCost V.tm)) + Polynomial.C 28

@[simp] theorem eval_sizePoly (p : Polynomial ℕ) (n : ℕ) :
    (sizePoly V p).eval n = costBound V (p.eval n) := by
  simp [sizePoly, costBound, width]

def emptyCircuit (n : ℕ) : Circuit n 0 := fun i => Fin.elim0 i

theorem Cost.realize {f : Signal n} {b : ℕ} (h : Cost (emptyCircuit n) b f) :
    ∃ r ≤ b + 2, ∃ D : Circuit n r, D.eval = f := by
  obtain ⟨t, ht, D, _, hd⟩ := h _ (Extends.refl _)
  exact ⟨t + 2, by omega, finish hd⟩

end
end Simulation

open Simulation

/-- The nonuniform upper bound used here allows a different circuit at every length. -/
def HasPolyCircuits (L : Lang) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n : ℕ, ∃ s ≤ p.eval n, ∃ C : Circuit n s,
    ∀ x, List.ofFn x ∈ L ↔ C.eval x = true

variable {M : Decider} {L : Lang} {T : ℕ → ℕ}

theorem Decider.DecidesWithin.as_verifier (h : M.DecidesWithin L T) (x : Word) :
    x ∈ L ↔ M.toVerifier.AcceptsInTime x [] (T x.length) := by
  obtain ⟨t, ht, c, hr, hl, hout⟩ := h x
  have e : run M.toVerifier.tm (M.toVerifier.init x []) t = some (liftCfg [] c) := by
    rw [Decider.toVerifier_init]
    exact (run_lift M.tm [] (M.init x) t).trans (by rw [hr]; rfl)
  constructor
  · intro hx
    exact ⟨t, ht, _, e, hl, hout.mp hx⟩
  · rintro ⟨u, _, d, hd, hld, ho⟩
    obtain ⟨_, rfl⟩ := halted_unique hd hld e hl
    exact hout.mpr ho

/-- At most O_M((T(n)+1)²) gates for *any* deterministic time bound. -/
theorem Decider.DecidesWithin.circuits (h : M.DecidesWithin L T) (n : ℕ) :
    ∃ s ≤ costBound M.toVerifier (T n) + 2, ∃ D : Circuit n s,
      ∀ x, List.ofFn x ∈ L ↔ D.eval x = true := by
  have hcost := bit_cost (C := emptyCircuit n) (y := List.ofFn) (w := fun _ => [])
    M.toVerifier (fun D => presented_ofFn D id) (fun D => presented_const D []) (T n)
  obtain ⟨s, hs, D, hd⟩ := hcost.realize
  refine ⟨s, hs, D, fun x => ?_⟩
  rw [hd, h.as_verifier, List.length_ofFn]
  exact (bit_spec _ _ _ _).symm

/-- P is contained in polynomial-size NAND circuits in the repository's models. -/
theorem InP.hasPolyCircuits (h : InP L) : HasPolyCircuits L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨sizePoly M.toVerifier p + Polynomial.C 2, fun n => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_C, eval_sizePoly]
  exact (M.decidesInTime_iff L p |>.mp hM).circuits n

theorem pNeNP_of_circuit_lower_bound (hnp : InNP L) (hhard : ¬ HasPolyCircuits L) :
    PNeNP := pNeNP_iff.mpr ⟨L, hnp, fun hp => hhard (InP.hasPolyCircuits hp)⟩

/-- The circuit can take both the input and an arbitrary witness as inputs.
The gate bound is independent of the witness length since a machine has
bounded access to its stacks before the deadline. -/
theorem Verifier.circuits (V : Verifier) (n m B : ℕ) :
    ∃ s ≤ costBound V B + 2, ∃ D : Circuit (n + m) s, ∀ (x : Bits n) (w : Bits m),
      V.AcceptsInTime (List.ofFn x) (List.ofFn w) B ↔ D.eval (Fin.append x w) = true := by
  have hcost := bit_cost (C := emptyCircuit (n + m)) V
    (fun D => presented_ofFn D (Fin.castAdd m : Fin n → _))
    (fun D => presented_ofFn D (Fin.natAdd n : Fin m → _)) B
  obtain ⟨s, hs, D, hd⟩ := hcost.realize
  refine ⟨s, hs, D, fun x w => ?_⟩
  rw [hd]
  simp [bit_spec]

/-- One polynomial bound works for all input lengths and all witness lengths. -/
theorem InNP.verifier_circuits (h : InNP L) :
    ∃ (V : Verifier) (p q r : Polynomial ℕ),
      (∀ x, x ∈ L ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧
        V.AcceptsInTime x w (p.eval x.length)) ∧
      ∀ n m : ℕ, ∃ s ≤ r.eval n, ∃ D : Circuit (n + m) s, ∀ (x : Bits n) (w : Bits m),
        V.AcceptsInTime (List.ofFn x) (List.ofFn w) (p.eval n) ↔
          D.eval (Fin.append x w) = true := by
  obtain ⟨V, p, q, hV⟩ := h
  refine ⟨V, p, q, sizePoly V p + Polynomial.C 2, hV, fun n m => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_C, eval_sizePoly]
  exact V.circuits n m (p.eval n)

end PvsNP

