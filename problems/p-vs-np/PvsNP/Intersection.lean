import PvsNP.Reduction

/-!
# Closure of P under binary intersection

The two deciders have disjoint stacks. A reversal followed by a simultaneous
copy loads their inputs in the original order. After running the first decider
we reject immediately or run the second. In addition to the two original time
bounds, the composite needs at most `2(n+1)+1` steps on words of length `n`.
-/

open Turing

namespace PvsNP
namespace Intersection

section Simulation
variable {K K' : Type} [DecidableEq K] [DecidableEq K']
  {Γ : K → Type} {Γ' : K' → Type} {Λ σ Λ' σ' : Type}

/-- Simulating the transitions on nonhalted states suffices for any successful run.
The image of a halted state may have a continuation in the larger machine. -/
theorem lift_run (m : Λ → TM2.Stmt Γ Λ σ) (m' : Λ' → TM2.Stmt Γ' Λ' σ')
    (f : TM2.Cfg Γ Λ σ → TM2.Cfg Γ' Λ' σ')
    (hf : ∀ l v S, TM2.step m' (f ⟨some l, v, S⟩) = some (f (TM2.stepAux (m l) v S)))
    {c d : TM2.Cfg Γ Λ σ} {n : ℕ} (h : runP m c n = some d) :
    runP m' (f c) n = some (f d) := by
  induction n generalizing c with
  | zero =>
    rw [runP] at h
    cases h
    rfl
  | succ n ih =>
    obtain ⟨_ | l, v, S⟩ := c
    · rw [runP_succ'] at h
      cases h
    · rw [runP_succ'] at h ⊢
      rw [hf]
      exact ih h
end Simulation

variable (M N : Decider)
abbrev IΓ := CΓ M.tm.Γ N.tm.Γ
abbrev IΛ := CΛ M.tm.Λ N.tm.Λ
abbrev Iσ := Cσ M.tm.σ N.tm.σ
abbrev IState := TM2.Cfg (IΓ M N) (IΛ M N) (Iσ M N)

/-- The buffer starts full. At the shared control label `false` it distinguishes
the first reversal loop from the verdict check after the first machine halts.
The simulation of M preserves the empty buffer left by the second copy loop. -/
def prog : IΛ M N → TM2.Stmt (IΓ M N) (IΛ M N) (Iσ M N)
  | .inl l => lift₁ N.tm.Γ N.tm.Λ N.tm.σ (M.tm.m l)
  | .inr (.inl l) => lift₂ M.tm.Γ M.tm.Λ M.tm.σ (N.tm.m l)
  | .inr (.inr false) =>
    .branch (fun v => v.2.2.isSome)
      (.pop (some (.inl M.tm.k₀)) (fun v o => (v.1, v.2.1, o.map M.inEquiv))
        (.branch (fun v => v.2.2.isSome)
          (.push none (fun v => v.2.2.getD false) (.goto fun _ => .inr (.inr false)))
          (.goto fun _ => .inr (.inr true))))
      (.peek (some (.inl M.tm.k₁)) (fun v o => (v.1, v.2.1, o.map M.outEquiv))
        (.branch (fun v => v.2.2.getD false)
          (.goto fun _ => .inr (.inl N.tm.main))
          (.push (some (.inr N.tm.k₁)) (fun _ => N.outEquiv.symm false) .halt)))
  | .inr (.inr true) =>
    .pop none (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (some (.inl M.tm.k₀)) (fun v => M.inEquiv.symm (v.2.2.getD false))
          (.push (some (.inr N.tm.k₀)) (fun v => N.inEquiv.symm (v.2.2.getD false))
            (.goto fun _ => .inr (.inr true))))
        (.goto fun _ => .inl M.tm.main))

def machine : Decider where
  tm :=
    letI := M.tm.kFin
    letI := N.tm.kFin
    letI := M.tm.ΛFin
    letI := N.tm.ΛFin
    letI := M.tm.σFin
    letI := N.tm.σFin
    { K := Option (M.tm.K ⊕ N.tm.K)
      Γ := IΓ M N
      k₀ := some (.inl M.tm.k₀)
      k₁ := some (.inr N.tm.k₁)
      Γk₀Fin := M.tm.Γk₀Fin
      Λ := IΛ M N
      main := .inr (.inr false)
      σ := Iσ M N
      initialState := (M.tm.initialState, N.tm.initialState, some false)
      m := prog M N }
  inEquiv := M.inEquiv
  outEquiv := N.outEquiv

theorem run_first {c d : Cfg M.tm} {n : ℕ} (h : runP M.tm.m c n = some d)
    (S : ∀ k, List (N.tm.Γ k)) :
    runP (prog M N) (emb₁ N.tm.initialState none S [] c) n =
      some (emb₁ N.tm.initialState none S [] d) := by
  refine lift_run M.tm.m _ (emb₁ N.tm.initialState none S []) ?_ h
  exact fun l v T => congrArg some (stepAux_lift₁ (M.tm.m l) v N.tm.initialState none T S [])

theorem run_second {c d : Cfg N.tm} {n : ℕ} (h : runP N.tm.m c n = some d)
    (v : M.tm.σ) (o : Option Bool) (S : ∀ k, List (M.tm.Γ k)) :
    runP (prog M N) (emb₂ v o S [] c) n = some (emb₂ v o S [] d) := by
  refine lift_run N.tm.m _ (emb₂ v o S []) ?_ h
  exact fun l u T => congrArg some (stepAux_lift₂ (N.tm.m l) v u o S T [])

theorem init_stk (x : Word) : (M.init x).stk M.tm.k₀ = x.map M.inEquiv.symm :=
  by simp [Decider.init]

theorem pop_input (a : Bool) (x : Word) :
    Function.update (M.init (a :: x)).stk M.tm.k₀ (x.map M.inEquiv.symm) = (M.init x).stk := by
  simp only [Decider.init, Function.update_idem]

theorem push_input (a : Bool) (x : Word) :
    Function.update (M.init x).stk M.tm.k₀ (M.inEquiv.symm a :: (M.init x).stk M.tm.k₀) =
      (M.init (a :: x)).stk := by
  simp only [Decider.init, Function.update_idem, Function.update_self, List.map_cons]

def reverseState (x z : Word) (b : Bool) : IState M N :=
  ⟨some (.inr (.inr false)), (M.tm.initialState, N.tm.initialState, some b),
    pack (M.init x).stk (N.init []).stk z⟩

def copyState (x z : Word) (o : Option Bool) : IState M N :=
  ⟨some (.inr (.inr true)), (M.tm.initialState, N.tm.initialState, o),
    pack (M.init x).stk (N.init x).stk z⟩

theorem machine_init (x : Word) : (machine M N).init x = reverseState M N x [] false := by
  have hn : (N.init []).stk = fun _ => [] := by
    simp [Decider.init]
  have he : Function.update (fun _ => [] : ∀ k, List (IΓ M N k))
      (some (Sum.inl M.tm.k₀)) (x.map M.inEquiv.symm) =
      pack (M.init x).stk (N.init []).stk [] := by
    rw [hn]
    simp only [Decider.init]
    rw [← update_pack_inl, pack_nil]
  exact congrArg (fun S => (⟨some (.inr (.inr false)),
    (M.tm.initialState, N.tm.initialState, some false), S⟩ : IState M N)) he

theorem reverse_run (x z : Word) (b : Bool) :
    runP (prog M N) (reverseState M N x z b) (x.length + 1) =
      some (copyState M N [] (x.reverse ++ z) none) := by
  induction x generalizing z b with
  | nil =>
    have ht : (pack (M.init []).stk (N.init []).stk z (some (Sum.inl M.tm.k₀)) :
        List (M.tm.Γ M.tm.k₀)) = [] := init_stk M []
    simp only [List.length_nil, runP, Option.bind_some, reverseState, TM2.step, prog,
      TM2.stepAux, Option.isSome_some, Bool.cond_true, ht, List.head?_nil,
      Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil, copyState,
      List.reverse_nil, List.nil_append]
    rw [update_pack_inl]
    have he := init_stk M []
    rw [List.map_nil] at he
    rw [← he, Function.update_eq_self]
  | cons a x ih =>
    have hs : TM2.step (prog M N) (reverseState M N (a :: x) z b) =
        some (reverseState M N x (a :: z) a) := by
      have ht : (pack (M.init (a :: x)).stk (N.init []).stk z (some (Sum.inl M.tm.k₀)) :
          List (M.tm.Γ M.tm.k₀)) = M.inEquiv.symm a :: x.map M.inEquiv.symm := init_stk M _
      simp only [reverseState, TM2.step, prog, TM2.stepAux, Option.isSome_some, Bool.cond_true,
        ht, List.head?_cons, Option.map_some, List.tail_cons, Option.getD_some, Equiv.apply_symm_apply]
      rw [update_pack_inl, update_pack_none, pop_input]
      rfl
    rw [List.length_cons, runP_succ', hs]
    simp only [Option.bind_some, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (a :: z) a

def bothReady (x : Word) : IState M N :=
  emb₁ N.tm.initialState none (N.init x).stk [] (M.init x)

theorem copy_run (x z : Word) (o : Option Bool) :
    runP (prog M N) (copyState M N x z o) (z.length + 1) =
      some (bothReady M N (z.reverse ++ x)) := by
  induction z generalizing x o with
  | nil =>
    have ht : (pack (M.init x).stk (N.init x).stk [] none : List Bool) = [] := rfl
    simp only [List.length_nil, runP, Option.bind_some, copyState, TM2.step, prog, TM2.stepAux,
      ht, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
      List.reverse_nil, List.nil_append]
    rw [update_pack_none]
    rfl
  | cons a z ih =>
    have hs : TM2.step (prog M N) (copyState M N x (a :: z) o) =
        some (copyState M N (a :: x) z (some a)) := by
      have ht : (pack (M.init x).stk (N.init x).stk (a :: z) none : List Bool) = a :: z := rfl
      simp only [copyState, TM2.step, prog, TM2.stepAux, ht, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some]
      rw [update_pack_none, update_pack_inl, update_pack_inr]
      exact congrArg some (congrArg (fun S => (⟨some (.inr (.inr true)),
        (M.tm.initialState, N.tm.initialState, some a), S⟩ : IState M N))
          (congrArg₂ (fun S T => pack S T z) (push_input M a x) (push_input N a x)))
    rw [List.length_cons, runP_succ', hs]
    simp only [Option.bind_some, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (a :: x) (some a)

theorem prepare (x : Word) :
    runP (prog M N) ((machine M N).init x) (x.length + 1 + (x.length + 1)) =
      some (bothReady M N x) := by
  rw [machine_init]
  have hr := reverse_run M N x [] false
  have hc := copy_run M N [] x.reverse none
  rw [List.append_nil] at hr
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hc
  exact runP_trans hr hc

/-- The check itself takes one step. If the first output is true, continue with N. -/
theorem next_yes (x : Word) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k))
    (h : (S M.tm.k₁).head? = some (M.outEquiv.symm true)) :
    runP (prog M N) (emb₁ N.tm.initialState none (N.init x).stk []
      (⟨none, v, S⟩ : Cfg M.tm)) 1 = some (emb₂ v (some true) S [] (N.init x)) := by
  have he : (pack S (N.init x).stk [] (some (Sum.inl M.tm.k₁))).head? =
      some (M.outEquiv.symm true) := h
  simp only [runP, Option.bind_some, emb₁, TM2.step, prog, TM2.stepAux,
    Option.isSome_none, Bool.cond_false, he, Option.map_some, Equiv.apply_symm_apply,
    Option.getD_some, Bool.cond_true]
  rfl

/-- Empty output and a false output both count as rejection. -/
theorem next_no (x : Word) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k))
    (h : (S M.tm.k₁).head? ≠ some (M.outEquiv.symm true)) :
    ∃ c : IState M N, runP (prog M N) (emb₁ N.tm.initialState none (N.init x).stk []
      (⟨none, v, S⟩ : Cfg M.tm)) 1 = some c ∧ c.l = none ∧
        (c.stk (some (.inr N.tm.k₁))).head? = some (N.outEquiv.symm false) := by
  have he : (((pack S (N.init x).stk [] (some (Sum.inl M.tm.k₁))).head?).map
      M.outEquiv).getD false = false := by
    change ((S M.tm.k₁).head?.map M.outEquiv).getD false = false
    cases ht : (S M.tm.k₁).head? with
    | none => rfl
    | some a =>
      have ha : M.outEquiv a ≠ true := fun e =>
        h (ht.trans (congrArg some (by rw [← e]; simp)))
      simpa using ha
  simp only [runP, Option.bind_some, emb₁, TM2.step, prog, TM2.stepAux,
    Option.isSome_none, Bool.cond_false, he]
  refine ⟨_, rfl, rfl, ?_⟩
  simp

noncomputable def time (p q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + 1 + (Polynomial.X + 1) + p + 1 + q

theorem decides {A B : Lang} {p q : Polynomial ℕ} (ha : M.DecidesInTime A p)
    (hb : N.DecidesInTime B q) : (machine M N).DecidesInTime (A ∩ B) (time p q) := by
  intro x
  obtain ⟨n, hn, c, hc, hh, hA⟩ := ha x
  obtain ⟨l, v, S⟩ := c
  change l = none at hh
  subst l
  change x ∈ A ↔ (S M.tm.k₁).head? = some (M.outEquiv.symm true) at hA
  rw [run_eq_runP] at hc
  have first := runP_trans (prepare M N x) (run_first M N hc (N.init x).stk)
  simp only [time, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  by_cases hx : x ∈ A
  · obtain ⟨k, hk, d, hd, hd', hB⟩ := hb x
    rw [run_eq_runP] at hd
    have second := run_second M N hd v (some true) S
    have total := runP_trans (runP_trans first (next_yes M N x v S (hA.mp hx))) second
    refine ⟨x.length + 1 + (x.length + 1) + n + 1 + k, by omega, emb₂ v (some true) S [] d, ?_, ?_, ?_⟩
    · rw [run_eq_runP]
      exact total
    · simp [emb₂, hd']
      rfl
    · exact (and_iff_right hx).trans hB
  · obtain ⟨d, hd, hd', hout⟩ := next_no M N x v S (mt hA.mpr hx)
    have total := runP_trans first hd
    refine ⟨x.length + 1 + (x.length + 1) + n + 1, by omega, d, ?_, hd', ?_⟩
    · rw [run_eq_runP]
      exact total
    · change (x ∈ A ∧ x ∈ B) ↔ (d.stk (some (.inr N.tm.k₁))).head? =
        some (N.outEquiv.symm true)
      rw [hout]
      simp [hx]

end Intersection

/-- Deterministic polynomial time is closed under binary intersection. -/
theorem InP.inter {A B : Lang} (ha : InP A) (hb : InP B) : InP (A ∩ B) := by
  obtain ⟨M, p, hM⟩ := ha
  obtain ⟨N, q, hN⟩ := hb
  exact ⟨_, _, Intersection.decides M N hM hN⟩

end PvsNP
