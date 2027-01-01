import PvsNP.Basic

/-!
# An unconditional time lower bound for Turing machines

`P ≠ NP` needs a statement of the form "no machine decides `L` within `T(n)` steps" for a
superpolynomial `T`. Here is one such statement that can be proved, for linear `T`.

The method is indistinguishability. A machine pops a bounded number of symbols per step, so
within `t` steps it has only seen the top `t * c` symbols of its input. Two inputs that agree
on that part drive the machine through the same computation (`run_ext`), so it gives the same
answer on both (`Decider.agree_of_common_prefix`). A language that depends on the last symbol
therefore needs about `n / c` steps (`lastTrue_lower_bound`).

The method stops exactly there: after `n` steps the machine may have seen its whole input and
no two distinct inputs are indistinguishable any more.
-/

open Turing

namespace PvsNP

section Frame

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- The largest number of `pop`s a statement can perform in one execution. -/
def popCount : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => popCount q
  | .peek _ _ q => popCount q
  | .pop _ _ q => popCount q + 1
  | .load _ q => popCount q
  | .branch _ q₁ q₂ => max (popCount q₁) (popCount q₂)
  | .goto _ => 0
  | .halt => 0

variable [DecidableEq K] (k₀ : K)

/-- Put `r` underneath stack `k₀`. -/
def extStk (r : List (Γ k₀)) (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  Function.update S k₀ (S k₀ ++ r)

/-- Put `r` underneath stack `k₀` of a configuration. -/
def extCfg (r : List (Γ k₀)) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, extStk k₀ r c.stk⟩

theorem extStk_self (r : List (Γ k₀)) (S : ∀ k, List (Γ k)) :
    extStk k₀ r S k₀ = S k₀ ++ r := by
  unfold extStk
  rw [Function.update_self]

theorem extStk_of_ne (r : List (Γ k₀)) (S : ∀ k, List (Γ k)) {k : K} (h : k ≠ k₀) :
    extStk k₀ r S k = S k := by
  unfold extStk
  rw [Function.update_of_ne h]

theorem update_extStk_self (r : List (Γ k₀)) (S : ∀ k, List (Γ k)) (w : List (Γ k₀)) :
    Function.update (extStk k₀ r S) k₀ (w ++ r) = extStk k₀ r (Function.update S k₀ w) := by
  unfold extStk
  rw [Function.update_idem, Function.update_idem, Function.update_self]

theorem update_extStk_of_ne (r : List (Γ k₀)) (S : ∀ k, List (Γ k)) {k : K} (h : k ≠ k₀)
    (w : List (Γ k)) :
    Function.update (extStk k₀ r S) k w = extStk k₀ r (Function.update S k w) := by
  unfold extStk
  rw [Function.update_of_ne h.symm, Function.update_comm h]

/-- Frame lemma for one statement: if stack `k₀` holds more symbols than the statement can
pop, the statement cannot see what lies underneath, and it leaves all but `popCount` of the
original symbols in place. -/
theorem stepAux_ext (r : List (Γ k₀)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (h : popCount q < (S k₀).length) :
    TM2.stepAux q v (extStk k₀ r S) = extCfg k₀ r (TM2.stepAux q v S) ∧
      (S k₀).length ≤ ((TM2.stepAux q v S).stk k₀).length + popCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [popCount] at h ⊢
    simp only [TM2.stepAux]
    by_cases hk : k = k₀
    · subst hk
      have hS : (S k).length ≤ (Function.update S k (f v :: S k) k).length := by
        rw [Function.update_self]
        simp
      obtain ⟨h1, h2⟩ := ih v (Function.update S k (f v :: S k)) (by omega)
      refine ⟨?_, by omega⟩
      rw [← h1, extStk_self, ← List.cons_append, update_extStk_self]
    · have hS : (Function.update S k (f v :: S k) k₀) = S k₀ :=
        Function.update_of_ne (Ne.symm hk) _ _
      obtain ⟨h1, h2⟩ := ih v (Function.update S k (f v :: S k)) (by rw [hS]; exact h)
      rw [hS] at h2
      refine ⟨?_, h2⟩
      rw [← h1, extStk_of_ne k₀ r S hk, update_extStk_of_ne k₀ r S hk]
  | peek k f q ih =>
    simp only [popCount] at h ⊢
    simp only [TM2.stepAux]
    have hhead : (extStk k₀ r S k).head? = (S k).head? := by
      by_cases hk : k = k₀
      · subst hk
        rw [extStk_self]
        exact List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))
      · rw [extStk_of_ne k₀ r S hk]
    rw [hhead]
    exact ih _ S h
  | pop k f q ih =>
    simp only [popCount] at h ⊢
    simp only [TM2.stepAux]
    by_cases hk : k = k₀
    · subst hk
      have hne : S k ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhead : (extStk k r S k).head? = (S k).head? := by
        rw [extStk_self]
        exact List.head?_append_of_ne_nil _ hne
      have htail : (extStk k r S k).tail = (S k).tail ++ r := by
        rw [extStk_self]
        exact List.tail_append_of_ne_nil hne
      have hS : (Function.update S k (S k).tail k).length + 1 = (S k).length := by
        rw [Function.update_self, List.length_tail]
        have := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨h1, h2⟩ := ih (f v (S k).head?) (Function.update S k (S k).tail) (by omega)
      refine ⟨?_, by omega⟩
      rw [hhead, htail, update_extStk_self]
      exact h1
    · have hS : (Function.update S k (S k).tail k₀) = S k₀ :=
        Function.update_of_ne (Ne.symm hk) _ _
      obtain ⟨h1, h2⟩ := ih (f v (S k).head?) (Function.update S k (S k).tail)
        (by rw [hS]; omega)
      rw [hS] at h2
      refine ⟨?_, by omega⟩
      rw [extStk_of_ne k₀ r S hk, update_extStk_of_ne k₀ r S hk]
      exact h1
  | load a q ih =>
    simp only [popCount] at h ⊢
    simp only [TM2.stepAux]
    exact ih _ S h
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [popCount] at h ⊢
    simp only [TM2.stepAux]
    cases f v
    · obtain ⟨h1, h2⟩ := ih₂ v S (lt_of_le_of_lt (le_max_right _ _) h)
      exact ⟨h1, le_trans h2 (Nat.add_le_add_left (le_max_right _ _) _)⟩
    · obtain ⟨h1, h2⟩ := ih₁ v S (lt_of_le_of_lt (le_max_left _ _) h)
      exact ⟨h1, le_trans h2 (Nat.add_le_add_left (le_max_left _ _) _)⟩
  | goto l => exact ⟨rfl, by simp [TM2.stepAux]⟩
  | halt => exact ⟨rfl, by simp [TM2.stepAux]⟩

end Frame

/-- A bound on the number of `pop`s in one step of a machine. -/
def popBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => popCount (tm.m l)

theorem popCount_le_popBound (tm : FinTM2) (l : tm.Λ) : popCount (tm.m l) ≤ popBound tm := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l => popCount (tm.m l)) (Finset.mem_univ l)

/-- Frame lemma for one step. -/
theorem step_ext (tm : FinTM2) (r : List (tm.Γ tm.k₀)) (c : Cfg tm)
    (h : popBound tm < (c.stk tm.k₀).length) :
    TM2.step tm.m (extCfg tm.k₀ r c) = (TM2.step tm.m c).map (extCfg tm.k₀ r) ∧
      ∀ d, TM2.step tm.m c = some d →
        (c.stk tm.k₀).length ≤ (d.stk tm.k₀).length + popBound tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact ⟨rfl, fun d hd => by cases hd⟩
  | some l =>
    have hl := popCount_le_popBound tm l
    obtain ⟨h1, h2⟩ := stepAux_ext tm.k₀ r (tm.m l) v S (lt_of_le_of_lt hl h)
    refine ⟨?_, fun d hd => ?_⟩
    · simp only [extCfg, TM2.step, Option.map_some]
      exact congrArg some h1
    · simp only [TM2.step, Option.some.injEq] at hd
      subst hd
      exact le_trans h2 (Nat.add_le_add_left hl _)

/-- Frame lemma for `n` steps: with more than `n * popBound` symbols on the input stack, the
machine runs the same way whatever lies underneath them. -/
theorem run_ext (tm : FinTM2) (r : List (tm.Γ tm.k₀)) (c : Cfg tm) (n : ℕ)
    (h : n * popBound tm < (c.stk tm.k₀).length) :
    run tm (extCfg tm.k₀ r c) n = (run tm c n).map (extCfg tm.k₀ r) ∧
      ∀ d, run tm c n = some d →
        (c.stk tm.k₀).length ≤ (d.stk tm.k₀).length + n * popBound tm := by
  induction n with
  | zero =>
    refine ⟨rfl, fun d hd => ?_⟩
    simp only [run, Option.some.injEq] at hd
    subst hd
    simp
  | succ n ih =>
    have hn : n * popBound tm < (c.stk tm.k₀).length := by
      have : n * popBound tm ≤ (n + 1) * popBound tm :=
        Nat.mul_le_mul_right _ (Nat.le_succ n)
      omega
    obtain ⟨ih1, ih2⟩ := ih hn
    have hsucc : (n + 1) * popBound tm = n * popBound tm + popBound tm := by ring
    change (run tm (extCfg tm.k₀ r c) n).bind _ = ((run tm c n).bind _).map _ ∧
      ∀ d, (run tm c n).bind _ = some d → _
    rw [ih1]
    cases hrun : run tm c n with
    | none => exact ⟨rfl, fun d hd => by cases hd⟩
    | some e =>
      have he := ih2 e hrun
      obtain ⟨s1, s2⟩ := step_ext tm r e (by omega)
      refine ⟨s1, fun d hd => ?_⟩
      have := s2 d hd
      omega

/-! ## Deciders with an arbitrary time bound -/

/-- `M` decides `L` and halts within `T(|x|)` steps on every input `x`. -/
def Decider.DecidesWithin (M : Decider) (L : Lang) (T : ℕ → ℕ) : Prop :=
  ∀ x : Word, ∃ n ≤ T x.length, ∃ c : Cfg M.tm,
    run M.tm (M.init x) n = some c ∧ c.l = none ∧
      (x ∈ L ↔ (c.stk M.tm.k₁).head? = some (M.outEquiv.symm true))

theorem Decider.decidesInTime_iff (M : Decider) (L : Lang) (p : Polynomial ℕ) :
    M.DecidesInTime L p ↔ M.DecidesWithin L (fun n => p.eval n) := Iff.rfl

theorem Decider.init_append (M : Decider) (a r : Word) :
    M.init (a ++ r) = extCfg M.tm.k₀ (r.map M.inEquiv.symm) (M.init a) := by
  simp only [Decider.init, extCfg, extStk]
  rw [Function.update_idem, Function.update_self, List.map_append]

/-- Indistinguishability: a decider that halts within `T` steps gives the same answer on two
inputs of the same length that agree on more than `T * popBound` leading symbols. -/
theorem Decider.agree_of_common_prefix (M : Decider) {L : Lang} {T : ℕ → ℕ}
    (hM : M.DecidesWithin L T) (a r r' : Word) (hlen : r.length = r'.length)
    (h : T (a.length + r.length) * popBound M.tm < a.length) :
    a ++ r ∈ L ↔ a ++ r' ∈ L := by
  -- The verdict on `a ++ s` is read off the run on `a` alone, for both `s = r` and `s = r'`.
  have key : ∀ s : Word, s.length = r.length → ∃ n, ∃ c : Cfg M.tm,
      run M.tm (M.init a) n = some c ∧ c.l = none ∧ n ≤ T (a.length + r.length) ∧
      (a ++ s ∈ L ↔ ((extCfg M.tm.k₀ (s.map M.inEquiv.symm) c).stk M.tm.k₁).head? =
        some (M.outEquiv.symm true)) := by
    intro s hs
    obtain ⟨n, hn, c, hrun, hhalt, hacc⟩ := hM (a ++ s)
    rw [List.length_append, hs] at hn
    have hlt : n * popBound M.tm < ((M.init a).stk M.tm.k₀).length := by
      have h1 : n * popBound M.tm ≤ T (a.length + r.length) * popBound M.tm :=
        Nat.mul_le_mul_right _ hn
      have h2 : ((M.init a).stk M.tm.k₀).length = a.length := by
        simp [Decider.init]
      omega
    obtain ⟨hext, -⟩ := run_ext M.tm (s.map M.inEquiv.symm) (M.init a) n hlt
    rw [← Decider.init_append, hrun] at hext
    cases hrun' : run M.tm (M.init a) n with
    | none => rw [hrun'] at hext; cases hext
    | some c₀ =>
      rw [hrun'] at hext
      have hc : c = extCfg M.tm.k₀ (s.map M.inEquiv.symm) c₀ := Option.some.inj hext
      refine ⟨n, c₀, hrun', ?_, hn, ?_⟩
      · rw [hc] at hhalt
        exact hhalt
      · rw [hc] at hacc
        exact hacc
  obtain ⟨n, c, hrun, hhalt, hn, hacc⟩ := key r rfl
  obtain ⟨n', c', hrun', hhalt', -, hacc'⟩ := key r' hlen.symm
  obtain ⟨rfl, rfl⟩ := halted_unique hrun hhalt hrun' hhalt'
  rw [hacc, hacc']
  -- The halted configuration on `a` still has a symbol on the input stack, so what lies
  -- underneath cannot be the top of the output stack.
  have hpos : 0 < (c.stk M.tm.k₀).length := by
    have hlt : n * popBound M.tm < ((M.init a).stk M.tm.k₀).length := by
      have h1 : n * popBound M.tm ≤ T (a.length + r.length) * popBound M.tm :=
        Nat.mul_le_mul_right _ hn
      have h2 : ((M.init a).stk M.tm.k₀).length = a.length := by
        simp [Decider.init]
      omega
    have h3 := (run_ext M.tm [] (M.init a) n hlt).2 c hrun
    omega
  have hout : ∀ s : List (M.tm.Γ M.tm.k₀),
      ((extCfg M.tm.k₀ s c).stk M.tm.k₁).head? = (c.stk M.tm.k₁).head? := by
    intro s
    by_cases hk : M.tm.k₁ = M.tm.k₀
    · have e1 : ∀ k (hk' : k = M.tm.k₀),
          ((extCfg M.tm.k₀ s c).stk k).head? = (c.stk k).head? := by
        intro k hk'
        subst hk'
        change (extStk M.tm.k₀ s c.stk M.tm.k₀).head? = _
        rw [extStk_self]
        exact List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
      exact e1 _ hk
    · change (extStk M.tm.k₀ s c.stk M.tm.k₁).head? = _
      rw [extStk_of_ne M.tm.k₀ s c.stk hk]
  rw [hout, hout]

/-! ## An explicit language with a linear lower bound -/

/-- Words whose last symbol is `true`. On the input stack this is the bottom symbol. -/
def lastTrue : Lang := {x | x.getLast? = some true}

/-- Any machine deciding `lastTrue` within `T` steps satisfies `n ≤ T (n + 1) * popBound`:
its running time is at least linear. No assumption is made on `T`. -/
theorem lastTrue_lower_bound (M : Decider) (T : ℕ → ℕ) (hM : M.DecidesWithin lastTrue T)
    (n : ℕ) : n ≤ T (n + 1) * popBound M.tm := by
  by_contra hlt
  have h := M.agree_of_common_prefix hM (List.replicate n false) [true] [false] rfl
    (by simpa using Nat.lt_of_not_le hlt)
  simp [lastTrue] at h

/-- In particular no machine decides `lastTrue` in a bounded number of steps. -/
theorem lastTrue_not_constant_time (M : Decider) (t : ℕ) :
    ¬ M.DecidesWithin lastTrue (fun _ => t) := by
  intro hM
  have h : t * popBound M.tm + 1 ≤ t * popBound M.tm :=
    lastTrue_lower_bound M (fun _ => t) hM (t * popBound M.tm + 1)
  omega

/-! ## The same bound for nondeterministic machines

The frame lemma does not care whether there is a witness stack. So a verifier is subject to
exactly the same bound, and this method cannot tell P from NP: it bounds both alike. -/

theorem head?_extCfg (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (c : Cfg tm)
    (hpos : 0 < (c.stk tm.k₀).length) :
    ((extCfg tm.k₀ s c).stk tm.k₁).head? = (c.stk tm.k₁).head? := by
  by_cases hk : tm.k₁ = tm.k₀
  · have e1 : ∀ k (hk' : k = tm.k₀),
        ((extCfg tm.k₀ s c).stk k).head? = (c.stk k).head? := by
      intro k hk'
      subst hk'
      change (extStk tm.k₀ s c.stk tm.k₀).head? = _
      rw [extStk_self]
      exact List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    exact e1 _ hk
  · change (extStk tm.k₀ s c.stk tm.k₁).head? = _
    rw [extStk_of_ne tm.k₀ s c.stk hk]

theorem Verifier.init_append (V : Verifier) (a r w : Word) :
    V.init (a ++ r) w = extCfg V.tm.k₀ (r.map V.inEquiv.symm) (V.init a w) := by
  simp only [Verifier.init, extCfg, extStk]
  rw [Function.update_idem, Function.update_self, List.map_append]

/-- If a verifier accepts `(a ++ r, w)` within `T` steps and `a` is longer than
`T * popBound`, it accepts `(a ++ r', w)` within `T` steps too, for any `r'`. -/
theorem Verifier.accepts_of_common_prefix (V : Verifier) (a r r' w : Word) (T : ℕ)
    (h : T * popBound V.tm < a.length) (hacc : V.AcceptsInTime (a ++ r) w T) :
    V.AcceptsInTime (a ++ r') w T := by
  obtain ⟨n, hn, c, hrun, hhalt, hout⟩ := hacc
  have hlt : n * popBound V.tm < ((V.init a w).stk V.tm.k₀).length := by
    have h1 : n * popBound V.tm ≤ T * popBound V.tm := Nat.mul_le_mul_right _ hn
    have h2 : ((V.init a w).stk V.tm.k₀).length = a.length := by
      simp [Verifier.init]
    omega
  obtain ⟨hext, hlen⟩ := run_ext V.tm (r.map V.inEquiv.symm) (V.init a w) n hlt
  rw [← Verifier.init_append, hrun] at hext
  cases hrun' : run V.tm (V.init a w) n with
  | none =>
    rw [hrun'] at hext
    cases hext
  | some c₀ =>
    rw [hrun'] at hext
    have hc : c = extCfg V.tm.k₀ (r.map V.inEquiv.symm) c₀ := Option.some.inj hext
    have hpos : 0 < (c₀.stk V.tm.k₀).length := by
      have := hlen c₀ hrun'
      omega
    obtain ⟨hext', -⟩ := run_ext V.tm (r'.map V.inEquiv.symm) (V.init a w) n hlt
    rw [← Verifier.init_append, hrun'] at hext'
    refine ⟨n, hn, extCfg V.tm.k₀ (r'.map V.inEquiv.symm) c₀, hext', ?_, ?_⟩
    · rw [hc] at hhalt
      exact hhalt
    · rw [hc, head?_extCfg _ _ _ hpos] at hout
      rw [head?_extCfg _ _ _ hpos]
      exact hout

/-- Nondeterminism does not help with `lastTrue`: a verifier for it, with any witness-length
bound `q` and time bound `T`, also satisfies `n ≤ T (n + 1) * popBound`. -/
theorem lastTrue_verifier_lower_bound (V : Verifier) (T q : ℕ → ℕ)
    (hV : ∀ x : Word, x ∈ lastTrue ↔
      ∃ w : Word, w.length ≤ q x.length ∧ V.AcceptsInTime x w (T x.length)) (n : ℕ) :
    n ≤ T (n + 1) * popBound V.tm := by
  by_contra hlt
  have hl : (List.replicate n false ++ [true]).length = n + 1 := by simp
  have hl' : (List.replicate n false ++ [false]).length = n + 1 := by simp
  have hin : List.replicate n false ++ [true] ∈ lastTrue := by simp [lastTrue]
  obtain ⟨w, hw, hacc⟩ := (hV _).1 hin
  rw [hl] at hw hacc
  have hacc' := V.accepts_of_common_prefix (List.replicate n false) [true] [false] w
    (T (n + 1)) (by simpa using Nat.lt_of_not_le hlt) hacc
  have hin' : List.replicate n false ++ [false] ∈ lastTrue :=
    (hV _).2 ⟨w, by rw [hl']; exact hw, by rw [hl']; exact hacc'⟩
  simp [lastTrue] at hin'

end PvsNP
