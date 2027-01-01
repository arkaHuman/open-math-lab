import PvsNP.Packing

/-!
# Parsing the two unary budgets

The first block loads a clock. During the second block, move at most one
witness bit per marker to the scratch stack. A nonempty witness stack at
the delimiter means rejection. Otherwise restore the witness in order and
enter the original main label with the clock intact.
-/

open Turing
namespace PvsNP.Padding

variable (V : Verifier)

private def jump (l : Label V) : Instr V :=
  .load (fun _ => (V.tm.initialState, none)) (.goto (fun _ => l))

private def read (yes no : Instr V) : Instr V :=
  .pop (.inl V.tm.k₀) (fun v z => (v.1, z.map V.inEquiv))
    (.branch (fun v => v.2.getD false) yes no)

def parse : Fin 3 → Instr V
  | 0 => read V
    (.push (.inr false) (fun _ => true) (jump V (.inr 0)))
    (jump V (.inr 1))
  | 1 => read V
    (.pop (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
      (.branch (fun v => v.2.isSome)
        (.push (.inr true) (fun v => v.2.getD false) (jump V (.inr 1)))
        (jump V (.inr 1))))
    (.peek (.inl V.kw) (fun v z => (v.1, z.map V.witEquiv))
      (.branch (fun v => v.2.isSome) (reject V) (jump V (.inr 2))))
  | 2 => .pop (.inr true) (fun v z => (v.1, z))
    (.branch (fun v => v.2.isSome)
      (.push (.inl V.kw) (fun v => V.witEquiv.symm (v.2.getD false)) (jump V (.inr 2)))
      (jump V (.inl V.tm.main)))

private def store (x w : Word) (c : ℕ) (z : Word) : ∀ k, List (Alphabet V k)
  | .inl k => (V.init x w).stk k
  | .inr false => List.replicate c true
  | .inr true => z

private def stage (l : Fin 3) (x w : Word) (c : ℕ) (z : Word) : Config V :=
  ⟨some (.inr l), (V.tm.initialState, none), store V x w c z⟩

variable (x w : Word) (c : ℕ) (z : Word)

private theorem store_in : store V x w c z (.inl V.tm.k₀) = x.map V.inEquiv.symm := by
  simp [store, Verifier.init]

private theorem store_wit : store V x w c z (.inl V.kw) = w.map V.witEquiv.symm := by
  simp [store, Verifier.init, V.kw_ne]

private theorem set_in (y : Word) :
    Function.update (store V x w c z) (.inl V.tm.k₀) (y.map V.inEquiv.symm) =
      store V y w c z := by
  funext k
  rcases k with k | b
  · by_cases h : k = V.tm.k₀
    · subst k; rw [Function.update_self, store_in]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.tm.k₀ := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne hd]
      simp only [store, Verifier.init, Function.update_of_ne h]; rfl
  · cases b <;> rfl

private theorem set_wit (y : Word) :
    Function.update (store V x w c z) (.inl V.kw) (y.map V.witEquiv.symm) =
      store V x y c z := by
  funext k
  rcases k with k | b
  · by_cases h : k = V.kw
    · subst k; rw [Function.update_self, store_wit]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.kw := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne hd]
      by_cases h' : k = V.tm.k₀
      · subst k; rw [store_in, store_in]
      · simp only [store, Verifier.init, Function.update_of_ne h', Function.update_of_ne h]; rfl
  · cases b <;> rfl

private theorem set_scratch (y : Word) :
    Function.update (store V x w c z) (.inr true) y = store V x w c y := by
  funext k
  rcases k with k | (_ | _) <;> rfl

private theorem inc_clock :
    Function.update (store V x w c z) (.inr false) (true :: List.replicate c true) =
      store V x w (c + 1) z := by
  funext k
  rcases k with k | (_ | _) <;> rfl

private theorem read_cons (yes no : Instr V) (b : Bool) :
    TM2.stepAux (read V yes no) (V.tm.initialState, none) (store V (b :: x) w c z) =
      TM2.stepAux (cond b yes no) (V.tm.initialState, some b) (store V x w c z) := by
  rw [read, TM2.stepAux, store_in]
  change TM2.stepAux _ (V.tm.initialState, some (V.inEquiv (V.inEquiv.symm b)))
    (Function.update (store V (b :: x) w c z) (.inl V.tm.k₀) (x.map V.inEquiv.symm)) = _
  rw [Equiv.apply_symm_apply, set_in]
  cases b <;> rfl

variable (m : V.tm.Λ → Instr V)

private theorem initial :
    (machine V (parse V) m).init x w = stage V 0 x w 0 [] := by
  unfold Verifier.init stage
  congr 1
  change Function.update (Function.update
    (fun _ => [] : ∀ k, List (Alphabet V k)) (.inl V.kw) (w.map V.witEquiv.symm))
    (.inl V.tm.k₀) (x.map V.inEquiv.symm) = store V x w 0 []
  funext k
  rcases k with k | (_ | _)
  · by_cases hk : k = V.tm.k₀
    · subst k; rw [Function.update_self, store_in]; rfl
    · have hd : (Sum.inl k : Key V) ≠ .inl V.tm.k₀ := fun e => hk (Sum.inl.inj e)
      by_cases hw : k = V.kw
      · subst k; rw [Function.update_of_ne hd, Function.update_self, store_wit]; rfl
      · have he : (Sum.inl k : Key V) ≠ .inl V.kw := fun e => hw (Sum.inl.inj e)
        rw [Function.update_of_ne hd, Function.update_of_ne he]
        simp only [store, Verifier.init, Function.update_of_ne hk, Function.update_of_ne hw]
        rfl
  · rfl
  · rfl

private theorem count_step :
    TM2.step (program V (parse V) m) (stage V 0 (true :: x) w c z) =
      some (stage V 0 x w (c + 1) z) := by
  simp only [stage, TM2.step, program, Sum.elim_inr, parse, read_cons, Bool.cond_true, jump,
    TM2.stepAux]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (inc_clock V x w c z)

private theorem count_done :
    TM2.step (program V (parse V) m) (stage V 0 (false :: x) w c z) =
      some (stage V 1 x w c z) := by
  simp only [stage, TM2.step, program, Sum.elim_inr, parse, read_cons, Bool.cond_false, jump,
    TM2.stepAux]

private theorem witness_step (b : Bool) :
    TM2.step (program V (parse V) m) (stage V 1 (true :: x) (b :: w) c z) =
      some (stage V 1 x w c (b :: z)) := by
  simp only [stage, TM2.step, program, Sum.elim_inr, parse, read_cons, Bool.cond_true]
  rw [TM2.stepAux, store_wit]
  change some (TM2.stepAux _ (V.tm.initialState, some (V.witEquiv (V.witEquiv.symm b)))
    (Function.update (store V x (b :: w) c z) (.inl V.kw) (w.map V.witEquiv.symm))) = _
  rw [Equiv.apply_symm_apply, set_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_scratch V x w c z (b :: z))

private theorem witness_empty :
    TM2.step (program V (parse V) m) (stage V 1 (true :: x) [] c z) =
      some (stage V 1 x [] c z) := by
  simp only [stage, TM2.step, program, Sum.elim_inr, parse, read_cons, Bool.cond_true]
  rw [TM2.stepAux, store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_wit V x [] c z [])

private theorem witness_done :
    TM2.step (program V (parse V) m) (stage V 1 (false :: x) [] c z) =
      some (stage V 2 x [] c z) := by
  simp only [stage, TM2.step, program, Sum.elim_inr, parse, read_cons, Bool.cond_false]
  rw [TM2.stepAux, store_wit]
  rfl

private theorem witness_reject (b : Bool) :
    ∃ d : Config V, TM2.step (program V (parse V) m) (stage V 1 (false :: x) (b :: w) c z) =
        some d ∧ d.l = none ∧ (d.stk (.inl V.tm.k₁)).head? ≠ some (V.outEquiv.symm true) := by
  simp only [stage, TM2.step, program, Sum.elim_inr, parse, read_cons, Bool.cond_false]
  rw [TM2.stepAux, store_wit]
  refine ⟨_, rfl, rfl, ?_⟩
  change (Function.update (store V x (b :: w) c z) (.inl V.tm.k₁)
    (V.outEquiv.symm false :: store V x (b :: w) c z (.inl V.tm.k₁)) (.inl V.tm.k₁)).head? ≠ _
  rw [Function.update_self]
  intro h
  exact Bool.false_ne_true (V.outEquiv.symm.injective (Option.some.inj h))

private theorem restore_step (b : Bool) :
    TM2.step (program V (parse V) m) (stage V 2 x w c (b :: z)) =
      some (stage V 2 x (b :: w) c z) := by
  change some (TM2.stepAux _ (V.tm.initialState, some b)
    (Function.update (store V x w c (b :: z)) (.inr true) z)) = _
  rw [set_scratch]
  change some (TM2.Cfg.mk _ _ (Function.update (store V x w c z) (.inl V.kw)
    (V.witEquiv.symm b :: store V x w c z (.inl V.kw)))) = _
  rw [store_wit]
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_wit V x w c z (b :: w))

private theorem restore_done :
    TM2.step (program V (parse V) m) (stage V 2 x w c []) =
      some (wrap V c (V.init x w)) := by
  exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_scratch V x w c [] [])

private theorem count_block (a : ℕ) :
    runP (program V (parse V) m)
      (stage V 0 (List.replicate a true ++ false :: x) w c z) (a + 1) =
        some (stage V 1 x w (c + a) z) := by
  induction a generalizing c with
  | zero => exact count_done V x w c z m
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, runP_succ', count_step]
    rw [show c + (a + 1) = c + 1 + a by omega]
    exact ih (c + 1)

private theorem witness_block (b : ℕ) :
    runP (program V (parse V) m)
      (stage V 1 (List.replicate b true ++ false :: x) w c z) b =
        some (stage V 1 (false :: x) (w.drop b) c ((w.take b).reverse ++ z)) := by
  induction b generalizing w z with
  | zero => simp [runP]
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, runP_succ']
    cases w with
    | nil =>
      rw [witness_empty, Option.bind_some]
      simpa using ih [] z
    | cons u w =>
      rw [witness_step, Option.bind_some]
      simpa using ih w (u :: z)

private theorem restore_block :
    runP (program V (parse V) m) (stage V 2 x w c z) (z.length + 1) =
      some (wrap V c (V.init x (z.reverse ++ w))) := by
  induction z generalizing w with
  | nil => exact restore_done V x w c m
  | cons u z ih =>
    rw [List.length_cons, runP_succ', restore_step, Option.bind_some]
    simpa using ih (u :: w)

/-- The parser reaches the original verifier in at most a + 2b + 3 steps
when the witness fits. For a longer witness it halts with a rejecting bit
before running any instruction of the verifier. -/
theorem parse_spec (V : Verifier) (m : V.tm.Λ → Instr V) (x w : Word) (a b : ℕ) :
    ∃ i ≤ a + 2 * b + 3, ∃ d : Config V,
      runP (program V (parse V) m) ((machine V (parse V) m).init (pack x a b) w) i = some d ∧
        ((w.length ≤ b ∧ d = wrap V a (V.init x w)) ∨
         (b < w.length ∧ d.l = none ∧ (d.stk (.inl V.tm.k₁)).head? ≠
           some (V.outEquiv.symm true))) := by
  have h₁ : runP (program V (parse V) m) ((machine V (parse V) m).init (pack x a b) w)
      (a + 1) = some (stage V 1 (List.replicate b true ++ false :: x) w a []) := by
    rw [initial]
    simpa [pack] using count_block V (List.replicate b true ++ false :: x) w 0 [] m a
  have h₂ := runP_trans h₁ (witness_block V x w a [] m b)
  rw [List.append_nil] at h₂
  rcases le_or_gt w.length b with h | h
  · rw [List.drop_eq_nil_of_le h, List.take_of_length_le h] at h₂
    have h₃ := witness_done V x a w.reverse m
    have h₄ := restore_block V x [] a w.reverse m
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
    have h₅ := runP_trans (runP_trans h₂ (b := 1) h₃) h₄
    exact ⟨_, by omega, _, h₅, Or.inl ⟨h, rfl⟩⟩
  · cases hw : w.drop b with
    | nil =>
      have he := congrArg List.length hw
      rw [List.length_drop, List.length_nil] at he
      omega
    | cons u v =>
      rw [hw] at h₂
      obtain ⟨d, hd, hl, ho⟩ := witness_reject V x v a (w.take b).reverse m u
      exact ⟨_, by omega, d, runP_trans h₂ (b := 1) hd, Or.inr ⟨h, hl, ho⟩⟩

end PvsNP.Padding

#print axioms PvsNP.Padding.parse_spec
