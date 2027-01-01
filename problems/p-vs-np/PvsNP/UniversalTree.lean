import PvsNP.UniversalCore

/-!
# Flattening conditional programs and reading finite codes

Compilation preserves the original stack of enclosing guards. Inactive
subtrees preserve the entire state. A fixed-width code can be read by a
finite tree of nested bit tests, with the chosen continuation receiving
the original remaining data.
-/

namespace PvsNP.Universal

def Tree.emit : Tree → List Op
  | .nil => []
  | .action a => [.action a]
  | .seq s t => s.emit ++ t.emit
  | .branch b y n => .guard b :: (y.emit ++ .alt :: (n.emit ++ [.close]))

private theorem run_cons (o : Op) (p : List Op) (s : State) :
    runOps (o :: p) s = runOps p (step s o) := rfl

private theorem run_nil (s : State) : runOps [] s = s := rfl

theorem Tree.run_mode (t : Tree) (d : Data) (a : Bool) (w : Word) :
    runOps t.emit ⟨d,a,w⟩ = ⟨if a then t.eval d else d,a,w⟩ := by
  induction t generalizing d a w with
  | nil => simp [emit, run_nil, eval]
  | action o => cases a <;> rfl
  | seq s t hs ht =>
    cases a <;> simp [emit, run_append, hs, ht, eval]
  | branch b y n hy hn =>
    cases a <;> by_cases h : top d = b <;>
      simp [emit, run_cons, run_append, run_nil, step, hy, hn, eval, h]

theorem Tree.run_emit (t : Tree) (d : Data) (w : Word) :
    runOps t.emit ⟨d,true,w⟩ = ⟨t.eval d,true,w⟩ :=
  t.run_mode d true w

def pushWord : Word → Tree
  | [] => .nil
  | b :: x => .seq (pushWord x) (.action (.push (some b)))

theorem eval_pushWord (x : Word) (d : Data) :
    (pushWord x).eval d = {d with left := x.map some ++ d.left} := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [pushWord, Tree.eval, ih, act]

private def readBits : ℕ → (Word → Tree) → Tree
  | 0, f => f []
  | n + 1, f => .branch (some true)
      (.seq (.action .pop) (readBits n (fun x => f (true :: x))))
      (.seq (.action .pop) (readBits n (fun x => f (false :: x))))

private theorem eval_readBits (w : Word) (f : Word → Tree) (d : Data) :
    (readBits w.length f).eval {d with left := w.map some ++ d.left} = (f w).eval d := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih (fun x => f (false :: x))
    · exact ih (fun x => f (true :: x))

/-- The inverse selects a branch while constructing the finite tree.
An unused bit pattern selects the empty program. -/
noncomputable def readCode {α : Type} (c : α → Word) (n : ℕ) (f : α → Tree) : Tree :=
  readBits n (fun x => ((Function.partialInv c x).map f).getD .nil)

theorem eval_readCode {α : Type} (c : α → Word) (n : ℕ) (f : α → Tree)
    (hi : Function.Injective c) (hl : ∀ a, (c a).length = n) (a : α) (d : Data) :
    (readCode c n f).eval {d with left := (c a).map some ++ d.left} = (f a).eval d := by
  rw [readCode, ← hl a, eval_readBits, Function.partialInv_left hi]
  rfl

/-- An initial bit ensures positive width even for the empty type. -/
theorem exists_code (α : Type) [Fintype α] :
    ∃ (c : α → Word) (n : ℕ), Function.Injective c ∧ (∀ a, (c a).length = n) ∧ 0 < n := by
  let c : α → Word := fun a =>
    false :: List.ofFn (fun i => decide (i = Fintype.equivFin α a))
  refine ⟨c, Fintype.card α + 1, ?_, by simp [c], by omega⟩
  intro a b h
  have he := congrFun (List.ofFn_injective (List.cons.inj h).2) (Fintype.equivFin α a)
  simpa using he

end PvsNP.Universal

#print axioms PvsNP.Universal.Tree.run_emit
#print axioms PvsNP.Universal.eval_readCode
#print axioms PvsNP.Universal.exists_code
