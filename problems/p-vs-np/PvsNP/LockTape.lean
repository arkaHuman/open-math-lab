import PvsNP.UniversalTree

/-!
# Tape programs that require a witness in the opposite block order

The first part reads the witness onto the stack and tests the last
block. The second part tests the first block, then closes all remaining
guards. Missing witness bits fail the corresponding guard. Extra bits
past the prescribed prefix are never read.
-/

namespace PvsNP.Universal

/-- Keep only guards testing a bit value. -/
def guardBit : Op → Option Bool
  | .guard (some b) => some b
  | _ => none

namespace Lock

private def check : Word → Tree
  | [] => .action (.push (some true))
  | b :: x => .branch (some b) (.seq (.action .pop) (check x)) (.action (.push (some false)))

private def front : Word → List Op
  | [] => []
  | b :: x => .guard (some b) :: .action .pop :: front x

private def endings : ℕ → List Op
  | 0 => []
  | n+1 => endings n ++ [.alt, .action (.push (some false)), .close]

private theorem emit_append (x y : Word) :
    (check (x ++ y)).emit = front x ++ ((check y).emit ++ endings x.length) := by
  induction x with
  | nil => simp [front, endings]
  | cons b x ih => simp [check, Tree.emit, ih, front, endings]

private theorem length_front (x : Word) : (front x).length = 2*x.length := by
  induction x <;> simp_all [front]
  omega

private theorem length_endings (n : ℕ) : (endings n).length = 3*n := by
  induction n <;> simp_all [endings]
  omega

private theorem length_check (y : Word) : (check y).emit.length = 5*y.length+1 := by
  induction y <;> simp_all [check, Tree.emit]
  omega

private theorem check_ok (x y w : Word) (h : x.length ≤ y.length) :
    (top ((check y).eval ⟨x.map some, [], w⟩)).getD false = true ↔ x = y := by
  induction y generalizing x with
  | nil =>
    have e : x = [] := by simpa using h
    subst x
    exact iff_of_true rfl rfl
  | cons b y ih =>
    cases x with
    | nil => simp [check, Tree.eval, act, top]
    | cons a x =>
      have he := ih x (Nat.le_of_succ_le_succ h)
      cases a <;> cases b
      · exact he.trans (by simp)
      · simp [check, Tree.eval, act, top]
      · simp [check, Tree.eval, act, top]
      · exact he.trans (by simp)

private theorem read (n : ℕ) (w : Word) (l : Tape) :
    runOps (List.replicate n (Op.action .guess)) ⟨⟨l, [], w⟩, true, []⟩ =
      ⟨⟨(w.take n).reverse.map some ++ l, [], w.drop n⟩, true, []⟩ := by
  induction n generalizing w l with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    cases w with
    | nil => simpa [runOps, step, act] using ih [] l
    | cons b w =>
      rw [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.map_append,
        List.append_assoc]
      exact ih w (some b :: l)

private theorem result_check (n : ℕ) (y w : Word) (h : y.length = n) :
    result (List.replicate n (Op.action .guess) ++ (check y.reverse).emit) w = true
      ↔ w.take n = y := by
  rw [result, run_append, init, start, read, List.append_nil, Tree.run_emit]
  exact (check_ok _ _ _ (by simp [h])).trans List.reverse_inj

private theorem guards (n : ℕ) (y : Word) :
    ((List.replicate n (Op.action .guess) ++ (check y.reverse).emit).filterMap guardBit).reverse =
      y := by
  have h₁ : (List.replicate n (Op.action .guess)).filterMap guardBit = [] := by
    induction n <;> simp_all [List.replicate_succ, guardBit, List.filterMap_cons]
  have h₂ (z : Word) : (check z).emit.filterMap guardBit = z := by
    induction z <;> simp_all [check, Tree.emit, guardBit, List.filterMap_cons]
  rw [List.filterMap_append, h₁, h₂, List.nil_append, List.reverse_reverse]

end Lock

open Lock

/-- Reading the guards backwards recovers the required witness. -/
theorem reversal_tapes' (n : ℕ) :
    ∃ left right : (Fin n → Bool) → List Op,
      (∀ y, (left y).length = 4*n) ∧
      (∀ x, (right x).length = 8*n+1) ∧
      (∀ x y w, result (left y ++ right x) w = true ↔
        w.take (2*n) = List.ofFn x ++ List.ofFn y) ∧
      (∀ x y, ((left y ++ right x).filterMap guardBit).reverse = List.ofFn x ++ List.ofFn y) := by
  refine ⟨fun y => List.replicate (2*n) (.action .guess) ++ front (List.ofFn y).reverse,
    fun x => (check (List.ofFn x).reverse).emit ++ endings n, ?_, ?_, ?_, ?_⟩
  · intro y
    simp [length_front]
    omega
  · intro x
    simp [length_endings, length_check]
    omega
  · intro x y w
    have h := result_check (2*n) (List.ofFn x ++ List.ofFn y) w (by simp; omega)
    rw [List.reverse_append, emit_append, List.length_reverse, List.length_ofFn] at h
    rw [List.append_assoc]
    exact h
  · intro x y
    have h := guards (2*n) (List.ofFn x ++ List.ofFn y)
    rw [List.reverse_append, emit_append, List.length_reverse, List.length_ofFn] at h
    rw [List.append_assoc]
    exact h

/-- Both tape lengths are independent of the bit values. Every such
tape admits a witness and forces the first 2n bits of every witness. -/
theorem reversal_tapes (n : ℕ) :
    ∃ left right : (Fin n → Bool) → List Op,
      (∀ y, (left y).length = 4*n) ∧
      (∀ x, (right x).length = 8*n+1) ∧
      ∀ x y w, result (left y ++ right x) w = true ↔
        w.take (2*n) = List.ofFn x ++ List.ofFn y := by
  obtain ⟨left, right, hl, hr, hw, _⟩ := reversal_tapes' n
  exact ⟨left, right, hl, hr, hw⟩

end PvsNP.Universal

#print axioms PvsNP.Universal.reversal_tapes'
#print axioms PvsNP.Universal.reversal_tapes
