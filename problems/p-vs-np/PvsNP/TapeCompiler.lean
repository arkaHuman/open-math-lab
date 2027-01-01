import PvsNP.Tape

/-!
# Compiling NAND circuits to tape instructions

For each operand, move a prefix of the wire stack aside, inspect the
new top and restore that prefix. A reference to an unwritten wire moves
the entire stack aside, so the value read is false. Input and witness
bits precede the generated instructions. Witnesses of any length work.
-/
namespace PvsNP.Tape
open Simulation

variable {n m s t : ℕ}

private theorem append_bits (x : Bits n) (y : Bits m) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  have he : (fun i : Fin n => Fin.append x y (Fin.castAdd m i)) = x := funext (Fin.append_left x y)
  have hr : (fun i : Fin m => Fin.append x y (Fin.natAdd n i)) = y := funext (Fin.append_right x y)
  rw [hr]
  exact congrArg (fun f => List.ofFn f ++ List.ofFn y) he

private def Stores (C : Circuit n s) (x : Bits n) (t : ℕ) (v : Word) : Prop :=
  v.length = n + t ∧ ∀ i, (v.reverse[i]?).getD false = wires C x t i

private theorem stores_initial (C : Circuit n s) (x : Bits n) :
    Stores C x 0 (List.ofFn x).reverse := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases hi : i < n <;> simp [wires, hi]

private theorem stores_next {C : Circuit n s} {x : Bits n} {v : Word}
    (h : Stores C x t v) (ht : t < s) :
    Stores C x (t+1) ((!(wires C x t (C ⟨t, ht⟩).1 &&
      wires C x t (C ⟨t, ht⟩).2)) :: v) := by
  refine ⟨by simp [h.1, Nat.add_assoc], fun i => ?_⟩
  rw [List.reverse_cons]
  rcases lt_trichotomy i (n + t) with hi | rfl | hi
  · rw [List.getElem?_append_left (by simpa [h.1] using hi), h.2]
    simp [wires, hi.ne]
  · rw [List.getElem?_append_right (by simp [h.1])]
    simp [h.1, wires, ht]
  · rw [List.getElem?_eq_none (by simp [h.1]; omega), unwritten C x _ _ (by omega)]
    rfl

private def depth (size j : ℕ) := if j < size then size - 1 - j else size

private theorem depth_le (size j : ℕ) : depth size j ≤ size := by
  unfold depth
  split <;> omega

private theorem read_depth {C : Circuit n s} {x : Bits n} {v : Word}
    (h : Stores C x t v) (j : ℕ) : (v[depth (n + t) j]?).getD false = wires C x t j := by
  by_cases hj : j < n+t
  · have hm := h.2 j
    rw [List.getElem?_reverse (by simpa [h.1] using hj), h.1] at hm
    simpa [depth, hj] using hm
  · simp [depth, hj, List.getElem?_eq_none (le_of_eq h.1), unwritten C x t j (le_of_not_gt hj)]

private theorem read_final {C : Circuit n s} {x : Bits n} {v : Word}
    (h : Stores C x s v) : v.head?.getD false = C.eval x := by
  have he : depth (n+s) (n+s-1) = 0 := by unfold depth; split <;> omega
  simpa only [he, List.head?_eq_getElem?, Circuit.eval] using read_depth h (n+s-1)

private theorem run_append (p q : List Op) (s : State) :
    runOps (p ++ q) s = runOps q (runOps p s) := List.foldl_append

/-- Move to the requested depth, read one operand and restore the stack. -/
private def visit (combine : Bool) : ℕ → List Op
  | 0 => [if combine then .nand else .save]
  | d+1 => .move :: (visit combine d ++ [.back])

private theorem visit_length (combine : Bool) (d : ℕ) :
    (visit combine d).length = 2*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [visit, ih]; omega

private theorem visit_correct (combine : Bool) (d : ℕ) (v r w : Word) (a : Bool)
    (hd : d ≤ v.length) :
    runOps (visit combine d) ⟨v,r,a,w⟩ =
      ⟨v,r,if combine then !(a && (v[d]?).getD false) else (v[d]?).getD false,w⟩ := by
  induction d generalizing v r with
  | zero => cases combine <;> cases v <;> rfl
  | succ d ih =>
    cases v with
    | nil => simp at hd
    | cons z v =>
      rw [visit]
      change runOps (visit combine d ++ [.back]) ⟨v,z :: r,a,w⟩ = _
      rw [run_append, ih _ _ (by simpa using hd)]
      rfl

private def gate (size i j : ℕ) : List Op :=
  visit false (depth size i) ++ visit true (depth size j) ++ [.commit]

private theorem gate_length (size i j : ℕ) : (gate size i j).length ≤ 4 * size + 3 := by
  simp only [gate, List.length_append, List.length_cons, List.length_nil, visit_length]
  have := depth_le size i
  have := depth_le size j
  omega

private theorem gate_correct {C : Circuit n s} {x : Bits n} (S : State)
    (h : Stores C x t S.left) (ht : t < s) :
    Stores C x (t+1)
      (runOps (gate (n+t) (C ⟨t,ht⟩).1 (C ⟨t,ht⟩).2) S).left := by
  obtain ⟨v,r,a,w⟩ := S
  have h' : Stores C x t v := h
  have hd (j : ℕ) : depth (n+t) j ≤ v.length := by rw [h'.1]; exact depth_le _ _
  rw [gate, run_append, run_append, visit_correct _ _ _ _ _ _ (hd _),
    visit_correct _ _ _ _ _ _ (hd _)]
  simp only [read_depth h', Bool.false_eq_true, ↓reduceIte]
  exact stores_next h' ht

/-- Instructions for the first t gates, independent of the input and witness. -/
def body (C : Circuit n s) : ℕ → List Op
  | 0 => []
  | t + 1 => body C t ++ if ht : t < s then
      gate (n+t) (C ⟨t,ht⟩).1 (C ⟨t,ht⟩).2 else []

theorem body_length (C : Circuit n s) (ht : t ≤ s) :
    (body C t).length ≤ t * (4 * (n+s) + 3) := by
  induction t with
  | zero => simp [body]
  | succ t ih =>
    have hlt : t < s := ht
    rw [body, dite_eq_left hlt, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (ih hlt.le) ((gate_length _ _ _).trans (by omega))

private theorem body_correct (C : Circuit n s) (x : Bits n) (S : State)
    (h : S.left = (List.ofFn x).reverse) (ht : t ≤ s) :
    Stores C x t (runOps (body C t) S).left := by
  induction t with
  | zero =>
    change Stores C x 0 S.left
    rw [h]
    exact stores_initial _ _
  | succ t ih =>
    have hlt : t < s := ht
    rw [body, dite_eq_left hlt, run_append]
    exact gate_correct _ (ih hlt.le) hlt

private theorem data_left (x : Word) (S : State) :
    runOps (x.map Op.data) S = { S with left := x.reverse ++ S.left } := by
  induction x generalizing S with
  | nil => rfl
  | cons a x ih =>
    change runOps (x.map Op.data) (step S (.data a)) = _
    rw [ih]
    simp [step]

private theorem pad_cons (m : ℕ) (w : Word) :
    List.ofFn (pad (m+1) w) = w.head?.getD false :: List.ofFn (pad m w.tail) := by
  rw [List.ofFn_succ]
  simp [pad, List.head?_eq_getElem?]
  funext i
  simp [pad]

private theorem guess_left (m : ℕ) (S : State) :
    (runOps (List.replicate m Op.guess) S).left =
      (List.ofFn (pad m S.wit)).reverse ++ S.left := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, pad_cons]
    change (runOps (List.replicate m Op.guess) (step S .guess)).left = _
    rw [ih]
    simp [step]

theorem compile_circuit (C : Circuit (n+m) s) :
    ∃ body : List Op, body.length ≤ (n+m+s+1)^2 * 10 ∧
      ∀ (x : Bits n) (w : Word),
        result (((List.ofFn x).map Op.data) ++ List.replicate m Op.guess ++ body) w =
          C.eval (Fin.append x (pad m w)) := by
  refine ⟨body C s, (body_length C le_rfl).trans ?_, fun x w => ?_⟩
  · nlinarith
  · unfold result top
    rw [run_append]
    apply read_final
    apply body_correct _ _ _ _ le_rfl
    rw [run_append, guess_left, data_left, append_bits, List.reverse_append]
    simp [start]

end PvsNP.Tape
