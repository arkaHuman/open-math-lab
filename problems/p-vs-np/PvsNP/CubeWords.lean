import PvsNP.UniversalRegular

/-!
# Equal-width substitutions in the universal comparison program

Each variable chooses one of two equally long data blocks. The loader
pushes the blocks in coordinate order, so the stack to be inspected by
the suffix contains them in reverse order. The suffix checks the one
fixed choice where every coordinate is false.
-/

namespace PvsNP.Universal.Cube

def block (a : Word) : Word := encode (loadBits a)

def pick (a b : Word) (v : Bool) : Word := if v then b else a

def content (a b : Word) {n : ℕ} (x : Fin n → Bool) : Word :=
  (List.ofFn x).reverse.flatMap (pick a b)

def left (a b : Word) {n : ℕ} (x : Fin n → Bool) : Word := block (content a b x)

def right (a : Word) (n : ℕ) : Word :=
  encode (matchBits (content a a (fun _ : Fin n => false)))

variable {a b : Word} {B n : ℕ}

theorem length_block (x : Word) : (block x).length = 4 * x.length := by
  simp [block, length_load]

theorem length_pick (ha : a.length = B) (hb : b.length = B) (v : Bool) :
    (pick a b v).length = B := by
  cases v <;> simp [pick, ha, hb]

theorem content_succ (a b : Word) (x : Fin (n+1) → Bool) :
    content a b x = content a b (fun i : Fin n => x i.succ) ++ pick a b (x 0) := by
  simp [content, List.ofFn_succ]

private theorem load_append (x y : Word) :
    loadBits (x ++ y) = loadBits y ++ loadBits x := by
  induction x with
  | nil => simp [loadBits]
  | cons c x ih => simp [loadBits, ih]

theorem left_succ (a b : Word) (x : Fin (n+1) → Bool) :
    left a b x = block (pick a b (x 0)) ++ left a b (fun i : Fin n => x i.succ) := by
  simp only [left, block, content_succ, load_append, encode_append]

theorem length_content (ha : a.length = B) (hb : b.length = B) (x : Fin n → Bool) :
    (content a b x).length = n * B := by
  induction n with
  | zero => simp [content]
  | succ n ih =>
    rw [content_succ, List.length_append, ih, length_pick ha hb, Nat.succ_mul]

theorem length_left (ha : a.length = B) (hb : b.length = B) (x : Fin n → Bool) :
    (left a b x).length = 4 * (n * B) := by
  rw [left, length_block, length_content ha hb]

theorem length_right (ha : a.length = B) (n : ℕ) :
    (right a n).length = 8 * (n * B) + 4 := by
  rw [right, length_encode, length_match, length_content ha ha]
  omega

private theorem content_false (a b : Word) (n : ℕ) :
    content a b (fun _ : Fin n => false) = content a a (fun _ : Fin n => false) := by
  induction n with
  | zero => simp [content]
  | succ n ih => rw [content_succ, content_succ, ih]; rfl

theorem content_inj (ha : a.length = B) (hb : b.length = B) (hne : a ≠ b) :
    Function.Injective (content a b (n := n)) := by
  induction n with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    rw [content_succ a b x, content_succ a b y] at h
    obtain ⟨ht,hh⟩ := List.append_inj h
      ((length_content ha hb _).trans (length_content ha hb _).symm)
    have hp : Function.Injective (pick a b) := by
      intro u v e
      cases u <;> cases v <;> simp [pick, hne, Ne.symm hne] at *
    funext i
    exact Fin.cases (hp hh) (fun j => congrFun (ih ht) j) i

/-- Any chosen input can serve as the target of the comparison.
The suffix used in `accepts` below fixes the target to all false. -/
theorem compare_iff (ha : a.length = B) (hb : b.length = B) (hne : a ≠ b)
    (x y : Fin n → Bool) (w : Word) (t : ℕ) (ht : 3*(n*B)+2 ≤ t) :
    Runner.verifier.AcceptsInTime
      (left a b x ++ encode (matchBits (content a b y))) w t ↔ x = y := by
  rw [left, block, ← encode_append]
  have he := accepts_compare (content a b x) (content a b y) w
    ((length_content ha hb _).trans (length_content ha hb _).symm) t
    (by rwa [length_content ha hb])
  exact he.trans (content_inj ha hb hne).eq_iff

theorem accepts (ha : a.length = B) (hb : b.length = B) (hne : a ≠ b)
    (x : Fin n → Bool) (w : Word) (t : ℕ) (ht : 3*(n*B)+2 ≤ t) :
    Runner.verifier.AcceptsInTime (left a b x ++ right a n) w t ↔ x = fun _ => false := by
  rw [right, ← content_false a b]
  exact compare_iff ha hb hne x _ w t ht

theorem left_inj (ha : a.length = B) (hb : b.length = B) (hne : a ≠ b) :
    Function.Injective (left a b (n := n)) := by
  intro x y h
  apply (compare_iff ha hb hne x y [] _ le_rfl).mp
  rw [h]
  exact (compare_iff ha hb hne y y [] _ le_rfl).mpr rfl


/-- The coordinate and its decoding function are fixed before the
assignment is chosen. The function may be constant. -/
theorem coordinate (ha : a.length = B) (hb : b.length = B)
    (i : ℕ) (hi : i < 4*(n*B)) :
    ∃ j : Fin n, ∃ f : Bool → Bool, ∀ x : Fin n → Bool,
      (left a b x)[i]? = some (f (x j)) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have hw (v : Bool) : (block (pick a b v)).length = 4*B := by
      rw [length_block, length_pick ha hb]
    by_cases h : i < 4*B
    · have hlt (v : Bool) : i < (block (pick a b v)).length := by rwa [hw]
      refine ⟨0, fun v => (block (pick a b v))[i]'(hlt v), fun x => ?_⟩
      rw [left_succ, List.getElem?_append_left (hlt _), List.getElem?_eq_getElem (hlt _)]
    · rw [Nat.succ_mul n B] at hi
      obtain ⟨j, f, hf⟩ := ih (i - 4*B) (by omega)
      refine ⟨j.succ, f, fun x => ?_⟩
      rw [left_succ, List.getElem?_append_right (by rw [hw]; omega), hw]
      exact hf (fun j => x j.succ)

/-- A relation respecting concatenation lifts from the two available
blocks to every pair of assignments. -/
theorem substitute (C : Word → Word → Prop) (hr : ∀ x, C x x)
    (hs : ∀ {x y}, C x y → C y x)
    (hc : ∀ {x y z w}, C x y → C z w → C (x ++ z) (y ++ w))
    (hab : C (block a) (block b)) (x y : Fin n → Bool) :
    C (left a b x) (left a b y) := by
  induction n with
  | zero =>
    have he : x = y := funext fun i => Fin.elim0 i
    rw [he]
    exact hr _
  | succ n ih =>
    rw [left_succ a b x, left_succ a b y]
    apply hc _ (ih _ _)
    cases x 0 <;> cases y 0
    · exact hr _
    · exact hab
    · exact hs hab
    · exact hr _

/-- The automaton may start in any state when it enters the variable
part of the program. -/
theorem dfa {σ : Type} (M : DFA Bool σ)
    (h : ∀ q, M.evalFrom q (block a) = M.evalFrom q (block b))
    (x y : Fin n → Bool) (q : σ) :
    M.evalFrom q (left a b x) = M.evalFrom q (left a b y) := by
  refine substitute (fun u v => ∀ s, M.evalFrom s u = M.evalFrom s v)
    (fun _ _ => rfl) (fun e s => (e s).symm) ?_ h x y q
  intro u v z w e e' s
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, e, e']

end PvsNP.Universal.Cube
