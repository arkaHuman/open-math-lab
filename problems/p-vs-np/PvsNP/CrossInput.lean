import PvsNP.UniformDiagonal

/-!
# Crossing inputs with identical read tables

Control sees the second component only through table lookups. The first
component may still be reported at halt. Run two original inputs and
a mixed input in parallel: their registers and labels stay identical,
and each mixed stack location agrees with one of the other two cells
at that same location. This covers timeouts and invalid program labels.
-/

namespace PvsNP.UniformDiagonal
namespace Cross

private inductive Mix : List Cell → List Cell → List Cell → Prop
  | nil : Mix [] [] []
  | cons {a b c : Cell} {s t u : List Cell}
      (ab : ∀ i, lookup a.2 i [] = lookup b.2 i [])
      (ac : ∀ i, lookup a.2 i [] = lookup c.2 i [])
      (pick : c = a ∨ c = b) (rest : Mix s t u) : Mix (a::s) (b::t) (c::u)

private theorem Mix.append {a b c x y z : List Cell} (h : Mix a b c) (r : Mix x y z) :
    Mix (a ++ x) (b ++ y) (c ++ z) := by
  induction h with
  | nil => exact r
  | cons ab ac pick _ ih => exact .cons ab ac pick ih

private theorem Mix.tail {a b c : List Cell} (h : Mix a b c) :
    Mix a.tail b.tail c.tail := by
  cases h with
  | nil => exact .nil
  | cons _ _ _ r => exact r

private theorem Mix.read {a b c : List Cell} (h : Mix a b c)
    (i : ℕ) (e : List ℕ) (v : ℕ) :
    readReg i e v a = readReg i e v b ∧ readReg i e v a = readReg i e v c := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons ab ac _ _ => simp [readReg, ← ab, ← ac]

private def Mem (S T U : Memory) : Prop := ∀ k, Mix (S k) (T k) (U k)

private theorem Mem.set {S T U : Memory} (h : Mem S T U) (k : ℕ)
    {a b c : List Cell} (hs : Mix a b c) :
    Mem (Function.update S k a) (Function.update T k b) (Function.update U k c) := by
  intro j
  by_cases e : j = k
  · subst j
    simpa using hs
  · simpa [e] using h j

private def Sync (s t u : State) : Prop :=
  s.label = t.label ∧ s.label = u.label ∧ s.reg = t.reg ∧ s.reg = u.reg ∧ Mem s.mem t.mem u.mem

private theorem exec (q : Cmd) (v : ℕ) {S T U : Memory} (h : Mem S T U) :
    Sync (q.exec v S) (q.exec v T) (q.exec v U) := by
  induction q generalizing v S T U with
  | push k xs q ih =>
    exact ih v (h.set k (.cons (fun _ => rfl) (fun _ => rfl) (.inl rfl) (h k)))
  | read rm k i e q ih =>
    obtain ⟨ht, hu⟩ := (h k).read i e v
    simp only [Cmd.exec, ← ht, ← hu]
    cases rm
    · exact ih _ h
    · exact ih _ (h.set k (h k).tail)
  | load xs q ih => exact ih _ h
  | branch xs y n iy ino =>
    simp only [Cmd.exec]
    cases lookup xs v false
    · exact ino _ h
    · exact iy _ h
  | goto xs | halt => exact ⟨rfl, rfl, rfl, rfl, h⟩

private theorem out (p : Program) {s t u : State} (h : Mem s.mem t.mem u.mem) :
    p.result u = p.result s ∨ p.result u = p.result t := by
  unfold Program.result
  have hm := h p.output
  generalize s.mem p.output = a, t.mem p.output = b, u.mem p.output = c at hm ⊢
  cases hm with
  | nil => exact .inl rfl
  | cons _ _ pick _ => rcases pick with rfl | rfl <;> simp

private theorem run (p : Program) (n : ℕ) {s t u : State} (h : Sync s t u) :
    p.run n u = p.run n s ∨ p.run n u = p.run n t := by
  induction n generalizing s t u with
  | zero =>
    obtain ⟨ht, hu, _, _, hm⟩ := h
    simp only [Program.run, ← ht, ← hu]
    rcases out p hm with he | he
    · exact .inl (by rw [he])
    · exact .inr (by rw [he])
  | succ n ih =>
    obtain ⟨ht, hu, rt, ru, hm⟩ := h
    simp only [Program.run, ← ht, ← hu, ← rt, ← ru]
    cases s.label with
    | none => exact out p hm
    | some l => exact ih (exec _ _ hm)

private theorem inputs (a : Cell × Cell) (ha : ∀ i, lookup a.1.2 i [] = lookup a.2.2 i [])
    (x y : Word)
    (h : x.length = y.length) :
    Mix (x.map (bit a)) (y.map (bit a)) (x.map (bit a)) ∧
    Mix (x.map (bit a)) (y.map (bit a)) (y.map (bit a)) := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := by simpa using h.symm
    subst y
    exact ⟨.nil, .nil⟩
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      have e : ∀ i, lookup (bit a b).2 i [] = lookup (bit a c).2 i [] := by
        intro i
        cases b <;> cases c <;> simp [bit, ha]
      obtain ⟨hl, hr⟩ := ih y (Nat.succ.inj h)
      exact ⟨.cons e (fun _ => rfl) (.inl rfl) hl, .cons e e (.inr rfl) hr⟩

end Cross

open Cross

/-- At the same clock, the crossed answer agrees with one of the two
original answers. Neither program validity nor termination is required. -/
theorem cross_choice (d : DCode)
    (h : ∀ i, lookup d.1.inputBits.1.2 i [] = lookup d.1.inputBits.2.2 i [])
    (u v x y : Word) (hu : u.length = v.length) (hx : x.length = y.length) :
    testD d (u ++ y) = testD d (u ++ x) ∨ testD d (u ++ y) = testD d (v ++ y) := by
  simp only [testD, Program.accepts, List.length_append, hu, hx]
  refine Cross.run _ _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [Program.init, List.map_append, List.map_nil]
  have hm : Mem (fun _ => []) (fun _ => []) (fun _ => []) := fun _ => .nil
  exact (hm.set d.1.witness .nil).set d.1.input
    (((inputs _ h u v hu).1).append (inputs _ h x y hx).2)

theorem cross_input (d : DCode)
    (h : ∀ i, lookup d.1.inputBits.1.2 i [] = lookup d.1.inputBits.2.2 i [])
    (u v x y : Word) (hu : u.length = v.length) (hx : x.length = y.length)
    (he : testD d (u ++ x) = testD d (v ++ y)) :
    testD d (u ++ x) = testD d (u ++ y) := by
  rcases cross_choice d h u v x y hu hx with e | e
  · exact e.symm
  · exact he.trans e.symm

end PvsNP.UniformDiagonal

#print axioms PvsNP.UniformDiagonal.cross_input
