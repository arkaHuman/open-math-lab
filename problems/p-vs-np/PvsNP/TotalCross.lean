import PvsNP.TotalTest
import PvsNP.FieldBound
import PvsNP.CrossChallenge

/-!
# Crossing inputs in the total enumeration

A realized program may clip large indices or map several raw stack
numbers to a single physical stack. We therefore compare the three runs
on the physical stacks directly. Until the final report, each stack
location has identical read tables, and its mixed value comes from one
of the two original runs.
-/

open Turing
namespace PvsNP.TotalTest
open UniformDiagonal ProgramSound VerifierCode FiniteChallenge Universal.Slice

private def Rows (a b : Cell) : Prop := ∀ i, lookup a.2 i [] = lookup b.2 i []

private inductive Mix {α : Type} (u : α → Cell) : List α → List α → List α → Prop
  | nil : Mix u [] [] []
  | cons {a b c : α} {S T U : List α}
      (ab : Rows (u a) (u b)) (ac : Rows (u a) (u c))
      (pick : c = a ∨ c = b) (tail : Mix u S T U) :
      Mix u (a::S) (b::T) (c::U)

section

variable {α : Type} {u : α → Cell} {S T U : List α}

private theorem Mix.tail (h : Mix u S T U) : Mix u S.tail T.tail U.tail := by
  cases h with
  | nil => exact .nil
  | cons _ _ _ ht => exact ht

private theorem Mix.append {A B C : List α} (h : Mix u S T U) (hr : Mix u A B C) :
    Mix u (S ++ A) (T ++ B) (U ++ C) := by
  induction h with
  | nil => exact hr
  | cons ab ac pick _ ih => exact .cons ab ac pick ih

private theorem Mix.read (h : Mix u S T U) (i : ℕ) (e : List ℕ) (v : ℕ) :
    readReg i e v (S.head?.map u).toList = readReg i e v (T.head?.map u).toList ∧
    readReg i e v (S.head?.map u).toList = readReg i e v (U.head?.map u).toList := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons ab ac _ _ => simp [readReg, ← ab i, ← ac i]

private theorem Mix.head (h : Mix u S T U) :
    U.head? = S.head? ∨ U.head? = T.head? := by
  cases h with
  | nil => exact .inl rfl
  | cons _ _ pick _ => rcases pick with rfl | rfl <;> simp

end

variable {b : ℕ} {p : Program}

private def Aligned (p : Program) (S T U : Stacks b) : Prop :=
  ∀ k, Mix (unpack p k) (S k) (T k) (U k)

private theorem Aligned.set {S T U : Stacks b} (h : Aligned p S T U) (k : K b)
    {a c d : List (A k)} (he : Mix (unpack p k) a c d) :
    Aligned p (Function.update S k a) (Function.update T k c) (Function.update U k d) := by
  intro j
  by_cases hj : j = k
  · subst j; simpa using he
  · simpa [hj] using h j

private def Sync (p : Program) (a c d : Conf b) : Prop :=
  ∃ (l : Labels b) (v : Reg b) (S T U : Stacks b),
    a = ⟨some l, v, S⟩ ∧ c = ⟨some l, v, T⟩ ∧ d = ⟨some l, v, U⟩ ∧ Aligned p S T U

private theorem translated (q : Cmd) (v : Reg b) {S T U : Stacks b} (h : Aligned p S T U) :
    Sync p (TM2.stepAux (translate p b q) v S)
      (TM2.stepAux (translate p b q) v T) (TM2.stepAux (translate p b q) v U) := by
  induction q generalizing v S T U with
  | push k xs q ih =>
    exact ih v (h.set (key p b k) (.cons (fun _ => rfl) (fun _ => rfl) (.inl rfl) (h _)))
  | read rm k i e q ih =>
    obtain ⟨ht, hu⟩ := (h (key p b k)).read i e v.1.val
    cases rm
    · simp only [translate, Bool.false_eq_true, ↓reduceIte, TM2.stepAux, ← ht, ← hu]
      exact ih _ h
    · simp only [translate, ↓reduceIte, TM2.stepAux, ← ht, ← hu]
      exact ih _ (h.set _ (h _).tail)
  | load xs q ih => exact ih _ h
  | branch xs y n iy ino =>
    simp only [translate, TM2.stepAux]
    cases lookup xs v.1.val false
    · exact ino _ h
    · exact iy _ h
  | goto xs | halt => exact ⟨_, _, S, T, U, rfl, rfl, rfl, h⟩

private def acceptsAt (p : Program) (b : ℕ) (s : Conf b) (t : ℕ) : Prop :=
  acceptsBy (execute p b) (.inl false) (Equiv.refl Bool) s t

private theorem report (r : Option Bool) (v : Reg b) (S : Stacks b) (t : ℕ) :
    acceptsAt p b ⟨some (.inl r), v, S⟩ (t+1) ↔
      (((S (key p b p.output)).head?.map (unpack p _)).map Prod.fst).getD false = true := by
  simp only [acceptsAt, acceptsBy_succ, execute, TM2.stepAux, acceptsBy_halt,
    Function.update_self, List.head?_cons, Option.some.injEq]
  rfl

private theorem sync_run (t : ℕ) {a c d : Conf b} (h : Sync p a c d) :
    (acceptsAt p b d t ↔ acceptsAt p b a t) ∨
    (acceptsAt p b d t ↔ acceptsAt p b c t) := by
  induction t generalizing a c d with
  | zero =>
    obtain ⟨l, v, S, T, U, rfl, rfl, rfl, _⟩ := h
    simp [acceptsAt, acceptsBy, runP]
  | succ t ih =>
    obtain ⟨l, v, S, T, U, rfl, rfl, rfl, hm⟩ := h
    cases l with
    | inl r =>
      simp only [report]
      rcases (hm (key p b p.output)).head with he | he
      · exact .inl (by rw [he])
      · exact .inr (by rw [he])
    | inr l =>
      simp only [acceptsAt, acceptsBy_succ, execute]
      exact ih (translated _ v hm)

private theorem inputs (a : Cell × Cell) (h : Rows a.1 a.2)
    (x y : Word) (he : x.length = y.length) :
    Mix (bit a) x y x ∧ Mix (bit a) x y y := by
  induction x generalizing y with
  | nil =>
    have e : y = [] := by simpa using he.symm
    subst y
    exact ⟨.nil, .nil⟩
  | cons b x ih =>
    cases y with
    | nil => simp at he
    | cons c y =>
      have e : Rows (bit a b) (bit a c) := by
        intro i
        cases b <;> cases c <;> simp [bit, h i]
      obtain ⟨hl, hr⟩ := ih y (Nat.succ.inj he)
      exact ⟨.cons e (fun _ => rfl) (.inl rfl) hl, .cons e e (.inr rfl) hr⟩

private theorem init_sync (p : Program) (b : ℕ) (h : Rows p.inputBits.1 p.inputBits.2)
    (u v x y : Word) (hu : u.length = v.length) (hx : x.length = y.length) :
    Sync p ((realize p b).init (u ++ x) []) ((realize p b).init (v ++ y) [])
      ((realize p b).init (u ++ y) []) := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, ?_⟩
  have h₀ : Aligned (b := b) p (fun _ => []) (fun _ => []) (fun _ => []) := fun _ => .nil
  have hm : Mix (bit p.inputBits) (u ++ x) (v ++ y) (u ++ y) :=
    ((inputs _ h u v hu).1).append (inputs _ h x y hx).2
  change Aligned p
    (Function.update (Function.update (fun _ => []) (.inl true) []) (.inl false) ((u++x).map id))
    (Function.update (Function.update (fun _ => []) (.inl true) []) (.inl false) ((v++y).map id))
    (Function.update (Function.update (fun _ => []) (.inl true) []) (.inl false) ((u++y).map id))
  simp only [List.map_id]
  exact (h₀.set (.inl true) .nil).set (.inl false) hm

theorem cross_run (d : TotalTest.Code)
    (h : ∀ i, lookup d.1.1.inputBits.1.2 i [] = lookup d.1.1.inputBits.2.2 i []) :
    Crosses (TotalTest.run d) := by
  intro u v x y hu hx he
  have hspec (z : Word) : TotalTest.run d z = true ↔
      acceptsAt d.1.1 d.2 ((realize d.1.1 d.2).init z []) (ticks d.1.2 z.length + 1) := by
    rw [TotalTest.run, VerifierCode.accepts_iff]
    simp only [Verifier.AcceptsInTime, run_eq_runP]
    rfl
  apply Bool.eq_iff_iff.mpr
  have hxy := iff_of_eq (congrArg (· = true) he)
  simp only [hspec, List.length_append, hu, hx] at hxy ⊢
  rcases sync_run (ticks d.1.2 (v.length + y.length) + 1)
    (init_sync d.1.1 d.2 h u v x y hu hx) with ha | hb
  · exact ha.symm
  · exact hxy.trans hb.symm

/-- The finite-control bound is the second half of the code. Only
the first half has to lie below the input-table threshold. -/
theorem cross_of_unpair {j : ℕ} (hj : j.unpair.1 < fieldBound) : Crosses (answer j) := by
  unfold answer
  cases hd : (Encodable.decode j : Option TotalTest.Code) with
  | none => exact fun _ _ _ _ _ _ _ => rfl
  | some d =>
    rw [Encodable.decode_prod_val] at hd
    obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨b, _, he⟩ := Option.map_eq_some_iff.mp hm
    cases he
    exact cross_run (a, b) (field_bound hj ha)

theorem cross_below {j : ℕ} (hj : j < fieldBound) : Crosses (answer j) :=
  cross_of_unpair ((Nat.unpair_left_le j).trans_lt hj)

theorem cross_below_pair {j : ℕ} (hj : j < Nat.pair fieldBound 0) : Crosses (answer j) := by
  apply cross_of_unpair
  by_contra! he
  have hl : StrictMono fun n => Nat.pair n 0 := fun _ _ h => Nat.pair_lt_pair_left _ h
  have hr : StrictMono (Nat.pair j.unpair.1) := fun _ _ h => Nat.pair_lt_pair_right _ h
  exact hj.not_ge ((hl.monotone he).trans
    ((hr.monotone (Nat.zero_le _)).trans (Nat.pair_unpair j).le))

end PvsNP.TotalTest

#print axioms PvsNP.TotalTest.cross_below
#print axioms PvsNP.TotalTest.cross_below_pair
