import PvsNP.AdviceOutput

/-!
# Building a witness from suffixes

A word w of length at most n has a code of length exactly n+1. Prepend
a true bit and as many false bits as necessary. Reading past that unary
header gives w. Thus a full search tree of depth n+1 suffices even if
the verifier distinguishes the end of a witness from every bit.

The search builds a suffix p, initially empty. Its question asks whether
a valid code can end in true :: p. A negative answer forces the other bit
whenever there is a valid code ending in p. Unused iterations do nothing.
-/

namespace PvsNP.Advice
open UniformDiagonal

def Extends (V : Verifier) (x p : Word) : Prop :=
  ∃ z : Word, z.length + p.length ≤ x.length ∧
    V.AcceptsInTime x (strip (z ++ (true :: p))) (2*x.length)

def Feasible (V : Verifier) (x p : Word) : Prop :=
  ∃ z : Word, z.length + p.length = x.length+1 ∧
    V.AcceptsInTime x (strip (z ++ p)) (2*x.length)

theorem initial {V : Verifier} {x w : Word} (hw : w.length ≤ x.length)
    (ha : V.AcceptsInTime x w (2*x.length)) : Feasible V x [] := by
  refine ⟨header (x.length-w.length) w,?_,?_⟩
  · simp [header]; omega
  · simpa using ha

theorem strip_zeros (i : ℕ) (s : Word) :
    strip (List.replicate i false ++ s) = strip s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem feasible_true (V : Verifier) (x p : Word) :
    Feasible V x (true :: p) ↔ Extends V x p := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,by rw [List.length_cons] at hz; omega,h⟩
  · rintro ⟨z,hz,h⟩
    refine ⟨List.replicate (x.length - (z.length + p.length)) false ++ z,?_,?_⟩
    · rw [List.length_append,List.length_replicate,List.length_cons]; omega
    · rwa [List.append_assoc,strip_zeros]

theorem feasible_next {V : Verifier} {x p : Word} (h : Feasible V x p)
    (hp : p.length ≤ x.length) (b : Bool) (he : b = true ↔ Extends V x p) :
    Feasible V x (b :: p) := by
  cases b
  · obtain ⟨z,hz,ha⟩ := h
    cases z using List.reverseRecOn with
    | nil => simp at hz; omega
    | append_singleton z b =>
      rw [List.length_append,List.length_singleton] at hz
      rw [List.append_assoc,List.singleton_append] at ha
      have hs : Feasible V x (b :: p) :=
        ⟨z,by rw [List.length_cons]; omega,ha⟩
      cases b
      · exact hs
      · exact (Bool.false_ne_true (he.mpr ((feasible_true _ _ _).mp hs))).elim
  · exact (feasible_true _ _ _).mpr (he.mp rfl)

theorem iterate_search (V : Verifier) (x : Word) (f : Word → Bool) (g : Word → Word)
    (hstep : ∀ p : Word, p.length < x.length+1 →
      g (query x p) = query x (f (query x p) :: p))
    (hdone : ∀ p : Word, p.length = x.length+1 → g (query x p) = query x p)
    (hpred : ∀ p : Word, p.length ≤ x.length → (f (query x p) = true ↔ Extends V x p))
    (h : Feasible V x []) (i : ℕ) :
    ∃ p : Word, p.length = min i (x.length+1) ∧
      (g^[i]) (query x []) = query x p ∧ Feasible V x p := by
  induction i with
  | zero => exact ⟨[],rfl,rfl,h⟩
  | succ i ih =>
    obtain ⟨p,hp,hr,ha⟩ := ih
    rw [Function.iterate_succ_apply',hr]
    by_cases he : p.length = x.length+1
    · exact ⟨p,by omega,hdone p he,ha⟩
    · exact ⟨_,by rw [List.length_cons]; omega,hstep p (by omega),
        feasible_next ha (by omega) _ (hpred p (by omega))⟩

theorem feasible_end {V : Verifier} {x p : Word} (hp : p.length = x.length+1)
    (h : Feasible V x p) : V.AcceptsInTime x (strip p) (2*x.length) := by
  obtain ⟨z,hz,ha⟩ := h
  have he : z = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [he,List.nil_append] using ha

end PvsNP.Advice
