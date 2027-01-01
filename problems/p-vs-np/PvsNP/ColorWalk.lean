import PvsNP.PolyIterate
import PvsNP.AdviceOutput

/-!
# From linearly many labels to two Boolean observations

For a length-preserving transformation, follow strict decreases of an
integer label and record the parity of their number. The walk stabilizes
within the initial label. The parity flips along each decreasing edge.
Applying the same construction to the reversed labels covers increases.
-/

namespace PvsNP.Coloring
open UniformDiagonal

def first : Lang := {w | w.head? = some true}

theorem first_inP : InP first := by
  have hv : Visible first 1 := by intro x; cases x <;> rfl
  obtain ⟨M,hM⟩ := hv.oneStep
  exact ⟨M,1,hM⟩

theorem tail_poly : PolyTime (List.tail : Word → Word) := by
  refine ⟨transducer (.pop () (fun v _ => v) .halt),1,fun x => ?_⟩
  refine ⟨1,by simp,⟨none,none,fun _ => x.tail⟩,?_,rfl,(List.map_id _).symm⟩
  rw [transducer_init]
  rfl

variable (f : Word → Word) (c : Word → ℕ)

def shade : ℕ → Word → Bool
  | 0, _ => false
  | t+1, x => if c (f x) < c x then !shade t (f x) else false

theorem stable (t : ℕ) (x : Word) (hx : c x ≤ t) :
    shade f c (t+1) x = shade f c t x := by
  induction t generalizing x with
  | zero => simp [shade,show ¬ c (f x) < c x by omega]
  | succ t ih =>
    by_cases h : c (f x) < c x
    · rw [shade,ite_eq_left h,ih _ (by omega),shade,ite_eq_left h]
    · simp [shade,h]

def parity : Lang := {x | shade f c (2*(x.length+1)) x = true}

theorem separates (hl : ∀ x, (f x).length = x.length) (hb : ∀ x, c x ≤ 2*x.length+1)
    (x : Word) (h : c (f x) < c x) : ¬ (x ∈ parity f c ↔ f x ∈ parity f c) := by
  have he := stable f c (2*(x.length+1)) x (by have := hb x; omega)
  rw [shade,ite_eq_left h] at he
  simp only [parity,Set.mem_ofPred_eq,hl x,← he]
  cases shade f c (2*(x.length+1)) (f x) <;> simp

def step (w : Word) : Word :=
  if c (f w.tail) < c w.tail then
    if w.head? = some true then false :: f w.tail else true :: f w.tail
  else w

theorem iter_length (hl : ∀ x, (f x).length = x.length) (w : Word) (t : ℕ) :
    ((step f c)^[t] w).length ≤ w.length+t := by
  have h (u : Word) : (step f c u).length ≤ u.length+1 := by
    unfold step
    split
    · split <;> simp [hl]
    · omega
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans (Nat.succ_le_succ ih)

theorem iter_bit (t : ℕ) (b : Bool) (x : Word) :
    ((step f c)^[t] (b::x)).head? = some (if b then !shade f c t x else shade f c t x) := by
  induction t generalizing b x with
  | zero => cases b <;> rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : c (f x) < c x
    · cases b <;> simp only [step,List.tail_cons,List.head?_cons,h,↓reduceIte,
        Option.some.injEq,Bool.false_eq_true,ih,shade,Bool.not_not]
    · have he : step f c (b::x) = b::x := by simp [step,h]
      rw [he,Function.iterate_fixed he]
      cases b <;> simp [shade,h]

end PvsNP.Coloring
