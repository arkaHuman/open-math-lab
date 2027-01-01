import PvsNP.ColorWalk
import PvsNP.PolyBranch
import PvsNP.WordCompare

/-! # Computing the two parity observations on stack machines -/

namespace PvsNP.Coloring
open UniformDiagonal

theorem parity_inP {f : Word → Word} (hf : PolyTime f) (hl : ∀ x, (f x).length = x.length)
    (c : Word → ℕ) (ha : InP {x | c (f x) < c x}) : InP (parity f c) := by
  classical
  let D := {w : Word | c (f w.tail) < c w.tail}
  have hd : InP D := Reduces.inP ⟨List.tail,tail_poly,fun _ => Iff.rfl⟩ ha
  have move := first_inP.branch ((polyTime_prepend [false]).comp (hf.comp tail_poly))
    ((polyTime_prepend [true]).comp (hf.comp tail_poly))
  have hs : PolyTime (step f c) := by
    convert hd.branch move polyTime_id using 1
    funext w
    by_cases h : c (f w.tail) < c w.tail <;> by_cases h' : w.head? = some true <;>
      simp [D,first,step,h,h']
  have hbound := hs.iterate_bounded (2*Polynomial.X) Polynomial.X
    (fun x i => by simpa only [Polynomial.eval_X] using iter_length f c hl x i)
  refine Reduces.inP ⟨_,hbound.comp (polyTime_prepend [false]),fun x => ?_⟩ first_inP
  simp only [Function.comp_apply,List.singleton_append,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,List.length_cons,first,Set.mem_ofPred_eq,iter_bit,parity]
  simp

/-- One test follows decreasing labels. The other follows increases
by subtracting the label from a length-dependent upper bound. -/
theorem tests_of_labels {f : Word → Word} (hf : PolyTime f) (hl : ∀ x, (f x).length = x.length)
    (c : Word → ℕ) (hb : ∀ x, c x ≤ 2*x.length+1) (he : ∀ x, x ≠ f x → c x ≠ c (f x))
    (hc : PolyTime (fun x => List.replicate (c x) true)) :
    ∃ A B : Lang, InP A ∧ InP B ∧ ∀ x, x ≠ f x →
      ¬ ((x ∈ A ↔ f x ∈ A) ∧ (x ∈ B ↔ f x ∈ B)) := by
  let d := fun x : Word => 2*x.length+1 - c x
  have hb' (x : Word) : d x ≤ 2*x.length+1 := Nat.sub_le _ _
  have ha : InP {x | c (f x) < c x} := by
    simpa only [Function.comp_apply,List.length_replicate] using (hc.comp hf).length_lt hc
  have ib : InP {x | c x < c (f x)} := by
    simpa only [Function.comp_apply,List.length_replicate] using hc.length_lt (hc.comp hf)
  have flip (x : Word) : d (f x) < d x ↔ c x < c (f x) := by
    have h₁ := hb x
    have h₂ := hb (f x)
    rw [hl] at h₂
    unfold d
    rw [hl]
    omega
  have hd : InP {x | d (f x) < d x} := by simpa only [flip] using ib
  refine ⟨parity f c,parity f d,parity_inP hf hl c ha,parity_inP hf hl d hd,fun x hx h => ?_⟩
  rcases lt_or_gt_of_ne (he _ hx) with hlt|hlt
  · exact separates f d hl hb' x ((flip x).mpr hlt) h.2
  · exact separates f c hl hb x hlt h.1

end PvsNP.Coloring
