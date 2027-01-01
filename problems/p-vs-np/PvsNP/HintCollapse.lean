import PvsNP.HintSearch
import PvsNP.AdviceVerifier
import PvsNP.AdviceMenu
import PvsNP.UnarySearch

/-!
# Polynomially many guesses for a length-dependent hint

The hint consists of a finite index and a natural number with a polynomial
bound. Its description in binary would use logarithmically many bits.
The algorithm can enumerate all possibilities in polynomial time. No
effective selection of a correct hint is assumed.
-/

namespace PvsNP.Advice
open Padding.Unary UniformDiagonal FiniteChallenge

def Hints (L : Lang) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : I → Lang) (r : Polynomial ℕ),
    (∀ j, InP (A j)) ∧ ∀ n : ℕ, ∃ (j : I) (i : ℕ), i ≤ r.eval n ∧
      ∀ x : Word, x.length = n → (block i x ∈ A j ↔ x ∈ L)

theorem Hints.collapse (H : ∀ L : Lang, InNP L → Hints L) : P = NP := by
  apply p_eq_np_iff.mpr
  rintro L ⟨V,p,q,hV⟩
  let W := Padding.checked V
  obtain ⟨B,hB,hQ⟩ := extension W
  obtain ⟨I,hI,A,r,hA,hs⟩ := H B hB
  choose f hf hc using fun j => hinted_search W (hA j)
  let pad := fun x : Word => Padding.pack x (p.eval x.length) (q.eval x.length)
  let u := fun t : Word => (cut t).2
  let input := fun t : Word => block (cut t).1 (pad (u t))
  have hi : PolyTime input := restore_poly ((Padding.compute p q).comp cut_poly)
  let valid := fun j : I => {t : Word | u t ∈ V.atWord p q (f j (input t))}
  have hv (j : I) : InP (valid j) := V.inP_proposed_on p q cut_poly ((hf j).comp hi)
  let budget := r.comp (3*(p+q+Polynomial.X+2)+4)
  have hb (x : Word) : budget.eval x.length = r.eval (3*(pad x).length+4) := by
    simp only [budget,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X,pad,Padding.length_pack]
  let accepts := fun j => {x : Word | ∃ i ≤ budget.eval x.length, block i x ∈ valid j}
  have ha (j : I) : InP (accepts j) := (hv j).exists_unary budget
  have he : L = {x | ∃ j ∈ Finset.univ, x ∈ accepts j} := by
    ext x
    let y := pad x
    have ok (j : I) (i : ℕ) : block i x ∈ valid j ↔ x ∈ V.atWord p q (f j (block i y)) := by
      simp only [valid,u,input,Set.mem_ofPred_eq,cut_block,y]
    constructor
    · intro hx
      have ht : 2*p.eval x.length+2*q.eval x.length+3 ≤ 2*y.length := by
        unfold y pad
        rw [Padding.length_pack]
        omega
      have halts (w : Word) (t : ℕ) (hw : W.AcceptsInTime y w t) :
          W.AcceptsInTime y w (2*y.length) :=
        (Padding.checked_iff V x w _ _ _ ht).mpr (Padding.checked_sound V x w _ _ t hw)
      obtain ⟨j,i,hle,hans⟩ := hs (3*y.length+4)
      have hpred (v : Word) (hv : v.length ≤ y.length) :
          block i (query y v) ∈ A j ↔ Extends W y v :=
        (hans _ (query_length y v (by omega))).trans (hQ y v hv halts)
      have hy : y ∈ Padding.language V := (Padding.pack_iff V x _ _).mpr ((hV x).mp hx)
      have hh := hc j y i hpred hy
      refine ⟨j,Finset.mem_univ _,i,by rw [hb]; exact hle,(ok _ _).mpr ?_⟩
      exact Padding.checked_sound V x _ _ _ _ hh
    · rintro ⟨j,_,i,_,hv⟩
      exact (hV x).mpr ⟨_,(ok j i).mp hv⟩
  rw [he]
  exact inP_any _ _ ha

/-- A table at one length in every polynomial window gives a bounded
hint. The table index selects the classifier and the number supplies
the additional time padding of the fixed program. -/
theorem hints_of_windows {k b : ℕ} {p : Polynomial ℕ}
    (h : ∀ n ≥ b, ∃ m, n ≤ m ∧ m ≤ p.eval n ∧ ¬ Mixed Universal.fixed k m)
    (L : Lang) (hL : InNP L) : Hints L := by
  obtain ⟨f,ht,hl,hr⟩ := Universal.pad_map hL
  obtain ⟨I,hI,A,ha,hA⟩ := tables Universal.fixed k
  let g := fun t : Word => List.replicate (cut t).1 true ++ f (cut t).2
  have hg : PolyTime g := extend_poly (ht.comp cut_poly)
  let D := fun j => {t | g t ∈ A j}
  have hd (j : I) : InP (D j) := Reduces.inP ⟨g,hg,fun _ => Iff.rfl⟩ (ha j)
  obtain ⟨M,q,hq⟩ := ht
  let r := p.comp (Polynomial.X + Polynomial.C (pushBound M.tm) * q + Polynomial.C b)
  refine ⟨I,hI,D,r,hd,fun n => ?_⟩
  let z := List.replicate n false
  have hz : z.length = n := List.length_replicate
  obtain ⟨m,hm,hb,he⟩ := h ((f z).length+b) (by omega)
  obtain ⟨j,hj⟩ := hA m he
  refine ⟨j,m-(f z).length,?_,fun x hx => ?_⟩
  · have hle := hq.length_le z
    rw [hz] at hle
    simp only [r,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]
    exact (Nat.sub_le _ _).trans (hb.trans (poly_eval_mono _ (by omega)))
  · have heq : (f x).length = (f z).length := hl x z (hx.trans hz.symm)
    simp only [D,Set.mem_ofPred_eq,g,cut_block]
    refine (hj _ ?_).trans (hr _ _)
    rw [List.length_append,List.length_replicate,heq]
    omega

end PvsNP.Advice
