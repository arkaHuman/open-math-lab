import PvsNP.TagTape
import PvsNP.TagAvoidance
import PvsNP.DoubleHints

/-!
# Simultaneous collisions for every short tag

A gap in a polynomial window now needs two pieces of information.
One tells us how many extra time steps to request. The other specifies
a tag on which the observers already determine every answer. Decoding
a tag from a unary index costs polynomial time because the tag length
is logarithmic in the target length.
-/

namespace PvsNP.Universal.Slice
open Advice FiniteChallenge PairSearch Padding.Unary Polynomial

private noncomputable def resources (d : ℕ) : Polynomial ℕ := X^d + ((X+3)^2+X+X+2)

private theorem fit {m d : ℕ} (x : Word)
    (h : (resources d).eval x.length ≤ m) :
    x.length^d ≤ m ∧ (timed x).length ≤ m := by
  simp only [resources,eval_add,eval_pow,eval_X,eval_ofNat] at h
  rw [timed_length]
  omega

private theorem budget (q r : Polynomial ℕ) (k d b : ℕ) :
    ∃ P : Polynomial ℕ, ∀ n m, P.eval n ≤ m → n ≤ m ∧ b ≤ m ∧ k ≤ m ∧
      ∀ v x : Word, v.length = tagLength r m → x.length ≤ q.eval n →
        (tag v ++ x).length^d ≤ m ∧ (timed (tag v ++ x)).length ≤ m := by
  obtain ⟨a,ha⟩ := poly_tag_fits r ((resources d).comp (16*X))
  refine ⟨(resources d).comp (2*q) + C a + C b + C k + X,fun n m hm => ?_⟩
  simp only [eval_add,eval_C,eval_comp,eval_mul,eval_ofNat,eval_X] at hm
  refine ⟨by omega,by omega,by omega,fun v x hv hx => fit _ ?_⟩
  rw [List.length_append,tag_length,hv]
  rcases le_total x.length (8*tagLength r m) with h|h
  · have h' := ha m (by omega)
    rw [eval_comp,eval_mul,eval_ofNat,eval_X] at h'
    exact (poly_eval_mono (resources d)
      (show 8*tagLength r m + x.length ≤ 16*tagLength r m by omega)).trans h'
  · exact (poly_eval_mono (resources d)
      (show 8*tagLength r m + x.length ≤ 2*q.eval n by omega)).trans (by omega)

def Gap (k d : ℕ) (p r : Polynomial ℕ) (a : ℕ) : Prop :=
  ∃ m, a ≤ m ∧ m ≤ p.eval a ∧
    ∃ v : Word, v.length = tagLength r m ∧ ¬ Tagged k d m (tag v)

/-- The same polynomial P works simultaneously for every source
length n. Even a single missing tag in the window starting at P(n)
produces hints for the entire source length n. -/
theorem hints_at_gap (k d b : ℕ) (p r : Polynomial ℕ) (L : Lang) (hL : InNP L) :
    ∃ (I : Type) (_ : Fintype I) (D : I → Lang) (P R : Polynomial ℕ),
      (∀ j, InP (D j)) ∧ ∀ n : ℕ, n ≤ P.eval n ∧ b ≤ P.eval n ∧
        (Gap k d p r (P.eval n) → ∃ (j : I) (i u : ℕ), i ≤ R.eval n ∧ u ≤ R.eval n ∧
          ∀ x : Word, x.length = n → (block i (block u x) ∈ D j ↔ x ∈ L)) := by
  classical
  obtain ⟨f,hf,hl,hr⟩ := tagged_map hL
  obtain ⟨dec,hdec,hidx⟩ := Advice.unary_decode
  let extra := fun w : Word => tag (dec w) ++ f (cut w).2
  have hx : PolyTime extra := (tag_poly.comp hdec).append (hf.comp cut_poly)
  let g := fun w : Word => List.replicate (cut w).1 true ++ timed (extra (cut w).2)
  have hg : PolyTime g := extend_poly ((timed_poly.comp hx).comp cut_poly)
  let I := (ValidIndex fixed k → Bool) → Bool
  let D := fun j : I => {w | j (profile fixed k (g w)) = true}
  have hd (j : I) : InP (D j) := Reduces.inP ⟨g,hg,fun _ => Iff.rfl⟩ (table_inP k j)
  obtain ⟨cutoff,hcut⟩ := stable k
  obtain ⟨q,hq⟩ := bound_of_poly hf
  obtain ⟨P,hP⟩ := budget q r cutoff d b
  let R := p.comp P
  refine ⟨I,inferInstance,D,P,R+4*(r.comp R+1),hd,fun n =>
    ⟨(hP n _ le_rfl).1,(hP n _ le_rfl).2.1,?_⟩⟩
  rintro ⟨m,hm,hmp,v,hv,no⟩
  have hR : m ≤ R.eval n := by rwa [show R = p.comp P from rfl,eval_comp]
  obtain ⟨_,_,hc,hfit⟩ := hP n m hm
  obtain ⟨u,hu,hu'⟩ := hidx v
  rw [hv] at hu
  have hbound : u ≤ 4*(r.eval (R.eval n) + 1) :=
    (hu.le.trans (unary_cost r m)).trans (Nat.mul_le_mul_left 4
      (Nat.add_le_add_right (poly_eval_mono r hR) 1))
  let z := List.replicate n false
  let i := m-(timed (tag v ++ f z)).length
  let W := fun x : Word => g (block i (block u x))
  have good (x : Word) (he : x.length = n) :
      (tag v ++ f x).length^d ≤ m ∧ (timed (tag v ++ f x)).length ≤ m :=
    hfit v (f x) hv (by simpa only [he] using hq x)
  have equal (x : Word) (he : x.length = n) : word m (tag v ++ f x) = W x := by
    have hlen : (timed (tag v ++ f x)).length = (timed (tag v ++ f z)).length := by
      simp only [timed_length,List.length_append,hl x z (by simpa only [z,List.length_replicate])]
    rw [as_padded (good x he).2,hlen]
    simp only [W,g,extra,cut_block,hu',i]
  have yes (x : Word) (he : x.length = n) : label m (tag v ++ f x) = true ↔ x ∈ L := by
    rw [label_iff,equal x he]
    simpa only [W,g,extra,cut_block,hu'] using hr x v i
  let t : I := fun a => decide (∃ y : Word, y.length = n ∧ y ∈ L ∧ profile fixed k (W y) = a)
  refine ⟨t,i,u,?_,?_,fun x he => ?_⟩
  · rw [eval_add]
    exact (Nat.sub_le _ _).trans (hR.trans (Nat.le_add_right _ _))
  · simp only [eval_add,eval_mul,eval_ofNat,eval_comp,eval_one]
    exact hbound.trans (Nat.le_add_left _ _)
  · change t (profile fixed k (W x)) = true ↔ _
    unfold t
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,ha,hey⟩
      by_contra hx'
      apply no
      refine ⟨f y,f x,by rw [List.length_append,List.length_append,hl y x (hy.trans he.symm)],
        (good y hy).1,(good y hy).2,(yes y hy).mpr ha,
        (Bool.not_eq_true _).mp (mt (yes x he).mp hx'),?_⟩
      rw [equal y hy,equal x he]
      exact hcut m hc _ _ hey
    · exact fun hx' => ⟨x,he,hx',rfl⟩

theorem doubleHints_of_tag_gaps {k d b : ℕ} {p r : Polynomial ℕ}
    (h : ∀ n ≥ b, ∃ m, n ≤ m ∧ m ≤ p.eval n ∧
      ∃ v : Word, v.length = tagLength r m ∧ ¬ Tagged k d m (tag v))
    (L : Lang) (hL : InNP L) : DoubleHints L := by
  obtain ⟨I,hI,D,P,R,hD,hs⟩ := hints_at_gap k d b p r L hL
  exact ⟨I,hI,D,R,hD,fun n => (hs n).2.2 (h _ (hs n).2.1)⟩

/-- Every eligible tag works at every length in the window. -/
theorem tagged_windows (hne : PNeNP) (k d b : ℕ) (p r : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n →
      ∀ v : Word, v.length = tagLength r m → Tagged k d m (tag v) := by
  by_contra! h
  exact hne (DoubleHints.collapse (doubleHints_of_tag_gaps h))

theorem avoid_windows (hne : PNeNP) (k d b : ℕ) (p r : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n →
      ∀ S : Finset Word, S.card ≤ r.eval m →
        ∃ x y, Pair k d m x y ∧ word m x ∉ S ∧ word m y ∉ S := by
  obtain ⟨n,hn,hw⟩ := tagged_windows hne k d b p r
  exact ⟨n,hn,fun m hm hp => avoid tag tag_injective tag_length (hw m hm hp)⟩

end PvsNP.Universal.Slice
