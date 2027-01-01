import PvsNP.FixedClocks
import PvsNP.FixWitness
import PvsNP.ClockHalts

/-!
# A lower bound on the shortest witnesses of any separating verifier

The clocked wrapper makes the test of a fixed witness deterministic even
when the original verifier does not halt. A finite list of witnesses
therefore covers only a P language. The bound is strengthened below to
hold simultaneously at every positive example of a perfect late batch.
-/

namespace PvsNP

open UniformDiagonal

namespace Verifier

/-- Acceptance subject to both original deadlines and a fixed witness. -/
def atWord (V : Verifier) (p q : Polynomial ℕ) (w : Word) : Lang :=
  {x | w.length ≤ q.eval x.length ∧ V.AcceptsInTime x w (p.eval x.length)}

theorem inP_atWord (V : Verifier) (p q : Polynomial ℕ) (w : Word) : InP (V.atWord p q w) := by
  let f := fun x : Word => Padding.pack x (p.eval x.length) (q.eval x.length)
  obtain ⟨M,r,hM⟩ : PolyTime f := Padding.compute p q
  let U := Padding.checked V
  let D := U.fixWitness w
  let s : Polynomial ℕ := 2*Polynomial.X+1
  refine ⟨M.comp D, compTime M r s, fun x => ?_⟩
  obtain ⟨t,ht,c,hr,hl⟩ := Padding.checked_halts V x w (p.eval x.length) (q.eval x.length)
  obtain ⟨d,hd,hh,hv⟩ := U.fix_run (f x) w t c hr hl
  obtain ⟨a,ha,v,S,hR⟩ := Decider.comp_run D hM x hd
  have ht' : t+1 ≤ s.eval (f x).length := by
    simpa only [s,f,Nat.succ_eq_add_one,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Polynomial.eval_one] using Nat.succ_le_succ ht
  refine ⟨a,compTime_bound hM s x ha ht',_,hR,?_,?_⟩
  · change d.l.map _ = none
    rw [hh]
    rfl
  · refine Iff.trans ?_ hv.symm
    constructor
    · intro hx
      have hw := (Padding.checked_iff V x w (p.eval x.length) (q.eval x.length)
        (2*(f x).length) (by unfold f; rw [Padding.length_pack]; omega)).mpr hx
      obtain ⟨u,_,e,he,hel,heo⟩ := hw
      obtain ⟨_,rfl⟩ := halted_unique hr hl he hel
      exact heo
    · intro ho
      exact Padding.checked_sound V _ _ _ _ t ⟨t,le_rfl,c,hr,hl,ho⟩

def short (V : Verifier) (p q : Polynomial ℕ) (b : ℕ) : Lang :=
  {x | ∃ w : Word, w.length ≤ b ∧ x ∈ V.atWord p q w}

theorem inP_short (V : Verifier) (p q : Polynomial ℕ) (b : ℕ) : InP (V.short p q b) := by
  have h := inP_any (witnesses b).toFinset (V.atWord p q) (V.inP_atWord p q)
  simpa only [short,List.mem_toFinset,mem_witnesses] using h

theorem constant_witness (V : Verifier) (p : Polynomial ℕ) (b : ℕ) :
    InP (witnessLang V p (Polynomial.C b)) := by
  simpa only [short,atWord,witnessLang,Set.mem_ofPred_eq,Polynomial.eval_C,
    and_self_left] using V.inP_short p (Polynomial.C b) b

theorem short_subset (V : Verifier) (p q : Polynomial ℕ) (b : ℕ) :
    V.short p q b ⊆ witnessLang V p q :=
  fun _ ⟨w,_,hw⟩ => ⟨w,hw⟩

theorem large_witness {V : Verifier} {p q : Polynomial ℕ} (h : ¬ InP (witnessLang V p q))
    (b m : ℕ) : ∃ x ∈ witnessLang V p q, m ≤ x.length ∧
      ∀ w : Word, x ∈ V.atWord p q w → b < w.length := by
  have hn : ¬ InP (witnessLang V p q ∩ (V.short p q b)ᶜ) := by
    intro hi
    apply h
    have he : witnessLang V p q = witnessLang V p q ∩ (V.short p q b)ᶜ ∪ V.short p q b := by
      ext x
      have hs : x ∈ V.short p q b → x ∈ witnessLang V p q := fun h' => V.short_subset p q b h'
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
      tauto
    rw [he]
    exact hi.union (V.inP_short p q b)
  obtain ⟨x,⟨hx,he⟩,hm⟩ := PairSearch.unbounded_of_not_inP hn m
  exact ⟨x,hx,hm,fun w hw => lt_of_not_ge fun le => he ⟨w,le,hw⟩⟩

end Verifier
end PvsNP

namespace PvsNP.BatchTest
open UniformDiagonal Filter

/-- Every perfect sufficiently large comparison avoids any fixed
polynomial-time recognizable subset of the yes instances. -/
theorem avoid_subset {L A : Lang} (ha : InP A) (hs : A ⊆ L) :
    ∀ᶠ k in atTop, ∀ B : Batch k, ∀ j : Fin (k+1),
      B.word j false ∉ L → B.word j true ∉ A := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (SparsePairs.same ha)
  filter_upwards [eventually_ge_atTop r] with k hk
  intro B j hn hy
  have h : r ≤ B.stage j := hk.trans <| (Nat.left_le_pair k j).trans <|
    (Nat.left_le_pair _ _).trans (Nat.left_le_pair _ _)
  exact hn (hs ((hr _ h).mp hy))

/-- All yes instances in each of these large batches require long
witnesses. The cutoff can be chosen before the batch size. -/
theorem long_witness_batches {V : Verifier} {p q : Polynomial ℕ}
    (h : ¬ InP (witnessLang V p q)) (b : ℕ) :
    ∀ᶠ k in atTop, ∃ B : Batch k, B.Valid ∧ ∀ j : Fin (k+1),
      B.word j true ∈ witnessLang V p q ∧ B.word j false ∉ witnessLang V p q ∧
      ∀ w : Word, B.word j true ∈ V.atWord p q w → b < w.length := by
  have hn : InNP (witnessLang V p q) := ⟨V,p,q,fun _ => Iff.rfl⟩
  obtain ⟨i,hi⟩ := PairSearch.covers_signed (Or.inl hn)
  filter_upwards [eventually_ge_atTop i, avoid_subset (V.inP_short p q b)
    (V.short_subset p q b)] with k hk hav
  obtain ⟨B,hB,he⟩ := valid_for h hi hk
  refine ⟨B,hB,fun j => ?_⟩
  have hl := hB.labels j
  rw [he] at hl
  have hno : B.word j false ∉ witnessLang V p q :=
    fun h' => Bool.false_ne_true (hl.2.symm.trans ((hi _).mpr h'))
  exact ⟨(hi _).mp hl.1,hno,fun w hw => lt_of_not_ge fun hw' =>
    hav B j hno ⟨w,hw',hw⟩⟩

end PvsNP.BatchTest
