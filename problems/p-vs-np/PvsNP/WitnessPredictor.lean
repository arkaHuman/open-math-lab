import PvsNP.WitnessLimits
import PvsNP.ReadPair
import PvsNP.PolyPair

/-!
# Hard examples for input-dependent witness proposals

The quantifiers matter. One candidate determines the batches. Every fixed
finite collection of polynomial-time functions must eventually fail on
all of their positive examples. The functions may see the full input.
-/

namespace PvsNP

open UniformDiagonal Filter

namespace Verifier

def proposed (V : Verifier) (p q : Polynomial ℕ) (f : Word → Word) : Lang :=
  {x | x ∈ V.atWord p q (f x)}

theorem proposed_subset (V : Verifier) (p q : Polynomial ℕ) (f : Word → Word) :
    V.proposed p q f ⊆ witnessLang V p q :=
  fun x hx => ⟨f x,hx⟩

end Verifier

namespace BatchTest

/-- One index specifies a unique valid batch at each sufficiently large
level. The index is independent of all the deterministic tests below. -/
def Track (L : Lang) (i : ℕ) : Prop :=
  ∀ k ≥ i, ∃ B : Batch k, B.Valid ∧ B.idx = i ∧
    ∀ j : Fin (k+1), B.word j true ∈ L ∧ B.word j false ∉ L

theorem track_iff {L : Lang} (hn : InNP L) : (∃ i, Track L i) ↔ ¬ InP L := by
  constructor
  · rintro ⟨i,hi⟩ hp
    obtain ⟨k,hk,ha⟩ := ((eventually_ge_atTop i).and (avoid_subset hp (Set.Subset.refl L))).exists
    obtain ⟨B,_,_,hb⟩ := hi k hk
    exact ha B 0 (hb 0).2 (hb 0).1
  · intro hp
    obtain ⟨i,hi⟩ := PairSearch.covers_signed (Or.inl hn)
    refine ⟨i,fun k hk => ?_⟩
    obtain ⟨B,hB,he⟩ := valid_for hp hi hk
    refine ⟨B,hB,he,fun j => ?_⟩
    have hl := hB.labels j
    rw [he] at hl
    exact ⟨(hi _).mp hl.1, fun h => Bool.false_ne_true (hl.2.symm.trans ((hi _).mpr h))⟩

theorem Track.avoids {L : Lang} {i : ℕ} (h : Track L i) {A : Lang}
    (ha : InP A) (hs : A ⊆ L) :
    ∀ᶠ k in atTop, ∀ B : Batch k, B.Valid → B.idx = i →
      ∀ j : Fin (k+1), B.word j true ∉ A := by
  filter_upwards [eventually_ge_atTop i,avoid_subset ha hs] with k hk he
  intro B hb hi j
  obtain ⟨D,hd,hi',hs⟩ := h k hk
  obtain rfl := hb.unique hd (hi.trans hi'.symm)
  exact he _ _ (hs j).2

end BatchTest

namespace Verifier

variable (V : Verifier) (p q : Polynomial ℕ)

/-- The instance and the witness may both be computed from a longer
input. The original deadlines are evaluated on the instance itself. -/
theorem inP_proposed_on {u f : Word → Word} (hu : PolyTime u) (hf : PolyTime f) :
    InP {x | u x ∈ V.atWord p q (f x)} := by
  let y := fun x : Word => Padding.pack (u x) (p.eval (u x).length) (q.eval (u x).length)
  let g := fun x : Word => joinWords (f x) (y x)
  obtain ⟨M,r,hM⟩ : PolyTime g := hf.joinWords ((Padding.compute p q).comp hu)
  let U := Padding.checked V
  let D := U.readPair
  let s : Polynomial ℕ := 5 * Polynomial.X + 3
  refine ⟨M.comp D, compTime M r s, fun x => ?_⟩
  obtain ⟨t,ht,c,hr,hl⟩ := Padding.checked_halts V (u x) (f x) (p.eval (u x).length) (q.eval (u x).length)
  obtain ⟨i,hi,d,hd,hh,hv⟩ := U.readPair_run (y x) (f x) t c hr hl
  obtain ⟨a,ha,v,S,hR⟩ := Decider.comp_run D hM x hd
  have hi' : i ≤ s.eval (g x).length := by
    simp only [s,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    have hy : (y x).length ≤ (g x).length := joinWords_right_le _ _
    change t ≤ 2*(y x).length at ht
    change i ≤ 3*(g x).length+3+t at hi
    omega
  refine ⟨a,compTime_bound hM s x ha hi',_,hR,?_,?_⟩
  · change d.l.map _ = none
    rw [hh]
    rfl
  · refine Iff.trans ?_ hv.symm
    constructor
    · intro hx
      have hw := (Padding.checked_iff V (u x) (f x) (p.eval (u x).length) (q.eval (u x).length)
        (2*(y x).length) (by unfold y; rw [Padding.length_pack]; omega)).mpr hx
      obtain ⟨u,_,e,he,hel,heo⟩ := hw
      obtain ⟨_,rfl⟩ := halted_unique hr hl he hel
      exact heo
    · exact fun ho => Padding.checked_sound V _ _ _ _ t ⟨t,le_rfl,c,hr,hl,ho⟩

/-- A deterministic witness proposal, tested under the original
deadline, gives a polynomial-time recognizable subset. -/
theorem inP_proposed {f : Word → Word} (hf : PolyTime f) :
    InP (V.proposed p q f) :=
  V.inP_proposed_on p q polyTime_id hf

/-- No finite set of deterministic proposal rules can cover a
language outside P. Which rule succeeds may depend on the input. -/
theorem inP_of_proposals {ι : Type} [Fintype ι] (f : ι → Word → Word)
    (hf : ∀ i, PolyTime (f i))
    (h : ∀ x ∈ witnessLang V p q, ∃ i, x ∈ V.proposed p q (f i)) :
    InP (witnessLang V p q) := by
  have he : witnessLang V p q = {x | ∃ i ∈ Finset.univ, x ∈ V.proposed p q (f i)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := h x hx
      exact ⟨i,Finset.mem_univ _,hi⟩
    · rintro ⟨i,_,hi⟩
      exact V.proposed_subset p q (f i) hi
  rw [he]
  exact inP_any _ _ fun i => V.inP_proposed p q (hf i)

end Verifier

namespace BatchTest

variable {V : Verifier} {p q : Polynomial ℕ} {i : ℕ}

theorem Track.no_proposals (h : Track (witnessLang V p q) i)
    {ι : Type} [Finite ι] (f : ι → Word → Word) (hf : ∀ r, PolyTime (f r)) :
    ∀ᶠ k in atTop, ∀ B : Batch k, B.Valid → B.idx = i →
      ∀ j : Fin (k+1), ∀ r, B.word j true ∉ V.proposed p q (f r) := by
  have one (r : ι) := h.avoids (V.inP_proposed p q (hf r)) (V.proposed_subset p q (f r))
  filter_upwards [eventually_all.mpr one] with k hk
  exact fun B hb he j r => hk r B hb he j

/-- The decoder may see the entire instance as well as an arbitrary
short binary hint. Every hint fails on every positive example in the
chosen batch at all sufficiently large levels. -/
theorem Track.no_short_hints (h : Track (witnessLang V p q) i)
    {d : Word → Word} (hd : PolyTime d) (b : ℕ) :
    ∀ᶠ k in atTop, ∀ B : Batch k, B.Valid → B.idx = i →
      ∀ j : Fin (k+1), ∀ c : Word, c.length ≤ b →
        B.word j true ∉ V.atWord p q (d (joinWords c (B.word j true))) := by
  let T := (witnesses b).toFinset
  let f := fun (c : T) (x : Word) => d (joinWords c x)
  have hf (c : T) : PolyTime (f c) :=
    hd.comp (polyTime_prepend ((c.val.flatMap fun v => [true,v]) ++ [false]))
  filter_upwards [h.no_proposals f hf] with k hk
  intro B hb he j c hc
  have hm : c ∈ T := by simpa only [T, List.mem_toFinset, mem_witnesses] using hc
  exact hk B hb he j ⟨c,hm⟩

end BatchTest
end PvsNP
