import PvsNP.WitnessPredictor

/-!
# One finite predicate and a totality question

The input e is a program description with both clocks fixed to input
length. At depth k, a proposal r gives two words of increasing lengths
and a budget for checking failed deterministic descriptions. The test is
finite. For a fixed e the solvable depths form an initial segment.

The unresolved question is whether one e works at all depths.
-/

namespace PvsNP.FiniteChallenge

open PairSearch ProgramSound UniformDiagonal Filter

def scheme (e : ℕ) : Scheme :=
  {setup ValidAt with
    candidate := fun _ => FixedClocks.testAt e
    allowed := fun k _ x y => decide (k ≤ x.length ∧ x.length < y.length)}

def check (e k r : ℕ) : Bool := decide (Good (scheme e) k 0 r)

def Solved (e k : ℕ) : Prop := ∃ r, check e k r = true

theorem downward {e k j : ℕ} (hj : j ≤ k) (h : Solved e k) : Solved e j := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨_,hx,hy,ha,ht⟩ := of_decide_eq_true hr
  change decide (_ ∧ _) = true at ha
  obtain ⟨hl,he⟩ := of_decide_eq_true ha
  exact ⟨r,decide_eq_true ⟨by omega,hx,hy,decide_eq_true ⟨hj.trans hl,he⟩,
    fun i => ht ⟨i.val,by omega⟩⟩⟩

theorem solvable {e : ℕ} (h : ¬ InP (FixedClocks.language e)) (k : ℕ) : Solved e k := by
  have obs : ∀ j, Certified (scheme e) j → InP {x | (scheme e).test j x = true} :=
    observers_inP (valid := ValidAt) (fun _ hv => ProgramSound.sound hv)
  obtain ⟨z,hz⟩ := infinite_cell h obs k
  obtain ⟨x,hx,hx',hex⟩ := hz k true
  obtain ⟨y,hy,hy',hey⟩ := hz (x.length+1) false
  have h₁ : (scheme e).candidate 0 x = true := hx'.mpr rfl
  have h₂ : (scheme e).candidate 0 y = false :=
    (Bool.not_eq_true _).mp (mt hy'.mp Bool.false_ne_true)
  obtain ⟨r,hr⟩ := exists_first (Nat.zero_le k) h₁ h₂
    (decide_eq_true ⟨hx,hy⟩) (fun j hj hc => (hex j hj hc).trans (hey j hj hc).symm)
  exact ⟨r,decide_eq_true hr.1⟩

/-- The threshold depends on the particular observer alone. -/
theorem observer {L : Lang} (h : InP L) :
    ∃ K, ∀ e k r, K ≤ k → check e k r = true →
      ((proposal r).1.1 ∈ L ↔ (proposal r).1.2 ∈ L) := by
  obtain ⟨d, rfl, hd⟩ := ProgramSound.complete h
  let a := Encodable.encode d
  have hc : Certified (scheme 0) a :=
    (certified_iff ValidAt _).mpr ⟨d,Encodable.encodek d,hd⟩
  refine ⟨a+1, fun e k r hk hr => ?_⟩
  have ht := (of_decide_eq_true hr).2.2.2.2 (⟨a,hk⟩ : Fin k)
  rcases ht with he | ⟨t,ht⟩
  · change dispatch testD (Encodable.encode d) _ = dispatch testD (Encodable.encode d) _ at he
    rw [dispatch_encode,dispatch_encode] at he
    exact iff_of_eq (congrArg (· = true) he)
  · exact False.elim (Bool.false_ne_true (ht.symm.trans (hc t)))

theorem verdicts {e k r : ℕ} (h : check e k r = true) :
    (proposal r).1.1 ∈ FixedClocks.language e ∧
    (proposal r).1.2 ∉ FixedClocks.language e ∧
    k ≤ (proposal r).1.1.length ∧ (proposal r).1.1.length < (proposal r).1.2.length := by
  obtain ⟨_,hx,hy,ha,_⟩ := of_decide_eq_true h
  exact ⟨hx,fun h' => Bool.false_ne_true (hy.symm.trans h'),of_decide_eq_true ha⟩

theorem total_iff (e : ℕ) : (∀ k, Solved e k) ↔ ¬ InP (FixedClocks.language e) := by
  constructor
  · intro hs hp
    obtain ⟨K,hK⟩ := observer hp
    obtain ⟨r,hr⟩ := hs K
    have hh := verdicts hr
    exact hh.2.1 ((hK e K r (by omega) hr).mp hh.1)
  · exact solvable

theorem separation_iff :
    PNeNP ↔ ∃ e : ℕ, ∀ k : ℕ, ∃ r : ℕ, check e k r = true := by
  rw [FixedClocks.separation_iff]
  exact exists_congr fun e => (total_iff e).symm

theorem finite_failure (e : ℕ) : InP (FixedClocks.language e) ↔
    ∃ K, ∀ k ≥ K, ∀ r, check e k r = false := by
  constructor
  · intro hp
    obtain ⟨K,hK⟩ := observer hp
    refine ⟨K, fun k hk r => (Bool.not_eq_true _).mp fun hr => ?_⟩
    have hh := verdicts hr
    exact hh.2.1 ((hK e k r (by omega) hr).mp hh.1)
  · rintro ⟨K,hK⟩
    by_contra hp
    obtain ⟨r,hr⟩ := solvable hp K
    exact Bool.false_ne_true ((hK K le_rfl r).symm.trans hr)

private theorem singleton (x : Word) (hx : 2 ≤ x.length) :
    ∃ e, FixedClocks.language e = {x} ∧ InP (FixedClocks.language e) := by
  have hv : Visible {x} (x.length+1) := by
    intro y
    change y = x ↔ y.take (x.length+1) = x
    by_cases h : y.length ≤ x.length+1
    · rw [List.take_of_length_le h]
    · refine iff_of_false (by rintro rfl; omega) ?_
      intro he
      have hh := congrArg List.length he
      rw [List.length_take] at hh
      omega
  obtain ⟨M,hM⟩ := hv.oneStep
  let V := M.toVerifier
  let d : FixedClocks.Code := (compile V, cap V)
  let e := Encodable.encode d
  have he : FixedClocks.language e = {x} := by
    ext y
    change dispatch FixedClocks.test (Encodable.encode d) y = true ↔ y = x
    rw [dispatch_encode,FixedClocks.test_iff]
    constructor
    · rintro ⟨w,_,hw⟩
      have ha := Verifier.mono (Nat.le_succ _) hw
      change (VerifierCode.realize (compile V) (cap V)).AcceptsInTime y w (y.length+1) at ha
      obtain ⟨u,_,c,hr,hl,ho⟩ := (VerifierCode.realize_iff V y w _).mp ha
      obtain ⟨t,_,c',ht,hh,hout⟩ := hM y
      have hrun : run V.tm (V.init y w) t = some (liftCfg w c') := by
        unfold V
        rw [M.toVerifier_init]
        exact (run_lift M.tm w (M.init y) t).trans (by rw [ht]; rfl)
      obtain ⟨_,rfl⟩ := halted_unique hr hl hrun hh
      exact hout.mpr ho
    · rintro rfl
      refine ⟨[],by simp,?_⟩
      have h := (lift_accepts_iff hM y).mpr (Set.mem_singleton y)
      have ht := (VerifierCode.realize_iff V y [] ((1 : Polynomial ℕ).eval y.length)).mpr h
      rw [Polynomial.eval_one] at ht
      exact Verifier.mono hx ht
  exact ⟨e,he,by rw [he]; exact ⟨M,1,hM⟩⟩

/-- Every finite depth is attainable by a program recognizing a single
word. Its code may depend on the depth. -/
theorem finite_success (k : ℕ) :
    ∃ e, InP (FixedClocks.language e) ∧ ∀ j ≤ k, Solved e j := by
  have obs : ∀ j, Certified (scheme 0) j → InP {x | (scheme 0).test j x = true} :=
    observers_inP (valid := ValidAt) (fun _ hv => ProgramSound.sound hv)
  obtain ⟨z,hz⟩ := infinite_cell det_not_inP obs k
  obtain ⟨x,hx,_,hex⟩ := hz (k+2) true
  obtain ⟨y,hy,_,hey⟩ := hz (x.length+1) false
  obtain ⟨e,he,hp⟩ := singleton x (by omega)
  have hx' : x ∈ FixedClocks.language e := by rw [he]; rfl
  have hy' : y ∉ FixedClocks.language e := by rw [he]; rintro (h : y = x); subst y; omega
  have h₁ : (scheme e).candidate 0 x = true := hx'
  have h₂ : (scheme e).candidate 0 y = false := (Bool.not_eq_true _).mp hy'
  obtain ⟨r,hr⟩ := exists_first (Nat.zero_le k) h₁ h₂
    (decide_eq_true ⟨show k ≤ x.length by omega,hy⟩)
    (fun j hj hc => (hex j hj hc).trans (hey j hj hc).symm)
  exact ⟨e,hp,fun _ hj => downward hj ⟨r,decide_eq_true hr.1⟩⟩

theorem bounded_iff : PNeNP ↔ ∃ B : ℕ, ∀ k, ∃ e ≤ B, Solved e k := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := separation_iff.mp h
    exact ⟨e,fun k => ⟨e,le_rfl,he k⟩⟩
  · rintro ⟨B,hB⟩ he
    have h (i : Fin (B+1)) : ∀ᶠ k in atTop, ¬ Solved i k := by
      obtain ⟨K,hK⟩ := (finite_failure i).mp (p_eq_np_iff.mp he _ (FixedClocks.inNP i))
      filter_upwards [eventually_ge_atTop K] with k hk
      rintro ⟨r,hr⟩
      exact Bool.false_ne_true ((hK k hk r).symm.trans hr)
    obtain ⟨k,hk⟩ := (eventually_all.mpr h).exists
    obtain ⟨e,he',hs⟩ := hB k
    exact hk ⟨e,by omega⟩ hs

end PvsNP.FiniteChallenge
