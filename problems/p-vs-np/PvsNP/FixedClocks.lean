import PvsNP.NPReduction
import PvsNP.DoubleStep
import PvsNP.VerifierCode
import PvsNP.PrefixLimit

/-!
# The same two linear bounds for every program in the search

For words of length n every test gets n steps and at most n witness bits.
A code is just a finite program and a finite-control size parameter. The
enumeration has no coefficients of time or witness polynomials.
-/

namespace PvsNP.FixedClocks

open UniformDiagonal VerifierCode ProgramSound Filter

abbrev Code := Program × ℕ

def test (d : Code) (x : Word) : Bool :=
  (witnesses x.length).any fun w => accepts (realize d.1 d.2) x w x.length

def testAt (i : ℕ) := dispatch test i

def language (i : ℕ) : Lang := {x | testAt i x = true}

theorem test_iff (d : Code) (x : Word) :
    test d x = true ↔ ∃ w : Word, w.length ≤ x.length ∧
      (realize d.1 d.2).AcceptsInTime x w x.length := by
  simp only [test, List.any_eq_true, mem_witnesses, accepts_iff]

theorem inNP (i : ℕ) : InNP (language i) := by
  unfold language testAt dispatch
  cases he : (Encodable.decode i : Option Code) with
  | none => simpa using inP_empty.inNP
  | some d =>
    refine ⟨realize d.1 d.2, Polynomial.X, Polynomial.X, fun x => ?_⟩
    simpa only [Polynomial.eval_X, Set.mem_ofPred_eq, Option.map_some, Option.getD_some] using
      test_iff d x

/-- Comparing only the first n+1 codes makes each term a bounded
finite search, even when no code in that range wins. -/
def wins (i n : ℕ) : Bool :=
  decide (BatchTest.half n < BatchTest.correct (testAt i) n)

def cutoff (n : ℕ) : ℕ :=
  ((List.range (n+1)).find? fun i => wins i n).getD (n+1)

theorem cutoff_wins {n : ℕ} (h : cutoff n ≤ n) : wins (cutoff n) n = true := by
  unfold cutoff at *
  cases e : (List.range (n+1)).find? (fun i => wins i n) with
  | none => rw [e] at h; simp at h
  | some j => exact (show wins j n = true from List.find?_some (p := fun i => wins i n) e)

theorem cutoff_le {i n : ℕ} (hi : i ≤ n) (h : wins i n = true) : cutoff n ≤ i := by
  obtain ⟨j,hj,e⟩ := Buckets.first_le (fun j => wins j n) hi h
  rw [cutoff, e, Option.getD_some]
  exact hj

theorem escape_of_equal (h : P = NP) : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hfail (i : Fin b) : ∀ᶠ n in atTop, wins i n = false := by
    filter_upwards [BatchTest.eventually_half (testAt i) (p_eq_np_iff.mp h _ (inNP i))]
      with n hn
    simp [wins, hn]
  filter_upwards [eventually_ge_atTop b, eventually_all.mpr hfail] with n hn he
  by_contra! hlt
  exact Bool.false_ne_true ((he ⟨cutoff n,hlt⟩).symm.trans (cutoff_wins (by omega)))

/-- Grouping four old statements per step leaves a spare step for
the compiled machine to return the answer, even on the shortest legal
padding (two delimiter bits). -/
noncomputable def indexOf (V : Verifier) : ℕ :=
  let W := (Padding.checked V).group 4
  Encodable.encode (compile W, cap W)

theorem at_packed (V : Verifier) (x : Word) (a b : ℕ) :
    Padding.pack x a b ∈ language (indexOf V) ↔
      ∃ w : Word, w.length ≤ b ∧ V.AcceptsInTime x w a := by
  let W := (Padding.checked V).group 4
  let y := Padding.pack x a b
  have hy : y.length = a+b+x.length+2 := Padding.length_pack _ _ _
  have e : testAt (indexOf V) y = test (compile W,cap W) y := dispatch_encode _ _ _
  change testAt (indexOf V) y = true ↔ _
  rw [e, test_iff]
  apply exists_congr
  intro w
  have hr : (realize (compile W) (cap W)).AcceptsInTime y w y.length ↔
      W.AcceptsInTime y w (y.length-1) := by
    have h := realize_iff W y w (y.length-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ y.length)] at h
  change y.length ≥ w.length ∧
    (realize (compile W) (cap W)).AcceptsInTime y w y.length ↔ _
  rw [hr, show W = (Padding.checked V).group 4 by rfl, Verifier.group_iff]
  have ha := Padding.checked_iff V x w a b (4*(y.length-1)) (by omega)
  change (Padding.checked V).AcceptsInTime y w _ ↔ _ at ha
  rw [ha]
  exact ⟨And.right,fun h => ⟨by have := h.1; omega,h⟩⟩

theorem complete_family {L : Lang} (h : InNP L) : ∃ i, L ≤ₚ language i := by
  obtain ⟨V,p,q,hV⟩ := h
  exact ⟨indexOf V, _, Padding.compute p q, fun x =>
    (hV x).trans (at_packed V x _ _).symm⟩

theorem reduction_iff {L : Lang} : InNP L ↔ ∃ i, L ≤ₚ language i :=
  ⟨complete_family,fun ⟨i,h⟩ => h.inNP (inNP i)⟩

theorem separation_iff : PNeNP ↔ ∃ i, ¬ InP (language i) := by
  constructor
  · intro h
    obtain ⟨L,hn,hp⟩ := pNeNP_iff.mp h
    obtain ⟨i,hi⟩ := complete_family hn
    exact ⟨i,fun h => hp (hi.inP h)⟩
  · exact fun ⟨i,h⟩ => pNeNP_iff.mpr ⟨_,inNP i,h⟩

theorem bounded_subsequence :
    PNeNP ↔ ∃ b : ℕ, ∀ N : ℕ, ∃ n ≥ N, cutoff n ≤ b := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := separation_iff.mp h
    have hf := (BatchTest.often_beats_half_iff (testAt i) (inNP i)).mpr hi
    refine ⟨i,fun N => ?_⟩
    obtain ⟨n,hn,hw⟩ := frequently_atTop.mp hf (max i N)
    exact ⟨n,by omega,cutoff_le (by omega : i ≤ n) (decide_eq_true hw)⟩
  · rintro ⟨b,h⟩ he
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((escape_of_equal he).eventually (eventually_gt_atTop b))
    obtain ⟨n,hn,hb⟩ := h N
    exact (hN n hn).not_ge hb

end PvsNP.FixedClocks
