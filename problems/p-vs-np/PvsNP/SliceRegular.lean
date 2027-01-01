import PvsNP.FiniteSlice
import PvsNP.UniversalRegular

/-!
# A single pair of payloads against regular observers

For each left part of a comparison program, keep the action on every
state of every certified automaton. A collision among these finite tuples
survives arbitrary prefixes and suffixes. In particular the time and
witness clocks can change without changing which two payloads work.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge PairSearch Filter

private theorem summary_of_regular {I : Type} [Fintype I] (obs : I → Word → Bool)
    (h : ∀ i, Language.IsRegular {x | obs i x = true}) :
    ∃ (T : Type) (_ : Fintype T) (key : Word → T),
      ∀ x y : Word, key x = key y → ∀ z w : Word,
        ∀ i, obs i (z ++ (x ++ w)) = obs i (z ++ (y ++ w)) := by
  classical
  choose σ fs M hM using h
  let _ : ∀ j, Fintype (σ j) := fs
  refine ⟨∀ j, σ j → σ j, inferInstance, fun x j s => (M j).evalFrom s x, ?_⟩
  intro x y he z w j
  have hs (s : σ j) : (M j).evalFrom s x = (M j).evalFrom s y :=
    congrFun (congrFun he j) s
  have hl (v : Word) : obs j v = true ↔ v ∈ (M j).accepts := by
    rw [hM j]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [hl, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hs]

/-- A fixed pair of payloads is enough against any finite list of DFAs.
For every sufficiently large length the labels differ, and all DFA
answers agree. This result is independent of any choice of enumeration. -/
theorem payloads_regular {I : Type} [Fintype I] (obs : I → Word → Bool)
    (h : ∀ i, Language.IsRegular {x | obs i x = true}) :
    ∃ x y : Word, x.length = y.length ∧ ∀ᶠ m in atTop,
      (timed x).length ≤ m ∧ label m x = true ∧ label m y = false ∧
      ∀ i, obs i (word m x) = obs i (word m y) := by
  obtain ⟨T, hT, key, hk⟩ := summary_of_regular obs h
  let n := Fintype.card T
  obtain ⟨u, v, hu, hv, he⟩ := equality_payloads n
  have hc : Fintype.card T < Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_two_pow_self
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (key ∘ u) hc
  let x := u i ++ v i
  let y := u j ++ v i
  have hy : y.length = x.length := by simp only [x, y, List.length_append, hu]
  have hp (m : ℕ) : ∀ i, obs i (word m x) = obs i (word m y) := by
    unfold word
    rw [hy]
    exact hk (u i) (u j) heq _ (v i)
  refine ⟨x, y, hy.symm, ?_⟩
  filter_upwards [eventually_ge_atTop (timed x).length, eventually_ge_atTop (3*n+2+(2*x.length+2))]
    with m ht ha
  have ht' : 3*n+2 ≤ clock m x.length := by unfold clock; omega
  refine ⟨ht, ?_, ?_, hp m⟩
  · rw [label_iff, word, fixed, FixedClocks.at_packed]
    exact ⟨[], Nat.zero_le _, (he i i [] _ ht').mpr rfl⟩
  · apply (Bool.not_eq_true _).mp
    rw [label_iff, word, hy, fixed, FixedClocks.at_packed]
    rintro ⟨w, _, hw⟩
    exact hij ((he j i w _ ht').mp hw).symm

/-- The same fixed program works at every depth when the tests are
any k regular languages. The bound enforces strictly increasing lengths,
as required in the original challenge. -/
theorem regular_all_depths (k : ℕ) (obs : Fin k → Word → Bool)
    (h : ∀ i, Language.IsRegular {x | obs i x = true}) :
    ∀ b : ℕ, ∃ x y : Word, max b k ≤ x.length ∧ x.length < y.length ∧
      x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed ∧
      ∀ i, obs i x = obs i y := by
  obtain ⟨u,v,huv,hm⟩ := payloads_regular obs h
  obtain ⟨a,ha⟩ := eventually_atTop.mp hm
  intro b
  let m := fun i : Fin (2^k+1) => a + b + k + i.val
  let f := fun i : Fin (2^k+1) => fun j => obs j (word (m i) u)
  have aux (i j : Fin (2^k+1)) (hl : i < j) (he : f i = f j) :
      max b k ≤ (word (m i) u).length ∧ (word (m i) u).length < (word (m j) v).length ∧
      word (m i) u ∈ FixedClocks.language fixed ∧ word (m j) v ∉ FixedClocks.language fixed ∧
      ∀ t, obs t (word (m i) u) = obs t (word (m j) v) := by
    obtain ⟨ht,hy,_,_⟩ := ha (m i) (by unfold m; omega)
    obtain ⟨ht',_,hn,ho⟩ := ha (m j) (by unfold m; omega)
    have hv : (timed v).length ≤ m j := by simpa only [timed_length,huv] using ht'
    rw [length_word ht,length_word hv]
    exact ⟨by unfold m; omega,by unfold m; omega,(label_iff _ _).mp hy,
      fun h => Bool.false_ne_true (hn.symm.trans ((label_iff _ _).mpr h)),
      fun t => (congrFun he t).trans (ho t)⟩
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact ⟨_,_,aux i j hlt he⟩
  · exact ⟨_,_,aux j i hlt he.symm⟩

/-- The exponent may depend on the padded length. The only eventual
restriction on it is the required payload size condition. -/
theorem uniform_regular {k : ℕ} (h : ∀ i < k, Certified (scheme fixed) i →
    Language.IsRegular {x | (scheme fixed).test i x = true}) :
    ∃ x y : Word, ∀ᶠ m in atTop, ∀ d : ℕ, x.length^d ≤ m → Pair k d m x y := by
  classical
  obtain ⟨x,y,hxy,hm⟩ := payloads_regular
    (fun j : ValidIndex fixed k => (scheme fixed).test j.val)
    (fun j => h j.val j.val.isLt j.property)
  obtain ⟨b, hb⟩ := stable k
  refine ⟨x,y,?_⟩
  filter_upwards [hm,eventually_ge_atTop b] with m ht hl
  exact fun d hd => ⟨hxy,hd,ht.1,ht.2.1,ht.2.2.1,hb m hl _ _ (funext ht.2.2.2)⟩

/-- One pair works at every fixed exponent, with the starting length
allowed to depend on the exponent. -/
theorem fixed_pair_regular {k : ℕ} (h : ∀ i < k, Certified (scheme fixed) i →
    Language.IsRegular {x | (scheme fixed).test i x = true}) :
    ∃ x y : Word, ∀ d : ℕ, ∀ᶠ m in atTop, Pair k d m x y := by
  obtain ⟨x, y, hxy⟩ := uniform_regular h
  refine ⟨x, y, fun d => ?_⟩
  filter_upwards [hxy, eventually_ge_atTop (x.length^d)] with m hm hd
  exact hm d hd

theorem eventually_regular {k : ℕ} (h : ∀ i < k, Certified (scheme fixed) i →
    Language.IsRegular {x | (scheme fixed).test i x = true}) (d : ℕ) :
    ∀ᶠ m in atTop, hit k d m = true := by
  obtain ⟨x, y, hxy⟩ := fixed_pair_regular h
  filter_upwards [hxy d] with m hm
  exact (hit_iff k d m).mpr ⟨x, y, hm⟩

end PvsNP.Universal.Slice

#print axioms PvsNP.Universal.Slice.uniform_regular
#print axioms PvsNP.Universal.Slice.eventually_regular
