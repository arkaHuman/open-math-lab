import PvsNP.SliceInitial
import PvsNP.ObserverWitness
import PvsNP.UnarySearch
import PvsNP.UnaryTools
import PvsNP.UnaryDecode

/-!
# The size of any eventual successes

For every polynomial r there is a certified observer which recognizes
every positive word admitting a witness w with 2^(|w|+1) ≤ r(|x|).
It never accepts a negative. Thus even a single successful collision
at high depth requires long witnesses. For the test with d=k this also
bounds the smallest length at which a success could appear.
-/

namespace PvsNP
open UniformDiagonal Padding.Unary

/-- A single polynomial-time subset catches all witnesses up to the
given logarithmic size threshold. The bound on the enumeration can be
any polynomial in the instance length. -/
theorem Verifier.log_subset (V : Verifier) (p q r : Polynomial ℕ) :
    ∃ A : Lang, InP A ∧ A ⊆ witnessLang V p q ∧
      ∀ x w : Word, x ∈ V.atWord p q w → 2^(w.length+1) ≤ r.eval x.length → x ∈ A := by
  obtain ⟨f,hf,hcode⟩ := Advice.unary_decode
  have h := (V.inP_proposed_on p q cut_poly hf).exists_unary r
  refine ⟨_,h,?_,?_⟩
  · rintro x ⟨i,_,hi⟩
    exact ⟨f (block i x),by simpa only [atWord,Set.mem_ofPred_eq,cut_block] using hi⟩
  · intro x w hw he
    obtain ⟨i,hi,hf'⟩ := hcode w
    exact ⟨i,hi.le.trans he,by simpa only [Set.mem_ofPred_eq,cut_block,hf'] using hw⟩

theorem Verifier.log_inP (V : Verifier) (p q r : Polynomial ℕ)
    (h : ∀ x ∈ witnessLang V p q, ∃ w : Word,
      x ∈ V.atWord p q w ∧ 2^(w.length+1) ≤ r.eval x.length) :
    InP (witnessLang V p q) := by
  obtain ⟨A,hp,hs,hc⟩ := V.log_subset p q r
  have he : witnessLang V p q ⊆ A := by
    intro x hx
    obtain ⟨w,hw,he⟩ := h x hx
    exact hc x w hw he
  rwa [Set.Subset.antisymm he hs]

namespace Universal.Slice
open FiniteChallenge Polynomial

theorem long_witness (r : Polynomial ℕ) :
    ∃ K, ∀ k ≥ K, ∀ x y : Word, y ∉ FixedClocks.language fixed →
      profile fixed k x = profile fixed k y →
      ∀ w : Word, x ∈ fixedVerifier.atWord X X w → r.eval x.length < 2^(w.length+1) := by
  obtain ⟨A,ha,hs,hc⟩ := fixedVerifier.log_subset X X r
  rw [fixedVerifier_lang] at hs
  obtain ⟨K,hK⟩ := profile_agrees_inP ha
  refine ⟨K,fun k hk x y hy he w hw => ?_⟩
  by_contra! hle
  exact hy (hs ((hK k hk x y he).mp (hc x w hw hle)))

/-- A single additional observer suffices to rule out reusing fixed
payloads indefinitely. For each polynomial the depth threshold is
uniform in both payloads, the exponent, and the total length. -/
theorem payload_floor (r : Polynomial ℕ) :
    ∃ K, ∀ k ≥ K, ∀ d m x y, Pair k d m x y → r.eval m < 2^(x.length+1) := by
  obtain ⟨K,hK⟩ := long_witness r
  refine ⟨K,fun k hk d m x y hh => ?_⟩
  obtain ⟨_,_,ht,hx,hy,he⟩ := hh
  have hx' := (label_iff _ _).mp hx
  have hy' : word m y ∉ FixedClocks.language fixed := mt (label_iff _ _).mpr
    (fun h => Bool.false_ne_true (hy.symm.trans h))
  rw [word,fixed,FixedClocks.at_packed] at hx'
  obtain ⟨w,hw,ha⟩ := hx'
  have hb := hK k hk _ _ hy' he.sound w ((fixedVerifier_atWord _ _ _ _).mpr ⟨hw,ha⟩)
  rw [length_word ht] at hb
  exact hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hw))

theorem no_fixed_payloads :
    ∃ K, ∀ k ≥ K, ∀ x y : Word, ∀ m ≥ 2^(x.length+1), ∀ d, ¬ Pair k d m x y := by
  obtain ⟨K,hK⟩ := payload_floor X
  refine ⟨K,fun k hk x y m hm d hp => ?_⟩
  have hh := hK k hk d m x y hp
  rw [eval_X] at hh
  exact hm.not_gt hh

/-- At successful lengths the common short suffix still has to be
longer than any fixed multiple of the logarithm of the total length,
once enough certified tests have entered. -/
theorem size_gap (r : Polynomial ℕ) :
    ∃ K, ∀ k ≥ K, ∀ d m, hit k d m = true →
      ∃ s : ℕ, s^d ≤ m ∧ r.eval m < 2^(s+1) := by
  obtain ⟨K,hK⟩ := payload_floor r
  refine ⟨K,fun k hk d m hh => ?_⟩
  obtain ⟨x,y,hp⟩ := (hit_iff _ _ _).mp hh
  exact ⟨x.length,hp.2.1,hK k hk d m x y hp⟩

/-- Every fixed multiple of k times log₂(k), raised to k, eventually
lower-bounds the length of any successful pair. This is a constraint
on a finite search, not a bound on the running time of all deciders. -/
theorem length_floor (c : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ m, hit k k m = true → (c*k*Nat.log 2 k)^k ≤ m := by
  obtain ⟨K,hK⟩ := size_gap (X^(c+1))
  refine ⟨K+1,fun k hk m hh => ?_⟩
  obtain ⟨s,hs,he⟩ := hK k (by omega) k m hh
  rw [eval_pow,eval_X] at he
  have hm := (necessary hh).2
  have hpos := (necessary hh).1
  have bound : ∀ j : ℕ, 2^j ≤ m^(c+1) → j ≤ s := by
    intro j hj
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hj.trans_lt he))
  have hk' : k ≤ s := bound k (calc
    2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
    _ ≤ m := hm
    _ ≤ m^(c+1) := by simpa using
      (Nat.pow_le_pow_right (show 0 < m by omega) (show 1 ≤ c+1 by omega)))
  have hlog : c*k*Nat.log 2 k ≤ s := bound _ (calc
    2^(c*k*Nat.log 2 k) = ((2^(Nat.log 2 k))^k)^c := by
      rw [← pow_mul, ← pow_mul,show c*k*Nat.log 2 k = Nat.log 2 k*(k*c) by ring]
    _ ≤ (k^k)^c := Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (Nat.pow_log_le_self 2 (by omega : k ≠ 0)) _) _
    _ ≤ (s^k)^c := Nat.pow_le_pow_left (Nat.pow_le_pow_left hk' _) _
    _ ≤ m^c := Nat.pow_le_pow_left hs _
    _ ≤ m^(c+1) := Nat.pow_le_pow_right (by omega) (by omega))
  exact (Nat.pow_le_pow_left hlog k).trans hs

end Universal.Slice
end PvsNP
