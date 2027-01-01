import PvsNP.ShortScore

/-!
# First successes at the new score

When the score rises from N-1 to N, every certificate achieving the new
score requires exactly N instructions. At sufficiently high records, no
accepting witness for such a tape is as short as a prescribed logarithmic
bound. This holds even for accepting witnesses other than the one in
the certificate.
-/

namespace PvsNP.Universal.Positive
open Advice Polynomial

def Record (N : ℕ) : Prop := high (N-1) < high N

instance (N : ℕ) : Decidable (Record N) := by unfold Record; infer_instance

theorem exact_length {N : ℕ} (hr : Record N) {t : List Op} {w : Word}
    (hl : t.length ≤ N) (h : miss (high N) t w = true) : t.length = N := by
  have hp : 0 < high N := (Nat.zero_le _).trans_lt hr
  by_contra! hn
  exact hr.not_ge ((le_high hp).mpr ((success_iff _ _).mpr ⟨t,w,by omega,h⟩))

theorem records_iff :
    (∀ k, FiniteChallenge.Solved fixed k) ↔ ∀ b, ∃ N ≥ b, Record N := by
  refine every_depth_iff.trans ?_
  constructor
  · intro h b
    obtain ⟨m,hm⟩ := high_iff.mpr h (high b)
    let n := Nat.find (show ∃ j, high b < high j from ⟨m,hm⟩)
    have hn : high b < high n := Nat.find_spec (show ∃ j, high b < high j from ⟨m,hm⟩)
    have hb : b < n := by_contra fun e =>
      hn.not_ge (high_mono (le_of_not_gt e))
    have hmin : high (n-1) ≤ high b := le_of_not_gt
      (Nat.find_min (show ∃ j, high b < high j from ⟨m,hm⟩)
        (show n-1 < n by omega))
    exact ⟨n,hb.le,hmin.trans_lt hn⟩
  · intro h he
    obtain ⟨a,b,hb⟩ := high_stable_iff.mpr he
    obtain ⟨N,hn,hr⟩ := h (b+1)
    unfold Record at hr
    rw [hb N (by omega),hb (N-1) (by omega)] at hr
    exact lt_irrefl a hr

theorem all_witnesses (r : Polynomial ℕ) :
    ∃ K, ∀ k ≥ K, ∀ t w, miss k t w = true →
      ∀ u, result t u = true → r.eval t.length < 2^(u.length+1) := by
  obtain ⟨f,hf,hcode⟩ := unary_decode
  obtain ⟨K,hK⟩ := eventually_misses_list hf r
  refine ⟨K,fun k hk t w h u hu => ?_⟩
  obtain ⟨i,hi,he⟩ := hcode u
  by_contra! hle
  have hb : t.length ≤ (encode t).length := by rw [length_encode]; omega
  have hm := hK k hk t w h i (hi.le.trans (hle.trans (poly_eval_mono r hb)))
  rw [he] at hm
  exact Bool.false_ne_true (hm.symm.trans hu)

/-- No separation hypothesis is needed for the eventual constraint.
If the score stabilizes there are no records beyond that point. -/
theorem record_floor (r : Polynomial ℕ) :
    ∃ B, ∀ N ≥ B, Record N →
      ∀ t w, List.length t ≤ N → miss (high N) t w = true →
        ∀ u, result t u = true → r.eval N < 2^(u.length+1) := by
  obtain ⟨K,hK⟩ := all_witnesses r
  by_cases h : P = NP
  · obtain ⟨a,b,hb⟩ := high_stable_iff.mpr h
    refine ⟨b+1,fun N hn hr => ?_⟩
    unfold Record at hr
    rw [hb N (by omega),hb (N-1) (by omega)] at hr
    exact (lt_irrefl a hr).elim
  · obtain ⟨B,hB⟩ := high_iff.mpr h K
    refine ⟨B,fun N hn hr t w hl hm u hu => ?_⟩
    have ht := exact_length hr hl hm
    simpa only [ht] using hK (high N) (hB.le.trans (high_mono hn)) t w hm u hu

end PvsNP.Universal.Positive
