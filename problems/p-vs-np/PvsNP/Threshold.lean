import PvsNP.BatchStream
import PvsNP.VerifierCode
import PvsNP.PairLimits

/-!
# A numerical sequence whose escape to infinity is equivalent to P = NP

`winner n` is the least natural-number code of an NP language scoring
above half on the nth batch. It exists at each n by finite fitting.
It may change completely from one n to the next.

All searches in the definitions terminate. Their cost is not claimed to
be feasible. In particular `langTest` can enumerate all witnesses. The
class NP enters through the proved soundness and completeness of its codes.
-/

namespace PvsNP.Threshold

open BatchTest VerifierCode Filter

def wins (i n : ℕ) : Bool := decide (half n < correct (langTest i) n)

theorem separation_iff_recurs : PNeNP ↔ ∃ i : ℕ, ∀ N : ℕ, ∃ n ≥ N, wins i n = true := by
  constructor
  · intro h
    obtain ⟨L, hn, hp⟩ := pNeNP_iff.mp h
    obtain ⟨i, hi⟩ := VerifierCode.complete hn
    have e : {x | langTest i x = true} = L := Set.ext hi
    have hnp : ¬ InP {x | langTest i x = true} := by rw [e]; exact hp
    refine ⟨i, ?_⟩
    simpa only [wins, decide_eq_true_eq, frequently_atTop] using
      (often_beats_half_iff _ (sound i)).mpr hnp
  · rintro ⟨i, hi⟩ he
    have hf : ∃ᶠ n in atTop, half n < correct (langTest i) n := by
      simpa only [wins, decide_eq_true_eq, frequently_atTop] using hi
    exact (often_beats_half_iff _ (sound i)).mp hf (p_eq_np_iff.mp he _ (sound i))

def wordsAt (n : ℕ) : Finset Word :=
  Finset.univ.image fun j : Fin (level n + 1) × Bool => (atIndex n).word j.1 j.2

/-- For any finite prefix of the stream a *single* P classifier can score
perfectly on every batch in that prefix. Its description may depend on N. -/
theorem fit_prefix (N : ℕ) :
    ∃ i, InP {x | langTest i x = true} ∧
      ∀ n ≤ N, correct (langTest i) n = 2 * half n := by
  let S := (Finset.range (N+1)).biUnion wordsAt
  obtain ⟨M, A, hM, hA⟩ := SparsePairs.fit_finite S
  have hp : InP A := ⟨M, 1, hM⟩
  obtain ⟨i, hi⟩ := VerifierCode.complete hp.inNP
  have e : {x | langTest i x = true} = A := Set.ext hi
  refine ⟨i, by rw [e]; exact hp, fun n hn => ?_⟩
  have label (j : Fin (level n + 1)) (v : Bool) :
      langTest i ((atIndex n).word j v) = v := by
    have hm : (atIndex n).word j v ∈ S :=
      Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨(j, v), Finset.mem_univ _, rfl⟩⟩
    apply Bool.eq_iff_iff.mpr
    rw [hi, hA _ hm]
    change SparsePairs.bit _ = true ↔ _
    rw [(valid_at n).correct]
  have h (j : Fin (level n+1)) : hits (langTest i) (atIndex n) j = 2 := by
    rw [hits, label, label]
    rfl
  simp [correct, score, h, half, Nat.mul_comm]

theorem has_winner (n : ℕ) : ∃ i, wins i n = true := by
  obtain ⟨i, _, hi⟩ := fit_prefix n
  refine ⟨i, ?_⟩
  rw [wins, decide_eq_true_eq, hi n le_rfl, half]
  omega

/-- A single total sequence, fixed independently of the truth of P = NP. -/
def winner (n : ℕ) : ℕ := Nat.find (has_winner n)

theorem wins_at (n : ℕ) : wins (winner n) n = true := Nat.find_spec (has_winner n)

theorem least {i n : ℕ} (h : wins i n = true) : winner n ≤ i :=
  Nat.find_min' (has_winner n) h

theorem escape_iff : Tendsto winner atTop atTop ↔ P = NP := by
  constructor
  · intro he
    by_contra h
    obtain ⟨i, hi⟩ := separation_iff_recurs.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually (eventually_gt_atTop i))
    obtain ⟨n, hn, hw⟩ := hi N
    exact (hN n hn).not_ge (least hw)
  · intro he
    apply tendsto_atTop.mpr
    intro b
    have h (i : Fin b) : ∀ᶠ n in atTop, wins i n = false := by
      filter_upwards [eventually_half _ (p_eq_np_iff.mp he _ (sound i))] with n hn
      simp [wins, hn]
    filter_upwards [eventually_all.mpr h] with n hn
    exact le_of_not_gt fun hlt =>
      Bool.false_ne_true ((hn ⟨winner n, hlt⟩).symm.trans (wins_at n))

/-- A bounded subsequence suffices. The proof reflects the distinction
between a bound recurring indefinitely and bounds fitted to finite samples. -/
theorem separation_iff_bounded_subsequence :
    PNeNP ↔ ∃ b : ℕ, ∀ N : ℕ, ∃ n ≥ N, winner n ≤ b := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := separation_iff_recurs.mp h
    refine ⟨i, fun N => ?_⟩
    obtain ⟨n, hn, hw⟩ := hi N
    exact ⟨n, hn, least hw⟩
  · rintro ⟨b, hb⟩ he
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((escape_iff.mpr he).eventually (eventually_gt_atTop b))
    obtain ⟨n, hn, hle⟩ := hb N
    exact (hN n hn).not_ge hle

end PvsNP.Threshold

