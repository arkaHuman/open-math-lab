import PvsNP.Threshold

/-!
# Why the finite prefix construction cannot prove recurrence

The list of challenges includes both polarities of each verifier. An NP
classifier outside P would have infinitely many perfect batches *and*
infinitely many batches on which every prediction is wrong.

The least code that wins every batch through n therefore tends to infinity
unconditionally. This differs from `Threshold.winner n`, which only has to win
the single batch n. The latter is the sequence relevant to separation.
-/

namespace PvsNP.BatchTest
open Filter

theorem score_complement (f : Word → Bool) {k : ℕ} (B : Batch k) :
    score f B + score (fun x => !f x) B = 2 * (k+1) := by
  have h (j : Fin (k+1)) : hits f B j + hits (fun x => !f x) B j = 2 := by
    simp only [hits]
    cases f (B.word j true) <;> cases f (B.word j false) <;> rfl
  rw [score, score, ← Finset.sum_add_distrib]
  simp [h, Nat.mul_comm]

theorem often_zero (f : Word → Bool) (hnp : InNP {x | f x = true})
    (hp : ¬ InP {x | f x = true}) :
    ∃ᶠ n in atTop, correct f n = 0 := by
  have he : {x | (!f x) = true} = ({x | f x = true} : Lang)ᶜ := by
    ext x
    cases hx : f x <;> simp [hx]
  have hc : {x | (!f x) = true} ∈ coNP := by
    rw [he]
    change (({x | f x = true} : Lang)ᶜ)ᶜ ∈ NP
    rw [compl_compl]
    exact hnp
  have hn : ¬ InP {x | (!f x) = true} := by rwa [he, inP_compl_iff]
  apply (often_perfect_signed (fun x => !f x) (Or.inr hc) hn).mono
  intro n h
  have heq : correct f n + correct (fun x => !f x) n = 2 * half n :=
    score_complement f (atIndex n)
  omega

end PvsNP.BatchTest

namespace PvsNP.Threshold
open BatchTest VerifierCode Filter

theorem loses_often (i : ℕ) : ∃ᶠ n in atTop, wins i n = false := by
  by_cases hp : InP {x | langTest i x = true}
  · exact (eventually_half _ hp).frequently.mono fun n he => by simp [wins, he]
  · exact (often_zero _ (sound i) hp).mono fun n he => by simp [wins, he]

/-- A single verifier must win every batch through N. -/
def sweep (N i : ℕ) : Bool := decide (∀ n : Fin (N+1), wins i n = true)

theorem sweep_iff (N i : ℕ) :
    sweep N i = true ↔ ∀ n ≤ N, wins i n = true := by
  rw [sweep, decide_eq_true_eq]
  exact ⟨fun h n hn => h ⟨n, by omega⟩, fun h n => h n (by omega)⟩

theorem sweep_exists (N : ℕ) : ∃ i, sweep N i = true := by
  obtain ⟨i, _, h⟩ := fit_prefix N
  refine ⟨i, (sweep_iff N i).mpr fun n hn => ?_⟩
  rw [wins, decide_eq_true_eq, h n hn, half]
  omega

def prefixWinner (N : ℕ) : ℕ := Nat.find (sweep_exists N)

theorem prefix_spec (N : ℕ) : ∀ n ≤ N, wins (prefixWinner N) n = true :=
  (sweep_iff _ _).mp (Nat.find_spec (sweep_exists N))

theorem winner_le_prefix (N : ℕ) : winner N ≤ prefixWinner N :=
  least (prefix_spec N N le_rfl)

theorem monotone_prefix : Monotone prefixWinner := by
  intro n m hnm
  apply Nat.find_min' (sweep_exists n)
  exact (sweep_iff _ _).mpr fun t ht => prefix_spec m t (ht.trans hnm)

/-- No finite set of verifier descriptions suffices for fitting arbitrarily
large prefixes, whether or not P equals NP. -/
theorem prefix_escapes : Tendsto prefixWinner atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h (i : Fin b) : ∀ᶠ N in atTop, prefixWinner N ≠ i.val := by
    obtain ⟨n, hn⟩ := (loses_often i).exists
    filter_upwards [eventually_ge_atTop n] with N hN
    intro he
    have hw := prefix_spec N n hN
    rw [he, hn] at hw
    cases hw
  filter_upwards [eventually_all.mpr h] with N hn
  exact le_of_not_gt fun hlt => hn ⟨_, hlt⟩ rfl

/-- A sharp oscillation criterion. A single verifier must attain both
extreme scores infinitely often. -/
theorem separation_iff_extremes : PNeNP ↔ ∃ i,
    (∃ᶠ n in atTop, correct (langTest i) n = 2 * half n) ∧
    (∃ᶠ n in atTop, correct (langTest i) n = 0) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := separation_iff_recurs.mp h
    have hh : ∃ᶠ n in atTop, half n < correct (langTest i) n := by
      simpa only [frequently_atTop, wins, decide_eq_true_eq] using hi
    have hp := (often_beats_half_iff _ (sound i)).mp hh
    exact ⟨i, often_perfect _ (sound i) hp, often_zero _ (sound i) hp⟩
  · rintro ⟨i, _, hz⟩ heq
    obtain ⟨n, hn, he⟩ := (hz.and_eventually
      (eventually_half _ (p_eq_np_iff.mp heq _ (sound i)))).exists
    rw [hn, half] at he
    omega

end PvsNP.Threshold

