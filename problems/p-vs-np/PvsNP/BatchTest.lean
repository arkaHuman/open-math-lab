import PvsNP.SparsePairs

/-!
# Arbitrarily large, disjoint batches with a sharp accuracy test

A valid batch at level k consists of k+1 pairs from the sparse search.
Each endpoint has a different length. A candidate classifier sees just the
word. The batch description and the word's position are *not* inputs to it.

Each P language gets exactly k+1 correct on every valid batch for all
sufficiently large k. For any NP language outside P, at every sufficiently
large k there is a valid batch on which it gets all 2(k+1) correct.

The set of valid batches is fixed and decidable. Finding one can require
vast resources. The theorem is a characterization, not a separation.
-/

namespace PvsNP.BatchTest

open SparsePairs PairSearch UniformDiagonal ProgramSound Filter

/-- Candidate index and the first successful proposal for each comparison. -/
structure Batch (k : ℕ) where
  idx : ℕ
  proposals : Fin (k + 1) → ℕ

variable {k m : ℕ} {B : Batch k}

def Batch.Valid (B : Batch k) : Prop :=
  B.idx ≤ k ∧ ∀ j : Fin (k + 1), First search (Nat.pair k j) B.idx (B.proposals j)

instance (B : Batch k) : Decidable B.Valid := by
  unfold Batch.Valid
  infer_instance

def Batch.stage (B : Batch k) (j : Fin (k + 1)) :=
  Nat.pair (Nat.pair (Nat.pair k j) B.idx) (B.proposals j)

def Batch.word (B : Batch k) (j : Fin (k + 1)) (v : Bool) : Word :=
  endpoint (B.stage j) v

/-- Count the correct predictions at the two words of one pair. -/
def hits (f : Word → Bool) (B : Batch k) (j : Fin (k + 1)) : ℕ :=
  (f (B.word j true)).toNat + (!f (B.word j false)).toNat

def score (f : Word → Bool) (B : Batch k) : ℕ := ∑ j, hits f B j

theorem Batch.Valid.unique {D : Batch k} (h : B.Valid) (hd : D.Valid)
    (he : B.idx = D.idx) : B = D := by
  have e : B.proposals = D.proposals := by
    funext j
    have hj := h.2 j
    rw [he] at hj
    exact first_unique hj (hd.2 j)
  cases B; cases D
  congr

theorem Batch.Valid.labels (h : B.Valid) (j : Fin (k + 1)) :
    challenges B.idx (B.word j true) = true ∧ challenges B.idx (B.word j false) = false := by
  have H := h.2 j
  simp only [word, endpoint, stage, inputs, pair_at, PairSearch.emit, ite_eq_left H,
    ↓reduceIte, Bool.false_eq_true]
  exact ⟨H.1.2.1, H.1.2.2.1⟩

theorem Batch.Valid.active (h : B.Valid) (j : Fin (k + 1)) : Active (B.stage j) := by
  obtain ⟨ht, hf⟩ := h.labels j
  intro he
  have e : B.word j true = B.word j false := he
  rw [e, hf] at ht
  cases ht

theorem Batch.Valid.correct (h : B.Valid) (j : Fin (k + 1)) (v : Bool) :
    SparsePairs.bit (B.word j v) = v := by
  simp only [word, SparsePairs.bit, endpoint_slot (h.active j), Nat.unpair_pair]
  cases v <;> rfl

/-- Equality of lengths already determines the entire batch and position.
The two widths k and m may initially be different. -/
theorem different_lengths {D : Batch m} (hb : B.Valid) (hd : D.Valid)
    {j : Fin (k + 1)} {l : Fin (m + 1)} {v w : Bool}
    (he : (B.word j v).length = (D.word l w).length) :
    k = m ∧ B.idx = D.idx ∧ j.val = l.val ∧ v = w := by
  obtain ⟨h, hv⟩ := fresh (hb.active j) (hd.active l) v w he
  simp only [Batch.stage, Nat.pair_eq_pair] at h
  exact ⟨h.1.1.1, h.1.2, h.1.1.2, hv⟩

/-- Any candidate outside P generates a valid batch for each sufficiently
large level. No search over *all* candidate indices is needed for this fact. -/
theorem valid_for {i : ℕ} {L : Lang} (h : ¬ InP L)
    (hi : ∀ x, challenges i x = true ↔ x ∈ L) (hk : i ≤ k) :
    ∃ B : Batch k, B.Valid ∧ B.idx = i := by
  have H (j : Fin (k+1)) : ∃ r, First search (Nat.pair k j) i r := by
    obtain ⟨x, y, hx, hy, hs, he⟩ := witnesses_at_depth h hi (Nat.pair k j)
    exact exists_first (hk.trans (Nat.left_le_pair _ _)) hx hy hs he
  choose r hr using H
  exact ⟨⟨i, r⟩, ⟨hk, hr⟩, rfl⟩

theorem nonempty (k : ℕ) : ∃ B : Batch k, B.Valid := by
  obtain ⟨B, hb, _⟩ := valid_for det_not_inP (fun _ => Iff.rfl) (Nat.zero_le k)
  exact ⟨B, hb⟩

theorem p_score (f : Word → Bool) (hp : InP {x | f x = true}) :
    ∀ᶠ k in atTop, ∀ B : Batch k, B.Valid → score f B = k+1 := by
  obtain ⟨d, hd, hok⟩ := complete hp
  have hc : Certified search (Encodable.encode d) :=
    (certified_iff ValidAt _).mpr ⟨d, Encodable.encodek d, hok⟩
  have he (x : Word) : search.test (Encodable.encode d) x = f x := by
    change dispatch testD _ _ = _
    rw [dispatch_encode]
    exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp hd x)
  filter_upwards [eventually_gt_atTop (Encodable.encode d)] with k hk
  intro B _
  have hon (j : Fin (k+1)) : hits f B j = 1 := by
    have e : search.test (Encodable.encode d) (B.word j true) =
        search.test (Encodable.encode d) (B.word j false) := by
      simp only [Batch.word, endpoint, inputs, Batch.stage, pair_at, Bool.false_eq_true, ↓reduceIte]
      exact equal_of_certified hc (hk.trans_le (Nat.left_le_pair k _))
    rw [he, he] at e
    rw [hits, e]
    cases f (B.word j false) <;> rfl
  simp [score, hon]

theorem perfect_signed (f : Word → Bool) (hnp : {x | f x = true} ∈ NP ∪ coNP)
    (h : ¬ InP {x | f x = true}) :
    ∀ᶠ k in atTop, ∃ B : Batch k, B.Valid ∧ score f B = 2 * (k+1) := by
  obtain ⟨i, hi⟩ := covers_signed hnp
  filter_upwards [eventually_ge_atTop i] with k hk
  obtain ⟨B, hb, he⟩ := valid_for (i := i) h hi hk
  have hf (x : Word) : challenges B.idx x = f x := by
    rw [he]
    exact Bool.eq_iff_iff.mpr (hi x)
  have hon (j : Fin (k+1)) : hits f B j = 2 := by
    have hv := hb.labels j
    rw [hf, hf] at hv
    rw [hits, hv.1, hv.2]
    rfl
  exact ⟨B, hb, by simp [score, hon, Nat.mul_comm]⟩

theorem perfect (f : Word → Bool) (hnp : InNP {x | f x = true})
    (h : ¬ InP {x | f x = true}) :
    ∀ᶠ k in atTop, ∃ B : Batch k, B.Valid ∧ score f B = 2 * (k+1) :=
  perfect_signed f (Or.inl hnp) h

/-- Even a single extra correct answer over half, on batches of unbounded
sizes, would suffice. A fixed predictor has to work without its batch index. -/
theorem separation_iff : PNeNP ↔ ∃ f : Word → Bool, InNP {x | f x = true} ∧
    ∃ᶠ k in atTop, ∃ B : Batch k, B.Valid ∧ k+1 < score f B := by
  constructor
  · intro h
    obtain ⟨L, hnp, hn⟩ := pNeNP_iff.mp h
    obtain ⟨d, hd⟩ := coverNP hnp
    have e : {x | testN d x = true} = L := Set.ext hd
    refine ⟨testN d, by rw [e]; exact hnp, ?_⟩
    have hf := perfect (testN d) (by rw [e]; exact hnp) (by rw [e]; exact hn)
    exact hf.frequently.mono fun k ⟨B, hb, hs⟩ => ⟨B, hb, by omega⟩
  · rintro ⟨f, hn, hf⟩ he
    obtain ⟨k, ⟨B, hb, hs⟩, heq⟩ := (hf.and_eventually (p_score f (p_eq_np_iff.mp he _ hn))).exists
    exact hs.ne (heq B hb).symm

end PvsNP.BatchTest
