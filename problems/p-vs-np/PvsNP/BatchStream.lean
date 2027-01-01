import PvsNP.BatchTest
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Encodable.Pi

/-!
# Enumerate all the valid batches in one fixed order

Every term in the sequence is a valid batch. Its size tends to infinity.
Neither the sequence nor its labels depend on the classifier being scored.
No resource bound on computing a term of the sequence is claimed.
-/

namespace PvsNP.BatchTest

open Filter

instance (k : ℕ) : Encodable (Batch k) :=
  Encodable.ofEquiv (ℕ × (Fin (k+1) → ℕ))
    ⟨fun B => (B.idx, B.proposals), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

abbrev Entry := Σ k, {B : Batch k // B.Valid}

theorem entry_infinite : Infinite Entry := by
  apply Infinite.of_surjective (fun u : Entry => u.1)
  intro k
  obtain ⟨B, hb⟩ := nonempty k
  exact ⟨⟨k, B, hb⟩, rfl⟩

/-- Enumerating the decidable range skips malformed descriptions and
ensures no duplicates. The proof of infinitude ensures termination. -/
def stream : ℕ ≃ Entry :=
  letI : Infinite Entry := entry_infinite
  letI : Denumerable Entry := Denumerable.ofEncodableOfInfinite Entry
  (Denumerable.eqv Entry).symm

def level (n : ℕ) := (stream n).1

def atIndex (n : ℕ) : Batch (level n) := (stream n).2.val

theorem valid_at (n : ℕ) : (atIndex n).Valid := (stream n).2.property

theorem fiber_injective (k : ℕ) : Function.Injective
    (fun b : {B : Batch k // B.Valid} => (⟨b.val.idx, Nat.lt_succ_of_le b.property.1⟩ : Fin (k+1))) := by
  intro b c he
  exact Subtype.ext (b.property.unique c.property (congrArg Fin.val he))

theorem grows : Tendsto level atTop atTop := by
  classical
  have finite_level (k : ℕ) : ∀ᶠ n in atTop, level n ≠ k := by
    let _ : Finite {B : Batch k // B.Valid} := Finite.of_injective _ (fiber_injective k)
    have avoid : ∀ᶠ n in atTop, ∀ b : {B : Batch k // B.Valid}, stream n ≠ ⟨k, b⟩ := by
      apply eventually_all.mpr
      intro b
      filter_upwards [eventually_gt_atTop (stream.symm ⟨k, b⟩)] with n hn
      intro h
      rw [← h, stream.symm_apply_apply] at hn
      exact hn.false
    filter_upwards [avoid] with n hn
    unfold level
    generalize stream n = e at *
    obtain ⟨j, b⟩ := e
    intro he
    change j = k at he
    subst j
    exact hn b rfl
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_all.mpr (fun k : Fin m => finite_level k.val)] with n hn
  exact le_of_not_gt fun h => hn ⟨level n, h⟩ rfl

def correct (f : Word → Bool) (n : ℕ) : ℕ := score f (atIndex n)

def half (n : ℕ) : ℕ := level n + 1

theorem eventually_half (f : Word → Bool) (hp : InP {x | f x = true}) :
    ∀ᶠ n in atTop, correct f n = half n := by
  filter_upwards [grows.eventually (p_score f hp)] with n hn
  exact hn _ (valid_at n)

/-- Arbitrarily good batches do occur in this particular enumeration.
A finite prefix can contain only finitely many levels. -/
theorem often_perfect_signed (f : Word → Bool) (hnp : {x | f x = true} ∈ NP ∪ coNP)
    (hn : ¬ InP {x | f x = true}) :
    ∃ᶠ n in atTop, correct f n = 2 * half n := by
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hk, B, hb, hs⟩ := ((eventually_gt_atTop ((Finset.range N).sup level)).and
    (perfect_signed f hnp hn)).exists
  obtain ⟨n, he⟩ := stream.surjective ⟨k, B, hb⟩
  have hlev : level n = k := congrArg Sigma.fst he
  refine ⟨n, ?_, ?_⟩
  · by_contra! hn'
    exact hk.not_ge (hlev ▸ (Finset.le_sup (f := level) (Finset.mem_range.mpr hn')))
  · change score f (stream n).2.val = 2 * ((stream n).1 + 1)
    rw [he]
    exact hs

theorem often_perfect (f : Word → Bool) (hnp : InNP {x | f x = true})
    (hn : ¬ InP {x | f x = true}) :
    ∃ᶠ n in atTop, correct f n = 2 * half n :=
  often_perfect_signed f (Or.inl hnp) hn

theorem often_beats_half_iff (f : Word → Bool) (hnp : InNP {x | f x = true}) :
    (∃ᶠ n in atTop, half n < correct f n) ↔ ¬ InP {x | f x = true} := by
  constructor
  · intro h hp
    obtain ⟨_, hlt, he⟩ := (h.and_eventually (eventually_half f hp)).exists
    exact hlt.ne he.symm
  · intro h
    apply (often_perfect f hnp h).mono
    intro n hn
    rw [hn, half]
    omega

/-- Net correct minus incorrect over the first n complete batches. -/
def lead (f : Word → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, 2 * ((correct f i : ℤ) - half i)

theorem bounded_lead_iff (f : Word → Bool) (hnp : InNP {x | f x = true}) :
    (∃ b : ℤ, ∀ n, |lead f n| ≤ b) ↔ InP {x | f x = true} := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra h
    obtain ⟨n, he, hbig⟩ := ((often_perfect f hnp h).and_eventually
      (grows.eventually (eventually_gt_atTop b.toNat))).exists
    have h1 := abs_le.mp (hb n)
    have h2 := abs_le.mp (hb (n+1))
    rw [lead, Finset.sum_range_succ, he, ← lead, half] at h2
    omega
  · intro hp
    obtain ⟨N, h⟩ := eventually_atTop.mp (eventually_half f hp)
    have cutoff (n : ℕ) : lead f n = lead f (min n N) := by
      induction n with
      | zero => simp
      | succ n ih =>
        by_cases hn : N ≤ n
        · rw [min_eq_right (by omega : N ≤ n+1), lead, Finset.sum_range_succ, h n hn, ← lead,
            ih, min_eq_right hn]
          simp
        · rw [min_eq_left (by omega : n+1 ≤ N)]
    let b := (Finset.range (N+1)).sup (fun i => (lead f i).natAbs)
    refine ⟨b, fun n => ?_⟩
    rw [cutoff]
    have hb : (lead f (min n N)).natAbs ≤ b :=
      Finset.le_sup (f := fun i => (lead f i).natAbs) (Finset.mem_range.mpr (by omega))
    simpa using (Int.ofNat_le.mpr hb)

end PvsNP.BatchTest
