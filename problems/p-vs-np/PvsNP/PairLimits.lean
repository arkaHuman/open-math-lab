import PvsNP.SparsePairs
import PvsNP.CircuitSimulation

/-!
# Three tests of the sparse-pair approach

* A proposed NP certificate that proves the input is an endpoint cannot
  cover infinitely many endpoints, even if it ignores orientation.
* A single bit of advice per length solves every active comparison, but
  the resulting language is outside NP and coNP.
* Every finite sample fits a one-step decider. Keeping the same decider
  for all samples is impossible.
-/

namespace PvsNP.SparsePairs
open PairSearch UniformDiagonal Simulation Filter

def endpoints : Lang := {x | ∃ n, Active n ∧ ∃ v, x = endpoint n v}

variable {L : Lang}

theorem off_sample (h : L ∈ NP ∪ coNP) (hu : ∀ b : ℕ, ∃ x ∈ L, b ≤ List.length x)
    (b : ℕ) : ∃ x ∈ L, b ≤ List.length x ∧ x ∉ endpoints := by
  obtain ⟨x, hx, hb, he⟩ := every_slot_type h hu b 2
  refine ⟨x, hx, hb, ?_⟩
  rintro ⟨n, hn, v, rfl⟩
  rw [endpoint_slot hn v, Option.some.injEq, Nat.pair_eq_pair] at he
  cases v <;> simp at he

theorem endpoint_certificates_bounded (hl : L ∈ NP ∪ coNP) (hs : L ⊆ endpoints) :
    ∃ b : ℕ, ∀ x ∈ L, List.length x < b := by
  by_contra! hu
  obtain ⟨x, hx, _, hn⟩ := off_sample hl hu 0
  exact hn (hs hx)

/-- A language that succeeds infinitely often must make false positive
and false negative predictions on arbitrarily long reserved words. -/
theorem unavoidable_errors (h : InNP L)
    (hw : ∃ᶠ n in atTop, Active n ∧ Matches L n) (b : ℕ) :
    (∃ x ∈ sample, b ≤ List.length x ∧ x ∈ L ∧ x ∉ target) ∧
    (∃ y ∈ sample, b ≤ List.length y ∧ y ∉ L ∧ y ∈ target) := by
  have nh := (perfect_often_iff h).mp hw
  have nc : ¬ InP Lᶜ := mt inP_compl_iff.mp nh
  have hc : Lᶜ ∈ coNP := by
    change (Lᶜ)ᶜ ∈ NP
    rw [compl_compl]
    exact h
  obtain ⟨x, hx, bx, sx, fx⟩ := both_labels (L := L) (Or.inl h)
    (unbounded_of_not_inP nh) b false
  obtain ⟨y, hy, by', sy, fy⟩ := both_labels (L := Lᶜ) (Or.inr hc)
    (unbounded_of_not_inP nc) b true
  exact ⟨⟨x, sx, bx, hx, fun ht => Bool.false_ne_true (fx.symm.trans ht)⟩,
    ⟨y, sy, by', hy, fy⟩⟩

/-- One answer bit at length n. If no word was reserved, use false. -/
def adviceBit (n : ℕ) : Bool :=
  match Buckets.reservation tests n with
  | some (_, j) => j.unpair.2 == 1
  | none => false

def byLength : Lang := {x | adviceBit x.length = true}

theorem advice_on_sample {x : Word} (h : x ∈ sample) : adviceBit x.length = bit x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h
  have e := Buckets.bucket_iff.mp hj
  rw [adviceBit, e, bit]
  change slot x = some j at hj
  rw [hj]

theorem advice_perfect {n : ℕ} (hn : Active n) : Matches byLength n := by
  have eq (v : Bool) := iff_of_eq (congrArg (· = true) (advice_on_sample (endpoint_mem hn v)))
  exact ⟨eq true, eq false⟩

theorem advice_constant (n : ℕ) :
    ∃ s ≤ 3, ∃ C : Circuit n s, ∀ x, List.ofFn x ∈ byLength ↔ C.eval x = true := by
  obtain ⟨s, hs, C, he⟩ := (cost_const (emptyCircuit n) (adviceBit n)).realize
  refine ⟨s, hs, C, fun x => ?_⟩
  rw [he]
  simp only [byLength, Set.mem_ofPred_eq, List.length_ofFn]

theorem advice_outside : byLength ∉ NP ∪ coNP := by
  intro h
  have hu : ∀ b : ℕ, ∃ x ∈ byLength, b ≤ List.length x := by
    intro b
    obtain ⟨x, hx, hb, hs, ht⟩ := both_labels (L := Set.univ) (Or.inl inNP_univ)
      (fun m => ⟨List.replicate m false, trivial, le_of_eq List.length_replicate.symm⟩) b true
    exact ⟨x, (advice_on_sample hs).trans ht, hb⟩
  obtain ⟨x, hx, _, hs, he⟩ := both_labels h hu 0 false
  exact Bool.false_ne_true (he.symm.trans ((advice_on_sample hs).symm.trans hx))

/-- Even if both classified words and their labels are known, fitting any
finite sample in one step is no evidence for an asymptotic separation. -/
theorem fit_finite (S : Finset Word) :
    ∃ (M : Decider) (A : Lang), M.DecidesInTime A 1 ∧ ∀ x ∈ S, (x ∈ A ↔ x ∈ target) := by
  let b := S.sup List.length
  let A : Lang := {x | x.take b ∈ target}
  have hv : Visible A b := fun _ => by simp [A, List.take_take]
  obtain ⟨M, hm⟩ := hv.oneStep
  refine ⟨M, A, hm, fun x hx => ?_⟩
  have hl : x.length ≤ b := Finset.le_sup (f := List.length) hx
  simp [A, List.take_of_length_le hl]

end PvsNP.SparsePairs
