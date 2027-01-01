import PvsNP.Comm
import PvsNP.Khrapchenko

/-!
# Randomness helps in communication complexity

Deciding whether two `n`-bit strings are equal needs `n` bits of deterministic communication
(`Comm.neq_cost`). With shared random bits two bits are enough, with one-sided error `1/2`:
Alice and Bob share a random string `r`, Alice sends the parity of the bits of `x` selected by
`r`, Bob compares it with the same parity for `y`.

If `x = y` the two parities agree for every `r`. `card_mask_ne`: if `x ≠ y` they agree for
exactly half of all `r`.

So in this model the analogue of `P ≠ BPP` holds, while for Turing machines `P = BPP` is the
expected answer. Each model answers these questions in its own way, which is one reason the
restricted models do not settle the machine question.
-/

namespace PvsNP.RandComm

open PvsNP

variable {n : ℕ}

/-- The parity of the bits of `x` selected by `r`. -/
def mask (r x : Pt n) : Bool := parity fun i => r i && x i

/-- Flipping a selected position flips the masked parity. -/
theorem mask_flipAt (r x : Pt n) (i : Fin n) (hx : x i = true) :
    mask (flipAt r i) x = !mask r x := by
  unfold mask
  have e : (fun j => flipAt r i j && x j) = flipAt (fun j => r j && x j) i := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [flipAt_same, hx]
    · simp [flipAt_of_ne _ hj]
  rw [e, parity_flipAt]

/-- Flipping a position that is not selected changes nothing. -/
theorem mask_flipAt_of_false (r x : Pt n) (i : Fin n) (hx : x i = false) :
    mask (flipAt r i) x = mask r x := by
  unfold mask
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hx]
  · simp [flipAt_of_ne _ hj]

theorem flipAt_flipAt (r : Pt n) (i : Fin n) : flipAt (flipAt r i) i = r := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt_same]
  · simp [flipAt_of_ne _ hj]

/-- **Soundness.** If `x ≠ y`, the test "the two masked parities agree" passes for exactly
half of the random strings. -/
theorem card_mask_ne (x y : Pt n) (hxy : x ≠ y) :
    2 * (Finset.univ.filter fun r : Pt n => mask r x = mask r y).card = 2 ^ n := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  -- flipping `r` at a position where `x` and `y` differ toggles the outcome of the test
  have htoggle : ∀ r : Pt n, (mask (flipAt r i) x = mask (flipAt r i) y) ↔
      ¬ (mask r x = mask r y) := by
    intro r
    cases hxi : x i <;> cases hyi : y i
    · exact absurd (hxi.trans hyi.symm) hi
    · rw [mask_flipAt_of_false r x i hxi, mask_flipAt r y i hyi]
      cases mask r x <;> cases mask r y <;> simp
    · rw [mask_flipAt r x i hxi, mask_flipAt_of_false r y i hyi]
      cases mask r x <;> cases mask r y <;> simp
    · exact absurd (hxi.trans hyi.symm) hi
  have hcard : (Finset.univ.filter fun r : Pt n => mask r x = mask r y).card =
      (Finset.univ.filter fun r : Pt n => ¬ (mask r x = mask r y)).card := by
    refine Finset.card_bij (fun r _ => flipAt r i) (fun r hr => ?_) (fun r _ r' _ h => ?_)
      (fun r hr => ?_)
    · have h := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => ?_⟩
      exact (htoggle r).mp h' h
    · have := congrArg (fun z => flipAt z i) h
      simpa [flipAt_flipAt] using this
    · have h := (Finset.mem_filter.mp hr).2
      refine ⟨flipAt r i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoggle r).mpr h⟩,
        flipAt_flipAt r i⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Pt n)))
    (fun r => mask r x = mask r y)
  rw [← hcard] at hsum
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin] at hsum
  omega

/-- **The gap.** For different strings the shared-randomness test errs for exactly half of
the random strings and never errs for equal strings, using two bits of communication; every
deterministic protocol for the same problem has at least `2 ^ n` leaves. -/
theorem randomness_helps (n : ℕ) :
    (∀ x y : Pt n, x ≠ y →
        2 * (Finset.univ.filter fun r : Pt n => mask r x = mask r y).card = 2 ^ n) ∧
      ∀ p : Comm.Prot (Fin n → Bool) (Fin n → Bool) Bool, p.eval = Comm.neq n → 2 ^ n ≤ p.leaves :=
  ⟨card_mask_ne, fun p hp => (Comm.neq_cost n p hp).1⟩

end PvsNP.RandComm
