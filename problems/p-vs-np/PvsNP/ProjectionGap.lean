import PvsNP.Projection
import PvsNP.ProjectionHardwire
import PvsNP.NPPoly
import PvsNP.QuantitativeGap
import PvsNP.Correlation

/-!
# The precise nonuniform statement and its consequences

Polynomial elimination of existential inputs is equivalent to NP ⊆ P/poly.
It is enough to consider one fixed linear-time verifier on instruction
tapes. Failure of this polynomial bound implies P ≠ NP. The converse
implication from P ≠ NP to failure of the bound is not proved.
-/

namespace PvsNP.Projection
open Simulation Filter CountingGap

theorem tape_iff : HasPolyCircuits Tape.language ↔ PolyBound :=
  ⟨fun h => of_slices (Tape.poly_input_circuits h), fun h => np_poly_of_bound h Tape.tape_inNP⟩

theorem np_poly_iff : (∀ L : Lang, InNP L → HasPolyCircuits L) ↔ PolyBound :=
  ⟨fun h => tape_iff.mp (h _ Tape.tape_inNP), fun h _ => np_poly_of_bound h⟩

theorem gap_iff : ¬ PolyBound ↔ ∀ p : Polynomial ℕ, ∃ n m s : ℕ,
    ∃ C : Circuit (n+m) s, ∀ t ≤ p.eval s, ∀ D : Circuit n t,
      ¬ ∀ x, accepts C x ↔ D.eval x = true := by
  unfold PolyBound
  simp only [not_exists, not_forall, not_and]

theorem polynomial_cap (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ s : ℕ, p.eval s ≤ (s+2)^k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, fun s => ?_⟩
    rw [Polynomial.eval_add, pow_succ]
    have ha' := (ha s).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
    have hb' := (hb s).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
    exact (Nat.add_le_add ha' hb').trans (by rw [← mul_two]; gcongr; omega)
  | monomial a k =>
    refine ⟨k+a, fun s => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)

/-- Under NP ⊆ P/poly, even nonuniform existential circuits for the
specific hard tables would need exponentially many gates. The witness
length is unrestricted, and the same exponent works at every large n. -/
theorem hard_exponential_of_bound (h : PolyBound) :
    ∃ d : ℕ, ∀ᶠ n in atTop, ∀ m s : ℕ, ∀ C : Circuit (n+m) s,
      (∀ x, List.ofFn x ∈ hardLanguage ↔ accepts C x) → 2^n ≤ (s+2)^d := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨k, hk⟩ := polynomial_cap p
  refine ⟨k*2, ?_⟩
  filter_upwards [eventually_ge_atTop 1, polynomial_lt_pow ((2*Polynomial.X + 1)^2)]
    with n hn hn'
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X] at hn'
  intro m s C hC
  obtain ⟨t,ht,D,hd⟩ := hp C
  have hl : 2^n ≤ p.eval s * (2*n+1) := by
    by_contra! hlt
    have hb : p.eval s ≤ budget n :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2*n+1)).mpr (by omega)
    exact finite_lower_bound n hn t (ht.trans hb) D (fun x => (hC x).trans (hd x))
  have hle : 2*n+1 ≤ p.eval s := by
    by_contra! ha
    rw [sq] at hn'
    exact hn'.not_ge (hl.trans (Nat.mul_le_mul_right _ ha.le))
  rw [pow_mul, sq]
  exact hl.trans (Nat.mul_le_mul (hk s) (hle.trans (hk s)))

/-- Exhibiting subexponential existential circuits along an unbounded
sequence of lengths would suffice. The circuits need no uniform generator. -/
theorem separation_of_subexponential (h : ∀ d : ℕ, ∃ᶠ n in atTop, ∃ m s : ℕ,
    ∃ C : Circuit (n+m) s, (s+2)^d < 2^n ∧
      ∀ x, List.ofFn x ∈ hardLanguage ↔ accepts C x) : PNeNP := by
  intro he
  obtain ⟨d, hd⟩ := hard_exponential_of_bound (of_equal he)
  obtain ⟨n, ⟨m,s,C,hs,hc⟩, hl⟩ := ((h d).and_eventually hd).exists
  exact hs.not_ge (hl m s C hc)

/-- Even an inverse-polynomial correlation in either direction on an
unbounded set of lengths suffices for the other explicit tables. -/
theorem separation_of_correlation (p q : Polynomial ℕ)
    (h : ∃ᶠ n in atTop, ∃ m s : ℕ, s ≤ p.eval n ∧ ∃ C : Circuit (n+m) s,
      ∃ f : Bits n → Bool, (∀ x, accepts C x ↔ f x = true) ∧
      2^n ≤ q.eval n * (Correlation.score (Correlation.chosen n) f).natAbs) :
    PNeNP := by
  intro he
  obtain ⟨r, hr⟩ := of_equal he
  obtain ⟨n, ⟨m,s,hs,C,f,hc,hf⟩, hl⟩ :=
    (h.and_eventually (Correlation.negligible (r.comp p) q)).exists
  obtain ⟨u, hu, D, hd⟩ := hr C
  have heq : D.eval = f := funext fun x => Bool.eq_iff_iff.mpr ((hd x).symm.trans (hc x))
  rw [Polynomial.eval_comp] at hl
  rw [← heq] at hf
  exact (hl u (hu.trans (poly_eval_mono r hs)) D).not_ge hf

end PvsNP.Projection
