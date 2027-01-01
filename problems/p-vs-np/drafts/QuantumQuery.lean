import Mathlib

/-!
# Quantum query complexity: the polynomial method

Draft.
-/

set_option linter.unusedSectionVars false

namespace PvsNP.QuantumQuery

open Finset

/-- The sign `(-1)^b` of a bit, as an element of a ring. -/
def sgn {R : Type*} [Ring R] (b : Bool) : R := if b then -1 else 1

@[simp] lemma sgn_true {R : Type*} [Ring R] : (sgn true : R) = -1 := rfl
@[simp] lemma sgn_false {R : Type*} [Ring R] : (sgn false : R) = 1 := rfl

lemma sgn_mul_self {R : Type*} [Ring R] (b : Bool) : (sgn b : R) * sgn b = 1 := by
  cases b <;> simp

lemma map_sgn {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (b : Bool) :
    φ (sgn b) = sgn b := by
  cases b <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character `χ_S(x) = ∏_{i ∈ S} (-1)^{x i}`. -/
def chi {R : Type*} [CommRing R] (S : Finset ι) (x : ι → Bool) : R := ∏ i ∈ S, sgn (x i)

lemma chi_eq_prod_univ {R : Type*} [CommRing R] (S : Finset ι) (x : ι → Bool) :
    (chi S x : R) = ∏ i, if i ∈ S then sgn (x i) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl

lemma chi_mul {R : Type*} [CommRing R] (S S' : Finset ι) (x : ι → Bool) :
    (chi S x : R) * chi S' x = chi (symmDiff S S') x := by
  rw [chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;>
    simp [h1, h2, Finset.mem_symmDiff, sgn_mul_self]

lemma map_chi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (T : Finset ι)
    (x : ι → Bool) : φ (chi T x) = chi T x := by
  simp [chi, map_prod, map_sgn]

@[simp] lemma chi_empty {R : Type*} [CommRing R] (x : ι → Bool) : (chi ∅ x : R) = 1 := by
  simp [chi]

@[simp] lemma chi_singleton {R : Type*} [CommRing R] (i : ι) (x : ι → Bool) :
    (chi {i} x : R) = sgn (x i) := by
  simp [chi]

lemma card_symmDiff_le (S S' : Finset ι) : (symmDiff S S').card ≤ S.card + S'.card :=
  (Finset.card_le_card (symmDiff_le_sup (a := S) (b := S'))).trans (Finset.card_union_le _ _)

variable (ι) in
/-- Functions of degree at most `d`: the `R`-span of the characters `χ_S` with `#S ≤ d`. -/
def lowDeg (R : Type*) [CommRing R] (d : ℕ) : Submodule R ((ι → Bool) → R) :=
  Submodule.span R (Set.range fun S : {S : Finset ι // S.card ≤ d} => (chi S.1 : _ → R))

section LowDeg

variable {R : Type*} [CommRing R]

lemma chi_mem_lowDeg {S : Finset ι} {d : ℕ} (h : S.card ≤ d) :
    (chi S : (ι → Bool) → R) ∈ lowDeg ι R d :=
  Submodule.subset_span ⟨⟨S, h⟩, rfl⟩

lemma lowDeg_mono {d e : ℕ} (h : d ≤ e) : lowDeg ι R d ≤ lowDeg ι R e := by
  apply Submodule.span_mono
  rintro _ ⟨S, rfl⟩
  exact ⟨⟨S.1, S.2.trans h⟩, rfl⟩

lemma const_mem_lowDeg (c : R) (d : ℕ) : (fun _ => c : (ι → Bool) → R) ∈ lowDeg ι R d := by
  have : (fun _ => c : (ι → Bool) → R) = c • (chi ∅ : (ι → Bool) → R) := by
    funext x; simp
  rw [this]
  exact Submodule.smul_mem _ _ (chi_mem_lowDeg (by simp))

lemma mul_mem_lowDeg {f g : (ι → Bool) → R} {d e : ℕ} (hf : f ∈ lowDeg ι R d)
    (hg : g ∈ lowDeg ι R e) : f * g ∈ lowDeg ι R (d + e) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [lowDeg, lowDeg, Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨S, rfl⟩, _, ⟨S', rfl⟩, rfl⟩
  have : (chi S.1 : (ι → Bool) → R) * chi S'.1 = chi (symmDiff S.1 S'.1) := by
    funext x; exact chi_mul _ _ _
  show (chi S.1 : (ι → Bool) → R) * chi S'.1 ∈ _
  rw [this]
  exact chi_mem_lowDeg ((card_symmDiff_le _ _).trans (Nat.add_le_add S.2 S'.2))

end LowDeg

end PvsNP.QuantumQuery
