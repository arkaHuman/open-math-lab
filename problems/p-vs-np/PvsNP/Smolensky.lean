import Mathlib
import PvsNP.Khrapchenko

/-!
# Razborov–Smolensky: parity is hard for bounded-depth circuits with MOD-3 gates

An explicit function with an exponential lower bound against a real circuit class.

Circuits here (`Ckt`) are trees of unbounded fan-in OR gates and MOD-3 gates, with NOT for
free (so AND is available by De Morgan at no cost in depth). This is the class `AC⁰[3]`.

* `approx`: a circuit of depth `d` with `s` OR gates agrees, on all but `s * 2 ^ n / 2 ^ ℓ`
  inputs, with a function of degree at most `(2 ℓ) ^ d` over the field with three elements.
* `parity_agree_le`: a function of degree `D` agrees with parity on at most
  `#{U ⊆ [n] : |U| ≤ (n + D) / 2}` inputs.
* `smolensky`: so a circuit of depth `d` with `s` OR gates computing parity satisfies

    `2 ^ n * 2 ^ ℓ ≤ s * 2 ^ n + #{U : |U| ≤ (n + (2 ℓ) ^ d) / 2} * 2 ^ ℓ`  for every `ℓ ≥ 1`.

* `parity_lower_bound`: the explicit form. If `4 * ((2 ℓ) ^ d + 2) ^ 2 ≤ n` then
  `s ≥ 2 ^ ℓ / 4`. Taking `ℓ` of order `n ^ (1 / (2 d))` gives size exponential in
  `n ^ (1 / (2 d))`.

The circuits are trees, and `s` counts OR gates only (MOD-3 gates and negations are free). A
circuit with shared subcircuits of size `s` and depth `d` unfolds to a tree with at most
`s ^ d` gates, so for such circuits the bound reads `s ^ d ≥ 2 ^ ℓ / 4`.

"Degree" is measured in the basis of characters `chi U x = ∏_{i ∈ U} (-1) ^ (x i)`, which
avoids polynomial rings: `LowDeg D` is the span of the characters of at most `D` positions.
-/

namespace PvsNP.Smolensky

open Finset PvsNP

variable {n : ℕ}

/-- The field with three elements. -/
abbrev K := ZMod 3

/-- `1` for `false`, `-1` for `true`. -/
def sgn (b : Bool) : K := if b then -1 else 1

/-- `1` for `true`, `0` for `false`. -/
def ind (b : Bool) : K := if b then 1 else 0

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- The character of a set of positions. -/
def chi (U : Finset (Fin n)) (x : Pt n) : K := ∏ i, if i ∈ U then sgn (x i) else 1

theorem chi_mul (U V : Finset (Fin n)) : chi U * chi V = chi (symmDiff U V) := by
  funext x
  simp only [Pi.mul_apply, chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;>
    simp [hU, hV, Finset.mem_symmDiff, sgn_mul_self]

theorem chi_singleton (i : Fin n) (x : Pt n) : chi {i} x = sgn (x i) := by
  simp [chi, Finset.mem_singleton, Finset.prod_ite_eq']

theorem chi_empty : chi (∅ : Finset (Fin n)) = 1 := by
  funext x
  simp [chi]

/-- Functions of degree at most `D`: combinations of characters of at most `D` positions. -/
def LowDeg (D : ℕ) : Submodule K (Pt n → K) :=
  Submodule.span K (chi '' {U : Finset (Fin n) | U.card ≤ D})

theorem chi_mem {U : Finset (Fin n)} {D : ℕ} (h : U.card ≤ D) : chi U ∈ LowDeg D :=
  Submodule.subset_span ⟨U, h, rfl⟩

theorem lowDeg_mono {D D' : ℕ} (h : D ≤ D') :
    (LowDeg D : Submodule K (Pt n → K)) ≤ LowDeg D' :=
  Submodule.span_mono (Set.image_mono fun _ hU => le_trans hU h)

theorem one_mem (D : ℕ) : (1 : Pt n → K) ∈ LowDeg D := by
  rw [← chi_empty]
  exact chi_mem (by simp)

theorem mul_mem {D₁ D₂ : ℕ} {f g : Pt n → K} (hf : f ∈ LowDeg D₁) (hg : g ∈ LowDeg D₂) :
    f * g ∈ LowDeg (D₁ + D₂) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [LowDeg, LowDeg, Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨U, hU, rfl⟩, _, ⟨V, hV, rfl⟩, rfl⟩
  change chi U * chi V ∈ _
  rw [chi_mul]
  refine chi_mem ?_
  have hsub : symmDiff U V ⊆ U ∪ V := fun i hi => by
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact Finset.mem_union_left _ h.1
    · exact Finset.mem_union_right _ h.1
  have hU' : U.card ≤ D₁ := hU
  have hV' : V.card ≤ D₂ := hV
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem prod_mem {ι : Type} (s : Finset ι) (f : ι → Pt n → K) (D : ℕ)
    (h : ∀ j ∈ s, f j ∈ LowDeg D) : ∏ j ∈ s, f j ∈ LowDeg (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem (n := n) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := mul_mem (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    have e : (s.card + 1) * D = D + s.card * D := by ring
    rw [e]
    exact this

/-- The value of an input bit has degree one. -/
theorem ind_mem (i : Fin n) : (fun x : Pt n => ind (x i)) ∈ LowDeg 1 := by
  have e : (fun x : Pt n => ind (x i)) = (2 : K) • (1 : Pt n → K) + chi {i} := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, chi_singleton, smul_eq_mul, mul_one]
    cases x i <;> simp [ind, sgn] <;> decide
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem 1)) (chi_mem (by simp))

/-! ## Every function is a combination of characters -/

/-- The indicator of the point `a`, as a product of `n` factors of degree one. -/
def delta (a : Pt n) : Pt n → K :=
  ∏ i, ((2 : K) • (1 : Pt n → K) + (2 * sgn (a i)) • chi {i})

theorem delta_mem (a : Pt n) : delta a ∈ LowDeg n := by
  have h := prod_mem (n := n) Finset.univ
    (fun i => (2 : K) • (1 : Pt n → K) + (2 * sgn (a i)) • chi {i}) 1 fun i _ =>
      Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem 1))
        (Submodule.smul_mem _ _ (chi_mem (by simp)))
  simpa [delta] using h

theorem delta_apply (a x : Pt n) : delta a x = if x = a then 1 else 0 := by
  have hfac : ∀ i, ((2 : K) • (1 : Pt n → K) + (2 * sgn (a i)) • chi {i}) x =
      if x i = a i then 1 else 0 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, chi_singleton, smul_eq_mul, mul_one]
    cases x i <;> cases a i <;> simp [sgn] <;> decide
  rw [delta, Finset.prod_apply]
  simp only [hfac]
  by_cases hxa : x = a
  · subst hxa
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxa
    simp only [hxa, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem lowDeg_top : (LowDeg n : Submodule K (Pt n → K)) = ⊤ := by
  refine eq_top_iff.mpr fun h _ => ?_
  have e : h = ∑ a, h a • delta a := by
    funext x
    simp [Finset.sum_apply, delta_apply]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (delta_mem a)

/-! ## Parity is far from every function of low degree -/

theorem chi_univ (x : Pt n) : chi Finset.univ x = 1 + ind (parity x) := by
  have h1 : chi Finset.univ x = ∏ i : Fin n, (-1 : K) ^ (x i).toNat := by
    simp only [chi, Finset.mem_univ, ↓reduceIte]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp [sgn]
  rw [h1, Finset.prod_pow_eq_pow_sum]
  unfold parity
  by_cases hodd : Odd (∑ i, (x i).toNat)
  · rw [hodd.neg_one_pow]
    simp only [hodd, decide_true, ind, ↓reduceIte]
    decide
  · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow]
    simp [hodd, ind]

theorem chi_compl_mul (T : Finset (Fin n)) : chi Tᶜ * chi Finset.univ = chi T := by
  rw [chi_mul]
  congr 1
  ext i
  simp [Finset.mem_symmDiff]

/-- **Smolensky's lemma.** A function of degree at most `D` agrees with parity on at most as
many inputs as there are sets of at most `(n + D) / 2` positions. -/
theorem parity_agree_le (D : ℕ) (g : Pt n → K) (hg : g ∈ LowDeg D) :
    (univ.filter fun x : Pt n => g x = ind (parity x)).card ≤
      (univ.filter fun U : Finset (Fin n) => U.card ≤ (n + D) / 2).card := by
  classical
  set A := univ.filter fun x : Pt n => g x = ind (parity x) with hA
  set m := (n + D) / 2 with hm
  -- restriction to the agreement set
  let ρ : (Pt n → K) →ₗ[K] (A → K) := LinearMap.funLeft K K (Subtype.val : A → Pt n)
  have hρ : ∀ (h : Pt n → K) (a : A), ρ h a = h a.1 := fun h a => rfl
  -- on the agreement set every character is a function of degree at most `m`
  have hchar : ∀ T : Finset (Fin n), ρ (chi T) ∈ Submodule.map ρ (LowDeg m) := by
    intro T
    by_cases hT : T.card ≤ m
    · exact Submodule.mem_map_of_mem (chi_mem hT)
    · have hmem : chi Tᶜ * (1 + g) ∈ LowDeg m := by
        refine lowDeg_mono ?_ (mul_mem (chi_mem (le_refl _)) (Submodule.add_mem _ (one_mem D) hg))
        have hc : Tᶜ.card = n - T.card := by simp [Finset.card_compl]
        have hTn : T.card ≤ n := by simpa using Finset.card_le_univ T
        omega
      have heq : ρ (chi Tᶜ * (1 + g)) = ρ (chi T) := by
        funext a
        have ha : g a.1 = ind (parity a.1) := (Finset.mem_filter.mp a.2).2
        rw [hρ, hρ, ← chi_compl_mul T]
        simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, ha, chi_univ]
      rw [← heq]
      exact Submodule.mem_map_of_mem hmem
  -- hence every function on the agreement set is
  have htop : Submodule.map ρ (LowDeg m) = ⊤ := by
    refine eq_top_iff.mpr fun φ _ => ?_
    have hext : ρ (fun x => if hx : x ∈ A then φ ⟨x, hx⟩ else 0) = φ := by
      funext a
      rw [hρ]
      simp
    rw [← hext]
    have hall : (LowDeg n : Submodule K (Pt n → K)) ≤
        Submodule.comap ρ (Submodule.map ρ (LowDeg m)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨T, -, rfl⟩
      exact hchar T
    exact hall (by rw [lowDeg_top]; exact Submodule.mem_top)
  -- count dimensions
  have h1 : Module.finrank K (Submodule.map ρ (LowDeg m)) = A.card := by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h2 : Module.finrank K (Submodule.map ρ (LowDeg m)) ≤
      Module.finrank K (LowDeg m : Submodule K (Pt n → K)) := Submodule.finrank_map_le ρ _
  have h3 : Module.finrank K (LowDeg m : Submodule K (Pt n → K)) ≤
      (univ.filter fun U : Finset (Fin n) => U.card ≤ m).card := by
    have hset : chi '' {U : Finset (Fin n) | U.card ≤ m} =
        ((univ.filter fun U : Finset (Fin n) => U.card ≤ m).image chi : Set (Pt n → K)) := by
      ext f
      simp
    rw [LowDeg, hset]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  omega

/-! ## Circuits -/

/-- Circuits of unbounded fan-in, written as trees: OR gates, MOD-3 gates, and negation. -/
inductive Ckt (n : ℕ)
  /-- an input -/
  | var : Fin n → Ckt n
  /-- negation -/
  | not : Ckt n → Ckt n
  /-- OR of `k` subcircuits -/
  | or : (k : ℕ) → (Fin k → Ckt n) → Ckt n
  /-- `true` iff the number of `true` subcircuits is not a multiple of 3 -/
  | mod3 : (k : ℕ) → (Fin k → Ckt n) → Ckt n

namespace Ckt

/-- The value of a circuit. -/
def eval : Ckt n → Pt n → Bool
  | var i, x => x i
  | not c, x => !c.eval x
  | or _ f, x => decide (∃ i, (f i).eval x = true)
  | mod3 _ f, x => decide (¬ 3 ∣ (Finset.univ.filter fun i => (f i).eval x = true).card)

/-- The depth; negations are free. -/
def depth : Ckt n → ℕ
  | var _ => 0
  | not c => c.depth
  | or _ f => (Finset.univ.sup fun i => (f i).depth) + 1
  | mod3 _ f => (Finset.univ.sup fun i => (f i).depth) + 1

/-- The number of OR gates. -/
def ors : Ckt n → ℕ
  | var _ => 0
  | not c => c.ors
  | or _ f => (∑ i, (f i).ors) + 1
  | mod3 _ f => ∑ i, (f i).ors

end Ckt

/-! ## Random subsets detect a non-zero vector half of the time -/

/-- Toggle membership of `i₀`. -/
def flipSet {k : ℕ} (i₀ : Fin k) (T : Finset (Fin k)) : Finset (Fin k) :=
  if i₀ ∈ T then T.erase i₀ else insert i₀ T

theorem flipSet_flipSet {k : ℕ} (i₀ : Fin k) (T : Finset (Fin k)) :
    flipSet i₀ (flipSet i₀ T) = T := by
  unfold flipSet
  by_cases h : i₀ ∈ T
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

theorem sum_flipSet {k : ℕ} (v : Fin k → K) (i₀ : Fin k) (T : Finset (Fin k)) :
    ∑ i ∈ flipSet i₀ T, v i =
      if i₀ ∈ T then ∑ i ∈ T, v i - v i₀ else v i₀ + ∑ i ∈ T, v i := by
  unfold flipSet
  by_cases h : i₀ ∈ T
  · simp only [h, ↓reduceIte]
    exact Finset.sum_erase_eq_sub h
  · simp only [h, ↓reduceIte]
    exact Finset.sum_insert h

/-- If `v ≠ 0`, at most half of the subsets `T` have `∑_{i ∈ T} v i = 0`. -/
theorem card_zero_sum_le {k : ℕ} (v : Fin k → K) (i₀ : Fin k) (h : v i₀ ≠ 0) :
    2 * (univ.filter fun T : Finset (Fin k) => ∑ i ∈ T, v i = 0).card ≤ 2 ^ k := by
  classical
  have hinj : (univ.filter fun T : Finset (Fin k) => ∑ i ∈ T, v i = 0).card ≤
      (univ.filter fun T : Finset (Fin k) => ¬ ∑ i ∈ T, v i = 0).card := by
    refine Finset.card_le_card_of_injOn (flipSet i₀) (fun T hT => ?_) (fun T _ T' _ hTT => ?_)
    · have h0 : ∑ i ∈ T, v i = 0 := (Finset.mem_filter.mp hT).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sum_flipSet, h0]
      split <;> simpa using h
    · have := congrArg (flipSet i₀) hTT
      simpa [flipSet_flipSet] using this
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin k))))
    (fun T => ∑ i ∈ T, v i = 0)
  simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsum
  omega

/-- If `v ≠ 0`, at most a `2 ^ (-ℓ)` fraction of the `ℓ`-tuples of subsets have all `ℓ` sums
equal to zero. -/
theorem card_bad_le {k ℓ : ℕ} (v : Fin k → K) (hv : ∃ i, v i ≠ 0) :
    (univ.filter fun S : Fin ℓ → Finset (Fin k) => ∀ j, ∑ i ∈ S j, v i = 0).card * 2 ^ ℓ ≤
      (2 ^ k) ^ ℓ := by
  classical
  obtain ⟨i₀, h⟩ := hv
  have hpi : (univ.filter fun S : Fin ℓ → Finset (Fin k) => ∀ j, ∑ i ∈ S j, v i = 0) =
      Fintype.piFinset fun _ : Fin ℓ =>
        univ.filter fun T : Finset (Fin k) => ∑ i ∈ T, v i = 0 := by
    ext S
    simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by have := card_zero_sum_le v i₀ h; omega) ℓ

theorem sq_eq_one_of_ne_zero : ∀ a : K, a ≠ 0 → a ^ 2 = 1 := by decide

/-! ## Approximating a circuit by a function of low degree -/

/-- **Razborov's approximation.** A circuit of depth `d` with `s` OR gates agrees with a
function of degree at most `(2 ℓ) ^ d` on all but `s * 2 ^ n / 2 ^ ℓ` inputs. -/
theorem approx (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : Ckt n) :
    ∃ g : Pt n → K, g ∈ LowDeg ((2 * ℓ) ^ c.depth) ∧
      (univ.filter fun x : Pt n => g x ≠ ind (c.eval x)).card * 2 ^ ℓ ≤ c.ors * 2 ^ n := by
  classical
  have h2ℓ : 1 ≤ 2 * ℓ := by omega
  induction c with
  | var i =>
    refine ⟨fun x => ind (x i), by simpa [Ckt.depth] using ind_mem i, ?_⟩
    simp [Ckt.eval, Ckt.ors]
  | not c ih =>
    obtain ⟨g, hg, herr⟩ := ih
    refine ⟨1 - g, Submodule.sub_mem _ (one_mem _) hg, ?_⟩
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) herr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro h
    apply hx
    simp only [Pi.sub_apply, Pi.one_apply, h, Ckt.eval]
    cases c.eval x <;> simp [ind]
  | or k f ih =>
    choose g hdeg herr using ih
    obtain ⟨m, hm⟩ : ∃ m, m = Finset.univ.sup fun i => (f i).depth := ⟨_, rfl⟩
    have hdepth : (Ckt.or k f).depth = m + 1 := by rw [hm]; rfl
    have hD : ∀ i, g i ∈ LowDeg ((2 * ℓ) ^ m) := fun i =>
      lowDeg_mono (Nat.pow_le_pow_right h2ℓ (by
        rw [hm]
        exact Finset.le_sup (f := fun i => (f i).depth) (Finset.mem_univ i))) (hdeg i)
    -- the candidates: one for each choice of `ℓ` subsets of the inputs of the gate
    have hGdeg : ∀ S : Fin ℓ → Finset (Fin k),
        (1 - ∏ j, (1 - (∑ i ∈ S j, g i) ^ 2) : Pt n → K) ∈ LowDeg ((2 * ℓ) ^ (m + 1)) := by
      intro S
      have hsum : ∀ j, ∑ i ∈ S j, g i ∈ LowDeg ((2 * ℓ) ^ m) := fun j =>
        Submodule.sum_mem _ fun i _ => hD i
      have hfac : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)),
          (1 - (∑ i ∈ S j, g i) ^ 2 : Pt n → K) ∈ LowDeg ((2 * ℓ) ^ m + (2 * ℓ) ^ m) :=
        fun j _ => by
          refine Submodule.sub_mem _ (one_mem _) ?_
          rw [sq]
          exact mul_mem (hsum j) (hsum j)
      have hprod := prod_mem Finset.univ
        (fun j => (1 - (∑ i ∈ S j, g i) ^ 2 : Pt n → K)) _ hfac
      have e : (Finset.univ : Finset (Fin ℓ)).card * ((2 * ℓ) ^ m + (2 * ℓ) ^ m) =
          (2 * ℓ) ^ (m + 1) := by
        simp only [Finset.card_univ, Fintype.card_fin]
        ring
      rw [e] at hprod
      exact Submodule.sub_mem _ (one_mem _) hprod
    have hGapply : ∀ (S : Fin ℓ → Finset (Fin k)) (x : Pt n),
        (1 - ∏ j, (1 - (∑ i ∈ S j, g i) ^ 2) : Pt n → K) x =
          1 - ∏ j, (1 - (∑ i ∈ S j, g i x) ^ 2) := by
      intro S x
      simp [Finset.prod_apply, Finset.sum_apply]
    -- for each input, few choices are bad
    have hbad : ∀ x : Pt n, (univ.filter fun S : Fin ℓ → Finset (Fin k) =>
        (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card * 2 ^ ℓ ≤ (2 ^ k) ^ ℓ := by
      intro x
      by_cases hx : ∃ i, g i x ≠ 0
      · have e : (univ.filter fun S : Fin ℓ → Finset (Fin k) =>
            (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0) =
            univ.filter fun S : Fin ℓ → Finset (Fin k) => ∀ j, ∑ i ∈ S j, g i x = 0 :=
          Finset.filter_congr fun S _ => and_iff_right hx
        rw [e]
        exact card_bad_le (fun i => g i x) hx
      · have e : (univ.filter fun S : Fin ℓ → Finset (Fin k) =>
            (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun S _ h => hx h.1
        rw [e]
        simp
    have hcS : Fintype.card (Fin ℓ → Finset (Fin k)) = (2 ^ k) ^ ℓ := by
      rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
    have hcP : Fintype.card (Pt n) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    -- so some choice is bad for few inputs
    obtain ⟨S, hS⟩ : ∃ S : Fin ℓ → Finset (Fin k), (univ.filter fun x : Pt n =>
        (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card * 2 ^ ℓ ≤ 2 ^ n := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ S : Fin ℓ → Finset (Fin k), (univ.filter fun x : Pt n =>
            (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card =
          ∑ x : Pt n, (univ.filter fun S : Fin ℓ → Finset (Fin k) =>
            (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h2 : (∑ x : Pt n, (univ.filter fun S : Fin ℓ → Finset (Fin k) =>
            (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card) * 2 ^ ℓ ≤
          2 ^ n * (2 ^ k) ^ ℓ := by
        rw [Finset.sum_mul]
        calc ∑ x : Pt n, (univ.filter fun S : Fin ℓ → Finset (Fin k) =>
              (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card * 2 ^ ℓ
            ≤ ∑ _x : Pt n, (2 ^ k) ^ ℓ := Finset.sum_le_sum fun x _ => hbad x
          _ = 2 ^ n * (2 ^ k) ^ ℓ := by
            rw [Finset.sum_const, Finset.card_univ, hcP, smul_eq_mul]
      have h3 : (2 ^ k) ^ ℓ * 2 ^ n < (∑ S : Fin ℓ → Finset (Fin k),
          (univ.filter fun x : Pt n =>
            (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card) * 2 ^ ℓ := by
        rw [Finset.sum_mul]
        calc (2 ^ k) ^ ℓ * 2 ^ n = ∑ _S : Fin ℓ → Finset (Fin k), 2 ^ n := by
              rw [Finset.sum_const, Finset.card_univ, hcS, smul_eq_mul]
          _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun S _ => hcon S
      rw [h1] at h3
      have h4 := h3.trans_le h2
      rw [mul_comm] at h4
      exact lt_irrefl _ h4
    refine ⟨1 - ∏ j, (1 - (∑ i ∈ S j, g i) ^ 2), by rw [hdepth]; exact hGdeg S, ?_⟩
    -- where the chosen candidate is wrong
    have hsub : (univ.filter fun x : Pt n =>
          (1 - ∏ j, (1 - (∑ i ∈ S j, g i) ^ 2) : Pt n → K) x ≠ ind ((Ckt.or k f).eval x)) ⊆
        (Finset.univ.biUnion fun i => univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)) ∪
          univ.filter fun x : Pt n => (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0 := by
      intro x hx
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      obtain ⟨hgood, hnb⟩ := hnot
      have hgood' : ∀ i, g i x = ind ((f i).eval x) := fun i => by
        by_contra h
        exact hgood (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩)
      have hnb' : ¬ ((∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0) := fun h =>
        hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      apply (Finset.mem_filter.mp hx).2
      rw [hGapply]
      simp only [Ckt.eval]
      by_cases hex : ∃ i, (f i).eval x = true
      · obtain ⟨i, hi⟩ := hex
        have hne : ∃ i, g i x ≠ 0 := ⟨i, by rw [hgood' i, hi]; simp [ind]⟩
        have hnz : ¬ ∀ j, ∑ i ∈ S j, g i x = 0 := fun h => hnb' ⟨hne, h⟩
        push Not at hnz
        obtain ⟨j, hj⟩ := hnz
        have hz : ∏ j, (1 - (∑ i ∈ S j, g i x) ^ 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [sq_eq_one_of_ne_zero _ hj, sub_self])
        have hdec : decide (∃ i, (f i).eval x = true) = true := decide_eq_true ⟨i, hi⟩
        rw [hz, hdec]
        simp [ind]
      · have hz : ∀ i, g i x = 0 := fun i => by
          rw [hgood' i]
          have : (f i).eval x = false := by
            by_contra h
            exact hex ⟨i, by simpa using h⟩
          rw [this]
          rfl
        have hp : ∏ j, (1 - (∑ i ∈ S j, g i x) ^ 2) = 1 :=
          Finset.prod_eq_one fun j _ => by simp [hz]
        have hdec : decide (∃ i, (f i).eval x = true) = false := decide_eq_false hex
        rw [hp, hdec]
        simp [ind]
    have hB : (Finset.univ.biUnion fun i =>
          univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)).card ≤
        ∑ i, (univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)).card :=
      Finset.card_biUnion_le
    have hsumerr : (∑ i, (univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)).card) *
        2 ^ ℓ ≤ (∑ i, (f i).ors) * 2 ^ n := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => herr i
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc (univ.filter fun x : Pt n =>
            (1 - ∏ j, (1 - (∑ i ∈ S j, g i) ^ 2) : Pt n → K) x ≠
              ind ((Ckt.or k f).eval x)).card * 2 ^ ℓ
        ≤ ((∑ i, (univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)).card) +
            (univ.filter fun x : Pt n =>
              (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ (hcard.trans (Nat.add_le_add_right hB _))
      _ = (∑ i, (univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)).card) * 2 ^ ℓ +
            (univ.filter fun x : Pt n =>
              (∃ i, g i x ≠ 0) ∧ ∀ j, ∑ i ∈ S j, g i x = 0).card * 2 ^ ℓ := by ring
      _ ≤ (∑ i, (f i).ors) * 2 ^ n + 2 ^ n := Nat.add_le_add hsumerr hS
      _ = (Ckt.or k f).ors * 2 ^ n := by
        simp only [Ckt.ors]
        ring
  | mod3 k f ih =>
    choose g hdeg herr using ih
    obtain ⟨m, hm⟩ : ∃ m, m = Finset.univ.sup fun i => (f i).depth := ⟨_, rfl⟩
    have hdepth : (Ckt.mod3 k f).depth = m + 1 := by rw [hm]; rfl
    have hD : ∀ i, g i ∈ LowDeg ((2 * ℓ) ^ m) := fun i =>
      lowDeg_mono (Nat.pow_le_pow_right h2ℓ (by
        rw [hm]
        exact Finset.le_sup (f := fun i => (f i).depth) (Finset.mem_univ i))) (hdeg i)
    refine ⟨(∑ i, g i) ^ 2, ?_, ?_⟩
    · have hsum : ∑ i, g i ∈ LowDeg ((2 * ℓ) ^ m) := Submodule.sum_mem _ fun i _ => hD i
      have h2 : (∑ i, g i) ^ 2 ∈ LowDeg ((2 * ℓ) ^ m + (2 * ℓ) ^ m) := by
        rw [sq]
        exact mul_mem hsum hsum
      rw [hdepth]
      refine lowDeg_mono ?_ h2
      calc (2 * ℓ) ^ m + (2 * ℓ) ^ m = (2 * ℓ) ^ m * 2 := by ring
        _ ≤ (2 * ℓ) ^ m * (2 * ℓ) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * ℓ) ^ (m + 1) := (pow_succ _ _).symm
    · have hsub : (univ.filter fun x : Pt n =>
            ((∑ i, g i) ^ 2 : Pt n → K) x ≠ ind ((Ckt.mod3 k f).eval x)) ⊆
          Finset.univ.biUnion fun i => univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x) := by
        intro x hx
        by_contra hnot
        have hgood' : ∀ i, g i x = ind ((f i).eval x) := fun i => by
          by_contra h
          exact hnot (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩)
        apply (Finset.mem_filter.mp hx).2
        have hval : (∑ i, g i) x =
            ((Finset.univ.filter fun i => (f i).eval x = true).card : K) := by
          rw [Finset.sum_apply]
          simp only [hgood', ind]
          rw [Finset.sum_boole]
        rw [Pi.pow_apply, hval]
        simp only [Ckt.eval]
        by_cases hdvd : 3 ∣ (Finset.univ.filter fun i => (f i).eval x = true).card
        · have h0 : (((Finset.univ.filter fun i => (f i).eval x = true).card : ℕ) : K) = 0 :=
            (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
          rw [h0]
          simp [hdvd, ind]
        · have hne : (((Finset.univ.filter fun i => (f i).eval x = true).card : ℕ) : K) ≠ 0 :=
            fun h => hdvd ((ZMod.natCast_eq_zero_iff _ 3).mp h)
          rw [sq_eq_one_of_ne_zero _ hne]
          simp [hdvd, ind]
      have hsumerr : (∑ i, (univ.filter fun x : Pt n => g i x ≠ ind ((f i).eval x)).card) *
          2 ^ ℓ ≤ (∑ i, (f i).ors) * 2 ^ n := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => herr i
      exact (Nat.mul_le_mul_right _
        ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans hsumerr

/-- **Razborov–Smolensky.** A circuit with OR gates, MOD-3 gates and negations that computes
parity, of depth `d` with `s` OR gates, satisfies for every `ℓ ≥ 1`

  `2 ^ n * 2 ^ ℓ ≤ s * 2 ^ n + #{U ⊆ [n] : |U| ≤ (n + (2 ℓ) ^ d) / 2} * 2 ^ ℓ`. -/
theorem smolensky (c : Ckt n) (hc : ∀ x, c.eval x = parity x) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 ^ n * 2 ^ ℓ ≤ c.ors * 2 ^ n +
      (univ.filter fun U : Finset (Fin n) => U.card ≤ (n + (2 * ℓ) ^ c.depth) / 2).card *
        2 ^ ℓ := by
  classical
  obtain ⟨g, hg, herr⟩ := approx ℓ hℓ c
  have hagree := parity_agree_le _ g hg
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Pt n)))
    (fun x => g x = ind (parity x))
  have hbad : (univ.filter fun x : Pt n => ¬ g x = ind (parity x)) =
      univ.filter fun x : Pt n => g x ≠ ind (c.eval x) :=
    Finset.filter_congr fun x _ => by rw [hc x]
  rw [hbad] at hsplit
  have hcard : (univ : Finset (Pt n)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at hsplit
  calc 2 ^ n * 2 ^ ℓ
      = ((univ.filter fun x : Pt n => g x = ind (parity x)).card +
          (univ.filter fun x : Pt n => g x ≠ ind (c.eval x)).card) * 2 ^ ℓ := by rw [hsplit]
    _ = (univ.filter fun x : Pt n => g x ≠ ind (c.eval x)).card * 2 ^ ℓ +
          (univ.filter fun x : Pt n => g x = ind (parity x)).card * 2 ^ ℓ := by ring
    _ ≤ _ := Nat.add_le_add herr (Nat.mul_le_mul_right _ hagree)

/-! ## Making the bound explicit -/

/-- Fewer than half of the subsets have fewer than half of the elements. -/
theorem two_mul_card_lt_half :
    2 * (univ.filter fun U : Finset (Fin n) => 2 * U.card < n).card ≤ 2 ^ n := by
  classical
  have hinj : (univ.filter fun U : Finset (Fin n) => 2 * U.card < n).card ≤
      (univ.filter fun U : Finset (Fin n) => ¬ 2 * U.card < n).card := by
    refine Finset.card_le_card_of_injOn (fun U => Uᶜ) (fun U hU => ?_)
      (fun U _ V _ h => compl_injective h)
    have hU' : 2 * U.card < n := (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc : Uᶜ.card = n - U.card := by simp [Finset.card_compl]
    have hUn : U.card ≤ n := by simpa using Finset.card_le_univ U
    change ¬ 2 * Uᶜ.card < n
    omega
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Finset (Fin n)))) (fun U => 2 * U.card < n)
  simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsum
  omega

theorem card_layer (j : ℕ) :
    (univ.filter fun U : Finset (Fin n) => U.card = j).card = n.choose j := by
  have e : (univ.filter fun U : Finset (Fin n) => U.card = j) =
      Finset.powersetCard j (univ : Finset (Fin n)) := by
    ext U
    simp [Finset.mem_powersetCard]
  rw [e, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of subsets of size at most `t`: half of all, plus the layers from the middle
up to `t`, each at most the middle binomial coefficient. -/
theorem card_le_half_add (t : ℕ) :
    2 * (univ.filter fun U : Finset (Fin n) => U.card ≤ t).card ≤
      2 ^ n + 2 * ((t + 1 - (n + 1) / 2) * n.choose (n / 2)) := by
  classical
  have hsub : (univ.filter fun U : Finset (Fin n) => U.card ≤ t) ⊆
      (univ.filter fun U : Finset (Fin n) => 2 * U.card < n) ∪
        (Finset.Icc ((n + 1) / 2) t).biUnion fun j =>
          univ.filter fun U : Finset (Fin n) => U.card = j := by
    intro U hU
    have hU' : U.card ≤ t := (Finset.mem_filter.mp hU).2
    by_cases h : 2 * U.card < n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨U.card, Finset.mem_Icc.mpr ⟨by omega, hU'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.Icc ((n + 1) / 2) t).biUnion fun j =>
      univ.filter fun U : Finset (Fin n) => U.card = j).card ≤
      (t + 1 - (n + 1) / 2) * n.choose (n / 2) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.Icc ((n + 1) / 2) t,
          (univ.filter fun U : Finset (Fin n) => U.card = j).card
        ≤ ∑ _j ∈ Finset.Icc ((n + 1) / 2) t, n.choose (n / 2) :=
          Finset.sum_le_sum fun j _ => by
            rw [card_layer]
            exact Nat.choose_le_middle j n
      _ = (t + 1 - (n + 1) / 2) * n.choose (n / 2) := by simp [Nat.card_Icc]
  have h3 := two_mul_card_lt_half (n := n)
  omega

/-- The central binomial coefficient is at most `4 ^ m / √(3 m + 1)`. -/
theorem centralBinom_sq_le (m : ℕ) : Nat.centralBinom m ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hpoly : (2 * (2 * m + 1)) ^ 2 * (3 * (m + 1) + 1) ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) := by
      have e : 16 * (m + 1) ^ 2 * (3 * m + 1) =
          (2 * (2 * m + 1)) ^ 2 * (3 * (m + 1) + 1) + 4 * m := by ring
      rw [e]
      exact Nat.le_add_right _ _
    have key : ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1) * (3 * m + 1) ≤
        (m + 1) ^ 2 * (3 * m + 1) * 16 ^ (m + 1) := by
      rw [hrec]
      calc (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (3 * (m + 1) + 1) * (3 * m + 1)
          = ((2 * (2 * m + 1)) ^ 2 * (3 * (m + 1) + 1)) *
              (Nat.centralBinom m ^ 2 * (3 * m + 1)) := by ring
        _ ≤ (16 * (m + 1) ^ 2 * (3 * m + 1)) * 16 ^ m := Nat.mul_le_mul hpoly ih
        _ = (m + 1) ^ 2 * (3 * m + 1) * 16 ^ (m + 1) := by ring
    have hpos : 0 < (m + 1) ^ 2 * (3 * m + 1) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (m + 1) ^ 2 * (3 * m + 1) * (Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1))
        = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1) * (3 * m + 1) := by ring
      _ ≤ _ := key

/-- The middle binomial coefficient is at most `2 ^ n / √n`. -/
theorem choose_half_sq_le (n : ℕ) : n.choose (n / 2) ^ 2 * n ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := centralBinom_sq_le m
    have e : (2 * m).choose (2 * m / 2) = Nat.centralBinom m := by
      rw [Nat.mul_div_cancel_left m (by norm_num), Nat.centralBinom_eq_two_mul_choose]
    rw [e]
    calc Nat.centralBinom m ^ 2 * (2 * m) ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := h
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · have h := centralBinom_sq_le (m + 1)
    have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half m]
      ring
    rw [e1]
    rw [e2] at h
    have e3 : (16 : ℕ) ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      have e4 : (4 : ℕ) ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
      rw [pow_succ, pow_succ, e4]
      ring
    have h' : 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1))
          = (2 * (2 * m + 1).choose m) ^ 2 * (2 * m + 1) := by ring
        _ ≤ (2 * (2 * m + 1).choose m) ^ 2 * (3 * (m + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ 16 ^ (m + 1) := h
        _ = 4 * 4 ^ (2 * m + 1) := e3
    exact Nat.le_of_mul_le_mul_left h' (by norm_num)

/-- **Parity needs exponential size in `AC⁰[3]`.** If a circuit of OR gates, MOD-3 gates and
negations computes the parity of `n` bits and `4 * ((2 ℓ) ^ depth + 2) ^ 2 ≤ n`, then it has
at least `2 ^ ℓ / 4` OR gates. For depth `d` one can take `ℓ` of order `n ^ (1 / (2 d))`. -/
theorem parity_lower_bound (c : Ckt n) (hc : ∀ x, c.eval x = parity x) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (h : 4 * ((2 * ℓ) ^ c.depth + 2) ^ 2 ≤ n) : 2 ^ ℓ ≤ 4 * c.ors := by
  have hs := smolensky c hc ℓ hℓ
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * ℓ) ^ c.depth := ⟨_, rfl⟩
  rw [← hD] at hs h
  obtain ⟨C, hC⟩ : ∃ C, C = n.choose (n / 2) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = (univ.filter fun U : Finset (Fin n) =>
      U.card ≤ (n + D) / 2).card := ⟨_, rfl⟩
  rw [← hNdef] at hs
  have hN := card_le_half_add (n := n) ((n + D) / 2)
  rw [← hNdef, ← hC] at hN
  have hlayers : (n + D) / 2 + 1 - (n + 1) / 2 ≤ D / 2 + 1 := by omega
  have hCsq := choose_half_sq_le n
  rw [← hC] at hCsq
  have hkey : 4 * ((D / 2 + 1) * C) ≤ 2 ^ n := by
    have h1 : (4 * ((D / 2 + 1) * C)) ^ 2 ≤ (2 ^ n) ^ 2 := by
      have h2 : 4 * (D / 2 + 1) ≤ 2 * (D + 2) := by omega
      have h3 : (4 * (D / 2 + 1)) ^ 2 ≤ n := by
        calc (4 * (D / 2 + 1)) ^ 2 ≤ (2 * (D + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
          _ = 4 * (D + 2) ^ 2 := by ring
          _ ≤ n := h
      have e : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
        norm_num
      calc (4 * ((D / 2 + 1) * C)) ^ 2 = (4 * (D / 2 + 1)) ^ 2 * C ^ 2 := by ring
        _ ≤ n * C ^ 2 := Nat.mul_le_mul_right _ h3
        _ = C ^ 2 * n := by ring
        _ ≤ 4 ^ n := hCsq
        _ = (2 ^ n) ^ 2 := e
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have hN' : 4 * N ≤ 3 * 2 ^ n := by
    have hX : ((n + D) / 2 + 1 - (n + 1) / 2) * C ≤ (D / 2 + 1) * C :=
      Nat.mul_le_mul_right _ hlayers
    omega
  have h4 : 4 * (2 ^ n * 2 ^ ℓ) ≤ 4 * (c.ors * 2 ^ n) + 3 * (2 ^ n * 2 ^ ℓ) := by
    calc 4 * (2 ^ n * 2 ^ ℓ) ≤ 4 * (c.ors * 2 ^ n + N * 2 ^ ℓ) := Nat.mul_le_mul_left _ hs
      _ = 4 * (c.ors * 2 ^ n) + (4 * N) * 2 ^ ℓ := by ring
      _ ≤ 4 * (c.ors * 2 ^ n) + (3 * 2 ^ n) * 2 ^ ℓ :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hN') _
      _ = 4 * (c.ors * 2 ^ n) + 3 * (2 ^ n * 2 ^ ℓ) := by ring
  have h5 : 2 ^ n * 2 ^ ℓ ≤ 2 ^ n * (4 * c.ors) := by
    have e : 2 ^ n * (4 * c.ors) = 4 * (c.ors * 2 ^ n) := by ring
    rw [e]
    omega
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)

end PvsNP.Smolensky
