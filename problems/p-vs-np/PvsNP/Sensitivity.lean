import Mathlib
import PvsNP.Query
import PvsNP.Query.Certificates

/-!
# Sensitivity, block sensitivity, certificates, depth and degree

Relations between the complexity measures of a Boolean function `f : (Fin n → Bool) → Bool`
in the decision tree (query) model. Everything here is a statement about that model, where
an algorithm pays only for the input bits it reads. By itself it says nothing about P versus
NP.

## The measures

* `s f x`: sensitivity at `x`, the number of positions whose flip changes `f x`.
* `bs f x`: block sensitivity at `x`, the largest number of pairwise disjoint blocks of
  positions whose flip changes `f x`. It is pinned down by
  `le_bs_iff : m ≤ bs f x ↔ HasBlocks f x m`.
* `C f x`: certificate complexity at `x`, the least size of a certificate (`PvsNP.IsCert`) at
  `x`. It is pinned down by `C_le_iff : C f x ≤ c ↔ ∃ S, #S ≤ c ∧ IsCert f S x`.
* `sMax f`, `bsMax f`, `CMax f`: the maxima of the three over all inputs.
* `D f`: the least depth of a decision tree (`PvsNP.DTree`) computing `f`.
* `deg f`: the least total degree of a polynomial over `ℚ` that agrees with `f` on the
  Boolean cube `{0,1}ⁿ`.

## What is proved

* **`s ≤ bs ≤ C`** at every input: `hasBlocks_s`, `s_le_bs` (single sensitive positions are
  disjoint sensitive blocks) and `HasBlocks.le_card_cert`, `bs_le_C` (a certificate meets
  every sensitive block, and disjoint blocks are met in different positions).
* **Nisan's `C ≤ bs · s`**: `exists_cert_of_s_le`, `C_le_bs_mul`. Take a maximal family of
  pairwise disjoint minimal sensitive blocks at `x`. A minimal sensitive block `B` has at
  most `s f (flip x B)` positions, because flipping any one of them back restores the value
  `f x` (`card_le_s_flip_of_minimal`). The union of the family is a certificate, because an
  input agreeing with `x` there but with another value would differ from `x` on a sensitive
  block disjoint from the family, which contains a minimal one
  (`isCert_biUnion_of_maximal`).
* **`D ≤ (bs · s)²`, hence `D ≤ bs⁴`**: `exists_dtree_of_s_bs_le`, `exists_dtree_of_bs_le`,
  by feeding these certificates to `PvsNP.exists_dtree_of_certificates` (`D ≤ C⁰ · C¹`).
* **`D ≤ C¹ · bs`, hence `D ≤ bs³`** (Beals, Buhrman, Cleve, Mosca, de Wolf):
  `exists_dtree_of_cert_bs`, `exists_dtree_of_bs_le_cube`. Query a certificate of a `true`
  input still possible; each unsuccessful round gives every `false` input still possible a
  new sensitive block, disjoint from the earlier ones.
* **The chain for the global measures**: `sMax_le_bsMax`, `bsMax_le_CMax`, `CMax_le_D`,
  `CMax_le_bsMax_mul_sMax`, `D_le_CMax_mul_bsMax`, `D_le_bsMax_pow_three`, summarised in
  `bs_C_D_polynomially_related : bsMax f ≤ CMax f ∧ CMax f ≤ D f ∧ D f ≤ bsMax f ^ 3`.
  As a check that the definitions are not degenerate, `or_measures` shows that all four
  measures of the OR of `n` bits equal `n`.
* **Degree is at most depth**: `exists_poly_of_dtree` (a tree of depth `d` agrees on the cube
  with a polynomial of total degree at most `d`, built as `(1 - X i) * P₀ + X i * P₁` at each
  query), `deg_le_D`.
* **A degree lower bound**: `sum_sign_mul_eval_eq_zero` (the signed sum over the cube of a
  polynomial of total degree below `n` is zero, because every monomial misses a variable and
  cancels along it), hence `le_totalDegree_of_represents_and`, `..._or`, `..._parity`: a
  polynomial agreeing with AND, OR or parity of `n` bits on the cube has total degree at least
  `n`; `deg_and_or_parity`. With the previous item this gives `and_needs_all_queries`,
  `or_needs_all_queries_poly` (a second proof of `PvsNP.or_needs_all_queries`) and
  `parity_needs_all_queries`: the polynomial method.
* **The multilinear representation**: `existsUnique_multilinear_represents` (every Boolean
  function agrees on the cube with exactly one multilinear polynomial),
  `totalDegree_le_of_multilinear` and `totalDegree_eq_deg_of_multilinear` (it has the least
  total degree among all representing polynomials, namely `deg f`).

## What is not proved

* Huang's theorem (`bs ≤ s⁴`, the sensitivity conjecture) is not proved here. Sensitivity
  appears only in `s ≤ bs` and `C ≤ bs · s`; no upper bound on `bs`, `C` or `D` in terms of
  `s` alone is shown.
* No upper bound on `D`, `C` or `bs` in terms of `deg` (Nisan–Szegedy) is shown; `deg` is
  only bounded above by `D`.
* Nothing here concerns Turing machines or circuits.
-/

namespace PvsNP.Sens

open Finset

variable {n : ℕ}

/-! ## Flipping a block -/

/-- Flip the bits of `x` at the positions in the block `B`. -/
def flip (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !x i else x i

theorem flip_of_mem {x : Fin n → Bool} {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    flip x B i = !x i := by
  simp [flip, hi]

theorem flip_of_notMem {x : Fin n → Bool} {B : Finset (Fin n)} {i : Fin n} (hi : i ∉ B) :
    flip x B i = x i := by
  simp [flip, hi]

@[simp]
theorem flip_empty (x : Fin n → Bool) : flip x ∅ = x := by
  funext i
  simp [flip]

/-- Flipping `B` and then flipping one position of `B` back is flipping `B` without it. -/
theorem flip_flip_singleton (x : Fin n → Bool) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    flip (flip x B) {i} = flip x (B.erase i) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [flip, hi]
  · by_cases hjB : j ∈ B <;> simp [flip, hji, hjB]

/-- Every input `y` is `x` with the block of positions where they differ flipped. -/
theorem flip_filter_ne (x y : Fin n → Bool) : flip x {i | y i ≠ x i} = y := by
  funext i
  by_cases h : y i = x i
  · simp [flip, h]
  · have h' : (!x i) = y i := by
      cases hx : x i <;> cases hy : y i <;> simp_all
    simp [flip, h, h']

/-! ## The three local measures -/

/-- The block `B` is sensitive for `f` at `x`: flipping it changes the value of `f`. -/
def Sensitive (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (B : Finset (Fin n)) : Prop :=
  f (flip x B) ≠ f x

instance (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : DecidablePred (Sensitive f x) :=
  fun B => inferInstanceAs (Decidable (f (flip x B) ≠ f x))

variable {f : (Fin n → Bool) → Bool} {x : Fin n → Bool} {B : Finset (Fin n)}

/-- A sensitive block is not empty. -/
theorem Sensitive.nonempty (h : Sensitive f x B) : B.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact h (by rw [flip_empty])

/-- **Sensitivity** of `f` at `x`: the number of single positions whose flip changes `f`. -/
def s (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  #{i | Sensitive f x {i}}

/-- `F` is a family of pairwise disjoint sensitive blocks of `f` at `x`. -/
def BlockFamily (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, Sensitive f x B) ∧ ∀ B ∈ F, ∀ B' ∈ F, B ≠ B' → Disjoint B B'

/-- `f` has `m` pairwise disjoint sensitive blocks at `x`. -/
def HasBlocks (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (m : ℕ) : Prop :=
  ∃ F : Finset (Finset (Fin n)), #F = m ∧ BlockFamily f x F

theorem hasBlocks_zero (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : HasBlocks f x 0 :=
  ⟨∅, rfl, by simp [BlockFamily]⟩

theorem HasBlocks.mono {m m' : ℕ} (h : HasBlocks f x m) (hm : m' ≤ m) : HasBlocks f x m' := by
  obtain ⟨F, rfl, hF, hdisj⟩ := h
  obtain ⟨G, hGF, hG⟩ := exists_subset_card_eq hm
  exact ⟨G, hG, fun B hB => hF B (hGF hB), fun B hB B' hB' => hdisj B (hGF hB) B' (hGF hB')⟩

/-- A certificate meets every sensitive block. -/
theorem Sensitive.exists_mem_cert {S : Finset (Fin n)} (h : Sensitive f x B)
    (hS : IsCert f S x) : ∃ i ∈ B, i ∈ S := by
  by_contra hcon
  push Not at hcon
  exact h (hS _ fun i hi => flip_of_notMem fun hiB => hcon i hiB hi)

/-- **Block sensitivity is at most certificate size**, predicate form: a certificate at `x`
has at least as many positions as any family of pairwise disjoint sensitive blocks at `x`. -/
theorem HasBlocks.le_card_cert {m : ℕ} {S : Finset (Fin n)} (h : HasBlocks f x m)
    (hS : IsCert f S x) : m ≤ #S := by
  obtain ⟨F, rfl, hF, hdisj⟩ := h
  rcases F.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · simp
  obtain ⟨i₀, -, -⟩ := (hF B₀ hB₀).exists_mem_cert hS
  have : Nonempty (Fin n) := ⟨i₀⟩
  choose! g hgB hgS using fun B (hB : B ∈ F) => (hF B hB).exists_mem_cert hS
  refine card_le_card_of_injOn g (fun B hB => hgS B hB) fun B hB B' hB' hgg => ?_
  by_contra hne
  have hd := hdisj B hB B' hB' hne
  exact disjoint_left.mp hd (hgB B hB) (hgg ▸ hgB B' hB')

/-- The set of all positions is a certificate at every input. -/
theorem isCert_univ (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : IsCert f univ x := by
  intro y hy
  have : y = x := funext fun i => hy i (mem_univ i)
  rw [this]

/-- There are at most `n` pairwise disjoint sensitive blocks. -/
theorem HasBlocks.le_n {m : ℕ} (h : HasBlocks f x m) : m ≤ n := by
  simpa using h.le_card_cert (isCert_univ f x)

/-- **Block sensitivity** of `f` at `x`: the largest number of pairwise disjoint sensitive
blocks at `x`. -/
noncomputable def bs (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  sSup {m | HasBlocks f x m}

/-- The defining property of `bs`: there are `m` pairwise disjoint sensitive blocks at `x`
exactly when `m ≤ bs f x`. -/
theorem le_bs_iff {m : ℕ} : m ≤ bs f x ↔ HasBlocks f x m := by
  have hbdd : BddAbove {m | HasBlocks f x m} := ⟨n, fun m hm => HasBlocks.le_n hm⟩
  have hne : {m | HasBlocks f x m}.Nonempty := ⟨0, hasBlocks_zero f x⟩
  constructor
  · intro hm
    have hmem : HasBlocks f x (bs f x) := Nat.sSup_mem hne hbdd
    exact hmem.mono hm
  · intro hm
    exact le_csSup hbdd hm

theorem hasBlocks_bs (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    HasBlocks f x (bs f x) :=
  le_bs_iff.mp le_rfl

theorem bs_le_n (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : bs f x ≤ n :=
  (hasBlocks_bs f x).le_n

/-- **Certificate complexity** of `f` at `x`: the least size of a certificate at `x`. -/
noncomputable def C (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  sInf {c | ∃ S : Finset (Fin n), #S ≤ c ∧ IsCert f S x}

/-- The defining property of `C`: `x` has a certificate of size at most `c` exactly when
`C f x ≤ c`. -/
theorem C_le_iff {c : ℕ} : C f x ≤ c ↔ ∃ S : Finset (Fin n), #S ≤ c ∧ IsCert f S x := by
  constructor
  · intro hc
    have hne : {c | ∃ S : Finset (Fin n), #S ≤ c ∧ IsCert f S x}.Nonempty :=
      ⟨n, univ, by simp, isCert_univ f x⟩
    obtain ⟨S, hS, hcert⟩ := Nat.sInf_mem hne
    exact ⟨S, hS.trans hc, hcert⟩
  · intro h
    exact Nat.sInf_le h

theorem exists_cert_card_le_C (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∃ S : Finset (Fin n), #S ≤ C f x ∧ IsCert f S x :=
  C_le_iff.mp le_rfl

theorem C_le_n (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : C f x ≤ n :=
  C_le_iff.mpr ⟨univ, by simp, isCert_univ f x⟩

/-! ## Part 1: `s ≤ bs ≤ C` -/

/-- The sensitive single positions are pairwise disjoint sensitive blocks. -/
theorem hasBlocks_s (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : HasBlocks f x (s f x) := by
  refine ⟨({i | Sensitive f x {i}} : Finset (Fin n)).image singleton, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ singleton_injective, s]
  · intro B hB
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hi).2
  · intro B hB B' hB' hne
    obtain ⟨i, -, rfl⟩ := mem_image.mp hB
    obtain ⟨j, -, rfl⟩ := mem_image.mp hB'
    exact disjoint_singleton.mpr fun h => hne (by rw [h])

/-- **`s ≤ bs`.** Sensitivity is at most block sensitivity, at every input. -/
theorem s_le_bs (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : s f x ≤ bs f x :=
  le_bs_iff.mpr (hasBlocks_s f x)

/-- Block sensitivity at `x` is at most the size of any certificate at `x`. -/
theorem bs_le_card_of_isCert {S : Finset (Fin n)} (hS : IsCert f S x) : bs f x ≤ #S :=
  (hasBlocks_bs f x).le_card_cert hS

/-- **`bs ≤ C`.** Block sensitivity is at most certificate complexity, at every input. -/
theorem bs_le_C (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : bs f x ≤ C f x := by
  obtain ⟨S, hS, hcert⟩ := exists_cert_card_le_C f x
  exact (bs_le_card_of_isCert hcert).trans hS

/-! ## Part 2: certificates from block sensitivity (Nisan) -/

/-- Every sensitive block contains a minimal sensitive block. -/
theorem Sensitive.exists_minimal (h : Sensitive f x B) :
    ∃ B' ⊆ B, Minimal (Sensitive f x) B' := by
  obtain ⟨B', hle, hmin⟩ := Finite.exists_le_minimal (p := Sensitive f x) h
  exact ⟨B', hle, hmin⟩

/-- A minimal sensitive block `B` at `x` is no larger than the sensitivity of `f` at the
flipped input: flipping any one position of `B` back restores the value `f x`. -/
theorem card_le_s_flip_of_minimal (hB : Minimal (Sensitive f x) B) : #B ≤ s f (flip x B) := by
  refine card_le_card fun i hi => ?_
  refine mem_filter.mpr ⟨mem_univ i, ?_⟩
  have hnot : ¬ Sensitive f x (B.erase i) := fun hsens =>
    notMem_erase i B (hB.2 hsens (erase_subset i B) hi)
  have heq : f (flip x (B.erase i)) = f x := not_not.mp hnot
  show f (flip (flip x B) {i}) ≠ f (flip x B)
  rw [flip_flip_singleton x hi, heq]
  exact fun h => hB.1 h.symm

/-- `F` is a family of pairwise disjoint minimal sensitive blocks of `f` at `x`. -/
def MinFamily (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, Minimal (Sensitive f x) B) ∧ ∀ B ∈ F, ∀ B' ∈ F, B ≠ B' → Disjoint B B'

theorem MinFamily.card_le_bs {F : Finset (Finset (Fin n))} (hF : MinFamily f x F) :
    #F ≤ bs f x :=
  le_bs_iff.mpr ⟨F, rfl, fun B hB => (hF.1 B hB).1, hF.2⟩

/-- The union of a maximal family of pairwise disjoint minimal sensitive blocks at `x` is a
certificate at `x`: an input agreeing with `x` there but with another value would differ from
`x` on a sensitive block disjoint from the family, which contains a minimal one. -/
theorem isCert_biUnion_of_maximal {F : Finset (Finset (Fin n))}
    (hF : Maximal (MinFamily f x) F) : IsCert f (F.biUnion id) x := by
  intro y hy
  by_contra hne
  have hsens : Sensitive f x {i | y i ≠ x i} := by
    show f (flip x {i | y i ≠ x i}) ≠ f x
    rwa [flip_filter_ne]
  obtain ⟨B, hBD, hBmin⟩ := hsens.exists_minimal
  -- `B` avoids the union
  have hBS : ∀ i ∈ B, i ∉ F.biUnion id := fun i hi hiS =>
    (mem_filter.mp (hBD hi)).2 (hy i hiS)
  have hBF : B ∉ F := fun hBF => by
    obtain ⟨i, hi⟩ := hBmin.1.nonempty
    exact hBS i hi (mem_biUnion.mpr ⟨B, hBF, hi⟩)
  have hdisj : ∀ B' ∈ F, Disjoint B B' := fun B' hB' =>
    disjoint_left.mpr fun i hi hi' => hBS i hi (mem_biUnion.mpr ⟨B', hB', hi'⟩)
  have hbig : MinFamily f x (insert B F) := by
    refine ⟨fun B' hB' => ?_, fun B₁ hB₁ B₂ hB₂ hne' => ?_⟩
    · rcases mem_insert.mp hB' with h | h
      · rw [h]
        exact hBmin
      · exact hF.1.1 B' h
    · rcases mem_insert.mp hB₁ with h₁ | h₁ <;> rcases mem_insert.mp hB₂ with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hne'
      · rw [h₁]
        exact hdisj B₂ h₂
      · rw [h₂]
        exact (hdisj B₁ h₁).symm
      · exact hF.1.2 B₁ h₁ B₂ h₂ hne'
  exact hBF (hF.2 hbig (subset_insert B F) (mem_insert_self B F))

/-- **Nisan: `C ≤ bs · s`**, existence form. If the sensitivity of `f` is at most `smax` at
every input, then every input `x` has a certificate of size at most `bs f x * smax`. -/
theorem exists_cert_of_s_le (f : (Fin n → Bool) → Bool) (smax : ℕ)
    (hs : ∀ y, s f y ≤ smax) (x : Fin n → Bool) :
    ∃ S : Finset (Fin n), #S ≤ bs f x * smax ∧ IsCert f S x := by
  have h0 : MinFamily f x ∅ := by simp [MinFamily]
  obtain ⟨F, -, hF⟩ := Finite.exists_le_maximal (p := MinFamily f x) h0
  refine ⟨F.biUnion id, ?_, isCert_biUnion_of_maximal hF⟩
  have h1 : #(F.biUnion id) ≤ #F * smax :=
    card_biUnion_le_card_mul F id smax fun B hB =>
      (card_le_s_flip_of_minimal (hF.1.1 B hB)).trans (hs _)
  exact h1.trans (Nat.mul_le_mul_right smax hF.1.card_le_bs)

/-- **Nisan: `C ≤ bs · s`.** If the sensitivity of `f` is at most `smax` at every input, then
the certificate complexity at `x` is at most `bs f x * smax`. -/
theorem C_le_bs_mul (f : (Fin n → Bool) → Bool) (smax : ℕ) (hs : ∀ y, s f y ≤ smax)
    (x : Fin n → Bool) : C f x ≤ bs f x * smax :=
  C_le_iff.mpr (exists_cert_of_s_le f smax hs x)

/-! ## Part 3: depth is polynomial in block sensitivity -/

/-- **`C ≤ D`** at every input: a tree computing `f` gives certificates of size its depth. -/
theorem C_le_depth (t : DTree n) (ht : t.eval = f) (x : Fin n → Bool) : C f x ≤ t.depth :=
  C_le_iff.mpr (certificate_of_dtree f t ht x)

/-- **`bs ≤ D`** at every input. -/
theorem bs_le_depth (t : DTree n) (ht : t.eval = f) (x : Fin n → Bool) : bs f x ≤ t.depth :=
  (bs_le_C f x).trans (C_le_depth t ht x)

/-- **`D ≤ (bs · s)²`.** If the sensitivity of `f` is at most `smax` and its block sensitivity
at most `bsmax` at every input, then a decision tree of depth at most
`(bsmax * smax) * (bsmax * smax)` computes `f`. -/
theorem exists_dtree_of_s_bs_le (f : (Fin n → Bool) → Bool) (smax bsmax : ℕ)
    (hs : ∀ y, s f y ≤ smax) (hbs : ∀ y, bs f y ≤ bsmax) :
    ∃ t : DTree n, t.depth ≤ (bsmax * smax) * (bsmax * smax) ∧ t.eval = f := by
  have hc : ∀ x, ∃ S : Finset (Fin n), #S ≤ bsmax * smax ∧ IsCert f S x := fun x => by
    obtain ⟨S, hS, hcert⟩ := exists_cert_of_s_le f smax hs x
    exact ⟨S, hS.trans (Nat.mul_le_mul_right smax (hbs x)), hcert⟩
  exact exists_dtree_of_certificates f _ _ (fun z _ => hc z) (fun z _ => hc z)

/-- **`D ≤ bs⁴`.** If the block sensitivity of `f` is at most `bsmax` at every input, then a
decision tree of depth at most `bsmax ^ 4` computes `f`. -/
theorem exists_dtree_of_bs_le (f : (Fin n → Bool) → Bool) (bsmax : ℕ)
    (hbs : ∀ y, bs f y ≤ bsmax) : ∃ t : DTree n, t.depth ≤ bsmax ^ 4 ∧ t.eval = f := by
  obtain ⟨t, hd, ht⟩ :=
    exists_dtree_of_s_bs_le f bsmax bsmax (fun y => (s_le_bs f y).trans (hbs y)) hbs
  exact ⟨t, hd.trans (le_of_eq (by ring)), ht⟩

/-! ## A sharper bound: `D ≤ C¹ · bs`, hence `D ≤ bs³` -/

/-- A sensitive block disjoint from all blocks of a family can be added to the family. -/
theorem BlockFamily.insert {F : Finset (Finset (Fin n))} (hF : BlockFamily f x F)
    (hB : Sensitive f x B) (hdisj : ∀ B' ∈ F, Disjoint B B') :
    BlockFamily f x (insert B F) := by
  refine ⟨fun B' hB' => ?_, fun B₁ hB₁ B₂ hB₂ hne => ?_⟩
  · rcases mem_insert.mp hB' with h | h
    · rw [h]
      exact hB
    · exact hF.1 B' h
  · rcases mem_insert.mp hB₁ with h₁ | h₁ <;> rcases mem_insert.mp hB₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [h₁]
      exact hdisj B₂ h₂
    · rw [h₂]
      exact (hdisj B₁ h₁).symm
    · exact hF.2 B₁ h₁ B₂ h₂ hne

/-- The induction behind `D ≤ C¹ · bs`. Each round queries a certificate of some `true` input
still possible. If the answers do not confirm it, every `false` input still possible gains a
new sensitive block inside the positions just queried, disjoint from the blocks found in
earlier rounds. After `b` rounds a `false` input still possible has `b` disjoint sensitive
blocks among the queried positions, so no `true` input can still be possible: it would give
one more block, outside the queried positions. -/
theorem solves_of_cert_bs (f : (Fin n → Bool) → Bool) (c₁ b : ℕ)
    (h₁ : ∀ z, f z = true → ∃ S : Finset (Fin n), #S ≤ c₁ ∧ IsCert f S z)
    (hb : ∀ y, f y = false → ¬ HasBlocks f y (b + 1)) :
    ∀ (k : ℕ) (Q : Finset (Fin n)) (r : Fin n → Bool),
      (∀ y, AgreeOn Q y r → f y = false →
        ∃ F : Finset (Finset (Fin n)), BlockFamily f y F ∧ (∀ B ∈ F, B ⊆ Q) ∧ b ≤ #F + k) →
      Solves f Q r (c₁ * k) := by
  intro k
  induction k with
  | zero =>
    intro Q r h
    by_cases hex : ∃ y, AgreeOn Q y r ∧ f y = false
    · obtain ⟨y, hy, hfy⟩ := hex
      refine ⟨.leaf false, Nat.zero_le _, fun z hz => ?_⟩
      cases hfz : f z
      · rfl
      · exfalso
        obtain ⟨F, hF, hFQ, hcard⟩ := h y hy hfy
        have hsens : Sensitive f y {i | z i ≠ y i} := by
          show f (flip y {i | z i ≠ y i}) ≠ f y
          rw [flip_filter_ne, hfz, hfy]
          simp
        have hDQ : ∀ i ∈ ({i | z i ≠ y i} : Finset (Fin n)), i ∉ Q := fun i hi hiQ =>
          (mem_filter.mp hi).2 ((hz i hiQ).trans (hy i hiQ).symm)
        have hDF : ({i | z i ≠ y i} : Finset (Fin n)) ∉ F := fun hmem => by
          obtain ⟨i, hi⟩ := hsens.nonempty
          exact hDQ i hi (hFQ _ hmem hi)
        have hdisj : ∀ B' ∈ F, Disjoint ({i | z i ≠ y i} : Finset (Fin n)) B' :=
          fun B' hB' => disjoint_left.mpr fun i hi hi' => hDQ i hi (hFQ B' hB' hi')
        have hblocks : HasBlocks f y (#F + 1) :=
          ⟨_, card_insert_of_notMem hDF, hF.insert hsens hdisj⟩
        exact hb y hfy (hblocks.mono (by omega))
    · refine ⟨.leaf true, Nat.zero_le _, fun z hz => ?_⟩
      cases hfz : f z
      · exact absurd ⟨z, hz, hfz⟩ hex
      · rfl
  | succ k ih =>
    intro Q r h
    by_cases hex : ∃ z, AgreeOn Q z r ∧ f z = true
    · obtain ⟨z, hz, hfz⟩ := hex
      obtain ⟨S, hS, hcert⟩ := h₁ z hfz
      have hstep : Solves f Q r (c₁ * k + #(S \ Q)) := by
        refine Solves.querySet (S \ Q) Q r sdiff_disjoint fun r' hr' => ?_
        refine ih (Q ∪ (S \ Q)) r' fun y hy hfy => ?_
        have hyQ : AgreeOn Q y r := fun i hi =>
          (hy i (mem_union_left _ hi)).trans (hr' i hi)
        obtain ⟨F, hF, hFQ, hcard⟩ := h y hyQ hfy
        -- the new block: where `y` contradicts the certificate of `z`
        have hBsens : Sensitive f y {i ∈ S | y i ≠ z i} := by
          show f (flip y {i ∈ S | y i ≠ z i}) ≠ f y
          have hflip : f (flip y {i ∈ S | y i ≠ z i}) = f z := hcert _ fun i hi => by
            by_cases hne : y i = z i
            · rw [flip_of_notMem (by simp [hne]), hne]
            · rw [flip_of_mem (by simp [hi, hne])]
              cases hyi : y i <;> cases hzi : z i <;> simp_all
          rw [hflip, hfz, hfy]
          simp
        have hBT : ({i ∈ S | y i ≠ z i} : Finset (Fin n)) ⊆ S \ Q := fun i hi => by
          have hi' := mem_filter.mp hi
          exact mem_sdiff.mpr
            ⟨hi'.1, fun hiQ => hi'.2 ((hyQ i hiQ).trans (hz i hiQ).symm)⟩
        have hBF : ({i ∈ S | y i ≠ z i} : Finset (Fin n)) ∉ F := fun hmem => by
          obtain ⟨i, hi⟩ := hBsens.nonempty
          exact (mem_sdiff.mp (hBT hi)).2 (hFQ _ hmem hi)
        have hdisj : ∀ B' ∈ F, Disjoint ({i ∈ S | y i ≠ z i} : Finset (Fin n)) B' :=
          fun B' hB' => disjoint_left.mpr fun i hi hi' =>
            (mem_sdiff.mp (hBT hi)).2 (hFQ B' hB' hi')
        refine ⟨_, hF.insert hBsens hdisj, fun B' hB' => ?_, ?_⟩
        · rcases mem_insert.mp hB' with h' | h'
          · rw [h']
            exact hBT.trans subset_union_right
          · exact (hFQ B' h').trans subset_union_left
        · rw [card_insert_of_notMem hBF]
          omega
      refine hstep.mono ?_
      have hSc : #(S \ Q) ≤ c₁ := (card_le_card sdiff_subset).trans hS
      rw [Nat.mul_succ]
      omega
    · refine ⟨.leaf false, Nat.zero_le _, fun z hz => ?_⟩
      cases hfz : f z
      · rfl
      · exact absurd ⟨z, hz, hfz⟩ hex

/-- **`D ≤ C¹ · bs`** (Beals, Buhrman, Cleve, Mosca, de Wolf). If every `true` input of `f`
has a certificate of size at most `c₁` and the block sensitivity at every `false` input is at
most `b`, then a decision tree of depth at most `c₁ * b` computes `f`. -/
theorem exists_dtree_of_cert_bs (f : (Fin n → Bool) → Bool) (c₁ b : ℕ)
    (h₁ : ∀ z, f z = true → ∃ S : Finset (Fin n), #S ≤ c₁ ∧ IsCert f S z)
    (hb : ∀ y, f y = false → bs f y ≤ b) :
    ∃ t : DTree n, t.depth ≤ c₁ * b ∧ t.eval = f := by
  have hb' : ∀ y, f y = false → ¬ HasBlocks f y (b + 1) := fun y hy hblocks => by
    have h1 := le_bs_iff.mpr hblocks
    have h2 := hb y hy
    omega
  obtain ⟨t, hd, ht⟩ := solves_of_cert_bs f c₁ b h₁ hb' b ∅ (fun _ => false) fun y _ _ =>
    ⟨∅, by simp [BlockFamily], by simp, by simp⟩
  exact ⟨t, hd, funext fun x => ht x fun i hi => absurd hi (notMem_empty i)⟩

/-- **`D ≤ bs³`.** If the block sensitivity of `f` is at most `bsmax` at every input, then a
decision tree of depth at most `bsmax ^ 3` computes `f`. -/
theorem exists_dtree_of_bs_le_cube (f : (Fin n → Bool) → Bool) (bsmax : ℕ)
    (hbs : ∀ y, bs f y ≤ bsmax) : ∃ t : DTree n, t.depth ≤ bsmax ^ 3 ∧ t.eval = f := by
  have hc : ∀ z, f z = true → ∃ S : Finset (Fin n), #S ≤ bsmax * bsmax ∧ IsCert f S z :=
    fun z _ => by
      obtain ⟨S, hS, hcert⟩ :=
        exists_cert_of_s_le f bsmax (fun y => (s_le_bs f y).trans (hbs y)) z
      exact ⟨S, hS.trans (Nat.mul_le_mul_right bsmax (hbs z)), hcert⟩
  obtain ⟨t, hd, ht⟩ := exists_dtree_of_cert_bs f (bsmax * bsmax) bsmax hc fun y _ => hbs y
  exact ⟨t, hd.trans (le_of_eq (by ring)), ht⟩

/-! ## The global measures and the chain `s ≤ bs ≤ C ≤ D ≤ bs³` -/

/-- Sensitivity of `f`: the maximum of `s f x` over all inputs. -/
def sMax (f : (Fin n → Bool) → Bool) : ℕ := univ.sup (s f)

/-- Block sensitivity of `f`: the maximum of `bs f x` over all inputs. -/
noncomputable def bsMax (f : (Fin n → Bool) → Bool) : ℕ := univ.sup (bs f)

/-- Certificate complexity of `f`: the maximum of `C f x` over all inputs. -/
noncomputable def CMax (f : (Fin n → Bool) → Bool) : ℕ := univ.sup (C f)

/-- Deterministic query complexity of `f`: the least depth of a decision tree computing it. -/
noncomputable def D (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d | ∃ t : DTree n, t.depth ≤ d ∧ t.eval = f}

theorem s_le_sMax (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : s f x ≤ sMax f :=
  le_sup (f := s f) (mem_univ x)

theorem bs_le_bsMax (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : bs f x ≤ bsMax f :=
  le_sup (f := bs f) (mem_univ x)

theorem C_le_CMax (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : C f x ≤ CMax f :=
  le_sup (f := C f) (mem_univ x)

/-- Every function of `n` bits is computed by a decision tree of depth at most `n`: query
everything. -/
theorem exists_dtree_depth_le_n (f : (Fin n → Bool) → Bool) :
    ∃ t : DTree n, t.depth ≤ n ∧ t.eval = f := by
  have h : Solves f ∅ (fun _ => false) (0 + #(univ : Finset (Fin n))) :=
    Solves.querySet univ ∅ (fun _ => false) (disjoint_empty_right _) fun r' _ =>
      ⟨.leaf (f r'), le_rfl, fun x hx => by
        have hxr : x = r' := funext fun i => hx i (by simp)
        rw [hxr]
        rfl⟩
  obtain ⟨t, hd, ht⟩ := h
  exact ⟨t, by simpa using hd, funext fun x => ht x fun i hi => absurd hi (notMem_empty i)⟩

/-- The defining property of `D`: some tree of depth at most `d` computes `f` exactly when
`D f ≤ d`. -/
theorem D_le_iff {d : ℕ} : D f ≤ d ↔ ∃ t : DTree n, t.depth ≤ d ∧ t.eval = f := by
  constructor
  · intro hd
    have hne : {d | ∃ t : DTree n, t.depth ≤ d ∧ t.eval = f}.Nonempty :=
      ⟨n, exists_dtree_depth_le_n f⟩
    obtain ⟨t, ht, hf⟩ := Nat.sInf_mem hne
    exact ⟨t, ht.trans hd, hf⟩
  · intro h
    exact Nat.sInf_le h

/-- **`D(f) ≤ n`.** -/
theorem D_le_n (f : (Fin n → Bool) → Bool) : D f ≤ n :=
  D_le_iff.mpr (exists_dtree_depth_le_n f)

/-- Some decision tree of depth `D f` computes `f`. -/
theorem exists_dtree_depth_le_D (f : (Fin n → Bool) → Bool) :
    ∃ t : DTree n, t.depth ≤ D f ∧ t.eval = f :=
  D_le_iff.mp le_rfl

/-- **`s(f) ≤ bs(f)`.** -/
theorem sMax_le_bsMax (f : (Fin n → Bool) → Bool) : sMax f ≤ bsMax f :=
  Finset.sup_le fun x _ => (s_le_bs f x).trans (bs_le_bsMax f x)

/-- **`bs(f) ≤ C(f)`.** -/
theorem bsMax_le_CMax (f : (Fin n → Bool) → Bool) : bsMax f ≤ CMax f :=
  Finset.sup_le fun x _ => (bs_le_C f x).trans (C_le_CMax f x)

/-- **`C(f) ≤ D(f)`.** -/
theorem CMax_le_D (f : (Fin n → Bool) → Bool) : CMax f ≤ D f := by
  obtain ⟨t, hd, ht⟩ := exists_dtree_depth_le_D f
  exact Finset.sup_le fun x _ => (C_le_depth t ht x).trans hd

/-- **Nisan: `C(f) ≤ bs(f) · s(f)`.** -/
theorem CMax_le_bsMax_mul_sMax (f : (Fin n → Bool) → Bool) : CMax f ≤ bsMax f * sMax f :=
  Finset.sup_le fun x _ =>
    (C_le_bs_mul f (sMax f) (s_le_sMax f) x).trans (Nat.mul_le_mul_right _ (bs_le_bsMax f x))

/-- **`D(f) ≤ C(f)²`**, from `exists_dtree_of_certificates`. -/
theorem D_le_CMax_mul_CMax (f : (Fin n → Bool) → Bool) : D f ≤ CMax f * CMax f := by
  have hc : ∀ x, ∃ S : Finset (Fin n), #S ≤ CMax f ∧ IsCert f S x := fun x => by
    obtain ⟨S, hS, hcert⟩ := exists_cert_card_le_C f x
    exact ⟨S, hS.trans (C_le_CMax f x), hcert⟩
  exact D_le_iff.mpr (exists_dtree_of_certificates f _ _ (fun z _ => hc z) (fun z _ => hc z))

/-- **`C(f) ≤ bs(f)²`.** -/
theorem CMax_le_bsMax_sq (f : (Fin n → Bool) → Bool) : CMax f ≤ bsMax f ^ 2 := by
  rw [pow_two]
  exact (CMax_le_bsMax_mul_sMax f).trans (Nat.mul_le_mul_left _ (sMax_le_bsMax f))

/-- **`D(f) ≤ bs(f)⁴`**, the bound obtained from `C ≤ bs · s` and `D ≤ C⁰ · C¹`. -/
theorem D_le_bsMax_pow_four (f : (Fin n → Bool) → Bool) : D f ≤ bsMax f ^ 4 :=
  D_le_iff.mpr (exists_dtree_of_bs_le f (bsMax f) (bs_le_bsMax f))

/-- **`D(f) ≤ C(f) · bs(f)`.** -/
theorem D_le_CMax_mul_bsMax (f : (Fin n → Bool) → Bool) : D f ≤ CMax f * bsMax f := by
  refine D_le_iff.mpr (exists_dtree_of_cert_bs f _ _ (fun z _ => ?_) fun y _ => bs_le_bsMax f y)
  obtain ⟨S, hS, hcert⟩ := exists_cert_card_le_C f z
  exact ⟨S, hS.trans (C_le_CMax f z), hcert⟩

/-- **`D(f) ≤ bs(f)³`**, the bound obtained from `C ≤ bs · s` and `D ≤ C¹ · bs`. -/
theorem D_le_bsMax_pow_three (f : (Fin n → Bool) → Bool) : D f ≤ bsMax f ^ 3 :=
  D_le_iff.mpr (exists_dtree_of_bs_le_cube f (bsMax f) (bs_le_bsMax f))

/-- **Block sensitivity, certificate complexity and deterministic query complexity are
polynomially related:** `bs(f) ≤ C(f) ≤ D(f) ≤ bs(f)³`. -/
theorem bs_C_D_polynomially_related (f : (Fin n → Bool) → Bool) :
    bsMax f ≤ CMax f ∧ CMax f ≤ D f ∧ D f ≤ bsMax f ^ 3 :=
  ⟨bsMax_le_CMax f, CMax_le_D f, D_le_bsMax_pow_three f⟩

/-! ## Sanity check: every measure of OR is `n` -/

/-- At the all-`false` input every position is sensitive for OR. -/
theorem s_or_zero (n : ℕ) : s (orFn n) (fun _ => false) = n := by
  have hall : ({i | Sensitive (orFn n) (fun _ => false) {i}} : Finset (Fin n)) = univ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, iff_true]
    show orFn n (flip (fun _ => false) {i}) ≠ orFn n (fun _ => false)
    have h1 : orFn n (flip (fun _ => false) {i}) = true := by
      simp only [orFn, decide_eq_true_eq]
      exact ⟨i, by simp [flip]⟩
    have h0 : orFn n (fun _ => false) = false := by simp [orFn]
    rw [h1, h0]
    simp
  rw [s, hall, card_univ, Fintype.card_fin]

/-- The definitions are not degenerate: sensitivity, block sensitivity, certificate
complexity and query complexity of the OR of `n` bits are all exactly `n`. -/
theorem or_measures (n : ℕ) :
    sMax (orFn n) = n ∧ bsMax (orFn n) = n ∧ CMax (orFn n) = n ∧ D (orFn n) = n := by
  have h1 : n ≤ sMax (orFn n) := (s_or_zero n).ge.trans (s_le_sMax _ _)
  have h2 := sMax_le_bsMax (orFn n)
  have h3 := bsMax_le_CMax (orFn n)
  have h4 := CMax_le_D (orFn n)
  have h5 := D_le_n (orFn n)
  omega

/-! ## Part 4: degree is at most depth -/

/-- The polynomial `P` represents `f`: at every Boolean point, read as a `0/1` point of `ℚⁿ`,
the value of `P` is the `0/1` value of `f`. -/
def Represents (P : MvPolynomial (Fin n) ℚ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool,
    MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P = if f x then 1 else 0

/-- **Degree is at most depth.** A decision tree of depth `d` is represented by a polynomial
of total degree at most `d`: a leaf is a constant, and a query of `i` with subtrees
represented by `P₀`, `P₁` is represented by `(1 - X i) * P₀ + X i * P₁`. -/
theorem exists_poly_of_dtree (t : DTree n) :
    ∃ P : MvPolynomial (Fin n) ℚ, P.totalDegree ≤ t.depth ∧
      ∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P =
          if t.eval x then 1 else 0 := by
  induction t with
  | leaf b =>
    refine ⟨MvPolynomial.C (if b then 1 else 0), ?_, fun x => ?_⟩
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [MvPolynomial.eval_C]
      rfl
  | query i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨P₀, hd₀, h₀⟩ := ih₀
    obtain ⟨P₁, hd₁, h₁⟩ := ih₁
    refine ⟨(1 - MvPolynomial.X i) * P₀ + MvPolynomial.X i * P₁, ?_, fun x => ?_⟩
    · have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℚ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X i
      have h1X : (1 - MvPolynomial.X i : MvPolynomial (Fin n) ℚ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        rw [hX, MvPolynomial.totalDegree_one]
        simp
      have ha := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X i) P₀
      have hb := MvPolynomial.totalDegree_mul (MvPolynomial.X i) P₁
      have hc := MvPolynomial.totalDegree_add ((1 - MvPolynomial.X i) * P₀)
        (MvPolynomial.X i * P₁)
      have hm₀ : t₀.depth ≤ max t₀.depth t₁.depth := le_max_left _ _
      have hm₁ : t₁.depth ≤ max t₀.depth t₁.depth := le_max_right _ _
      simp only [DTree.depth]
      rw [hX] at hb
      refine hc.trans (max_le ?_ ?_) <;> omega
    · simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, h₀ x, h₁ x,
        DTree.eval]
      rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;> simp [hx]

/-- **Degree is at most depth**, in terms of `Represents`: a function computed by a decision
tree of depth `d` is represented by a polynomial of total degree at most `d`. -/
theorem exists_represents_of_dtree (t : DTree n) (ht : t.eval = f) :
    ∃ P : MvPolynomial (Fin n) ℚ, P.totalDegree ≤ t.depth ∧ Represents P f := by
  obtain ⟨P, hd, hP⟩ := exists_poly_of_dtree t
  exact ⟨P, hd, fun x => by rw [hP x, ht]⟩

/-- The **degree** of `f`: the least total degree of a rational polynomial that agrees with
`f` on the Boolean cube. -/
noncomputable def deg (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d | ∃ P : MvPolynomial (Fin n) ℚ, P.totalDegree ≤ d ∧ Represents P f}

/-- The defining property of `deg`: some polynomial of total degree at most `d` represents
`f` exactly when `deg f ≤ d`. -/
theorem deg_le_iff {d : ℕ} :
    deg f ≤ d ↔ ∃ P : MvPolynomial (Fin n) ℚ, P.totalDegree ≤ d ∧ Represents P f := by
  constructor
  · intro hd
    have hne : {d | ∃ P : MvPolynomial (Fin n) ℚ, P.totalDegree ≤ d ∧ Represents P f}.Nonempty := by
      obtain ⟨t, -, ht⟩ := exists_dtree_depth_le_n f
      exact ⟨t.depth, exists_represents_of_dtree t ht⟩
    obtain ⟨P, hP, hf⟩ := Nat.sInf_mem hne
    exact ⟨P, hP.trans hd, hf⟩
  · intro h
    exact Nat.sInf_le h

/-- Every representing polynomial has total degree at least `deg f`. -/
theorem deg_le_totalDegree {P : MvPolynomial (Fin n) ℚ} (hP : Represents P f) :
    deg f ≤ P.totalDegree :=
  deg_le_iff.mpr ⟨P, le_rfl, hP⟩

/-- **`deg(f) ≤ D(f)`.** -/
theorem deg_le_D (f : (Fin n → Bool) → Bool) : deg f ≤ D f := by
  obtain ⟨t, hd, ht⟩ := exists_dtree_depth_le_D f
  obtain ⟨P, hP, hrep⟩ := exists_represents_of_dtree t ht
  exact deg_le_iff.mpr ⟨P, hP.trans hd, hrep⟩

/-! ## Part 5: a degree lower bound by Möbius inversion -/

/-- The sign `(-1) ^ (number of false bits of x)`. -/
def sign (x : Fin n → Bool) : ℚ := ∏ i, if x i then 1 else -1

/-- **Möbius inversion kills low degree.** The signed sum over the Boolean cube of a
polynomial of total degree less than `n` is zero: every monomial of such a polynomial misses
some variable `i`, and its signed sum cancels in pairs along coordinate `i`. -/
theorem sum_sign_mul_eval_eq_zero (P : MvPolynomial (Fin n) ℚ) (hP : P.totalDegree < n) :
    ∑ x : Fin n → Bool,
      sign x * MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P = 0 := by
  simp only [MvPolynomial.eval_eq', mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  -- the monomial `d` misses some variable
  have hex : ∃ i, d i = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i, d i ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hd
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    have h2 : n ≤ ∑ i, d i :=
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i, d i := sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr (hcon i)
    omega
  obtain ⟨i, hi⟩ := hex
  have key : ∀ x : Fin n → Bool,
      sign x * (P.coeff d * ∏ j, (if x j then (1 : ℚ) else 0) ^ d j) =
        P.coeff d * ∏ j, ((if x j then (1 : ℚ) else -1) * (if x j then (1 : ℚ) else 0) ^ d j) := by
    intro x
    rw [sign, prod_mul_distrib]
    ring
  simp only [key]
  rw [← mul_sum, ← Fintype.prod_sum
    (fun j (b : Bool) => (if b then (1 : ℚ) else -1) * (if b then (1 : ℚ) else 0) ^ d j)]
  rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]

/-- **Degree lower bound.** If the signed sum of the values of `f` over the cube is not zero,
every polynomial representing `f` has total degree at least `n`. -/
theorem le_totalDegree_of_sum_sign_ne_zero {P : MvPolynomial (Fin n) ℚ} (hP : Represents P f)
    (hf : ∑ x : Fin n → Bool, sign x * (if f x then (1 : ℚ) else 0) ≠ 0) :
    n ≤ P.totalDegree := by
  by_contra hlt
  push Not at hlt
  refine hf ?_
  calc ∑ x : Fin n → Bool, sign x * (if f x then (1 : ℚ) else 0)
      = ∑ x : Fin n → Bool,
          sign x * MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P :=
        sum_congr rfl fun x _ => by rw [hP x]
    _ = 0 := sum_sign_mul_eval_eq_zero P hlt

/-- The AND of `n` bits. -/
def andFn (n : ℕ) (x : Fin n → Bool) : Bool := decide (∀ i, x i = true)

/-- For AND only the all-`true` input contributes to the signed sum. -/
theorem sum_sign_and (n : ℕ) :
    ∑ x : Fin n → Bool, sign x * (if andFn n x then (1 : ℚ) else 0) = 1 := by
  rw [sum_eq_single (fun _ => true)]
  · simp [sign, andFn]
  · intro x _ hx
    have hand : andFn n x = false := by
      simp only [andFn, decide_eq_false_iff_not]
      exact fun h => hx (funext h)
    simp [hand]
  · simp

/-- **AND has degree `n`.** Every polynomial that agrees with the AND of `n` bits on the
Boolean cube has total degree at least `n`. -/
theorem le_totalDegree_of_represents_and {P : MvPolynomial (Fin n) ℚ}
    (hP : Represents P (andFn n)) : n ≤ P.totalDegree :=
  le_totalDegree_of_sum_sign_ne_zero hP (by rw [sum_sign_and]; exact one_ne_zero)

/-- **AND needs `n` queries, by the polynomial method.** -/
theorem and_needs_all_queries (t : DTree n) (ht : t.eval = andFn n) : n ≤ t.depth := by
  obtain ⟨P, hd, hP⟩ := exists_represents_of_dtree t ht
  exact (le_totalDegree_of_represents_and hP).trans hd

/-- The signs over the cube sum to zero when there is at least one variable. -/
theorem sum_sign_eq_zero (hn : 0 < n) : ∑ x : Fin n → Bool, sign x = 0 := by
  simp only [sign]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then (1 : ℚ) else -1)]
  simp [hn.ne']

/-- For OR the signed sum is minus the sign of the all-`false` input. -/
theorem sum_sign_or (hn : 0 < n) :
    ∑ x : Fin n → Bool, sign x * (if orFn n x then (1 : ℚ) else 0) = -(-1) ^ n := by
  have key : ∀ x : Fin n → Bool, sign x * (if orFn n x then (1 : ℚ) else 0) =
      sign x - (if x = fun _ => false then sign x else 0) := by
    intro x
    by_cases hx : x = fun _ => false
    · subst hx
      simp [orFn]
    · have hor : orFn n x = true := by
        simp only [orFn, decide_eq_true_eq]
        by_contra hcon
        push Not at hcon
        exact hx (funext fun i => by simpa using hcon i)
      simp [hor, hx]
  simp only [key]
  rw [sum_sub_distrib, sum_sign_eq_zero hn]
  simp [sign]

/-- **OR has degree `n`.** Every polynomial that agrees with the OR of `n` bits on the Boolean
cube has total degree at least `n`. -/
theorem le_totalDegree_of_represents_or {P : MvPolynomial (Fin n) ℚ}
    (hP : Represents P (orFn n)) : n ≤ P.totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact le_totalDegree_of_sum_sign_ne_zero hP (by rw [sum_sign_or hn]; simp)

/-- **OR needs `n` queries, by the polynomial method.** This reproves
`PvsNP.or_needs_all_queries`, which uses an adversary argument. -/
theorem or_needs_all_queries_poly (t : DTree n) (ht : t.eval = orFn n) : n ≤ t.depth := by
  obtain ⟨P, hd, hP⟩ := exists_represents_of_dtree t ht
  exact (le_totalDegree_of_represents_or hP).trans hd

/-- The parity (XOR) of `n` bits. -/
def parityFn (n : ℕ) (x : Fin n → Bool) : Bool := decide (Odd #{i | x i = true})

/-- For parity the signed sum is `-(-2) ^ n / 2`, which is not zero. -/
theorem sum_sign_parity (hn : 0 < n) :
    ∑ x : Fin n → Bool, sign x * (if parityFn n x then (1 : ℚ) else 0) =
      -((-1) ^ n * 2 ^ n) / 2 := by
  have h1 : ∀ x : Fin n → Bool, (if parityFn n x then (1 : ℚ) else 0) =
      (1 - ∏ i, (if x i then (-1 : ℚ) else 1)) / 2 := by
    intro x
    have hprod : ∏ i, (if x i then (-1 : ℚ) else 1) = (-1) ^ #{i | x i = true} := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [hprod]
    by_cases hodd : Odd #{i | x i = true}
    · simp only [parityFn, hodd, decide_true, ↓reduceIte, hodd.neg_one_pow]
      norm_num
    · have heven := Nat.not_odd_iff_even.mp hodd
      simp [parityFn, hodd, heven.neg_one_pow]
  have h2 : ∀ x : Fin n → Bool, sign x * ∏ i, (if x i then (-1 : ℚ) else 1) = (-1) ^ n := by
    intro x
    have hfac : ∀ i ∈ (univ : Finset (Fin n)),
        (if x i then (1 : ℚ) else -1) * (if x i then (-1 : ℚ) else 1) = -1 := by
      intro i _
      cases x i <;> simp
    rw [sign, ← prod_mul_distrib, prod_congr rfl hfac, prod_const, card_univ, Fintype.card_fin]
  have h3 : ∀ x : Fin n → Bool, sign x * (if parityFn n x then (1 : ℚ) else 0) =
      (sign x - (-1) ^ n) / 2 := by
    intro x
    rw [h1, ← h2 x]
    ring
  simp only [h3]
  rw [← sum_div, sum_sub_distrib, sum_sign_eq_zero hn, sum_const, card_univ]
  simp
  ring

/-- **Parity has degree `n`.** Every polynomial that agrees with the parity of `n` bits on the
Boolean cube has total degree at least `n`. -/
theorem le_totalDegree_of_represents_parity {P : MvPolynomial (Fin n) ℚ}
    (hP : Represents P (parityFn n)) : n ≤ P.totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact le_totalDegree_of_sum_sign_ne_zero hP (by rw [sum_sign_parity hn]; simp)

/-- **Parity needs `n` queries, by the polynomial method.** -/
theorem parity_needs_all_queries (t : DTree n) (ht : t.eval = parityFn n) : n ≤ t.depth := by
  obtain ⟨P, hd, hP⟩ := exists_represents_of_dtree t ht
  exact (le_totalDegree_of_represents_parity hP).trans hd

/-- **`deg(AND) = deg(OR) = deg(parity) = n`.** -/
theorem deg_and_or_parity (n : ℕ) :
    deg (andFn n) = n ∧ deg (orFn n) = n ∧ deg (parityFn n) = n := by
  have hle : ∀ f : (Fin n → Bool) → Bool, deg f ≤ n := fun f => (deg_le_D f).trans (D_le_n f)
  refine ⟨le_antisymm (hle _) ?_, le_antisymm (hle _) ?_, le_antisymm (hle _) ?_⟩
  · obtain ⟨P, hd, hP⟩ := deg_le_iff.mp (le_refl (deg (andFn n)))
    exact (le_totalDegree_of_represents_and hP).trans hd
  · obtain ⟨P, hd, hP⟩ := deg_le_iff.mp (le_refl (deg (orFn n)))
    exact (le_totalDegree_of_represents_or hP).trans hd
  · obtain ⟨P, hd, hP⟩ := deg_le_iff.mp (le_refl (deg (parityFn n)))
    exact (le_totalDegree_of_represents_parity hP).trans hd

/-! ## The multilinear representation is unique and has the least degree -/

/-- `P` is multilinear: every variable has degree at most one in `P`. -/
def Multilinear (P : MvPolynomial (Fin n) ℚ) : Prop := ∀ i, P.degreeOf i ≤ 1

theorem Multilinear.le_one {P : MvPolynomial (Fin n) ℚ} (hP : Multilinear P)
    {d : Fin n →₀ ℕ} (hd : d ∈ P.support) (i : Fin n) : d i ≤ 1 :=
  MvPolynomial.degreeOf_le_iff.mp (hP i) d hd

/-- A multilinear polynomial that vanishes on the Boolean cube is zero: at the indicator
point of a minimal monomial of `P`, only that monomial survives. -/
theorem eq_zero_of_multilinear {P : MvPolynomial (Fin n) ℚ} (hP : Multilinear P)
    (h0 : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P = 0) : P = 0 := by
  by_contra hne
  obtain ⟨d, hd, hmin⟩ := P.support.exists_minimal (MvPolynomial.support_nonempty.mpr hne)
  have h := h0 fun i => decide (0 < d i)
  rw [MvPolynomial.eval_eq', sum_eq_single d] at h
  · have hprod : ∏ i, (if decide (0 < d i) = true then (1 : ℚ) else 0) ^ d i = 1 :=
      prod_eq_one fun i _ => by
        rcases Nat.eq_zero_or_pos (d i) with hi | hi <;> simp [hi]
    rw [hprod, mul_one] at h
    exact MvPolynomial.mem_support_iff.mp hd h
  · intro e he hed
    have hnle : ¬ e ≤ d := fun hle => hed (le_antisymm hle (hmin he hle))
    obtain ⟨i, hi⟩ : ∃ i, d i < e i := by
      by_contra hcon
      push Not at hcon
      exact hnle fun i => hcon i
    have hei := hP.le_one he i
    have hdi : d i = 0 := by omega
    have he1 : e i = 1 := by omega
    rw [prod_eq_zero (mem_univ i) (by simp [hdi, he1]), mul_zero]
  · intro hd'
    exact absurd hd hd'

/-- **Uniqueness of the multilinear representation.** Two multilinear polynomials that
represent the same Boolean function are equal. -/
theorem multilinear_unique {P Q : MvPolynomial (Fin n) ℚ} (hP : Multilinear P)
    (hQ : Multilinear Q) (hPf : Represents P f) (hQf : Represents Q f) : P = Q := by
  have hsub : Multilinear (P - Q) := fun i =>
    (MvPolynomial.degreeOf_sub_le i P Q).trans (max_le (hP i) (hQ i))
  exact sub_eq_zero.mp
    (eq_zero_of_multilinear hsub fun x => by rw [map_sub, hPf x, hQf x, sub_self])

/-- Replace every exponent of a monomial by its minimum with `1`. -/
noncomputable def clip (d : Fin n →₀ ℕ) : Fin n →₀ ℕ := d.mapRange (fun k => min k 1) rfl

@[simp]
theorem clip_apply (d : Fin n →₀ ℕ) (i : Fin n) : clip d i = min (d i) 1 := by
  simp [clip]

/-- **Multilinearization:** replace every power `X i ^ k`, `k ≥ 1`, by `X i`. -/
noncomputable def multilinearize (P : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  ∑ d ∈ P.support, MvPolynomial.monomial (clip d) (P.coeff d)

/-- Every monomial of the multilinearization is a clipped monomial of `P`. -/
theorem exists_of_mem_support_multilinearize {P : MvPolynomial (Fin n) ℚ} {e : Fin n →₀ ℕ}
    (he : e ∈ (multilinearize P).support) : ∃ d ∈ P.support, e = clip d := by
  classical
  have h1 := MvPolynomial.support_sum (s := P.support)
    (f := fun d => MvPolynomial.monomial (clip d) (P.coeff d)) he
  obtain ⟨d, hd, hed⟩ := mem_biUnion.mp h1
  exact ⟨d, hd, mem_singleton.mp (MvPolynomial.support_monomial_subset hed)⟩

theorem multilinear_multilinearize (P : MvPolynomial (Fin n) ℚ) :
    Multilinear (multilinearize P) := by
  intro i
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  obtain ⟨d, -, rfl⟩ := exists_of_mem_support_multilinearize he
  simp

/-- Multilinearization does not raise the total degree. -/
theorem totalDegree_multilinearize_le (P : MvPolynomial (Fin n) ℚ) :
    (multilinearize P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun e he => ?_
  obtain ⟨d, hd, rfl⟩ := exists_of_mem_support_multilinearize he
  have h1 := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1 ⊢
  refine le_trans (sum_le_sum fun i _ => ?_) h1
  rw [clip_apply]
  exact min_le_left _ _

/-- Multilinearization does not change the values on the Boolean cube. -/
theorem eval_multilinearize (P : MvPolynomial (Fin n) ℚ) (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) (multilinearize P) =
      MvPolynomial.eval (fun i => if x i then (1 : ℚ) else 0) P := by
  rw [multilinearize, map_sum, MvPolynomial.eval_eq']
  refine sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [clip_apply]
  rcases Bool.eq_false_or_eq_true (x i) with hx | hx
  · simp [hx]
  · rcases Nat.eq_zero_or_pos (d i) with hi | hi
    · simp [hi]
    · have hmin : min (d i) 1 = 1 := by omega
      simp [hx, hmin, hi.ne']

theorem represents_multilinearize {P : MvPolynomial (Fin n) ℚ} (hP : Represents P f) :
    Represents (multilinearize P) f :=
  fun x => by rw [eval_multilinearize, hP x]

/-- **Every Boolean function has exactly one multilinear representing polynomial.** -/
theorem existsUnique_multilinear_represents (f : (Fin n → Bool) → Bool) :
    ∃! P : MvPolynomial (Fin n) ℚ, Multilinear P ∧ Represents P f := by
  obtain ⟨t, -, ht⟩ := exists_dtree_depth_le_n f
  obtain ⟨P, -, hP⟩ := exists_represents_of_dtree t ht
  exact ⟨multilinearize P, ⟨multilinear_multilinearize P, represents_multilinearize hP⟩,
    fun Q hQ => multilinear_unique hQ.1 (multilinear_multilinearize P) hQ.2
      (represents_multilinearize hP)⟩

/-- **The multilinear representation has the least degree:** its total degree is at most that
of any other polynomial representing the same function. -/
theorem totalDegree_le_of_multilinear {P Q : MvPolynomial (Fin n) ℚ} (hQ : Multilinear Q)
    (hQf : Represents Q f) (hPf : Represents P f) : Q.totalDegree ≤ P.totalDegree := by
  have hQP : Q = multilinearize P :=
    multilinear_unique hQ (multilinear_multilinearize P) hQf (represents_multilinearize hPf)
  rw [hQP]
  exact totalDegree_multilinearize_le P

/-- The total degree of the multilinear representation of `f` is `deg f`. -/
theorem totalDegree_eq_deg_of_multilinear {Q : MvPolynomial (Fin n) ℚ} (hQ : Multilinear Q)
    (hQf : Represents Q f) : Q.totalDegree = deg f := by
  refine le_antisymm ?_ (deg_le_totalDegree hQf)
  obtain ⟨P, hd, hP⟩ := deg_le_iff.mp (le_refl (deg f))
  exact (totalDegree_le_of_multilinear hQ hQf hP).trans hd

/-- **The multilinear polynomial of AND has degree exactly `n`.** -/
theorem totalDegree_multilinear_and {Q : MvPolynomial (Fin n) ℚ} (hQ : Multilinear Q)
    (hQf : Represents Q (andFn n)) : Q.totalDegree = n := by
  rw [totalDegree_eq_deg_of_multilinear hQ hQf, (deg_and_or_parity n).1]

end PvsNP.Sens
