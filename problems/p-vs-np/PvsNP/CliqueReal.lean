import Mathlib
import PvsNP.MonotoneReal
import PvsNP.CliqueExp

/-!
# An exponential lower bound for monotone real circuits for clique

A *monotone real circuit* (`PvsNP.MonoReal.RProg`, from `PvsNP/MonotoneReal.lean`) computes
real numbers from Boolean inputs with gates `φ : ℝ → ℝ → ℝ` that are nondecreasing in both
arguments. This file proves that every monotone real circuit that separates the `k`-cliques
from the complete `(k - 1)`-partite graphs on `n` vertices has exponentially many gates. The
result is due to Pudlák (1997) and, independently, Haken and Cook (1999). The proof extends
the approximation argument of `PvsNP/CliqueExp.lean` (Razborov; Alon–Boppana) from the
Boolean gates AND and OR to arbitrary monotone real gates.

This is a lower bound for **monotone real circuits only**, a restricted model. It says nothing
about general circuits (with negations) and nothing about P versus NP.

## Main results

* `real_exp_criterion`: if a monotone real circuit with `t` gates computes a function `g` with
  `RSeparates k g`, then for all `ℓ, p ≥ 2` with `2 * ℓ.choose 2 ≤ k - 1` and
  `m = msize ℓ (2 * p) = ℓ! * (2 * p - 1) ^ ℓ`,
  `n.choose k ≤ t * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` or `2 ^ p ≤ 2 * t * m ^ 2`.
* `real_separator_exp_lower_bound`: for `a ≥ 2 ^ 14` and `n ≥ a ^ 8`,
  `RealSeparatorBound n (a ^ 2) (a ^ a)`: every monotone real circuit that separates the
  `a ^ 2`-cliques from the complete `(a ^ 2 - 1)`-partite graphs on `n` vertices has at least
  `a ^ a` gates.
* `real_separator_exponential`: for `n = a ^ 8` this is at least `2 ^ a = 2 ^ (n ^ (1 / 8))`
  gates, and at least `n ^ ⌊a / 8⌋` gates.
* `boolean_separator_exp_lower_bound`: the Boolean bound of `PvsNP/CliqueExp.lean` follows
  from the real one (`RealSeparatorBound.boolean`).
* `real_separator_exp_bounds`: the statement is not vacuous. There is a monotone real circuit
  that separates (the indicator of a monotone Boolean circuit for clique, `clique_upper`),
  and its size lies between `a ^ a` and `n.choose k * (k.choose 2 + 1)` for `k = a ^ 2`.

## The proof

*Test graphs.* As in `PvsNP/CliqueExp.lean`: the positive test graphs are the complete graphs
with loops `K.sym2` on `k` vertices, the negative ones are the graphs `multi h` of the
colourings `h : Fin n → Fin (k - 1)`.

*Weighted approximators.* An approximator is a family `𝒮` of at most `m` vertex sets with at
most `ℓ` vertices each, together with a real weight `w S` for each set. Its value on a graph
`x` is the largest weight of a set `S ∈ 𝒮` that is a clique of `x` (`wval`, with value `⊥` if
there is no such set). The approximator is good for a function `g` outside the error sets
`EY`, `EN` (`RApprox`) if `g K.sym2 ≤ value` for all `K ∉ EY` and `value ≤ g (multi h)` for all
`h ∉ EN`. The definition `RApprox` states these two inequalities without the maximum
(`rapprox_iff_wval` shows that this is the same).

*A gate* `φ (g₁, g₂)` (`rapprox_gate`), with approximators `(𝒮₁, w₁)` and `(𝒮₂, w₂)`:

1. Product. Take all unions `X ∪ Y`, with weight the maximum of `φ (w₁ X) (w₂ Y)` over the
   pairs with that union (`exists_fibre_max`). Because `φ` is monotone, no error is made.
2. Trim. Delete the unions with more than `ℓ` vertices. A positive test graph `K.sym2` on
   which the value drops contains a deleted set, and a set with more than `ℓ` vertices lies
   in at most `(n - (ℓ + 1)).choose (k - (ℓ + 1))` sets of `k` vertices.
3. Pluck (`exists_pluck_step`, `exists_wplucked`). While there are more than `m` sets, take a
   sunflower with `2 * p` petals and core `Z`, delete the `p` petals of smallest weight
   (`exists_light_subset`) and give the core `Z` the largest deleted weight (or its old weight
   if that is larger). The value never drops. It grows on `multi h` only if `Z` is a clique
   of `multi h` and none of the `p` remaining petals is, and this happens for at most
   `(k - 1) ^ n / 2 ^ p` colourings (`card_pluck_le` from `PvsNP/CliqueExp.lean`). Replacing
   all petals by the core, as in the Boolean proof, would be wrong for weights; this is why
   the sunflowers have `2 * p` petals.

*Induction* (`rapprox_all`): all errors lie in sets `EY`, `EN` with
`|EY| ≤ t * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` and
`|EN| * 2 ^ p ≤ t * m ^ 2 * (k - 1) ^ n`.

*Dichotomy* (`real_exp_criterion`): either every positive test graph is in `EY`, or there is
`K ∉ EY`. Then some `S ∈ 𝒮` with `S ⊆ K` has `g K.sym2 ≤ w S`. For a colouring `h ∉ EN` such
that `S` is a clique of `multi h` we would get `w S ≤ g (multi h) < g (complete K) ≤
g K.sym2 ≤ w S`. So all colourings that are injective on `S`, at least half of all
colourings, lie in `EN`.

*Numbers.* `k = a ^ 2`, `n ≥ a ^ 8`, `ℓ = a`, `p = 7 * a * b`, `b = log₂ a + 1`. The
sunflowers have `14 * a * b` petals, twice as many as in the Boolean proof. The factor
`2 ^ a` that this costs is paid by `a! * 2 ^ a ≤ a ^ a` (`factorial_mul_two_pow_le`), so the
constants are the same as in `PvsNP/CliqueExp.lean`.

## What is not proved

* Nothing about circuits with negations, and nothing about P versus NP. See the discussion in
  `PvsNP/CliqueExp.lean`.
* No statement about cutting planes proofs is made here. The link from cutting planes
  refutations to monotone real circuits (Pudlák's interpolation theorem) is not in this file.
* The constants are far from optimal: `a ≥ 2 ^ 14`, that is `n ≥ 2 ^ 112`.
-/

namespace PvsNP.MonoReal

open Finset PvsNP.Clique

/-! ### Two facts about finite families with real weights -/

section Aux

variable {α β : Type} [DecidableEq α]

/-- A finite family with real weights has, for every `j` up to its size, a subfamily of `j`
members that are all at most as heavy as every other member. -/
theorem exists_light_subset (w : α → ℝ) (ℱ : Finset α) : ∀ j : ℕ, j ≤ ℱ.card →
    ∃ 𝒟 ⊆ ℱ, 𝒟.card = j ∧ ∀ A ∈ 𝒟, ∀ B ∈ ℱ \ 𝒟, w A ≤ w B := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, card_empty, fun A hA => absurd hA (notMem_empty A)⟩
  | succ j ih =>
    intro hj
    obtain ⟨𝒟, h𝒟, hc, hle⟩ := ih (by omega)
    have hne : (ℱ \ 𝒟).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset h𝒟]
      omega
    obtain ⟨B₀, hB₀, hmin⟩ := exists_min_image (ℱ \ 𝒟) w hne
    refine ⟨insert B₀ 𝒟, insert_subset (mem_sdiff.mp hB₀).1 h𝒟, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hB₀).2, hc]
    · intro A hA B hB
      have hB' : B ∈ ℱ \ 𝒟 := mem_sdiff.mpr
        ⟨(mem_sdiff.mp hB).1, fun h => (mem_sdiff.mp hB).2 (mem_insert_of_mem h)⟩
      rcases mem_insert.mp hA with hA0 | hA'
      · rw [hA0]
        exact hmin B hB'
      · exact hle A hA' B hB'

/-- For a finite set `T`, a map `key : β → α` and values `f : β → ℝ` there is a weight on `α`
which on every `a` in the image of `key` is the maximum of `f` over the elements of `T` with
key `a`. -/
theorem exists_fibre_max (T : Finset β) (key : β → α) (f : β → ℝ) :
    ∃ w : α → ℝ, (∀ b ∈ T, f b ≤ w (key b)) ∧
      ∀ a ∈ T.image key, ∃ b ∈ T, key b = a ∧ w a = f b := by
  have h : ∀ a : α, ∃ r : ℝ, (∀ b ∈ T, key b = a → f b ≤ r) ∧
      (a ∈ T.image key → ∃ b ∈ T, key b = a ∧ r = f b) := by
    intro a
    by_cases ha : a ∈ T.image key
    · have hne : (T.filter fun b => key b = a).Nonempty := by
        obtain ⟨b, hb, hba⟩ := mem_image.mp ha
        exact ⟨b, mem_filter.mpr ⟨hb, hba⟩⟩
      obtain ⟨b₀, hb₀, hmax⟩ := exists_max_image _ f hne
      exact ⟨f b₀, fun b hb hba => hmax b (mem_filter.mpr ⟨hb, hba⟩),
        fun _ => ⟨b₀, (mem_filter.mp hb₀).1, (mem_filter.mp hb₀).2, rfl⟩⟩
    · exact ⟨0, fun b hb hba => absurd (mem_image.mpr ⟨b, hb, hba⟩) ha, fun h => absurd h ha⟩
  choose w hw1 hw2 using h
  exact ⟨w, fun b hb => hw1 (key b) b hb rfl, fun a ha => hw2 a ha⟩

end Aux

variable {n : ℕ}

/-! ### Plucking a weighted family -/

/-- **One plucking step.** A weighted family of more than `msize ℓ (2 * p)` sets with at most
`ℓ` vertices contains a sunflower with `2 * p` petals. Delete the `p` lightest petals and add
the core, with a weight that is at least the deleted weights. The new family is smaller, every
old set contains a new set that is at least as heavy, and outside a set `E` of at most
`c ^ n / 2 ^ p` colourings `h`, every new set that is a clique of `multi h` is at most as
heavy as some old set that is a clique of `multi h`. -/
theorem exists_pluck_step {c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hp : 2 ≤ p)
    (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) (hℓ : ∀ S ∈ 𝒮, S.card ≤ ℓ)
    (hbig : msize ℓ (2 * p) < 𝒮.card) :
    ∃ (𝒮' : Finset (Finset (Fin n))) (w' : Finset (Fin n) → ℝ), 𝒮'.card + 1 ≤ 𝒮.card ∧
      (∀ S ∈ 𝒮', S.card ≤ ℓ) ∧ (∀ S ∈ 𝒮, ∃ S' ∈ 𝒮', S' ⊆ S ∧ w S ≤ w' S') ∧
      ∃ E : Finset (Fin n → Fin c), E.card * 2 ^ p ≤ c ^ n ∧
        ∀ h, h ∉ E → ∀ S' ∈ 𝒮', S'.sym2 ⊆ multi h →
          ∃ S ∈ 𝒮, S.sym2 ⊆ multi h ∧ w' S' ≤ w S := by
  classical
  obtain ⟨ℱ, hℱ, hℱc, Z, hZ, hcore⟩ := exists_sunflower (2 * p) ℓ 𝒮 hℓ hbig
  obtain ⟨𝒟, h𝒟, h𝒟c, hlight⟩ := exists_light_subset w ℱ p (by omega)
  obtain ⟨A₀, hA₀, hmax⟩ := exists_max_image 𝒟 w (card_pos.mp (by omega))
  have hZℓ : Z.card ≤ ℓ := (card_le_card (hZ A₀ (h𝒟 hA₀))).trans (hℓ A₀ (hℱ (h𝒟 hA₀)))
  have hRc : (ℱ \ 𝒟).card = p := by
    rw [card_sdiff_of_subset h𝒟, hℱc, h𝒟c]
    omega
  -- the new weight of the core
  obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v : ℝ, w A₀ ≤ v ∧ (Z ∈ 𝒮 \ 𝒟 → w Z ≤ v) ∧
      (v = w A₀ ∨ (Z ∈ 𝒮 \ 𝒟 ∧ v = w Z)) := by
    by_cases hZm : Z ∈ 𝒮 \ 𝒟
    · rcases le_total (w Z) (w A₀) with h | h
      · exact ⟨w A₀, le_rfl, fun _ => h, Or.inl rfl⟩
      · exact ⟨w Z, h, fun _ => le_rfl, Or.inr ⟨hZm, rfl⟩⟩
    · exact ⟨w A₀, le_rfl, fun h => absurd h hZm, Or.inl rfl⟩
  refine ⟨insert Z (𝒮 \ 𝒟), Function.update w Z v, ?_, ?_, ?_,
    univ.filter fun h : Fin n → Fin c => Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ \ 𝒟, ¬ S.sym2 ⊆ multi h,
    ?_, ?_⟩
  · have h1 := card_insert_le Z (𝒮 \ 𝒟)
    have h2 := card_sdiff_of_subset (h𝒟.trans hℱ)
    have h3 := card_le_card (h𝒟.trans hℱ)
    omega
  · intro S hS
    rcases mem_insert.mp hS with hSZ | hS'
    · rw [hSZ]
      exact hZℓ
    · exact hℓ S (mem_sdiff.mp hS').1
  · intro S hS
    by_cases hSD : S ∈ 𝒟
    · refine ⟨Z, mem_insert_self _ _, hZ S (h𝒟 hSD), ?_⟩
      rw [Function.update_self]
      exact (hmax S hSD).trans hv1
    · have hSm : S ∈ 𝒮 \ 𝒟 := mem_sdiff.mpr ⟨hS, hSD⟩
      refine ⟨S, mem_insert_of_mem hSm, subset_rfl, ?_⟩
      by_cases hSZ : S = Z
      · rw [hSZ, Function.update_self]
        rw [hSZ] at hSm
        exact hv2 hSm
      · rw [Function.update_of_ne hSZ]
  · have h6 := card_pluck_le hc1 hc (ℱ \ 𝒟) Z (fun S hS => hℓ S (hℱ (mem_sdiff.mp hS).1))
      (fun A hA B hB hAB => hcore A (mem_sdiff.mp hA).1 B (mem_sdiff.mp hB).1 hAB)
    rwa [hRc] at h6
  · intro h hE S' hS' hS'h
    by_cases hSZ : S' = Z
    · rw [hSZ] at hS'h ⊢
      rw [Function.update_self]
      have hex : ∃ B ∈ ℱ \ 𝒟, B.sym2 ⊆ multi h := by
        by_contra hno
        refine hE (mem_filter.mpr ⟨mem_univ _, hS'h, fun B hB hBh => hno ⟨B, hB, hBh⟩⟩)
      obtain ⟨B, hB, hBh⟩ := hex
      rcases hv3 with hv | ⟨hZm, hv⟩
      · refine ⟨B, hℱ (mem_sdiff.mp hB).1, hBh, ?_⟩
        rw [hv]
        exact hlight A₀ hA₀ B hB
      · exact ⟨Z, (mem_sdiff.mp hZm).1, hS'h, hv.le⟩
    · rcases mem_insert.mp hS' with h0 | hS'm
      · exact absurd h0 hSZ
      · refine ⟨S', (mem_sdiff.mp hS'm).1, hS'h, ?_⟩
        rw [Function.update_of_ne hSZ]

/-- **Plucking until at most `msize ℓ (2 * p)` sets remain.** If the weighted family has at
most `msize ℓ (2 * p) + N` sets, at most `N` sunflowers are plucked. Every old set contains a
new set that is at least as heavy (the value does not drop), and outside a set `E` of
colourings with `|E| * 2 ^ p ≤ N * c ^ n`, every new clique of `multi h` is at most as heavy
as some old clique of `multi h` (the value on `multi h` does not grow). -/
theorem exists_wplucked {c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hp : 2 ≤ p)
    (N : ℕ) : ∀ (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ),
      (∀ S ∈ 𝒮, S.card ≤ ℓ) → 𝒮.card ≤ msize ℓ (2 * p) + N →
      ∃ (𝒮' : Finset (Finset (Fin n))) (w' : Finset (Fin n) → ℝ),
        𝒮'.card ≤ msize ℓ (2 * p) ∧ (∀ S ∈ 𝒮', S.card ≤ ℓ) ∧
        (∀ S ∈ 𝒮, ∃ S' ∈ 𝒮', S' ⊆ S ∧ w S ≤ w' S') ∧
        ∃ E : Finset (Fin n → Fin c), E.card * 2 ^ p ≤ N * c ^ n ∧
          ∀ h, h ∉ E → ∀ S' ∈ 𝒮', S'.sym2 ⊆ multi h →
            ∃ S ∈ 𝒮, S.sym2 ⊆ multi h ∧ w' S' ≤ w S := by
  induction N with
  | zero =>
    intro 𝒮 w hℓ hcard
    exact ⟨𝒮, w, hcard, hℓ, fun S hS => ⟨S, hS, subset_rfl, le_rfl⟩, ∅, by simp,
      fun h _ S' hS' hS'h => ⟨S', hS', hS'h, le_rfl⟩⟩
  | succ N ih =>
    intro 𝒮 w hℓ hcard
    by_cases hsmall : 𝒮.card ≤ msize ℓ (2 * p) + N
    · obtain ⟨𝒮', w', h1, h2, h3, E, h4, h5⟩ := ih 𝒮 w hℓ hsmall
      exact ⟨𝒮', w', h1, h2, h3, E, h4.trans (Nat.mul_le_mul_right _ (Nat.le_succ N)), h5⟩
    · obtain ⟨𝒮₁, w₁, s1, s2, s3, E₁, s4, s5⟩ :=
        exists_pluck_step hc1 hc hp 𝒮 w hℓ (by omega)
      obtain ⟨𝒮', w', h1, h2, h3, E, h4, h5⟩ := ih 𝒮₁ w₁ s2 (by omega)
      refine ⟨𝒮', w', h1, h2, ?_, E ∪ E₁, ?_, ?_⟩
      · intro S hS
        obtain ⟨S₁, hS₁, hsub₁, hw₁⟩ := s3 S hS
        obtain ⟨S', hS', hsub', hw'⟩ := h3 S₁ hS₁
        exact ⟨S', hS', hsub'.trans hsub₁, hw₁.trans hw'⟩
      · calc (E ∪ E₁).card * 2 ^ p ≤ (E.card + E₁.card) * 2 ^ p :=
              Nat.mul_le_mul_right _ (card_union_le _ _)
          _ = E.card * 2 ^ p + E₁.card * 2 ^ p := Nat.add_mul _ _ _
          _ ≤ N * c ^ n + c ^ n := Nat.add_le_add h4 s4
          _ = (N + 1) * c ^ n := (Nat.succ_mul _ _).symm
      · intro h hE S' hS' hS'h
        obtain ⟨S₁, hS₁, hS₁h, hw'⟩ :=
          h5 h (fun hh => hE (mem_union_left _ hh)) S' hS' hS'h
        obtain ⟨S, hS, hSh, hw₁⟩ := s5 h (fun hh => hE (mem_union_right _ hh)) S₁ hS₁ hS₁h
        exact ⟨S, hS, hSh, hw'.trans hw₁⟩

/-! ### Weighted approximators -/

/-- The value of the weighted approximator `(𝒮, w)` on the graph `x`: the largest weight of a
set in `𝒮` that is a clique of `x` (with loops), and `⊥` if there is none. -/
noncomputable def wval (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ)
    (x : Finset (Sym2 (Fin n))) : WithBot ℝ :=
  (𝒮.filter fun S => S.sym2 ⊆ x).sup fun S => (w S : WithBot ℝ)

/-- A real number is at most the value exactly when some clique of `x` in the family is at
least that heavy. -/
theorem le_wval_iff (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ)
    (x : Finset (Sym2 (Fin n))) (r : ℝ) :
    (r : WithBot ℝ) ≤ wval 𝒮 w x ↔ ∃ S ∈ 𝒮, S.sym2 ⊆ x ∧ r ≤ w S := by
  unfold wval
  rw [Finset.le_sup_iff (WithBot.bot_lt_coe r)]
  constructor
  · rintro ⟨S, hS, hr⟩
    exact ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2, WithBot.coe_le_coe.mp hr⟩
  · rintro ⟨S, hS, hSx, hr⟩
    exact ⟨S, mem_filter.mpr ⟨hS, hSx⟩, WithBot.coe_le_coe.mpr hr⟩

/-- The value is at most a real number exactly when every clique of `x` in the family is at
most that heavy. -/
theorem wval_le_iff (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ)
    (x : Finset (Sym2 (Fin n))) (r : ℝ) :
    wval 𝒮 w x ≤ (r : WithBot ℝ) ↔ ∀ S ∈ 𝒮, S.sym2 ⊆ x → w S ≤ r := by
  unfold wval
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS hSx
    exact WithBot.coe_le_coe.mp (h S (mem_filter.mpr ⟨hS, hSx⟩))
  · intro h S hS
    exact WithBot.coe_le_coe.mpr (h S (mem_filter.mp hS).1 (mem_filter.mp hS).2)

/-- `g` has a weighted approximator `(𝒮, w)` with at most `m` sets of at most `ℓ` vertices
which is right on the test graphs outside the error sets. For a set `K ∉ EY` of `k` vertices
some `S ∈ 𝒮` inside `K` has weight at least `g K.sym2` (the value on `K.sym2` is at least
`g K.sym2`). For a colouring `h ∉ EN` every `S ∈ 𝒮` that is a clique of `multi h` has weight
at most `g (multi h)` (the value on `multi h` is at most `g (multi h)`). -/
def RApprox (k ℓ m : ℕ) {c : ℕ} (EY : Finset (Finset (Fin n))) (EN : Finset (Fin n → Fin c))
    (g : Finset (Sym2 (Fin n)) → ℝ) : Prop :=
  ∃ (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ), 𝒮.card ≤ m ∧
    (∀ S ∈ 𝒮, S.card ≤ ℓ) ∧
    (∀ K : Finset (Fin n), K.card = k → K ∉ EY → ∃ S ∈ 𝒮, S ⊆ K ∧ g K.sym2 ≤ w S) ∧
    ∀ h : Fin n → Fin c, h ∉ EN → ∀ S ∈ 𝒮, S.sym2 ⊆ multi h → w S ≤ g (multi h)

/-- `RApprox` in terms of the value `wval` of the approximator: the value is at least `g` on
the positive test graphs outside `EY` and at most `g` on the negative ones outside `EN`. -/
theorem rapprox_iff_wval {k ℓ m c : ℕ} {EY : Finset (Finset (Fin n))}
    {EN : Finset (Fin n → Fin c)} {g : Finset (Sym2 (Fin n)) → ℝ} :
    RApprox k ℓ m EY EN g ↔
      ∃ (𝒮 : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ), 𝒮.card ≤ m ∧
        (∀ S ∈ 𝒮, S.card ≤ ℓ) ∧
        (∀ K : Finset (Fin n), K.card = k → K ∉ EY →
          (g K.sym2 : WithBot ℝ) ≤ wval 𝒮 w K.sym2) ∧
        ∀ h : Fin n → Fin c, h ∉ EN → wval 𝒮 w (multi h) ≤ (g (multi h) : WithBot ℝ) := by
  constructor
  · rintro ⟨𝒮, w, h1, h2, h3, h4⟩
    refine ⟨𝒮, w, h1, h2, fun K hK hKE => ?_, fun h hE => ?_⟩
    · obtain ⟨S, hS, hSK, hw⟩ := h3 K hK hKE
      exact (le_wval_iff 𝒮 w _ _).mpr ⟨S, hS, sym2_mono hSK, hw⟩
    · exact (wval_le_iff 𝒮 w _ _).mpr (h4 h hE)
  · rintro ⟨𝒮, w, h1, h2, h3, h4⟩
    refine ⟨𝒮, w, h1, h2, fun K hK hKE => ?_, fun h hE => ?_⟩
    · obtain ⟨S, hS, hSK, hw⟩ := (le_wval_iff 𝒮 w _ _).mp (h3 K hK hKE)
      exact ⟨S, hS, (sym2_subset_sym2_iff S K).mp hSK, hw⟩
    · exact (wval_le_iff 𝒮 w _ _).mp (h4 h hE)

/-- Enlarging the error sets keeps an approximation. -/
theorem RApprox.mono {k ℓ m c : ℕ} {EY EY' : Finset (Finset (Fin n))}
    {EN EN' : Finset (Fin n → Fin c)} {g : Finset (Sym2 (Fin n)) → ℝ}
    (h : RApprox k ℓ m EY EN g) (hY : EY ⊆ EY') (hN : EN ⊆ EN') :
    RApprox k ℓ m EY' EN' g := by
  obtain ⟨𝒮, w, h1, h2, h3, h4⟩ := h
  exact ⟨𝒮, w, h1, h2, fun K hK hKE => h3 K hK fun hh => hKE (hY hh),
    fun h' hE => h4 h' fun hh => hE (hN hh)⟩

/-- An input variable `s(u, v)` has the exact approximator `{∅ ↦ 0, {u, v} ↦ 1}`. -/
theorem rapprox_var {k ℓ m c : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (EY : Finset (Finset (Fin n)))
    (EN : Finset (Fin n → Fin c)) (e : Sym2 (Fin n)) :
    RApprox k ℓ m EY EN fun x => if e ∈ x then (1 : ℝ) else 0 := by
  induction e using Sym2.inductionOn with
  | mk u v =>
    have hne : ({u, v} : Finset (Fin n)) ≠ ∅ := (insert_nonempty _ _).ne_empty
    refine ⟨{∅, {u, v}}, fun S => if S = ∅ then 0 else 1, ?_, ?_, ?_, ?_⟩
    · exact card_le_two.trans hm
    · intro S hS
      rcases mem_insert.mp hS with h | h
      · rw [h, card_empty]
        exact Nat.zero_le ℓ
      · rw [mem_singleton.mp h]
        exact card_le_two.trans hℓ
    · intro K _ _
      by_cases he : s(u, v) ∈ K.sym2
      · obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp he
        refine ⟨{u, v}, mem_insert_of_mem (mem_singleton_self _), ?_, ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with hxu | hxv
          · rw [hxu]
            exact hu
          · rw [mem_singleton.mp hxv]
            exact hv
        · simp [he, hne]
      · exact ⟨∅, mem_insert_self _ _, empty_subset _, by simp [he]⟩
    · intro h _ S hS hSx
      rcases mem_insert.mp hS with hS0 | hS1
      · rw [hS0]
        by_cases he : s(u, v) ∈ multi h <;> simp [he]
      · rw [mem_singleton.mp hS1] at hSx ⊢
        have he : s(u, v) ∈ multi h := hSx (mk_mem_sym2_iff.mpr
          ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩)
        simp [he, hne]

/-- A constant `r` has the exact approximator `{∅ ↦ r}`. -/
theorem rapprox_const {k ℓ m c : ℕ} (hm : 1 ≤ m) (EY : Finset (Finset (Fin n)))
    (EN : Finset (Fin n → Fin c)) (r : ℝ) : RApprox k ℓ m EY EN fun _ => r := by
  refine ⟨{∅}, fun _ => r, by rw [card_singleton]; exact hm, ?_, ?_, ?_⟩
  · intro S hS
    rw [mem_singleton.mp hS, card_empty]
    exact Nat.zero_le ℓ
  · intro K _ _
    exact ⟨∅, mem_singleton_self _, empty_subset _, le_rfl⟩
  · intro h _ S _ _
    exact le_rfl

/-- **A monotone real gate.** From approximators of `g` and `g'` build one for
`fun x => φ (g x) (g' x)`: take the unions `X ∪ Y` with weight the maximum of
`φ (w X) (w' Y)`, delete the unions with more than `ℓ` vertices, and pluck. The new errors are
a set `D` of positive test graphs (those that contain a deleted union) and a set `E` of
colourings (those gained by plucking). -/
theorem rapprox_gate {k c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hp : 2 ≤ p)
    {EY : Finset (Finset (Fin n))} {EN : Finset (Fin n → Fin c)}
    {g g' : Finset (Sym2 (Fin n)) → ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Mono2 φ)
    (hg : RApprox k ℓ (msize ℓ (2 * p)) EY EN g)
    (hg' : RApprox k ℓ (msize ℓ (2 * p)) EY EN g') :
    ∃ (D : Finset (Finset (Fin n))) (E : Finset (Fin n → Fin c)),
      D.card ≤ msize ℓ (2 * p) * msize ℓ (2 * p) * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
      E.card * 2 ^ p ≤ msize ℓ (2 * p) * msize ℓ (2 * p) * c ^ n ∧
      RApprox k ℓ (msize ℓ (2 * p)) (EY ∪ D) (EN ∪ E) fun x => φ (g x) (g' x) := by
  classical
  obtain ⟨𝒮, w₁, a1, a2, a3, a4⟩ := hg
  obtain ⟨𝒯, w₂, b1, b2, b3, b4⟩ := hg'
  have hprod : (𝒮 ×ˢ 𝒯).card ≤ msize ℓ (2 * p) * msize ℓ (2 * p) := by
    rw [card_product]
    exact Nat.mul_le_mul a1 b1
  -- step 1: the product family, with the maximal weight on every union
  obtain ⟨w, hw1, hw2⟩ := exists_fibre_max (𝒮 ×ˢ 𝒯)
    (fun P : Finset (Fin n) × Finset (Fin n) => P.1 ∪ P.2)
    (fun P : Finset (Fin n) × Finset (Fin n) => φ (w₁ P.1) (w₂ P.2))
  -- steps 2 and 3: trim and pluck
  obtain ⟨𝒮', w', h1, h2, h3, E, h4, h5⟩ :=
    exists_wplucked hc1 hc hp (msize ℓ (2 * p) * msize ℓ (2 * p))
      (((𝒮 ×ˢ 𝒯).image fun P => P.1 ∪ P.2).filter fun S => S.card ≤ ℓ) w
      (fun S hS => (mem_filter.mp hS).2)
      (((card_filter_le _ _).trans card_image_le).trans (hprod.trans (Nat.le_add_left _ _)))
  refine ⟨((𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card).biUnion fun P =>
    (powersetCard k (univ : Finset (Fin n))).filter fun K => P.1 ∪ P.2 ⊆ K, E, ?_, h4,
    𝒮', w', h1, h2, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    calc ∑ P ∈ (𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card,
          ((powersetCard k (univ : Finset (Fin n))).filter fun K => P.1 ∪ P.2 ⊆ K).card
        ≤ ∑ _P ∈ (𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card,
            (n - (ℓ + 1)).choose (k - (ℓ + 1)) := sum_le_sum fun P hP =>
          card_supersets_large_le k _ (mem_filter.mp hP).2
      _ = ((𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card).card *
            (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by rw [sum_const, smul_eq_mul]
      _ ≤ msize ℓ (2 * p) * msize ℓ (2 * p) * (n - (ℓ + 1)).choose (k - (ℓ + 1)) :=
          Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hprod)
  · intro K hK hKE
    have hKY : K ∉ EY := fun hh => hKE (mem_union_left _ hh)
    obtain ⟨X, hX, hXK, hXw⟩ := a3 K hK hKY
    obtain ⟨Y, hY, hYK, hYw⟩ := b3 K hK hKY
    have hXY : (X, Y) ∈ 𝒮 ×ˢ 𝒯 := mem_product.mpr ⟨hX, hY⟩
    have hXYK : X ∪ Y ⊆ K := union_subset hXK hYK
    have hsmall : (X ∪ Y).card ≤ ℓ := by
      by_contra hbig
      have hbig' : ℓ + 1 ≤ (X ∪ Y).card := by omega
      exact hKE (mem_union_right _ (mem_biUnion.mpr ⟨(X, Y),
        mem_filter.mpr ⟨hXY, hbig'⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hK⟩, hXYK⟩⟩))
    obtain ⟨S', hS', hS'sub, hS'w⟩ := h3 (X ∪ Y)
      (mem_filter.mpr ⟨mem_image.mpr ⟨(X, Y), hXY, rfl⟩, hsmall⟩)
    exact ⟨S', hS', hS'sub.trans hXYK, ((hφ hXw hYw).trans (hw1 (X, Y) hXY)).trans hS'w⟩
  · intro h hE S' hS' hS'h
    have hN : h ∉ EN := fun hh => hE (mem_union_left _ hh)
    obtain ⟨U, hU, hUh, hUw⟩ := h5 h (fun hh => hE (mem_union_right _ hh)) S' hS' hS'h
    obtain ⟨P, hP, hPU, hwU⟩ := hw2 U (mem_filter.mp hU).1
    have hPU' : P.1 ∪ P.2 = U := hPU
    obtain ⟨hP1, hP2⟩ := mem_product.mp hP
    have e1 : w₁ P.1 ≤ g (multi h) := a4 h hN P.1 hP1
      ((sym2_mono (hPU' ▸ subset_union_left)).trans hUh)
    have e2 : w₂ P.2 ≤ g' (multi h) := b4 h hN P.2 hP2
      ((sym2_mono (hPU' ▸ subset_union_right)).trans hUh)
    rw [hwU] at hUw
    exact hUw.trans (hφ e1 e2)

/-- The number of sets allowed in an approximator is at least `2`. -/
theorem two_le_msize {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hp : 2 ≤ p) : 2 ≤ msize ℓ (2 * p) := by
  have h1 : 2 * p - 1 ≤ (2 * p - 1) ^ ℓ := Nat.le_self_pow (by omega) _
  have h2 : (2 * p - 1) ^ ℓ ≤ ℓ.factorial * (2 * p - 1) ^ ℓ :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos ℓ)
  unfold msize
  omega

/-- Every node of a monotone real circuit with `t` gates has a weighted approximator, and all
errors lie in two sets whose sizes are proportional to `t`. -/
theorem rapprox_all {k c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hℓ : 2 ≤ ℓ)
    (hp : 2 ≤ p) {t : ℕ} {L : List (Finset (Sym2 (Fin n)) → ℝ)} (hL : RProg t L) :
    ∃ (EY : Finset (Finset (Fin n))) (EN : Finset (Fin n → Fin c)),
      EY.card ≤ t * (msize ℓ (2 * p) * msize ℓ (2 * p) *
        (n - (ℓ + 1)).choose (k - (ℓ + 1))) ∧
      EN.card * 2 ^ p ≤ t * (msize ℓ (2 * p) * msize ℓ (2 * p) * c ^ n) ∧
      ∀ g ∈ L, RApprox k ℓ (msize ℓ (2 * p)) EY EN g := by
  have hm : 2 ≤ msize ℓ (2 * p) := two_le_msize (by omega) hp
  induction hL with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | var i _ ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    refine ⟨EY, EN, h1, h2, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact rapprox_var hℓ hm EY EN i
    · exact h3 g hg
  | const r _ ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    refine ⟨EY, EN, h1, h2, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact rapprox_const (by omega) EY EN r
    · exact h3 g hg
  | @gate t L g g' φ hφ _ hg hg' ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    obtain ⟨D, E, hD, hE, hA⟩ := rapprox_gate (k := k) hc1 hc hp hφ (h3 g hg) (h3 g' hg')
    refine ⟨EY ∪ D, EN ∪ E, ?_, ?_, fun g'' hg'' => ?_⟩
    · calc (EY ∪ D).card ≤ EY.card + D.card := card_union_le _ _
        _ ≤ t * (msize ℓ (2 * p) * msize ℓ (2 * p) * (n - (ℓ + 1)).choose (k - (ℓ + 1))) +
            msize ℓ (2 * p) * msize ℓ (2 * p) * (n - (ℓ + 1)).choose (k - (ℓ + 1)) :=
          Nat.add_le_add h1 hD
        _ = (t + 1) * (msize ℓ (2 * p) * msize ℓ (2 * p) *
            (n - (ℓ + 1)).choose (k - (ℓ + 1))) := (Nat.succ_mul _ _).symm
    · calc (EN ∪ E).card * 2 ^ p ≤ (EN.card + E.card) * 2 ^ p :=
          Nat.mul_le_mul_right _ (card_union_le _ _)
        _ = EN.card * 2 ^ p + E.card * 2 ^ p := Nat.add_mul _ _ _
        _ ≤ t * (msize ℓ (2 * p) * msize ℓ (2 * p) * c ^ n) +
            msize ℓ (2 * p) * msize ℓ (2 * p) * c ^ n := Nat.add_le_add h2 hE
        _ = (t + 1) * (msize ℓ (2 * p) * msize ℓ (2 * p) * c ^ n) := (Nat.succ_mul _ _).symm
    · rcases List.mem_cons.mp hg'' with rfl | hg''
      · exact hA
      · exact (h3 g'' hg'').mono subset_union_left subset_union_left

/-! ### The criterion -/

/-- **The criterion of the approximation method for monotone real circuits.** Let a monotone
real circuit with `t` gates compute a function `g` that separates the `k`-cliques from the
complete `(k - 1)`-partite graphs on `n` vertices, and let `ℓ, p ≥ 2` with
`2 * ℓ.choose 2 ≤ k - 1`. With `m = msize ℓ (2 * p) = ℓ! * (2 * p - 1) ^ ℓ`, either all
positive test graphs are errors and
`n.choose k ≤ t * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))`, or half of the colourings are
errors and `2 ^ p ≤ 2 * t * m ^ 2`. -/
theorem real_exp_criterion {k ℓ p t : ℕ} (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (hc : 2 * ℓ.choose 2 ≤ k - 1) {L : List (Finset (Sym2 (Fin n)) → ℝ)}
    {g : Finset (Sym2 (Fin n)) → ℝ} (hL : RProg t L) (hg : g ∈ L) (hsep : RSeparates k g) :
    n.choose k ≤ t * (msize ℓ (2 * p) * msize ℓ (2 * p) *
        (n - (ℓ + 1)).choose (k - (ℓ + 1))) ∨
      2 ^ p ≤ 2 * (t * (msize ℓ (2 * p) * msize ℓ (2 * p))) := by
  have hc1 : 1 ≤ k - 1 := by
    have h0 : 0 < ℓ.choose 2 := Nat.choose_pos hℓ
    omega
  obtain ⟨EY, EN, hEY, hEN, hall⟩ := rapprox_all (k := k) hc1 hc hℓ hp hL
  obtain ⟨𝒮, w, -, h𝒮ℓ, hyes, hno⟩ := hall g hg
  by_cases hallY : ∀ K : Finset (Fin n), K.card = k → K ∈ EY
  · -- every positive test graph is an error
    left
    have hsub : powersetCard k (univ : Finset (Fin n)) ⊆ EY := fun K hK =>
      hallY K (mem_powersetCard.mp hK).2
    calc n.choose k = (powersetCard k (univ : Finset (Fin n))).card := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ EY.card := card_le_card hsub
      _ ≤ _ := hEY
  · -- some positive test graph is approximated well, by a set `S`
    right
    obtain ⟨K, hK⟩ : ∃ K : Finset (Fin n), ¬ (K.card = k → K ∈ EY) := by
      by_contra hno'
      exact hallY fun K => by
        by_contra hK
        exact hno' ⟨K, hK⟩
    have hKk : K.card = k := by
      by_contra h
      exact hK fun h' => absurd h' h
    have hKE : K ∉ EY := fun h => hK fun _ => h
    obtain ⟨S, hS, hSK, hSw⟩ := hyes K hKk hKE
    have hsub : (univ.filter fun h : Fin n → Fin (k - 1) => S.sym2 ⊆ multi h) ⊆ EN := by
      intro h hh
      by_contra hE
      have e1 : w S ≤ g (multi h) := hno h hE S hS (mem_filter.mp hh).2
      have e2 : g (multi h) < g (complete K) := hsep K h hKk
      have e3 : g (complete K) ≤ g K.sym2 := hL.monotone g hg _ _ (complete_subset_sym2 K)
      linarith
    have h1 := half_proper hc1 hc S (h𝒮ℓ S hS)
    have h2 := card_le_card hsub
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k - 1) ^ n := ⟨_, rfl⟩
    have hQpos : 0 < Q := by
      rw [hQ]
      exact pow_pos hc1 n
    rw [← hQ] at h1 hEN
    have h3 : Q * 2 ^ p ≤ Q * (2 * (t * (msize ℓ (2 * p) * msize ℓ (2 * p)))) := by
      calc Q * 2 ^ p ≤ 2 * EN.card * 2 ^ p :=
            Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))
        _ = 2 * (EN.card * 2 ^ p) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (t * (msize ℓ (2 * p) * msize ℓ (2 * p) * Q)) := Nat.mul_le_mul_left _ hEN
        _ = Q * (2 * (t * (msize ℓ (2 * p) * msize ℓ (2 * p)))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hQpos

/-! ### An explicit exponential bound -/

/-- `a ^ j * (a + j) ≤ (a + 1) ^ j * a`: Bernoulli's inequality `1 + j / a ≤ (1 + 1 / a) ^ j`
without division. -/
theorem pow_mul_add_le (a : ℕ) : ∀ j : ℕ, a ^ j * (a + j) ≤ (a + 1) ^ j * a := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : a ^ j ≤ (a + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ a) j
    calc a ^ (j + 1) * (a + (j + 1)) = a * (a ^ j * (a + j)) + a * a ^ j := by ring
      _ ≤ a * ((a + 1) ^ j * a) + a * (a + 1) ^ j :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ h1)
      _ = (a + 1) ^ (j + 1) * a := by ring

/-- `2 * a ^ a ≤ (a + 1) ^ a` for `a ≥ 1`. -/
theorem two_mul_pow_le {a : ℕ} (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := pow_mul_add_le a a
  have h' : 2 * a ^ a * a ≤ (a + 1) ^ a * a := by
    calc 2 * a ^ a * a = a ^ a * (a + a) := by ring
      _ ≤ (a + 1) ^ a * a := h
  exact Nat.le_of_mul_le_mul_right h' ha

/-- `a! * 2 ^ a ≤ a ^ a` for `a ≥ 6`. This pays for the sunflowers with twice as many
petals. -/
theorem factorial_mul_two_pow_le {a : ℕ} (ha : 6 ≤ a) : a.factorial * 2 ^ a ≤ a ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ a ha ih =>
    calc (a + 1).factorial * 2 ^ (a + 1) = (a + 1) * (2 * (a.factorial * 2 ^ a)) := by
          rw [Nat.factorial_succ]
          ring
      _ ≤ (a + 1) * (2 * a ^ a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ ≤ (a + 1) * (a + 1) ^ a :=
          Nat.mul_le_mul_left _ (two_mul_pow_le (le_trans (by norm_num) ha))
      _ = (a + 1) ^ (a + 1) := by ring

/-- With `ℓ = a` and sunflowers with `2 * (7 * a * b)` petals, where `49 * b ^ 2 ≤ a`, an
approximator has at most `a ^ (5 * a / 2)` sets: `msize ^ 2 ≤ a ^ (5 * a)`. -/
theorem msize_two_mul_sq_le {a b : ℕ} (ha : 6 ≤ a) (hb : 49 * b ^ 2 ≤ a) :
    msize a (2 * (7 * a * b)) * msize a (2 * (7 * a * b)) ≤ a ^ (5 * a) := by
  have h1 : msize a (2 * (7 * a * b)) ≤ (a * (7 * a * b)) ^ a := by
    unfold msize
    calc a.factorial * (2 * (7 * a * b) - 1) ^ a
        ≤ a.factorial * (2 * (7 * a * b)) ^ a :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ 1) a)
      _ = a.factorial * 2 ^ a * (7 * a * b) ^ a := by
          rw [mul_pow]
          ring
      _ ≤ a ^ a * (7 * a * b) ^ a := Nat.mul_le_mul_right _ (factorial_mul_two_pow_le ha)
      _ = (a * (7 * a * b)) ^ a := (mul_pow _ _ _).symm
  have h2 : a * (7 * a * b) * (a * (7 * a * b)) ≤ a ^ 5 := by
    calc a * (7 * a * b) * (a * (7 * a * b)) = a ^ 4 * (49 * b ^ 2) := by ring
      _ ≤ a ^ 4 * a := Nat.mul_le_mul_left _ hb
      _ = a ^ 5 := by ring
  calc msize a (2 * (7 * a * b)) * msize a (2 * (7 * a * b))
      ≤ (a * (7 * a * b)) ^ a * (a * (7 * a * b)) ^ a := Nat.mul_le_mul h1 h1
    _ = (a * (7 * a * b) * (a * (7 * a * b))) ^ a := (mul_pow _ _ _).symm
    _ ≤ (a ^ 5) ^ a := Nat.pow_le_pow_left h2 a
    _ = a ^ (5 * a) := (pow_mul _ _ _).symm

/-- The explicit bound with a free parameter `b ≈ log₂ a`. -/
theorem real_separator_exp_param {a b t : ℕ} (ha : 2 ≤ a) (hab : a ≤ 2 ^ b)
    (hb : 49 * b ^ 2 ≤ a) (hn : a ^ 8 ≤ n) {L : List (Finset (Sym2 (Fin n)) → ℝ)}
    {g : Finset (Sym2 (Fin n)) → ℝ} (hL : RProg t L) (hg : g ∈ L)
    (hsep : RSeparates (a ^ 2) g) : a ^ a ≤ t := by
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have e : b = 0 := by omega
    rw [e, pow_zero] at hab
    omega
  have ha6 : 6 ≤ a := by
    have h1 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb1
    omega
  have haa : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
  have hp : 2 ≤ 7 * a * b := by
    have h1 : 7 * a * 1 ≤ 7 * a * b := Nat.mul_le_mul_left _ hb1
    omega
  have hc : 2 * a.choose 2 ≤ a ^ 2 - 1 := by
    rw [Nat.choose_two_right, sq]
    have h1 := Nat.mul_div_le (a * (a - 1)) 2
    have h2 : a * (a - 1) = a * a - a := Nat.mul_sub_one a a
    omega
  have hM := msize_two_mul_sq_le ha6 hb
  obtain ⟨M2, hM2⟩ :
    ∃ M2, M2 = msize a (2 * (7 * a * b)) * msize a (2 * (7 * a * b)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a ^ (5 * a) := ⟨_, rfl⟩
  have hYpos : 0 < Y := by
    rw [hY]
    exact pow_pos (by omega) _
  rw [← hM2, ← hY] at hM
  rcases real_exp_criterion ha hp hc hL hg hsep with hA | hB
  · -- all positive test graphs are errors
    rw [← hM2] at hA
    have hk8 : a ^ 2 * a ^ 6 ≤ n := by
      calc a ^ 2 * a ^ 6 = a ^ 8 := by ring
        _ ≤ n := hn
    have hkn : a ^ 2 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 6)) hk8
    have hak : a + 1 ≤ a ^ 2 := by
      rw [sq]
      omega
    have hP1 := choose_sub_mul_pow_le (j := a + 1) hak hkn hk8
    have hPpos : 0 < (n - (a + 1)).choose (a ^ 2 - (a + 1)) :=
      Nat.choose_pos (Nat.sub_le_sub_right hkn _)
    obtain ⟨P, hP⟩ : ∃ P, P = (n - (a + 1)).choose (a ^ 2 - (a + 1)) := ⟨_, rfl⟩
    rw [← hP] at hA hP1 hPpos
    have h1 : (a ^ 6) ^ (a + 1) * P ≤ t * M2 * P := by
      calc (a ^ 6) ^ (a + 1) * P = P * (a ^ 6) ^ (a + 1) := Nat.mul_comm _ _
        _ ≤ n.choose (a ^ 2) := hP1
        _ ≤ t * (M2 * P) := hA
        _ = t * M2 * P := (Nat.mul_assoc _ _ _).symm
    have h2 : (a ^ 6) ^ (a + 1) ≤ t * M2 := Nat.le_of_mul_le_mul_right h1 hPpos
    have h3 : a ^ (a + 6) * Y ≤ t * Y := by
      calc a ^ (a + 6) * Y = (a ^ 6) ^ (a + 1) := by
            rw [hY, ← pow_add, ← pow_mul]
            congr 1
            ring
        _ ≤ t * M2 := h2
        _ ≤ t * Y := Nat.mul_le_mul_left _ hM
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a 6)).trans
      (Nat.le_of_mul_le_mul_right h3 hYpos)
  · -- half of the colourings are errors
    rw [← hM2] at hB
    have h1 : a ^ (7 * a) ≤ 2 ^ (7 * a * b) := by
      calc a ^ (7 * a) ≤ (2 ^ b) ^ (7 * a) := Nat.pow_le_pow_left hab _
        _ = 2 ^ (7 * a * b) := by
            rw [← pow_mul]
            congr 1
            ring
    have h2 : 2 ≤ a ^ a := le_trans ha (Nat.le_self_pow (by omega) a)
    have h3 : 2 * a ^ a * Y ≤ 2 * t * Y := by
      calc 2 * a ^ a * Y ≤ a ^ a * a ^ a * Y :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
        _ = a ^ (7 * a) := by
            rw [hY, ← pow_add, ← pow_add]
            congr 1
            ring
        _ ≤ 2 ^ (7 * a * b) := h1
        _ ≤ 2 * (t * M2) := hB
        _ ≤ 2 * (t * Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
        _ = 2 * t * Y := (Nat.mul_assoc _ _ _).symm
    have h4 : 2 * a ^ a ≤ 2 * t := Nat.le_of_mul_le_mul_right h3 hYpos
    omega

/-- **An exponential lower bound for monotone real circuits.** Let `a ≥ 2 ^ 14`, `k = a ^ 2`
and `n ≥ a ^ 8`. Every monotone real circuit that separates the `k`-cliques from the complete
`(k - 1)`-partite graphs on `n` vertices has at least `a ^ a` gates. This is about monotone
real circuits only; it says nothing about general circuits. -/
theorem real_separator_exp_lower_bound {a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n) :
    RealSeparatorBound n (a ^ 2) (a ^ a) := fun _ _ _ hL hg hsep =>
  real_separator_exp_param (b := Nat.log 2 a + 1) (le_trans (by norm_num) ha)
    (Nat.lt_pow_succ_log_self (by norm_num) a).le (log_bound ha) hn hL hg hsep

/-- **The bound in terms of the number of vertices.** On `n = a ^ 8` vertices with
`a ≥ 2 ^ 14`, every monotone real circuit that separates the `a ^ 2`-cliques from the complete
`(a ^ 2 - 1)`-partite graphs has at least `2 ^ a = 2 ^ (n ^ (1 / 8))` gates, and even at least
`n ^ ⌊a / 8⌋` gates. -/
theorem real_separator_exponential {a t : ℕ} (ha : 2 ^ 14 ≤ a)
    {L : List (Finset (Sym2 (Fin (a ^ 8))) → ℝ)} {g : Finset (Sym2 (Fin (a ^ 8))) → ℝ}
    (hL : RProg t L) (hg : g ∈ L) (hsep : RSeparates (a ^ 2) g) :
    2 ^ a ≤ t ∧ (a ^ 8) ^ (a / 8) ≤ t := by
  have h := real_separator_exp_lower_bound ha le_rfl t L g hL hg hsep
  have ha2 : 2 ≤ a := le_trans (by norm_num) ha
  refine ⟨(Nat.pow_le_pow_left ha2 a).trans h, le_trans ?_ h⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le a 8)

/-! ### Sanity checks -/

/-- The Boolean bound `separator_exp_lower_bound` of `PvsNP/CliqueExp.lean` follows from the
real one: a monotone Boolean circuit is a monotone real circuit. -/
theorem boolean_separator_exp_lower_bound {a t : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {f : Finset (Sym2 (Fin n)) → Prop} (hf : IsSeparator (a ^ 2) f)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : Monotone.MProg t L) (hfL : f ∈ L) :
    a ^ a ≤ t :=
  (real_separator_exp_lower_bound ha hn).boolean hL hfL hf

/-- The exponential bound is not vacuous: there is a monotone real circuit that separates the
`a ^ 2`-cliques from the complete `(a ^ 2 - 1)`-partite graphs (the indicator of a monotone
Boolean circuit for clique), and its number of gates lies between `a ^ a` and
`n.choose k * (k.choose 2 + 1)` for `k = a ^ 2`. -/
theorem real_separator_exp_bounds {a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n) :
    ∃ (t : ℕ) (L : List (Finset (Sym2 (Fin n)) → ℝ)) (g : Finset (Sym2 (Fin n)) → ℝ),
      RProg t L ∧ g ∈ L ∧ RSeparates (a ^ 2) g ∧ a ^ a ≤ t ∧
        t ≤ n.choose (a ^ 2) * ((a ^ 2).choose 2 + 1) := by
  obtain ⟨t, L, hL, hmem, ht⟩ := clique_upper (n := n) (a ^ 2)
  have hsep : RSeparates (a ^ 2) (ind (clique (a ^ 2) : Finset (Sym2 (Fin n)) → Prop)) :=
    rSeparates_ind (isSeparator_clique (Nat.one_le_pow _ _ (le_trans (by norm_num) ha)))
  have hR := RProg.of_mprog hL
  have hmem' : ind (clique (a ^ 2) : Finset (Sym2 (Fin n)) → Prop) ∈ L.map ind :=
    List.mem_map_of_mem hmem
  exact ⟨t, L.map ind, _, hR, hmem', hsep,
    real_separator_exp_lower_bound ha hn t _ _ hR hmem' hsep, ht⟩

end PvsNP.MonoReal
