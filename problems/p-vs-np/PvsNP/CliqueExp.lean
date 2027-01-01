import Mathlib
import PvsNP.CliqueSeparator
import PvsNP.MonotoneUpper

/-!
# An exponential lower bound for monotone circuits for clique

`PvsNP/CliqueMonotone.lean` shows, by the switching criterion, that monotone circuits for the
`k`-clique function need `n ^ (c * log n / log log n)` gates. This file proves a truly
exponential bound, `n ^ (c * √k)` for `k = n ^ (1 / 4)`, by Razborov's *method of
approximations* in the form that uses sunflowers. The method is due to Razborov (1985); the
exponential bound for clique is due to Alon and Boppana (1987). We follow the textbook
presentation (Boppana–Sipser; Arora–Barak, Theorem 14.7), with cruder constants.

Everything here is about **monotone** circuits (AND and OR gates, no negations), in the model
`PvsNP.Monotone.MProg t L` of `PvsNP/MonotoneSwitch.lean`: `L` lists the functions computed
at the nodes and `t` counts the AND and OR gates. The variables are the elements of
`Sym2 (Fin n)`, as in `PvsNP/CliqueMonotone.lean`.

## Main results

* `exists_sunflower`: the Erdős–Rado sunflower lemma. A family of more than
  `ℓ! * (p - 1) ^ ℓ` different sets with at most `ℓ` elements each contains `p` sets whose
  pairwise intersections are all the same set.
* `exp_criterion`: if a monotone circuit with `t` gates computes a `k`-separator
  (`IsSeparator`, from `PvsNP/CliqueSeparator.lean`: true on every `k`-clique, false on every
  complete `(k - 1)`-partite graph), then for all `ℓ, p ≥ 2` with `2 * ℓ.choose 2 ≤ k - 1`
  and `m = ℓ! * (p - 1) ^ ℓ`,
  `n.choose k ≤ t * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` or `2 ^ p ≤ 2 * t * m ^ 2`.
* `separator_exp_lower_bound`, `clique_exp_lower_bound`: for `a ≥ 2 ^ 14`, `k = a ^ 2` and
  `n ≥ a ^ 8`, every monotone circuit for a `k`-separator on `n` vertices, in particular for
  `clique k`, has at least `a ^ a` gates.
* `clique_exponential`: for `n = a ^ 8` this is at least `2 ^ a = 2 ^ (n ^ (1 / 8))` gates,
  and at least `n ^ ⌊a / 8⌋` gates.
* `clique_exp_bounds`: the statement is not vacuous, since monotone circuits for clique
  exist (`clique_upper`).
* `clique_colouring_exp_lower_bound`: the same bound for the length of resolution refutations
  of the clique-colouring formulas. This one is **conditional**: it assumes
  `InterpolationProperty`, which is not proved in this file.

## The proof

*Test graphs.* The positive test graphs are the complete graphs `K.sym2` on `k` vertices,
the negative ones are the complete `(k - 1)`-partite graphs `multi h` of the colourings
`h : Fin n → Fin (k - 1)`. A separator computed by a monotone circuit accepts the former and
rejects the latter.

*Approximators.* An approximator is a family `𝒮` of at most `m` vertex sets with at most `ℓ`
vertices each; it accepts `x` if some `S ∈ 𝒮` is a clique of `x` (`apx`). A set `S` is a
clique of `multi h` exactly when `h` is injective on `S` (`sym2_subset_multi_iff`), and this
holds for at least half of the colourings when `2 * ℓ.choose 2 ≤ k - 1` (`half_proper`).

*Plucking.* If a family has more than `m` sets, the sunflower lemma gives `p` sets with a
common core `Z`; they are replaced by `Z`. The new family accepts more graphs. The graphs
`multi h` that it accepts in addition have `h` injective on `Z` but on none of the `p`
petals, and there are at most `(k - 1) ^ n / 2 ^ p` such `h` (`card_pluck_le`). Repeating
this gives `exists_plucked`.

*Gates.* A variable `s(u, v)` is the approximator `{{u, v}}`. For an OR gate take the union
of the two families and pluck at most `m` times (`approx_or`). For an AND gate take all
unions `S ∪ T` with at most `ℓ` vertices and pluck at most `m ^ 2` times (`approx_and`); a
positive test graph that is lost contains a union `S ∪ T` with more than `ℓ` vertices, and
such a set lies in at most `(n - (ℓ + 1)).choose (k - (ℓ + 1))` sets of `k` vertices. By
induction on the circuit (`approx_all`) all errors lie in two sets `EY`, `EN` with
`|EY| ≤ t * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` and
`|EN| * 2 ^ p ≤ t * m ^ 2 * (k - 1) ^ n`. All counts are exact statements about natural
numbers; no probabilities are used.

*Dichotomy.* The approximator of the output is either empty, so it rejects all `n.choose k`
positive test graphs and all of them lie in `EY`; or it has a set `S`, so it accepts at
least half of the negative test graphs and all of these lie in `EN`.

*Numbers.* With `k = a ^ 2`, `n ≥ a ^ 8`, `ℓ = a`, `p = 7 * a * b` and `b = log₂ a + 1` we
have `m ^ 2 ≤ a ^ (5 * a)` when `49 * b ^ 2 ≤ a` (`msize_sq_le`; this is where `a ≥ 2 ^ 14`
is used). The first case gives `a ^ (6 * (a + 1)) ≤ t * m ^ 2`, the second
`a ^ (7 * a) ≤ 2 ^ p ≤ 2 * t * m ^ 2`; both give `a ^ a ≤ t`.

## Loops

`Sym2 (Fin n)` contains the loops `s(u, u)`, which are dummy variables for the clique
function but may be read by a circuit. To treat them uniformly the clique indicator of a set
`S` is `S.sym2 ⊆ x`, which asks for the loops of `S` as well, and the positive test graph of
`K` is `K.sym2`, the graph `complete K` together with the loops on `K`. (With `complete S ⊆ x`
the indicator of a one-element set would be constantly true and the AND step would fail.)
Then `S.sym2 ⊆ K.sym2 ↔ S ⊆ K` for all `S`, and the variable `s(u, v)` is exactly the
indicator of `{u, v}` on all graphs, also for `u = v`. The graphs `multi h` contain all
loops. A separator accepts `K.sym2` because it accepts `complete K` and is monotone
(`MProg.monotone`).

## What is not proved

* Nothing is said about circuits with negations. The lower bounds here are for monotone
  circuits only and do not transfer: there are monotone functions with polynomial-size
  circuits that need superpolynomially many monotone gates (Razborov's bound for perfect
  matching; Tardos gave an exponential gap). Moreover Razborov himself showed that the
  method of approximations in this form cannot give superpolynomial bounds for circuits
  with negations, and the natural-proofs barrier of Razborov and Rudich restricts a much
  wider class of arguments. None of these facts is formalised here. In particular this file
  says nothing about P versus NP.
* The constants are far from optimal. The explicit bound needs `a ≥ 2 ^ 14`, that is
  `n ≥ 2 ^ 112`, and it is stated only for `k = a ^ 2 ≤ n ^ (1 / 4)`. The exponent
  `n ^ (1 / 8)` is not the best known one (Alon and Boppana get `2 ^ ((n / log n) ^ (1 / 3))`
  up to constants in the exponent for a larger `k`).
* `clique_colouring_exp_lower_bound` is conditional on `InterpolationProperty`.
-/

namespace PvsNP.Clique

open Finset PvsNP.Monotone

/-! ### The sunflower lemma -/

section Sunflower

variable {α : Type} [DecidableEq α]

/-- Every finite family of sets has a maximal subfamily of pairwise disjoint sets. -/
theorem exists_maximal_disjoint (𝒩 : Finset (Finset α)) :
    ∃ ℳ ⊆ 𝒩, (∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B) ∧
      ∀ S ∈ 𝒩, S ∉ ℳ → ∃ A ∈ ℳ, ¬ Disjoint S A := by
  classical
  obtain ⟨ℳ, hℳ, hmax⟩ := exists_max_image
    (𝒩.powerset.filter fun ℳ => ∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun A hA => absurd hA (notMem_empty A)⟩⟩
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hℳ
  refine ⟨ℳ, mem_powerset.mp hsub, hdis, fun S hS hSℳ => ?_⟩
  by_contra hall
  have hall' : ∀ A ∈ ℳ, Disjoint S A := fun A hA => by
    by_contra hd
    exact hall ⟨A, hA, hd⟩
  have hmem : insert S ℳ ∈ 𝒩.powerset.filter fun ℳ => ∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hS (mem_powerset.mp hsub)), ?_⟩
    intro A hA B hB hAB
    rcases mem_insert.mp hA with hAS | hA'
    · rcases mem_insert.mp hB with hBS | hB'
      · exact absurd (hAS.trans hBS.symm) hAB
      · rw [hAS]
        exact hall' B hB'
    · rcases mem_insert.mp hB with hBS | hB'
      · rw [hBS]
        exact (hall' A hA').symm
      · exact hdis A hA' B hB' hAB
  have h1 := hmax _ hmem
  rw [card_insert_of_notMem hSℳ] at h1
  omega

/-- A family of pairwise disjoint sets is a sunflower with empty core. -/
theorem sunflower_of_disjoint {ℱ : Finset (Finset α)}
    (h : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Disjoint A B) :
    ∃ Z : Finset α, (∀ A ∈ ℱ, Z ⊆ A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = Z :=
  ⟨∅, fun A _ => empty_subset A, fun A hA B hB hAB =>
    disjoint_iff_inter_eq_empty.mp (h A hA B hB hAB)⟩

/-- The sunflower lemma for `r + 1` petals, `r ≥ 1`. -/
theorem exists_sunflower_succ (r : ℕ) (hr : 1 ≤ r) : ∀ (ℓ : ℕ) (𝒮 : Finset (Finset α)),
    (∀ S ∈ 𝒮, S.card ≤ ℓ) → ℓ.factorial * r ^ ℓ < 𝒮.card →
    ∃ ℱ ⊆ 𝒮, ℱ.card = r + 1 ∧ ∃ Z : Finset α, (∀ A ∈ ℱ, Z ⊆ A) ∧
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = Z := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro 𝒮 hℓ hcard
    have hsub : 𝒮 ⊆ {∅} := fun S hS =>
      mem_singleton.mpr (card_eq_zero.mp (Nat.le_zero.mp (hℓ S hS)))
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    simp at hcard
    omega
  | succ ℓ ih =>
    intro 𝒮 hℓ hcard
    obtain ⟨M, hM⟩ : ∃ M, M = ℓ.factorial * r ^ ℓ := ⟨_, rfl⟩
    have hMpos : 0 < M := by
      rw [hM]
      exact Nat.mul_pos (Nat.factorial_pos ℓ) (pow_pos hr ℓ)
    have hcard' : r * ((ℓ + 1) * M) < 𝒮.card := by
      have e : (ℓ + 1).factorial * r ^ (ℓ + 1) = r * ((ℓ + 1) * M) := by
        rw [hM, Nat.factorial_succ]
        ring
      rwa [e] at hcard
    obtain ⟨ℳ, hℳsub, hℳdis, hℳmax⟩ := exists_maximal_disjoint (𝒮.erase ∅)
    have hℳ𝒮 : ℳ ⊆ 𝒮 := hℳsub.trans (erase_subset _ _)
    have hℳne : ∅ ∉ ℳ := fun h => (mem_erase.mp (hℳsub h)).1 rfl
    by_cases hbig : r + 1 ≤ ℳ.card
    · -- many pairwise disjoint sets
      obtain ⟨ℱ, hℱ, hℱc⟩ := exists_subset_card_eq hbig
      exact ⟨ℱ, hℱ.trans hℳ𝒮, hℱc, sunflower_of_disjoint fun A hA B hB hAB =>
        hℳdis A (hℱ hA) B (hℱ hB) hAB⟩
    by_cases hbig' : ∅ ∈ 𝒮 ∧ r ≤ ℳ.card
    · -- `r` pairwise disjoint sets and the empty set
      obtain ⟨ℱ, hℱ, hℱc⟩ := exists_subset_card_eq hbig'.2
      have hne : ∅ ∉ ℱ := fun h => hℳne (hℱ h)
      refine ⟨insert ∅ ℱ, insert_subset hbig'.1 (hℱ.trans hℳ𝒮), ?_, sunflower_of_disjoint ?_⟩
      · rw [card_insert_of_notMem hne, hℱc]
      · intro A hA B hB hAB
        rcases mem_insert.mp hA with hA0 | hA'
        · rw [hA0]
          exact disjoint_empty_left B
        · rcases mem_insert.mp hB with hB0 | hB'
          · rw [hB0]
            exact disjoint_empty_right A
          · exact hℳdis A (hℱ hA') B (hℱ hB') hAB
    -- otherwise some element lies in many sets
    have hcount : ℳ.card * ((ℓ + 1) * M) < (𝒮.erase ∅).card := by
      obtain ⟨W, hW⟩ : ∃ W, W = (ℓ + 1) * M := ⟨_, rfl⟩
      have hWpos : 0 < W := by
        rw [hW]
        exact Nat.mul_pos (Nat.succ_pos ℓ) hMpos
      rw [← hW] at hcard' ⊢
      by_cases h0 : ∅ ∈ 𝒮
      · have h1 : ℳ.card + 1 ≤ r := by
          by_contra h2
          exact hbig' ⟨h0, by omega⟩
        have h2 : (ℳ.card + 1) * W ≤ r * W := Nat.mul_le_mul_right _ h1
        have h3 : (ℳ.card + 1) * W = ℳ.card * W + W := by ring
        have h4 := card_erase_of_mem h0
        omega
      · rw [erase_eq_of_notMem h0]
        have h1 : ℳ.card ≤ r := by omega
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) hcard'
    have hU : (ℳ.biUnion id).card ≤ ℳ.card * (ℓ + 1) := by
      calc (ℳ.biUnion id).card ≤ ∑ A ∈ ℳ, (id A).card := card_biUnion_le
        _ ≤ ℳ.card • (ℓ + 1) := sum_le_card_nsmul _ _ _ fun A hA => hℓ A (hℳ𝒮 hA)
        _ = ℳ.card * (ℓ + 1) := smul_eq_mul _ _
    have hcover : 𝒮.erase ∅ ⊆ (ℳ.biUnion id).biUnion fun x => 𝒮.filter fun S => x ∈ S := by
      intro S hS
      obtain ⟨hSne, hS𝒮⟩ := mem_erase.mp hS
      by_cases hSℳ : S ∈ ℳ
      · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hSne
        exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨S, hSℳ, hx⟩, mem_filter.mpr ⟨hS𝒮, hx⟩⟩
      · obtain ⟨A, hA, hSA⟩ := hℳmax S hS hSℳ
        obtain ⟨x, hxS, hxA⟩ := not_disjoint_iff.mp hSA
        exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩, mem_filter.mpr ⟨hS𝒮, hxS⟩⟩
    have hex : ∃ x ∈ ℳ.biUnion id, M < (𝒮.filter fun S => x ∈ S).card := by
      by_contra hno
      have hno' : ∀ x ∈ ℳ.biUnion id, (𝒮.filter fun S => x ∈ S).card ≤ M := fun x hx => by
        by_contra h1
        exact hno ⟨x, hx, by omega⟩
      have h1 : (𝒮.erase ∅).card ≤ ℳ.card * ((ℓ + 1) * M) :=
        calc (𝒮.erase ∅).card
            ≤ ∑ x ∈ ℳ.biUnion id, (𝒮.filter fun S => x ∈ S).card :=
              (card_le_card hcover).trans card_biUnion_le
          _ ≤ (ℳ.biUnion id).card • M := sum_le_card_nsmul _ _ _ hno'
          _ = (ℳ.biUnion id).card * M := smul_eq_mul _ _
          _ ≤ ℳ.card * (ℓ + 1) * M := Nat.mul_le_mul_right _ hU
          _ = ℳ.card * ((ℓ + 1) * M) := Nat.mul_assoc _ _ _
      omega
    obtain ⟨x, -, hx⟩ := hex
    -- remove `x` from the sets that contain it and use induction
    have hinj : Set.InjOn (fun S : Finset α => S.erase x)
        (𝒮.filter fun S => x ∈ S : Finset (Finset α)) := by
      intro S hS S' hS' heq
      have h1 := (mem_filter.mp (mem_coe.mp hS)).2
      have h2 := (mem_filter.mp (mem_coe.mp hS')).2
      have heq' : S.erase x = S'.erase x := heq
      rw [← insert_erase h1, ← insert_erase h2, heq']
    have hTx : ∀ T ∈ (𝒮.filter fun S => x ∈ S).image fun S => S.erase x,
        x ∉ T ∧ insert x T ∈ 𝒮 := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
      obtain ⟨hS𝒮, hxS⟩ := mem_filter.mp hS
      refine ⟨notMem_erase x S, ?_⟩
      rw [insert_erase hxS]
      exact hS𝒮
    obtain ⟨ℱ', hℱ', hℱ'c, Z', hZ', hcore'⟩ :=
      ih ((𝒮.filter fun S => x ∈ S).image fun S => S.erase x)
        (by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          obtain ⟨hS𝒮, hxS⟩ := mem_filter.mp hS
          have h1 := hℓ S hS𝒮
          rw [card_erase_of_mem hxS]
          omega)
        (by
          rw [card_image_of_injOn hinj, ← hM]
          exact hx)
    have hinj' : Set.InjOn (fun T : Finset α => insert x T) (ℱ' : Set (Finset α)) := by
      intro T hT T' hT' heq
      have h1 := (hTx T (hℱ' (mem_coe.mp hT))).1
      have h2 := (hTx T' (hℱ' (mem_coe.mp hT'))).1
      have heq' : insert x T = insert x T' := heq
      rw [← erase_insert h1, ← erase_insert h2, heq']
    refine ⟨ℱ'.image fun T => insert x T, ?_, ?_, insert x Z', ?_, ?_⟩
    · intro A hA
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hA
      exact (hTx T (hℱ' hT')).2
    · rw [card_image_of_injOn hinj', hℱ'c]
    · intro A hA
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hA
      exact insert_subset_insert x (hZ' T hT')
    · intro A hA B hB hAB
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hA
      obtain ⟨T', hT'', rfl⟩ := mem_image.mp hB
      have hne : T ≠ T' := fun h => hAB (by rw [h])
      rw [← insert_inter_distrib, hcore' T hT' T' hT'' hne]

/-- **The Erdős–Rado sunflower lemma.** A family of more than `ℓ! * (p - 1) ^ ℓ` sets, each
with at most `ℓ` elements, contains `p` different sets whose pairwise intersections are all
equal to one set `Z`, the core. -/
theorem exists_sunflower (p ℓ : ℕ) (𝒮 : Finset (Finset α)) (hℓ : ∀ S ∈ 𝒮, S.card ≤ ℓ)
    (hcard : ℓ.factorial * (p - 1) ^ ℓ < 𝒮.card) :
    ∃ ℱ ⊆ 𝒮, ℱ.card = p ∧ ∃ Z : Finset α, (∀ A ∈ ℱ, Z ⊆ A) ∧
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = Z := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact ⟨∅, empty_subset _, card_empty, ∅, fun A hA => absurd hA (notMem_empty A),
        fun A hA => absurd hA (notMem_empty A)⟩
    · have hp1 : p = 1 := by omega
      obtain ⟨A, hA⟩ := card_pos.mp (Nat.zero_lt_of_lt hcard)
      refine ⟨{A}, singleton_subset_iff.mpr hA, by rw [card_singleton, hp1], A, ?_, ?_⟩
      · intro B hB
        rw [mem_singleton.mp hB]
      · intro B hB C hC hBC
        rw [mem_singleton.mp hB, mem_singleton.mp hC] at hBC
        exact absurd rfl hBC
  · obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hcard
    exact exists_sunflower_succ r (by omega) ℓ 𝒮 hℓ hcard

end Sunflower

variable {n : ℕ}

/-! ### Test graphs and colourings -/

/-- The approximator with vertex sets `𝒮`: some `S ∈ 𝒮` is a clique of `x`. Here a clique
has all its loops as well, so that a single vertex `{u}` stands for the loop variable. -/
def apx (𝒮 : Finset (Finset (Fin n))) (x : Finset (Sym2 (Fin n))) : Prop :=
  ∃ S ∈ 𝒮, S.sym2 ⊆ x

/-- The bound `ℓ! * (p - 1) ^ ℓ` of the sunflower lemma: the number of sets allowed in an
approximator. -/
def msize (ℓ p : ℕ) : ℕ := ℓ.factorial * (p - 1) ^ ℓ

/-- The bound of the sunflower lemma is positive for `p ≥ 2`. -/
theorem msize_pos {ℓ p : ℕ} (hp : 2 ≤ p) : 1 ≤ msize ℓ p :=
  Nat.mul_pos (Nat.factorial_pos ℓ) (pow_pos (by omega) ℓ)

/-- With loops, `S` is a clique of the complete graph on `K` exactly when `S ⊆ K`. -/
theorem sym2_subset_sym2_iff (S K : Finset (Fin n)) : S.sym2 ⊆ K.sym2 ↔ S ⊆ K :=
  ⟨fun h _ ha => diag_mem_sym2_iff.mp (h (diag_mem_sym2_iff.mpr ha)), sym2_mono⟩

/-- The complete graph without loops is contained in the complete graph with loops. -/
theorem complete_subset_sym2 (K : Finset (Fin n)) : complete K ⊆ K.sym2 := fun e he =>
  mem_sym2_iff.mpr ((mem_complete K e).mp he).2

/-- **(a)** A vertex set is a clique of the graph `multi h` exactly when `h` is injective on
it. -/
theorem sym2_subset_multi_iff {c : ℕ} (S : Finset (Fin n)) (h : Fin n → Fin c) :
    S.sym2 ⊆ multi h ↔ Set.InjOn h (S : Set (Fin n)) := by
  constructor
  · intro hsub a ha b hb hab
    by_contra hne
    rcases (mk_mem_multi h a b).mp
      (hsub (mk_mem_sym2_iff.mpr ⟨mem_coe.mp ha, mem_coe.mp hb⟩)) with h1 | h1
    · exact hne h1
    · exact h1 hab
  · intro hinj e he
    induction e using Sym2.inductionOn with
    | mk a b =>
      obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp he
      refine (mk_mem_multi h a b).mpr ?_
      by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr fun hh => hab (hinj (mem_coe.mpr ha) (mem_coe.mpr hb) hh)

/-- If `S` is not a clique of `multi h`, two different vertices of `S` have the same
colour. -/
theorem exists_mono_edge {c : ℕ} {S : Finset (Fin n)} {h : Fin n → Fin c}
    (hS : ¬ S.sym2 ⊆ multi h) : ∃ e ∈ complete S, e ∉ multi h := by
  obtain ⟨e, he, hne⟩ := not_subset.mp hS
  exact ⟨e, (mem_complete S e).mpr
    ⟨fun hd => hne ((mem_multi h e).mpr (Or.inl hd)), mem_sym2_iff.mp he⟩, hne⟩

/-- Colourings in which the colour of `a i` is forced to be that of `b i`, where the `a i`
are different vertices and no `b i` is among them: a `c ^ (-|ι|)` fraction. -/
theorem card_forced_le {ι : Type} [Fintype ι] (c : ℕ) (a b : ι → Fin n)
    (ha : Function.Injective a) (hab : ∀ i j, b i ≠ a j) :
    (univ.filter fun h : Fin n → Fin c => ∀ i, h (a i) = h (b i)).card * c ^ Fintype.card ι ≤
      c ^ n := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T = univ.image a := ⟨_, rfl⟩
  have hTc : T.card = Fintype.card ι := by
    rw [hT, card_image_of_injective _ ha, card_univ]
  have hTn : T.card ≤ n := by
    have h0 := card_le_univ T
    rwa [Fintype.card_fin] at h0
  have hcount : (univ.filter fun h : Fin n → Fin c => ∀ i, h (a i) = h (b i)).card ≤
      c ^ (n - T.card) := by
    calc (univ.filter fun h : Fin n → Fin c => ∀ i, h (a i) = h (b i)).card
        ≤ (univ : Finset (↥Tᶜ → Fin c)).card := by
          refine card_le_card_of_injOn (fun h x => h x.1) (fun _ _ => mem_coe.mpr (mem_univ _))
            ?_
          intro h hh h' hh' heq
          have h1 := (mem_filter.mp (mem_coe.mp hh)).2
          have h2 := (mem_filter.mp (mem_coe.mp hh')).2
          have hag : ∀ x, x ∉ T → h x = h' x := fun x hx =>
            congrFun heq ⟨x, mem_compl.mpr hx⟩
          funext x
          by_cases hx : x ∈ T
          · rw [hT] at hx
            obtain ⟨i, -, rfl⟩ := mem_image.mp hx
            have hb : b i ∉ T := by
              rw [hT]
              intro hbi
              obtain ⟨j, -, hj⟩ := mem_image.mp hbi
              exact hab i j hj.symm
            rw [h1 i, h2 i, hag _ hb]
          · exact hag x hx
      _ = c ^ (n - T.card) := by
          rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin,
            Fintype.card_fin]
  calc (univ.filter fun h : Fin n → Fin c => ∀ i, h (a i) = h (b i)).card * c ^ Fintype.card ι
      ≤ c ^ (n - T.card) * c ^ Fintype.card ι := Nat.mul_le_mul_right _ hcount
    _ = c ^ n := by rw [← hTc, ← pow_add, Nat.sub_add_cancel hTn]

/-- The same for edges `e i = s(a i, b i)` that must all be monochromatic. -/
theorem card_all_mono_le {ι : Type} [Fintype ι] (c : ℕ) (e : ι → Sym2 (Fin n))
    (a b : ι → Fin n) (he : ∀ i, e i = s(a i, b i)) (ha : Function.Injective a)
    (hab : ∀ i j, b i ≠ a j) :
    (univ.filter fun h : Fin n → Fin c => ∀ i, e i ∉ multi h).card * c ^ Fintype.card ι ≤
      c ^ n := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun h hh => ?_))
    (card_forced_le c a b ha hab)
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  have h1 := (mem_filter.mp hh).2 i
  rw [he i] at h1
  by_contra hne
  exact h1 ((mk_mem_multi h (a i) (b i)).mpr (Or.inr hne))

/-- A given edge that is not a loop is monochromatic in a `1 / c` fraction of the
colourings. -/
theorem card_mono_edge_le (c : ℕ) (e : Sym2 (Fin n)) (he : ¬ e.IsDiag) :
    (univ.filter fun h : Fin n → Fin c => e ∉ multi h).card * c ≤ c ^ n := by
  induction e using Sym2.inductionOn with
  | mk a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    have h0 := card_all_mono_le (ι := Unit) c (fun _ => s(a, b)) (fun _ => a) (fun _ => b)
      (fun _ => rfl) (Function.injective_of_subsingleton _) (fun _ _ => hab.symm)
    rw [Fintype.card_unit, pow_one] at h0
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun h hh => ?_)) h0
    exact mem_filter.mpr ⟨mem_univ _, fun _ => (mem_filter.mp hh).2⟩

/-- **(a)** At most a `|S|.choose 2 / c` fraction of the colourings is not injective on
`S`. -/
theorem card_not_proper_le (c : ℕ) (S : Finset (Fin n)) :
    (univ.filter fun h : Fin n → Fin c => ¬ S.sym2 ⊆ multi h).card * c ≤
      S.card.choose 2 * c ^ n := by
  have hsub : (univ.filter fun h : Fin n → Fin c => ¬ S.sym2 ⊆ multi h) ⊆
      (complete S).biUnion fun e => univ.filter fun h : Fin n → Fin c => e ∉ multi h := by
    intro h hh
    obtain ⟨e, he, hne⟩ := exists_mono_edge (mem_filter.mp hh).2
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  calc (univ.filter fun h : Fin n → Fin c => ¬ S.sym2 ⊆ multi h).card * c
      ≤ (∑ e ∈ complete S, (univ.filter fun h : Fin n → Fin c => e ∉ multi h).card) * c :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ e ∈ complete S, (univ.filter fun h : Fin n → Fin c => e ∉ multi h).card * c :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _e ∈ complete S, c ^ n := sum_le_sum fun e he =>
        card_mono_edge_le c e ((mem_complete S e).mp he).1
    _ = (complete S).card * c ^ n := by rw [sum_const, smul_eq_mul]
    _ ≤ S.card.choose 2 * c ^ n := Nat.mul_le_mul_right _ (card_complete_le S)

/-- **(a)** If `2 * ℓ.choose 2 ≤ c`, at least half of the colourings with `c` colours are
injective on a given set of at most `ℓ` vertices. -/
theorem half_proper {c ℓ : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (S : Finset (Fin n))
    (hS : S.card ≤ ℓ) :
    c ^ n ≤ 2 * (univ.filter fun h : Fin n → Fin c => S.sym2 ⊆ multi h).card := by
  have h1 := card_not_proper_le c S
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin c)))
    (fun h : Fin n → Fin c => S.sym2 ⊆ multi h)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  obtain ⟨G, hG⟩ : ∃ G, G = (univ.filter fun h : Fin n → Fin c => S.sym2 ⊆ multi h).card :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (univ.filter fun h : Fin n → Fin c => ¬ S.sym2 ⊆ multi h).card :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c ^ n := ⟨_, rfl⟩
  rw [← hG, ← hB, ← hQ] at h2
  rw [← hB, ← hQ] at h1
  rw [← hG, ← hQ]
  have h3 : c * (2 * B) ≤ c * Q := by
    calc c * (2 * B) = 2 * (B * c) := by ring
      _ ≤ 2 * (S.card.choose 2 * Q) := Nat.mul_le_mul_left _ h1
      _ ≤ 2 * (ℓ.choose 2 * Q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hS))
      _ = 2 * ℓ.choose 2 * Q := by ring
      _ ≤ c * Q := Nat.mul_le_mul_right _ hc
  have h4 : 2 * B ≤ Q := Nat.le_of_mul_le_mul_left h3 hc1
  omega

/-! ### Plucking a sunflower -/

/-- One monochromatic edge in every petal, none of them inside the core: a `c ^ (-p)`
fraction of the colourings. -/
theorem card_petal_edges_le (c : ℕ) (ℱ : Finset (Finset (Fin n))) (Z : Finset (Fin n))
    (hcore : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = Z) (φ : ↥ℱ → Sym2 (Fin n))
    (hφ : ∀ S : ↥ℱ, φ S ∈ complete S.1 \ Z.sym2) :
    (univ.filter fun h : Fin n → Fin c => ∀ S : ↥ℱ, φ S ∉ multi h).card * c ^ ℱ.card ≤
      c ^ n := by
  have hex : ∀ S : ↥ℱ, ∃ a b : Fin n, φ S = s(a, b) ∧ a ∈ S.1 ∧ a ∉ Z ∧ b ∈ S.1 ∧ b ≠ a := by
    intro S
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hφ S)
    obtain ⟨x, y, hxy⟩ : ∃ x y, s(x, y) = φ S := Sym2.inductionOn (φ S) fun x y => ⟨x, y, rfl⟩
    rw [← hxy] at h1 h2
    obtain ⟨hne, hx, hy⟩ := (mk_mem_complete S.1 x y).mp h1
    by_cases hxZ : x ∈ Z
    · have hyZ : y ∉ Z := fun hyZ => h2 (mk_mem_sym2_iff.mpr ⟨hxZ, hyZ⟩)
      exact ⟨y, x, by rw [← hxy, Sym2.eq_swap], hy, hyZ, hx, hne⟩
    · exact ⟨x, y, hxy.symm, hx, hxZ, hy, hne.symm⟩
  choose a b hφab haS haZ hbS hba using hex
  have ha : Function.Injective a := by
    intro S S' h
    by_contra hne
    have h1 : a S ∈ S.1 ∩ S'.1 := mem_inter.mpr ⟨haS S, by rw [h]; exact haS S'⟩
    rw [hcore S.1 S.2 S'.1 S'.2 fun h' => hne (Subtype.ext h')] at h1
    exact haZ S h1
  have hab : ∀ S S' : ↥ℱ, b S ≠ a S' := by
    intro S S' h
    by_cases hSS : S = S'
    · rw [hSS] at h
      exact hba S' h
    · have h1 : a S' ∈ S.1 ∩ S'.1 := mem_inter.mpr ⟨by rw [← h]; exact hbS S, haS S'⟩
      rw [hcore S.1 S.2 S'.1 S'.2 fun h' => hSS (Subtype.ext h')] at h1
      exact haZ S' h1
  have h0 := card_all_mono_le c φ a b hφab ha hab
  rwa [Fintype.card_coe] at h0

/-- **(b)** Let `ℱ` be a sunflower with core `Z` whose petals have at most `ℓ` vertices, and
`2 * ℓ.choose 2 ≤ c`. The colourings that are injective on `Z` but on no petal are at most a
`2 ^ (-|ℱ|)` fraction of all colourings. These are the graphs `multi h` that plucking adds. -/
theorem card_pluck_le {c ℓ : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c)
    (ℱ : Finset (Finset (Fin n))) (Z : Finset (Fin n)) (hℓ : ∀ S ∈ ℱ, S.card ≤ ℓ)
    (hcore : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = Z) :
    (univ.filter fun h : Fin n → Fin c =>
      Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h).card * 2 ^ ℱ.card ≤ c ^ n := by
  have hsub : (univ.filter fun h : Fin n → Fin c =>
      Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h) ⊆
      (Fintype.piFinset fun S : ↥ℱ => complete S.1 \ Z.sym2).biUnion fun φ =>
        univ.filter fun h : Fin n → Fin c => ∀ S : ↥ℱ, φ S ∉ multi h := by
    intro h hh
    obtain ⟨hZ, hall⟩ := (mem_filter.mp hh).2
    have hex : ∀ S : ↥ℱ, ∃ e, e ∈ complete S.1 \ Z.sym2 ∧ e ∉ multi h := by
      intro S
      obtain ⟨e, he, hne⟩ := exists_mono_edge (hall S.1 S.2)
      exact ⟨e, mem_sdiff.mpr ⟨he, fun heZ => hne (hZ heZ)⟩, hne⟩
    choose φ hφ1 hφ2 using hex
    exact mem_biUnion.mpr ⟨φ, Fintype.mem_piFinset.mpr hφ1, mem_filter.mpr ⟨mem_univ _, hφ2⟩⟩
  have hpi : (Fintype.piFinset fun S : ↥ℱ => complete S.1 \ Z.sym2).card ≤
      ℓ.choose 2 ^ ℱ.card := by
    rw [Fintype.card_piFinset]
    calc ∏ S : ↥ℱ, (complete S.1 \ Z.sym2).card
        ≤ ℓ.choose 2 ^ (univ : Finset ↥ℱ).card := prod_le_pow_card _ _ _ fun S _ =>
          (card_le_card sdiff_subset).trans ((card_complete_le S.1).trans
            (Nat.choose_le_choose 2 (hℓ S.1 S.2)))
      _ = ℓ.choose 2 ^ ℱ.card := by rw [card_univ, Fintype.card_coe]
  obtain ⟨B, hB⟩ : ∃ B, B = (univ.filter fun h : Fin n → Fin c =>
    Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h).card := ⟨_, rfl⟩
  rw [← hB]
  have h1 : B * c ^ ℱ.card ≤ ℓ.choose 2 ^ ℱ.card * c ^ n := by
    calc B * c ^ ℱ.card
        ≤ (∑ φ ∈ Fintype.piFinset fun S : ↥ℱ => complete S.1 \ Z.sym2,
            (univ.filter fun h : Fin n → Fin c => ∀ S : ↥ℱ, φ S ∉ multi h).card) *
            c ^ ℱ.card := by
          rw [hB]
          exact Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ φ ∈ Fintype.piFinset fun S : ↥ℱ => complete S.1 \ Z.sym2,
            (univ.filter fun h : Fin n → Fin c => ∀ S : ↥ℱ, φ S ∉ multi h).card *
              c ^ ℱ.card := Finset.sum_mul _ _ _
      _ ≤ ∑ _φ ∈ Fintype.piFinset fun S : ↥ℱ => complete S.1 \ Z.sym2, c ^ n :=
          sum_le_sum fun φ hφ =>
            card_petal_edges_le c ℱ Z hcore φ (Fintype.mem_piFinset.mp hφ)
      _ = (Fintype.piFinset fun S : ↥ℱ => complete S.1 \ Z.sym2).card * c ^ n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ℓ.choose 2 ^ ℱ.card * c ^ n := Nat.mul_le_mul_right _ hpi
  have h2 : (2 * ℓ.choose 2) ^ ℱ.card ≤ c ^ ℱ.card := Nat.pow_le_pow_left hc _
  have h3 : B * 2 ^ ℱ.card * c ^ ℱ.card ≤ c ^ n * c ^ ℱ.card := by
    calc B * 2 ^ ℱ.card * c ^ ℱ.card = B * c ^ ℱ.card * 2 ^ ℱ.card := by ring
      _ ≤ ℓ.choose 2 ^ ℱ.card * c ^ n * 2 ^ ℱ.card := Nat.mul_le_mul_right _ h1
      _ = (2 * ℓ.choose 2) ^ ℱ.card * c ^ n := by
          rw [mul_pow]
          ring
      _ ≤ c ^ ℱ.card * c ^ n := Nat.mul_le_mul_right _ h2
      _ = c ^ n * c ^ ℱ.card := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h3 (pow_pos hc1 _)

/-- **(c)** Plucking sunflowers until at most `msize ℓ p` sets remain. If the family has at
most `msize ℓ p + N` sets, at most `N` sunflowers are plucked. The new approximator accepts
every graph the old one accepts, and the graphs `multi h` that it accepts in addition lie in
a set `E` with `|E| * 2 ^ p ≤ N * c ^ n`. -/
theorem exists_plucked {c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hp : 2 ≤ p)
    (N : ℕ) : ∀ 𝒮 : Finset (Finset (Fin n)), (∀ S ∈ 𝒮, S.card ≤ ℓ) →
      𝒮.card ≤ msize ℓ p + N →
      ∃ 𝒮' : Finset (Finset (Fin n)), 𝒮'.card ≤ msize ℓ p ∧ (∀ S ∈ 𝒮', S.card ≤ ℓ) ∧
        (∀ x, apx 𝒮 x → apx 𝒮' x) ∧
        ∃ E : Finset (Fin n → Fin c), E.card * 2 ^ p ≤ N * c ^ n ∧
          ∀ h, apx 𝒮' (multi h) → ¬ apx 𝒮 (multi h) → h ∈ E := by
  induction N with
  | zero =>
    intro 𝒮 hℓ hcard
    exact ⟨𝒮, hcard, hℓ, fun x hx => hx, ∅, by simp, fun h h1 h2 => absurd h1 h2⟩
  | succ N ih =>
    intro 𝒮 hℓ hcard
    by_cases hsmall : 𝒮.card ≤ msize ℓ p + N
    · obtain ⟨𝒮', h1, h2, h3, E, h4, h5⟩ := ih 𝒮 hℓ hsmall
      exact ⟨𝒮', h1, h2, h3, E, h4.trans (Nat.mul_le_mul_right _ (Nat.le_succ N)), h5⟩
    · obtain ⟨ℱ, hℱ, hℱc, Z, hZ, hcore⟩ := exists_sunflower p ℓ 𝒮 hℓ (by
        unfold msize at hsmall
        omega)
      obtain ⟨A₀, hA₀⟩ : ℱ.Nonempty := card_pos.mp (by omega)
      have hZℓ : Z.card ≤ ℓ := (card_le_card (hZ A₀ hA₀)).trans (hℓ A₀ (hℱ hA₀))
      have hcard1 : (insert Z (𝒮 \ ℱ)).card ≤ msize ℓ p + N := by
        have h1 := card_insert_le Z (𝒮 \ ℱ)
        have h2 := card_sdiff_of_subset hℱ
        have h3 := card_le_card hℱ
        omega
      obtain ⟨𝒮', h1, h2, h3, E, h4, h5⟩ := ih (insert Z (𝒮 \ ℱ))
        (by
          intro S hS
          rcases mem_insert.mp hS with hSZ | hS'
          · rw [hSZ]
            exact hZℓ
          · exact hℓ S (mem_sdiff.mp hS').1) hcard1
      refine ⟨𝒮', h1, h2, fun x hx => h3 x ?_,
        E ∪ univ.filter fun h : Fin n → Fin c =>
          Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h, ?_, ?_⟩
      · obtain ⟨S, hS, hSx⟩ := hx
        by_cases hSℱ : S ∈ ℱ
        · exact ⟨Z, mem_insert_self _ _, (sym2_mono (hZ S hSℱ)).trans hSx⟩
        · exact ⟨S, mem_insert_of_mem (mem_sdiff.mpr ⟨hS, hSℱ⟩), hSx⟩
      · have h6 := card_pluck_le hc1 hc ℱ Z (fun S hS => hℓ S (hℱ hS)) hcore
        rw [hℱc] at h6
        calc (E ∪ univ.filter fun h : Fin n → Fin c =>
              Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h).card * 2 ^ p
            ≤ (E.card + (univ.filter fun h : Fin n → Fin c =>
              Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h).card) * 2 ^ p :=
              Nat.mul_le_mul_right _ (card_union_le _ _)
          _ = E.card * 2 ^ p + (univ.filter fun h : Fin n → Fin c =>
              Z.sym2 ⊆ multi h ∧ ∀ S ∈ ℱ, ¬ S.sym2 ⊆ multi h).card * 2 ^ p :=
              Nat.add_mul _ _ _
          _ ≤ N * c ^ n + c ^ n := Nat.add_le_add h4 h6
          _ = (N + 1) * c ^ n := (Nat.succ_mul _ _).symm
      · intro h hap hnap
        by_cases hmid : apx (insert Z (𝒮 \ ℱ)) (multi h)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
          · obtain ⟨S, hS, hSx⟩ := hmid
            rcases mem_insert.mp hS with hSZ | hS'
            · rw [← hSZ]
              exact hSx
            · exact absurd ⟨S, (mem_sdiff.mp hS').1, hSx⟩ hnap
          · intro S hS hSx
            exact hnap ⟨S, hℱ hS, hSx⟩
        · exact mem_union_left _ (h5 h hap hmid)

/-! ### Approximating a circuit gate by gate -/

/-- `g` has an approximator with at most `m` sets of at most `ℓ` vertices which is right on
the test graphs outside the error sets: if `g` accepts the complete graph on `K` (`|K| = k`,
with loops) and the approximator does not, then `K ∈ EY`; if the approximator accepts
`multi h` and `g` does not, then `h ∈ EN`. -/
def Approx (k ℓ m : ℕ) {c : ℕ} (EY : Finset (Finset (Fin n))) (EN : Finset (Fin n → Fin c))
    (g : Finset (Sym2 (Fin n)) → Prop) : Prop :=
  ∃ 𝒮 : Finset (Finset (Fin n)), 𝒮.card ≤ m ∧ (∀ S ∈ 𝒮, S.card ≤ ℓ) ∧
    (∀ K : Finset (Fin n), K.card = k → g K.sym2 → ¬ apx 𝒮 K.sym2 → K ∈ EY) ∧
    ∀ h : Fin n → Fin c, apx 𝒮 (multi h) → ¬ g (multi h) → h ∈ EN

/-- Enlarging the error sets keeps an approximation. -/
theorem Approx.mono {k ℓ m c : ℕ} {EY EY' : Finset (Finset (Fin n))}
    {EN EN' : Finset (Fin n → Fin c)} {g : Finset (Sym2 (Fin n)) → Prop}
    (h : Approx k ℓ m EY EN g) (hY : EY ⊆ EY') (hN : EN ⊆ EN') : Approx k ℓ m EY' EN' g := by
  obtain ⟨𝒮, h1, h2, h3, h4⟩ := h
  exact ⟨𝒮, h1, h2, fun K hK hg ha => hY (h3 K hK hg ha), fun h' ha hg => hN (h4 h' ha hg)⟩

/-- **(e)** An input variable `s(u, v)` is the clique indicator of `{u, v}`, without error. -/
theorem approx_var {k ℓ m c : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (EY : Finset (Finset (Fin n)))
    (EN : Finset (Fin n → Fin c)) (e : Sym2 (Fin n)) : Approx k ℓ m EY EN fun x => e ∈ x := by
  induction e using Sym2.inductionOn with
  | mk u v =>
    refine ⟨{{u, v}}, by rw [card_singleton]; exact hm, ?_, ?_, ?_⟩
    · intro S hS
      rw [mem_singleton.mp hS]
      exact card_le_two.trans hℓ
    · intro K _ hg ha
      obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp hg
      refine absurd ⟨{u, v}, mem_singleton_self _, sym2_mono ?_⟩ ha
      intro x hx
      rcases mem_insert.mp hx with hxu | hxv
      · rw [hxu]
        exact hu
      · rw [mem_singleton.mp hxv]
        exact hv
    · rintro h ⟨S, hS, hSx⟩ hg
      rw [mem_singleton.mp hS] at hSx
      exact absurd (hSx (mk_mem_sym2_iff.mpr
        ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩)) hg

/-- **(e)** The constant `True` is the clique indicator of the empty set. -/
theorem approx_tt {k ℓ m c : ℕ} (hm : 1 ≤ m) (EY : Finset (Finset (Fin n)))
    (EN : Finset (Fin n → Fin c)) : Approx k ℓ m EY EN fun _ => True := by
  refine ⟨{∅}, by rw [card_singleton]; exact hm, ?_, ?_, ?_⟩
  · intro S hS
    rw [mem_singleton.mp hS, card_empty]
    exact Nat.zero_le ℓ
  · intro K _ _ ha
    exact absurd ⟨∅, mem_singleton_self _, by rw [sym2_empty]; exact empty_subset _⟩ ha
  · intro h _ hg
    exact absurd trivial hg

/-- **(e)** The constant `False` is the empty approximator. -/
theorem approx_ff {k ℓ m c : ℕ} (EY : Finset (Finset (Fin n)))
    (EN : Finset (Fin n → Fin c)) : Approx k ℓ m EY EN fun _ => False := by
  refine ⟨∅, by simp, ?_, ?_, ?_⟩
  · intro S hS
    exact absurd hS (notMem_empty S)
  · intro K _ hg _
    exact hg.elim
  · rintro h ⟨S, hS, -⟩ _
    exact absurd hS (notMem_empty S)

/-- **(c)** An OR gate: take the union of the two families and pluck. No complete graph is
lost, and few graphs `multi h` are gained. -/
theorem approx_or {k c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hp : 2 ≤ p)
    {EY : Finset (Finset (Fin n))} {EN : Finset (Fin n → Fin c)}
    {g g' : Finset (Sym2 (Fin n)) → Prop} (hg : Approx k ℓ (msize ℓ p) EY EN g)
    (hg' : Approx k ℓ (msize ℓ p) EY EN g') :
    ∃ E : Finset (Fin n → Fin c), E.card * 2 ^ p ≤ msize ℓ p * c ^ n ∧
      Approx k ℓ (msize ℓ p) EY (EN ∪ E) fun x => g x ∨ g' x := by
  obtain ⟨𝒮, a1, a2, a3, a4⟩ := hg
  obtain ⟨𝒯, b1, b2, b3, b4⟩ := hg'
  obtain ⟨𝒮', h1, h2, h3, E, h4, h5⟩ := exists_plucked hc1 hc hp (msize ℓ p) (𝒮 ∪ 𝒯)
    (fun S hS => (mem_union.mp hS).elim (a2 S) (b2 S))
    ((card_union_le _ _).trans (Nat.add_le_add a1 b1))
  refine ⟨E, h4, 𝒮', h1, h2, ?_, ?_⟩
  · intro K hK hgK ha
    have hnS : ¬ apx 𝒮 K.sym2 := fun ⟨S, hS, hSx⟩ =>
      ha (h3 _ ⟨S, mem_union_left _ hS, hSx⟩)
    have hnT : ¬ apx 𝒯 K.sym2 := fun ⟨S, hS, hSx⟩ =>
      ha (h3 _ ⟨S, mem_union_right _ hS, hSx⟩)
    rcases hgK with hgK | hgK
    · exact a3 K hK hgK hnS
    · exact b3 K hK hgK hnT
  · intro h ha hgh
    by_cases hmid : apx (𝒮 ∪ 𝒯) (multi h)
    · obtain ⟨S, hS, hSx⟩ := hmid
      rcases mem_union.mp hS with hS | hS
      · exact mem_union_left _ (a4 h ⟨S, hS, hSx⟩ fun hgx => hgh (Or.inl hgx))
      · exact mem_union_left _ (b4 h ⟨S, hS, hSx⟩ fun hgx => hgh (Or.inr hgx))
    · exact mem_union_right _ (h5 h ha hmid)

/-- At most `(n - (ℓ + 1)).choose (k - (ℓ + 1))` sets of `k` vertices contain a given set of
more than `ℓ` vertices. -/
theorem card_supersets_large_le {ℓ : ℕ} (k : ℕ) (U : Finset (Fin n)) (hU : ℓ + 1 ≤ U.card) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun K => U ⊆ K).card ≤
      (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
  obtain ⟨U', hU', hU'c⟩ := exists_subset_card_eq hU
  calc ((powersetCard k (univ : Finset (Fin n))).filter fun K => U ⊆ K).card
      ≤ ((powersetCard k (univ : Finset (Fin n))).filter fun K => U' ⊆ K).card :=
        card_le_card fun K hK => mem_filter.mpr
          ⟨(mem_filter.mp hK).1, hU'.trans (mem_filter.mp hK).2⟩
    _ ≤ (n - U'.card).choose (k - U'.card) := card_supersets_le k U'
    _ = (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by rw [hU'c]

/-- **(d)** An AND gate: take the unions `S ∪ T` with at most `ℓ` vertices and pluck. The
complete graphs that are lost contain a union `S ∪ T` with more than `ℓ` vertices. -/
theorem approx_and {k c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hp : 2 ≤ p)
    {EY : Finset (Finset (Fin n))} {EN : Finset (Fin n → Fin c)}
    {g g' : Finset (Sym2 (Fin n)) → Prop} (hg : Approx k ℓ (msize ℓ p) EY EN g)
    (hg' : Approx k ℓ (msize ℓ p) EY EN g') :
    ∃ (D : Finset (Finset (Fin n))) (E : Finset (Fin n → Fin c)),
      D.card ≤ msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
      E.card * 2 ^ p ≤ msize ℓ p * msize ℓ p * c ^ n ∧
      Approx k ℓ (msize ℓ p) (EY ∪ D) (EN ∪ E) fun x => g x ∧ g' x := by
  obtain ⟨𝒮, a1, a2, a3, a4⟩ := hg
  obtain ⟨𝒯, b1, b2, b3, b4⟩ := hg'
  have hprod : (𝒮 ×ˢ 𝒯).card ≤ msize ℓ p * msize ℓ p := by
    rw [card_product]
    exact Nat.mul_le_mul a1 b1
  obtain ⟨𝒮', h1, h2, h3, E, h4, h5⟩ := exists_plucked hc1 hc hp (msize ℓ p * msize ℓ p)
    (((𝒮 ×ˢ 𝒯).image fun P => P.1 ∪ P.2).filter fun S => S.card ≤ ℓ)
    (fun S hS => (mem_filter.mp hS).2)
    (((card_filter_le _ _).trans card_image_le).trans (hprod.trans (Nat.le_add_left _ _)))
  refine ⟨((𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card).biUnion fun P =>
    (powersetCard k (univ : Finset (Fin n))).filter fun K => P.1 ∪ P.2 ⊆ K, E, ?_, h4,
    𝒮', h1, h2, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    calc ∑ P ∈ (𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card,
          ((powersetCard k (univ : Finset (Fin n))).filter fun K => P.1 ∪ P.2 ⊆ K).card
        ≤ ∑ _P ∈ (𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card,
            (n - (ℓ + 1)).choose (k - (ℓ + 1)) := sum_le_sum fun P hP =>
          card_supersets_large_le k _ (mem_filter.mp hP).2
      _ = ((𝒮 ×ˢ 𝒯).filter fun P => ℓ + 1 ≤ (P.1 ∪ P.2).card).card *
            (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by rw [sum_const, smul_eq_mul]
      _ ≤ msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1)) :=
          Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hprod)
  · intro K hK hgK ha
    by_cases hS : apx 𝒮 K.sym2
    · by_cases hT : apx 𝒯 K.sym2
      · obtain ⟨S, hS𝒮, hSK⟩ := hS
        obtain ⟨T, hT𝒯, hTK⟩ := hT
        have hSTK : S ∪ T ⊆ K := union_subset ((sym2_subset_sym2_iff S K).mp hSK)
          ((sym2_subset_sym2_iff T K).mp hTK)
        have hbig : ℓ + 1 ≤ (S ∪ T).card := by
          by_contra hsmall
          refine ha (h3 _ ⟨S ∪ T, mem_filter.mpr ⟨mem_image.mpr
            ⟨(S, T), mem_product.mpr ⟨hS𝒮, hT𝒯⟩, rfl⟩, by omega⟩, sym2_mono hSTK⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨(S, T), mem_filter.mpr
          ⟨mem_product.mpr ⟨hS𝒮, hT𝒯⟩, hbig⟩, mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, hK⟩, hSTK⟩⟩)
      · exact mem_union_left _ (b3 K hK hgK.2 hT)
    · exact mem_union_left _ (a3 K hK hgK.1 hS)
  · intro h ha hgh
    by_cases hmid : apx (((𝒮 ×ˢ 𝒯).image fun P => P.1 ∪ P.2).filter fun S => S.card ≤ ℓ)
        (multi h)
    · obtain ⟨U, hU, hUx⟩ := hmid
      obtain ⟨P, hP, rfl⟩ := mem_image.mp (mem_filter.mp hU).1
      obtain ⟨hP1, hP2⟩ := mem_product.mp hP
      have hS : apx 𝒮 (multi h) := ⟨P.1, hP1, (sym2_mono subset_union_left).trans hUx⟩
      have hT : apx 𝒯 (multi h) := ⟨P.2, hP2, (sym2_mono subset_union_right).trans hUx⟩
      by_cases hgx : g (multi h)
      · exact mem_union_left _ (b4 h hT fun hgx' => hgh ⟨hgx, hgx'⟩)
      · exact mem_union_left _ (a4 h hS hgx)
    · exact mem_union_right _ (h5 h ha hmid)

/-- **(f)** Every node of a monotone circuit with `t` gates has an approximator, and all
errors lie in two sets whose sizes are proportional to `t`. -/
theorem approx_all {k c ℓ p : ℕ} (hc1 : 1 ≤ c) (hc : 2 * ℓ.choose 2 ≤ c) (hℓ : 2 ≤ ℓ)
    (hp : 2 ≤ p) {t : ℕ} {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) :
    ∃ (EY : Finset (Finset (Fin n))) (EN : Finset (Fin n → Fin c)),
      EY.card ≤ t * (msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1))) ∧
      EN.card * 2 ^ p ≤ t * (msize ℓ p * msize ℓ p * c ^ n) ∧
      ∀ g ∈ L, Approx k ℓ (msize ℓ p) EY EN g := by
  have hm : 1 ≤ msize ℓ p := msize_pos hp
  induction hL with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | var i _ ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    refine ⟨EY, EN, h1, h2, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact approx_var hℓ hm EY EN i
    · exact h3 g hg
  | tt _ ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    refine ⟨EY, EN, h1, h2, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact approx_tt hm EY EN
    · exact h3 g hg
  | ff _ ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    refine ⟨EY, EN, h1, h2, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact approx_ff EY EN
    · exact h3 g hg
  | @and t L g g' _ hg hg' ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    obtain ⟨D, E, hD, hE, hA⟩ := approx_and (k := k) hc1 hc hp (h3 g hg) (h3 g' hg')
    refine ⟨EY ∪ D, EN ∪ E, ?_, ?_, fun g'' hg'' => ?_⟩
    · calc (EY ∪ D).card ≤ EY.card + D.card := card_union_le _ _
        _ ≤ t * (msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1))) +
            msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1)) :=
          Nat.add_le_add h1 hD
        _ = (t + 1) * (msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1))) :=
          (Nat.succ_mul _ _).symm
    · calc (EN ∪ E).card * 2 ^ p ≤ (EN.card + E.card) * 2 ^ p :=
          Nat.mul_le_mul_right _ (card_union_le _ _)
        _ = EN.card * 2 ^ p + E.card * 2 ^ p := Nat.add_mul _ _ _
        _ ≤ t * (msize ℓ p * msize ℓ p * c ^ n) + msize ℓ p * msize ℓ p * c ^ n :=
          Nat.add_le_add h2 hE
        _ = (t + 1) * (msize ℓ p * msize ℓ p * c ^ n) := (Nat.succ_mul _ _).symm
    · rcases List.mem_cons.mp hg'' with rfl | hg''
      · exact hA
      · exact (h3 g'' hg'').mono subset_union_left subset_union_left
  | @or t L g g' _ hg hg' ih =>
    obtain ⟨EY, EN, h1, h2, h3⟩ := ih
    obtain ⟨E, hE, hA⟩ := approx_or hc1 hc hp (h3 g hg) (h3 g' hg')
    refine ⟨EY, EN ∪ E, h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)), ?_,
      fun g'' hg'' => ?_⟩
    · calc (EN ∪ E).card * 2 ^ p ≤ (EN.card + E.card) * 2 ^ p :=
          Nat.mul_le_mul_right _ (card_union_le _ _)
        _ = EN.card * 2 ^ p + E.card * 2 ^ p := Nat.add_mul _ _ _
        _ ≤ t * (msize ℓ p * msize ℓ p * c ^ n) + msize ℓ p * msize ℓ p * c ^ n :=
          Nat.add_le_add h2 (hE.trans (Nat.mul_le_mul_right _
            (Nat.le_mul_of_pos_left _ hm)))
        _ = (t + 1) * (msize ℓ p * msize ℓ p * c ^ n) := (Nat.succ_mul _ _).symm
    · rcases List.mem_cons.mp hg'' with rfl | hg''
      · exact hA
      · exact (h3 g'' hg'').mono subset_rfl subset_union_left

/-! ### The criterion -/

/-- **The criterion of the approximation method.** Let a monotone circuit with `t` gates
compute a `k`-separator on `n` vertices, and let `ℓ, p ≥ 2` with `2 * ℓ.choose 2 ≤ k - 1`.
With `m = msize ℓ p = ℓ! * (p - 1) ^ ℓ`, either the approximator of the output is empty and
`n.choose k ≤ t * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))`, or it accepts half of the
colourings and `2 ^ p ≤ 2 * t * m ^ 2`. -/
theorem exp_criterion {k ℓ p t : ℕ} {f : Finset (Sym2 (Fin n)) → Prop} (hf : IsSeparator k f)
    (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p) (hc : 2 * ℓ.choose 2 ≤ k - 1)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hfL : f ∈ L) :
    n.choose k ≤ t * (msize ℓ p * msize ℓ p * (n - (ℓ + 1)).choose (k - (ℓ + 1))) ∨
      2 ^ p ≤ 2 * (t * (msize ℓ p * msize ℓ p)) := by
  have hc1 : 1 ≤ k - 1 := by
    have h0 : 0 < ℓ.choose 2 := Nat.choose_pos hℓ
    omega
  obtain ⟨EY, EN, hEY, hEN, hall⟩ := approx_all (k := k) hc1 hc hℓ hp hL
  obtain ⟨𝒮, -, h𝒮ℓ, hyes, hno⟩ := hall f hfL
  have hfY : ∀ K : Finset (Fin n), K.card = k → f K.sym2 := fun K hK =>
    hL.monotone f hfL _ _ (complete_subset_sym2 K) (hf.1 K hK)
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
  · -- the approximator rejects every complete graph
    left
    have hsub : powersetCard k (univ : Finset (Fin n)) ⊆ EY := fun K hK =>
      hyes K (mem_powersetCard.mp hK).2 (hfY K (mem_powersetCard.mp hK).2)
        fun ⟨S, hS, _⟩ => absurd hS (notMem_empty S)
    calc n.choose k = (powersetCard k (univ : Finset (Fin n))).card := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ EY.card := card_le_card hsub
      _ ≤ _ := hEY
  · -- the approximator accepts half of the colourings
    right
    have hsub : (univ.filter fun h : Fin n → Fin (k - 1) => S.sym2 ⊆ multi h) ⊆ EN :=
      fun h hh => hno h ⟨S, hS, (mem_filter.mp hh).2⟩ (hf.2 h)
    have h1 := half_proper hc1 hc S (h𝒮ℓ S hS)
    have h2 := card_le_card hsub
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k - 1) ^ n := ⟨_, rfl⟩
    have hQpos : 0 < Q := by
      rw [hQ]
      exact pow_pos hc1 n
    rw [← hQ] at h1 hEN
    have h3 : Q * 2 ^ p ≤ Q * (2 * (t * (msize ℓ p * msize ℓ p))) := by
      calc Q * 2 ^ p ≤ 2 * EN.card * 2 ^ p :=
            Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))
        _ = 2 * (EN.card * 2 ^ p) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (t * (msize ℓ p * msize ℓ p * Q)) := Nat.mul_le_mul_left _ hEN
        _ = Q * (2 * (t * (msize ℓ p * msize ℓ p))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hQpos

/-! ### An explicit exponential bound -/

/-- With `ℓ = a` and `p = 7 * a * b`, where `49 * b ^ 2 ≤ a`, an approximator has at most
`a ^ (5 * a / 2)` sets: `msize ^ 2 ≤ a ^ (5 * a)`. -/
theorem msize_sq_le {a b : ℕ} (hb : 49 * b ^ 2 ≤ a) :
    msize a (7 * a * b) * msize a (7 * a * b) ≤ a ^ (5 * a) := by
  have h1 : msize a (7 * a * b) ≤ (a * (7 * a * b)) ^ a := by
    unfold msize
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.factorial_le_pow a) (Nat.pow_le_pow_left (Nat.sub_le _ 1) a)
  have h2 : a * (7 * a * b) * (a * (7 * a * b)) ≤ a ^ 5 := by
    calc a * (7 * a * b) * (a * (7 * a * b)) = a ^ 4 * (49 * b ^ 2) := by ring
      _ ≤ a ^ 4 * a := Nat.mul_le_mul_left _ hb
      _ = a ^ 5 := by ring
  calc msize a (7 * a * b) * msize a (7 * a * b)
      ≤ (a * (7 * a * b)) ^ a * (a * (7 * a * b)) ^ a := Nat.mul_le_mul h1 h1
    _ = (a * (7 * a * b) * (a * (7 * a * b))) ^ a := (mul_pow _ _ _).symm
    _ ≤ (a ^ 5) ^ a := Nat.pow_le_pow_left h2 a
    _ = a ^ (5 * a) := (pow_mul _ _ _).symm

/-- The explicit bound with a free parameter `b ≈ log₂ a`. -/
theorem separator_exp_param {a b t : ℕ} (ha : 2 ≤ a) (hab : a ≤ 2 ^ b) (hb : 49 * b ^ 2 ≤ a)
    (hn : a ^ 8 ≤ n) {f : Finset (Sym2 (Fin n)) → Prop} (hf : IsSeparator (a ^ 2) f)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hfL : f ∈ L) : a ^ a ≤ t := by
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have e : b = 0 := by omega
    rw [e, pow_zero] at hab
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
  have hM := msize_sq_le hb
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = msize a (7 * a * b) * msize a (7 * a * b) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a ^ (5 * a) := ⟨_, rfl⟩
  have hYpos : 0 < Y := by
    rw [hY]
    exact pow_pos (by omega) _
  rw [← hM2, ← hY] at hM
  rcases exp_criterion hf ha hp hc hL hfL with hA | hB
  · -- the approximator of the output is empty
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
  · -- the approximator of the output accepts half of the colourings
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

/-- `49 * (i + 15) ^ 2 ≤ 2 ^ (i + 14)`: the induction behind `log_bound`. -/
theorem log_bound_aux : ∀ i : ℕ, 49 * (i + 15) ^ 2 ≤ 2 ^ (i + 14) := by
  intro i
  induction i with
  | zero => norm_num
  | succ i ih =>
    have h1 : 3 * (i + 15) ≤ (i + 15) * (i + 15) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (i + 1 + 15) ^ 2 = (i + 15) * (i + 15) + 2 * (i + 15) + 1 := by ring
    have h3 : (i + 15) ^ 2 = (i + 15) * (i + 15) := sq _
    obtain ⟨q, hq⟩ : ∃ q, q = (i + 15) * (i + 15) := ⟨_, rfl⟩
    rw [← hq] at h1 h2 h3
    calc 49 * (i + 1 + 15) ^ 2 ≤ 2 * (49 * (i + 15) ^ 2) := by
          rw [h2, h3]
          omega
      _ ≤ 2 * 2 ^ (i + 14) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (i + 1 + 14) := by ring

/-- For `a ≥ 2 ^ 14` the number `b = log₂ a + 1` satisfies `49 * b ^ 2 ≤ a`. -/
theorem log_bound {a : ℕ} (ha : 2 ^ 14 ≤ a) : 49 * (Nat.log 2 a + 1) ^ 2 ≤ a := by
  have h1 : 14 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) ha
  have h2 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨i, hi⟩ : ∃ i, Nat.log 2 a = i + 14 := ⟨Nat.log 2 a - 14, by omega⟩
  rw [hi] at h2 ⊢
  exact (log_bound_aux i).trans h2

/-- **An exponential lower bound for monotone separators.** Let `a ≥ 2 ^ 14`, `k = a ^ 2`
and `n ≥ a ^ 8`. Every monotone circuit that computes a `k`-separator on `n` vertices has at
least `a ^ a` gates. -/
theorem separator_exp_lower_bound {a t : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {f : Finset (Sym2 (Fin n)) → Prop} (hf : IsSeparator (a ^ 2) f)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hfL : f ∈ L) : a ^ a ≤ t :=
  separator_exp_param (b := Nat.log 2 a + 1) (le_trans (by norm_num) ha)
    (Nat.lt_pow_succ_log_self (by norm_num) a).le (log_bound ha) hn hf hL hfL

/-- **An exponential lower bound for the clique function.** Let `a ≥ 2 ^ 14`, `k = a ^ 2`
and `n ≥ a ^ 8`. Every monotone circuit for the `k`-clique function on `n` vertices has at
least `a ^ a` gates. -/
theorem clique_exp_lower_bound {a t : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hf : clique (a ^ 2) ∈ L) :
    a ^ a ≤ t :=
  separator_exp_lower_bound ha hn
    (isSeparator_clique (Nat.one_le_pow _ _ (le_trans (by norm_num) ha))) hL hf

/-- **The bound in terms of the number of vertices.** On `n = a ^ 8` vertices with
`a ≥ 2 ^ 14`, every monotone circuit for the `a ^ 2`-clique function has at least
`2 ^ a = 2 ^ (n ^ (1 / 8))` gates, and even at least `n ^ ⌊a / 8⌋` gates. -/
theorem clique_exponential {a t : ℕ} (ha : 2 ^ 14 ≤ a)
    {L : List (Finset (Sym2 (Fin (a ^ 8))) → Prop)} (hL : MProg t L)
    (hf : clique (a ^ 2) ∈ L) : 2 ^ a ≤ t ∧ (a ^ 8) ^ (a / 8) ≤ t := by
  have h := clique_exp_lower_bound ha le_rfl hL hf
  have ha2 : 2 ≤ a := le_trans (by norm_num) ha
  refine ⟨(Nat.pow_le_pow_left ha2 a).trans h, le_trans ?_ h⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le a 8)

/-- The exponential bound is not vacuous: there are monotone circuits for the clique
function, and the size of the smallest one lies between `a ^ a` and
`n.choose k * (k.choose 2 + 1)` for `k = a ^ 2`. -/
theorem clique_exp_bounds {a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n) :
    ∃ (t : ℕ) (L : List (Finset (Sym2 (Fin n)) → Prop)), MProg t L ∧ clique (a ^ 2) ∈ L ∧
      a ^ a ≤ t ∧ t ≤ n.choose (a ^ 2) * ((a ^ 2).choose 2 + 1) := by
  obtain ⟨t, L, hL, hmem, ht⟩ := clique_upper (n := n) (a ^ 2)
  exact ⟨t, L, hL, hmem, clique_exp_lower_bound ha hn hL hmem, ht⟩

/-- **Conditional: resolution refutations of the clique-colouring formulas are exponentially
long.** Assume `InterpolationProperty n (a ^ 2)` (monotone feasible interpolation, which is
not proved in this file). If `a ≥ 2 ^ 14` and `n ≥ a ^ 8`, every resolution refutation `L` of
`cliqueCNF n (a ^ 2) ++ colourCNF n (a ^ 2)` has `a ^ a ≤ 2 * |L|`. -/
theorem clique_colouring_exp_lower_bound {a : ℕ} (hI : InterpolationProperty n (a ^ 2))
    (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n) {L : List (SAT.Clause (CCVar n (a ^ 2)))}
    (hL : Haken.ResLines (cliqueCNF n (a ^ 2) ++ colourCNF n (a ^ 2)) L) (h0 : [] ∈ L) :
    a ^ a ≤ 2 * L.length := by
  obtain ⟨t, M, g, hM, hg, ht, h1, h2⟩ := hI hL h0
  exact (separator_exp_lower_bound ha hn (isSeparator_of_interpolant h1 h2) hM hg).trans ht

end PvsNP.Clique
