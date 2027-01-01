import Mathlib

/-!
# Counting arguments behind `BPP ⊆ P/poly` and `BPP ⊆ Σ₂ ∩ Π₂`

This file proves, as statements about finite sets, the counting arguments that drive two
classical theorems about randomized computation: Adleman's theorem (`BPP ⊆ P/poly`) and the
Sipser–Gács–Lautemann theorem (`BPP ⊆ Σ₂ ∩ Π₂`).  Inputs `X`, random strings `R` and the
group `G` of random strings are finite types, "probability" is a ratio of cardinalities, and
every bound is an inequality between natural numbers.

## Main results

* **Union bound (Adleman).** `exists_forall_not_of_sum_card_lt` and
  `exists_forall_not_of_card_mul_lt`: if every input `x` has fewer than `|R| / |X|` bad
  random strings, one random string is good for all inputs at once.
* **Amplification by majority vote.** `misled B k` is the set of `k`-tuples of random strings
  at least half of whose coordinates lie in the bad set `B`.  `card_misled_le` bounds its
  size by `choose k j * |B| ^ j * |R| ^ (k - j)` with `j = (k + 1) / 2`;
  `card_misled_mul_le` is the form `#misled * |R| ^ j ≤ 2 ^ k * |B| ^ j * |R| ^ k`.  When
  `16 * |B| ≤ |R|`, `card_misled_mul_four_pow_le` gives `#misled * 4 ^ j ≤ |R| ^ k`, with the
  weaker forms `card_misled_mul_two_pow_half_le` (`2 ^ j`) and `card_misled_mul_two_pow_le`
  (`2 ^ k`): the misled tuples are at most a `2 ^ (-k)` fraction of all tuples.
* **`BPP ⊆ P/poly`, combinatorial form.** `exists_advice`: if every input has at most a
  `1/16` fraction of bad strings and `|X| < 4 ^ ((k + 1) / 2)`, one `k`-tuple `t` has, for
  every input, fewer than half of its coordinates bad.  `exists_advice_of_lt_two_pow_half`
  and `exists_advice_of_lt_two_pow` are the same under `|X| < 2 ^ ((k + 1) / 2)` and
  `|X| < 2 ^ k`.  `exists_advice_majority` restates this for a decision problem `L` and an
  acceptance predicate `A` (the majority vote over the fixed tuple decides `L` on every
  input) and `exists_advice_majority_bits` specializes to inputs of length `n` with `n + 1`
  random strings.
* **Lautemann's covering lemma**, for an arbitrary finite group `G` (multiplicative, with
  additive versions `…_add_…` produced by `to_additive`).  `exists_mul_shifts_cover`: if
  `|G| * (|G| - |S|) ^ k < |G| ^ k`, some `k` shifts of `S` cover `G`
  (`exists_mul_shifts_cover_of_half`: enough that `S` has more than half of `G` and
  `|G| ≤ 2 ^ k`, `k ≥ 1`).  `exists_forall_mul_notMem`: if `k * |S| < |G|`, no `k` shifts of
  `S` cover `G`.
* **The `∃∀` characterization.** `iff_exists_mul_shifts_cover` combines both halves for any
  finite group, and `iff_forall_exists_mul_shifts` is the dual `∀∃` form.  `sigma2_iff` is
  the case `G = Fin m → ZMod 2` with `m ≥ 1` shifts: if every `x ∈ L` has fewer than half of
  the strings rejecting and every `x ∉ L` has fewer than a `1 / m` fraction accepting, then
  `L x ↔ ∃ t, ∀ y, ∃ i, A x (y + t i)`.  `pi2_iff` is the dual `∀∃` form.
  `sigma2_iff_of_error_le` and `pi2_iff_of_error_le` derive both from the single hypothesis
  "error probability at most `2 ^ (-n)`" when `2 ≤ n` and `0 < m < 2 ^ n`, and
  `sigma2_iff_flip` and `pi2_iff_flip` are a concrete instance in which the acceptance
  predicate really errs, so the hypotheses are satisfiable.

## Proof ideas

The union bound counts: the strings bad for some input number at most the sum of the
individual counts.  For majority vote, a misled tuple has a set `J` of exactly `j` positions
whose coordinates are all bad; there are `choose k j ≤ 2 ^ k` choices of `J` and
`|B| ^ j * |R| ^ (k - j)` tuples for each.  The advice theorem is the union bound applied to
tuples.  For the covering lemma, the tuples of shifts that miss a fixed `y` number
`(|G| - |S|) ^ k`, since `g ↦ y * g` is a bijection, and the union bound over `y` leaves a
tuple that misses nothing; conversely each shift covers exactly `|S|` elements.

## What is not here

Probabilistic Turing machines and the classes `BPP`, `P/poly`, `Σ₂` and `Π₂` are not defined
in this file, so the two theorems themselves are not stated; only their counting cores are
proved.  Nothing here bears directly on the P versus NP question.
-/

open Finset

namespace PvsNP.Derand

/-! ## Part A: the union bound -/

section UnionBound

variable {X R : Type*} [Fintype X] [Fintype R]

/-- Union bound: if the numbers of bad strings, summed over all inputs, stay below the number
of strings, then some string is bad for no input. -/
theorem exists_forall_not_of_sum_card_lt (Bad : X → R → Prop) [∀ x, DecidablePred (Bad x)]
    (h : ∑ x, #{r | Bad x r} < Fintype.card R) : ∃ r, ∀ x, ¬ Bad x r := by
  classical
  by_contra hne
  have hall : ∀ r, ∃ x, Bad x r := by
    intro r
    by_contra hr
    exact hne ⟨r, fun x hx => hr ⟨x, hx⟩⟩
  have hsub : (univ : Finset R) ⊆ (univ : Finset X).biUnion fun x => {r | Bad x r} := by
    intro r _
    obtain ⟨x, hx⟩ := hall r
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨x, hx⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  rw [card_univ] at hle
  omega

/-- Adleman's union bound: if each input has fewer than `|R| / |X|` bad strings, then some
string is bad for no input. -/
theorem exists_forall_not_of_card_mul_lt [Nonempty R] (Bad : X → R → Prop)
    [∀ x, DecidablePred (Bad x)]
    (h : ∀ x, #{r | Bad x r} * Fintype.card X < Fintype.card R) : ∃ r, ∀ x, ¬ Bad x r := by
  apply exists_forall_not_of_sum_card_lt
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Fintype.card_pos]
  · obtain ⟨x₀, -, hx₀⟩ := exists_max_image (univ : Finset X) (fun x => #{r | Bad x r})
      univ_nonempty
    calc ∑ x, #{r | Bad x r} ≤ #(univ : Finset X) • #{r | Bad x₀ r} :=
          sum_le_card_nsmul _ _ _ fun x hx => hx₀ x hx
      _ = #{r | Bad x₀ r} * Fintype.card X := by rw [card_univ, smul_eq_mul, mul_comm]
      _ < Fintype.card R := h x₀

end UnionBound

/-! ## Part B: amplification by majority vote -/

section Majority

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The `k`-tuples of strings at least half of whose coordinates lie in the bad set `B`. -/
def misled (B : Finset R) (k : ℕ) : Finset (Fin k → R) :=
  {t | k ≤ 2 * #{i | t i ∈ B}}

/-- Membership in `misled B k`, unfolded. -/
theorem mem_misled {B : Finset R} {k : ℕ} {t : Fin k → R} :
    t ∈ misled B k ↔ k ≤ 2 * #{i | t i ∈ B} := by
  simp [misled]

/-- The tuples whose coordinates at the positions in `J` all lie in `B` number
`|B| ^ |J| * |R| ^ (k - |J|)`. -/
theorem card_forall_mem (B : Finset R) {k : ℕ} (J : Finset (Fin k)) :
    #{t : Fin k → R | ∀ i ∈ J, t i ∈ B} = #B ^ #J * Fintype.card R ^ (k - #J) := by
  have h : ({t : Fin k → R | ∀ i ∈ J, t i ∈ B} : Finset _) =
      Fintype.piFinset fun i : Fin k => if i ∈ J then B else univ := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · split_ifs with hi
      · exact h i hi
      · exact mem_univ _
    · simpa [hi] using h i
  have hcard : ∀ i : Fin k,
      #(if i ∈ J then B else univ) = if i ∈ J then #B else Fintype.card R := by
    intro i
    split_ifs <;> simp
  have h1 : (univ.filter (· ∈ J) : Finset (Fin k)) = J := by
    ext i
    simp
  have h2 : (univ.filter (· ∉ J) : Finset (Fin k)) = Jᶜ := by
    ext i
    simp
  have h3 : #Jᶜ = k - #J := by rw [card_compl, Fintype.card_fin]
  rw [h, Fintype.card_piFinset]
  simp only [hcard]
  rw [prod_ite, prod_const, prod_const, h1, h2, h3]

/-- A misled tuple has `(k + 1) / 2` positions whose coordinates all lie in `B`. -/
theorem misled_subset_biUnion (B : Finset R) (k : ℕ) :
    misled B k ⊆ (powersetCard ((k + 1) / 2) (univ : Finset (Fin k))).biUnion
      fun J => ({t : Fin k → R | ∀ i ∈ J, t i ∈ B} : Finset (Fin k → R)) := by
  intro t ht
  rw [mem_misled] at ht
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (s := ({i | t i ∈ B} : Finset (Fin k)))
    (n := (k + 1) / 2) (by omega)
  simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
  exact ⟨J, ⟨subset_univ _, hJc⟩, fun i hi => by simpa using hJ hi⟩

/-- Majority-vote bound: with `j = (k + 1) / 2`, the misled `k`-tuples number at most
`choose k j * |B| ^ j * |R| ^ (k - j)`. -/
theorem card_misled_le (B : Finset R) (k : ℕ) :
    #(misled B k) ≤ k.choose ((k + 1) / 2) *
      (#B ^ ((k + 1) / 2) * Fintype.card R ^ (k - (k + 1) / 2)) := by
  obtain ⟨j, hj⟩ : ∃ j, j = (k + 1) / 2 := ⟨_, rfl⟩
  have hsub := misled_subset_biUnion B k
  rw [← hj] at hsub ⊢
  calc #(misled B k)
      ≤ #((powersetCard j (univ : Finset (Fin k))).biUnion
          fun J => ({t : Fin k → R | ∀ i ∈ J, t i ∈ B} : Finset (Fin k → R))) :=
        card_le_card hsub
    _ ≤ ∑ J ∈ powersetCard j (univ : Finset (Fin k)),
          #{t : Fin k → R | ∀ i ∈ J, t i ∈ B} := card_biUnion_le
    _ = ∑ _J ∈ powersetCard j (univ : Finset (Fin k)),
          #B ^ j * Fintype.card R ^ (k - j) := by
        refine sum_congr rfl fun J hJ => ?_
        rw [card_forall_mem, (mem_powersetCard.1 hJ).2]
    _ = k.choose j * (#B ^ j * Fintype.card R ^ (k - j)) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Majority-vote bound, multiplied out: with `j = (k + 1) / 2`,
`#misled * |R| ^ j ≤ 2 ^ k * |B| ^ j * |R| ^ k`.  As a fraction of all `|R| ^ k` tuples the
misled ones are at most `2 ^ k * (|B| / |R|) ^ j`. -/
theorem card_misled_mul_le (B : Finset R) (k : ℕ) :
    #(misled B k) * Fintype.card R ^ ((k + 1) / 2) ≤
      2 ^ k * #B ^ ((k + 1) / 2) * Fintype.card R ^ k := by
  have h := card_misled_le B k
  obtain ⟨j, hj⟩ : ∃ j, j = (k + 1) / 2 := ⟨_, rfl⟩
  rw [← hj] at h ⊢
  have hjk : j ≤ k := by omega
  calc #(misled B k) * Fintype.card R ^ j
      ≤ k.choose j * (#B ^ j * Fintype.card R ^ (k - j)) * Fintype.card R ^ j :=
        Nat.mul_le_mul_right _ h
    _ = k.choose j * #B ^ j * (Fintype.card R ^ (k - j) * Fintype.card R ^ j) := by ring
    _ = k.choose j * #B ^ j * Fintype.card R ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
    _ ≤ 2 ^ k * #B ^ j * Fintype.card R ^ k := by
        gcongr
        exact Nat.choose_le_two_pow _ _

/-- Majority-vote bound for bad sets of density at most `1 / c`: with `j = (k + 1) / 2`,
`#misled * c ^ j ≤ 2 ^ k * |R| ^ k`. -/
theorem card_misled_mul_pow_le (B : Finset R) (k c : ℕ) (hc : c * #B ≤ Fintype.card R) :
    #(misled B k) * c ^ ((k + 1) / 2) ≤ 2 ^ k * Fintype.card R ^ k := by
  have h := card_misled_le B k
  obtain ⟨j, hj⟩ : ∃ j, j = (k + 1) / 2 := ⟨_, rfl⟩
  rw [← hj] at h ⊢
  have hjk : j ≤ k := by omega
  calc #(misled B k) * c ^ j
      ≤ k.choose j * (#B ^ j * Fintype.card R ^ (k - j)) * c ^ j := Nat.mul_le_mul_right _ h
    _ = k.choose j * ((c * #B) ^ j * Fintype.card R ^ (k - j)) := by rw [mul_pow]; ring
    _ ≤ 2 ^ k * (Fintype.card R ^ j * Fintype.card R ^ (k - j)) := by
        gcongr
        exact Nat.choose_le_two_pow _ _
    _ = 2 ^ k * Fintype.card R ^ k := by rw [← pow_add, Nat.add_sub_cancel' hjk]

/-- Exponential decay of the misled tuples: if the bad set has density at most `1 / 16`, then
with `j = (k + 1) / 2` the misled tuples are at most a `4 ^ (-j)` fraction of all tuples. -/
theorem card_misled_mul_four_pow_le (B : Finset R) (k : ℕ) (hB : 16 * #B ≤ Fintype.card R) :
    #(misled B k) * 4 ^ ((k + 1) / 2) ≤ Fintype.card R ^ k := by
  have h := card_misled_mul_pow_le B k 16 hB
  obtain ⟨j, hj⟩ : ∃ j, j = (k + 1) / 2 := ⟨_, rfl⟩
  rw [← hj] at h ⊢
  have h2 : 2 ^ k ≤ 4 ^ j := by
    calc 2 ^ k ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ j := by rw [pow_mul]; norm_num
  have h16 : (16 : ℕ) ^ j = 4 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
  refine Nat.le_of_mul_le_mul_right (c := 4 ^ j) ?_ (by positivity)
  calc #(misled B k) * 4 ^ j * 4 ^ j = #(misled B k) * 16 ^ j := by rw [h16, mul_assoc]
    _ ≤ 2 ^ k * Fintype.card R ^ k := h
    _ ≤ 4 ^ j * Fintype.card R ^ k := Nat.mul_le_mul_right _ h2
    _ = Fintype.card R ^ k * 4 ^ j := mul_comm _ _

/-- The weaker form of `card_misled_mul_four_pow_le` with `2 ^ j` in place of `4 ^ j`. -/
theorem card_misled_mul_two_pow_half_le (B : Finset R) (k : ℕ)
    (hB : 16 * #B ≤ Fintype.card R) :
    #(misled B k) * 2 ^ ((k + 1) / 2) ≤ Fintype.card R ^ k :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)).trans
    (card_misled_mul_four_pow_le B k hB)

/-- `4 ^ ((k + 1) / 2)` is at least `2 ^ k`. -/
theorem two_pow_le_four_pow_half (k : ℕ) : 2 ^ k ≤ 4 ^ ((k + 1) / 2) := by
  calc 2 ^ k ≤ 2 ^ (2 * ((k + 1) / 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ ((k + 1) / 2) := by rw [pow_mul]; norm_num

/-- If the bad set has density at most `1 / 16`, the misled `k`-tuples are at most a
`2 ^ (-k)` fraction of all `k`-tuples. -/
theorem card_misled_mul_two_pow_le (B : Finset R) (k : ℕ) (hB : 16 * #B ≤ Fintype.card R) :
    #(misled B k) * 2 ^ k ≤ Fintype.card R ^ k :=
  (Nat.mul_le_mul_left _ (two_pow_le_four_pow_half k)).trans
    (card_misled_mul_four_pow_le B k hB)

end Majority

/-! ## Part C: one tuple of random strings that is good for every input -/

section Advice

variable {X R : Type*} [Fintype X] [Fintype R] [Nonempty R]

/-- Combinatorial form of `BPP ⊆ P/poly`: if every input has at most a `1/16` fraction of bad
strings and `|X| < 4 ^ ((k + 1) / 2)`, then a single `k`-tuple `t` of strings has, for every
input `x`, fewer than half of its coordinates bad for `x`. -/
theorem exists_advice (Bad : X → R → Prop) [∀ x, DecidablePred (Bad x)] (k : ℕ)
    (hBad : ∀ x, 16 * #{r | Bad x r} ≤ Fintype.card R)
    (hk : Fintype.card X < 4 ^ ((k + 1) / 2)) :
    ∃ t : Fin k → R, ∀ x, 2 * #{i | Bad x (t i)} < k := by
  classical
  have hlt : ∀ x, #{t : Fin k → R | k ≤ 2 * #{i | Bad x (t i)}} * Fintype.card X <
      Fintype.card (Fin k → R) := by
    intro x
    have hmis : ({t : Fin k → R | k ≤ 2 * #{i | Bad x (t i)}} : Finset (Fin k → R)) =
        misled ({r | Bad x r} : Finset R) k := by
      ext t
      simp [mem_misled]
    have hle := card_misled_mul_four_pow_le ({r | Bad x r} : Finset R) k (hBad x)
    rw [hmis, Fintype.card_pi_const]
    rcases Nat.eq_zero_or_pos #(misled ({r | Bad x r} : Finset R) k) with h0 | hpos
    · rw [h0, zero_mul]
      exact pow_pos Fintype.card_pos k
    · exact (Nat.mul_lt_mul_of_pos_left hk hpos).trans_le hle
  obtain ⟨t, ht⟩ := exists_forall_not_of_card_mul_lt
    (fun (x : X) (t : Fin k → R) => k ≤ 2 * #{i | Bad x (t i)}) hlt
  exact ⟨t, fun x => not_le.1 (ht x)⟩

/-- `exists_advice` under the stronger hypothesis `|X| < 2 ^ ((k + 1) / 2)`. -/
theorem exists_advice_of_lt_two_pow_half (Bad : X → R → Prop) [∀ x, DecidablePred (Bad x)]
    (k : ℕ) (hBad : ∀ x, 16 * #{r | Bad x r} ≤ Fintype.card R)
    (hk : Fintype.card X < 2 ^ ((k + 1) / 2)) :
    ∃ t : Fin k → R, ∀ x, 2 * #{i | Bad x (t i)} < k :=
  exists_advice Bad k hBad (hk.trans_le (Nat.pow_le_pow_left (by norm_num) _))

/-- `exists_advice` under the hypothesis `|X| < 2 ^ k`: any number `k` of random strings
that exceeds the binary logarithm of the number of inputs suffices. -/
theorem exists_advice_of_lt_two_pow (Bad : X → R → Prop) [∀ x, DecidablePred (Bad x)]
    (k : ℕ) (hBad : ∀ x, 16 * #{r | Bad x r} ≤ Fintype.card R)
    (hk : Fintype.card X < 2 ^ k) :
    ∃ t : Fin k → R, ∀ x, 2 * #{i | Bad x (t i)} < k := by
  exact exists_advice Bad k hBad (hk.trans_le (two_pow_le_four_pow_half k))

/-- `BPP ⊆ P/poly`, decision form: `A x r` says that the algorithm accepts input `x` with
random string `r`.  If it errs on at most a `1/16` fraction of the strings for every input
and `|X| < 2 ^ k`, then for one fixed `k`-tuple `t` the strict majority vote of
`A x (t 0), …, A x (t (k - 1))` decides `L` correctly on every input. -/
theorem exists_advice_majority (L : X → Prop) (A : X → R → Prop) [∀ x, DecidablePred (A x)]
    (k : ℕ) (hyes : ∀ x, L x → 16 * #{r | ¬ A x r} ≤ Fintype.card R)
    (hno : ∀ x, ¬ L x → 16 * #{r | A x r} ≤ Fintype.card R)
    (hk : Fintype.card X < 2 ^ k) :
    ∃ t : Fin k → R, ∀ x, (L x ↔ k < 2 * #{i | A x (t i)}) := by
  classical
  have hBad : ∀ x, 16 * #{r | ¬ (A x r ↔ L x)} ≤ Fintype.card R := by
    intro x
    by_cases hx : L x
    · have : ({r | ¬ (A x r ↔ L x)} : Finset R) = ({r | ¬ A x r} : Finset R) := by
        ext r
        simp [hx]
      rw [this]
      exact hyes x hx
    · have : ({r | ¬ (A x r ↔ L x)} : Finset R) = ({r | A x r} : Finset R) := by
        ext r
        simp [hx]
      rw [this]
      exact hno x hx
  obtain ⟨t, ht⟩ := exists_advice_of_lt_two_pow (fun x r => ¬ (A x r ↔ L x)) k hBad hk
  refine ⟨t, fun x => ?_⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => A x (t i))
  rw [card_univ, Fintype.card_fin] at hsum
  have hb := ht x
  by_cases hx : L x
  · have : ({i | ¬ (A x (t i) ↔ L x)} : Finset (Fin k)) =
        ({i | ¬ A x (t i)} : Finset (Fin k)) := by
      ext i
      simp [hx]
    rw [this] at hb
    exact ⟨fun _ => by omega, fun _ => hx⟩
  · have : ({i | ¬ (A x (t i) ↔ L x)} : Finset (Fin k)) =
        ({i | A x (t i)} : Finset (Fin k)) := by
      ext i
      simp [hx]
    rw [this] at hb
    exact ⟨fun h => absurd h hx, fun h => by omega⟩

/-- `exists_advice_majority` for inputs of length `n`: `n + 1` random strings suffice as
advice for all `2 ^ n` inputs. -/
theorem exists_advice_majority_bits (n : ℕ) (L : (Fin n → Bool) → Prop)
    (A : (Fin n → Bool) → R → Prop) [∀ x, DecidablePred (A x)]
    (hyes : ∀ x, L x → 16 * #{r | ¬ A x r} ≤ Fintype.card R)
    (hno : ∀ x, ¬ L x → 16 * #{r | A x r} ≤ Fintype.card R) :
    ∃ t : Fin (n + 1) → R, ∀ x, (L x ↔ n + 1 < 2 * #{i | A x (t i)}) := by
  refine exists_advice_majority L A (n + 1) hyes hno ?_
  rw [Fintype.card_pi_const, Fintype.card_bool]
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)

end Advice

/-! ## Part D: Lautemann's covering lemma -/

section Covering

variable {G : Type*} [Group G] [Fintype G]

/-- For a fixed `y`, the tuples of shifts none of which moves `y` into `S` number
`(|G| - |S|) ^ k`. -/
@[to_additive /-- For a fixed `y`, the tuples of shifts none of which moves `y` into `S`
number `(|G| - |S|) ^ k`. -/]
theorem card_forall_mul_notMem [DecidableEq G] (S : Finset G) (k : ℕ) (y : G) :
    #{t : Fin k → G | ∀ i, y * t i ∉ S} = (Fintype.card G - #S) ^ k := by
  have h : ({t : Fin k → G | ∀ i, y * t i ∉ S} : Finset _) =
      Fintype.piFinset fun _ : Fin k => ({g | y * g ∉ S} : Finset G) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  have hc : #({g | y * g ∉ S} : Finset G) = Fintype.card G - #S := by
    rw [← card_compl]
    exact card_equiv (Equiv.mulLeft y) fun g => by simp
  rw [h, Fintype.card_piFinset_const, hc]

/-- Lautemann's covering lemma, large sets: if `|G| * (|G| - |S|) ^ k < |G| ^ k`, then some
`k` shifts `t` have the property that every `y` is moved into `S` by one of them. -/
@[to_additive /-- Lautemann's covering lemma, large sets: if
`|G| * (|G| - |S|) ^ k < |G| ^ k`, then some `k` shifts `t` have the property that every `y`
is moved into `S` by one of them. -/]
theorem exists_mul_shifts_cover (S : Finset G) (k : ℕ)
    (h : Fintype.card G * (Fintype.card G - #S) ^ k < Fintype.card G ^ k) :
    ∃ t : Fin k → G, ∀ y : G, ∃ i, y * t i ∈ S := by
  classical
  have hbad : ∀ y : G, #{t : Fin k → G | ∀ i, y * t i ∉ S} * Fintype.card G <
      Fintype.card (Fin k → G) := by
    intro y
    rw [card_forall_mul_notMem, Fintype.card_pi_const, mul_comm]
    exact h
  obtain ⟨t, ht⟩ := exists_forall_not_of_card_mul_lt (fun (y : G) (t : Fin k → G) =>
    ∀ i, y * t i ∉ S) hbad
  refine ⟨t, fun y => ?_⟩
  by_contra hy
  exact ht y fun i hi => hy ⟨i, hi⟩

/-- Covering lemma, convenient form: a set containing more than half of a group of order at
most `2 ^ k` is covered by `k ≥ 1` shifts. -/
@[to_additive /-- Covering lemma, convenient form: a set containing more than half of an
additive group of order at most `2 ^ k` is covered by `k ≥ 1` shifts. -/]
theorem exists_mul_shifts_cover_of_half (S : Finset G) (k : ℕ) (hk : k ≠ 0)
    (hG : Fintype.card G ≤ 2 ^ k) (hS : 2 * (Fintype.card G - #S) < Fintype.card G) :
    ∃ t : Fin k → G, ∀ y : G, ∃ i, y * t i ∈ S := by
  refine exists_mul_shifts_cover S k ?_
  calc Fintype.card G * (Fintype.card G - #S) ^ k
      ≤ 2 ^ k * (Fintype.card G - #S) ^ k := Nat.mul_le_mul_right _ hG
    _ = (2 * (Fintype.card G - #S)) ^ k := (mul_pow _ _ _).symm
    _ < Fintype.card G ^ k := Nat.pow_lt_pow_left hS hk

/-- Lautemann's covering lemma, small sets: if `k * |S| < |G|`, then for any `k` shifts some
`y` is moved into `S` by none of them. -/
@[to_additive /-- Lautemann's covering lemma, small sets: if `k * |S| < |G|`, then for any
`k` shifts some `y` is moved into `S` by none of them. -/]
theorem exists_forall_mul_notMem (S : Finset G) (k : ℕ) (h : k * #S < Fintype.card G)
    (t : Fin k → G) : ∃ y : G, ∀ i, y * t i ∉ S := by
  classical
  have hcard : ∀ i, #({y | y * t i ∈ S} : Finset G) = #S := fun i =>
    card_equiv (Equiv.mulRight (t i)) fun g => by simp
  have hle : #((univ : Finset (Fin k)).biUnion fun i => ({y | y * t i ∈ S} : Finset G)) ≤
      k * #S := by
    calc #((univ : Finset (Fin k)).biUnion fun i => ({y | y * t i ∈ S} : Finset G))
        ≤ ∑ i : Fin k, #({y | y * t i ∈ S} : Finset G) := card_biUnion_le
      _ = k * #S := by simp [hcard]
  have hlt : #((univ : Finset (Fin k)).biUnion fun i => ({y | y * t i ∈ S} : Finset G)) <
      #(univ : Finset G) := by
    rw [card_univ]
    omega
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, fun i hi => hy ?_⟩
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨i, hi⟩

/-- The `∃∀` characterization over a finite group: if members of `L` have so few rejecting
strings that `k` shifts cover, and non-members so few accepting strings that `k` shifts
cannot cover, then `L x` holds exactly when some `k` shifts make every `y` accept. -/
@[to_additive /-- The `∃∀` characterization over a finite additive group: if members of `L`
have so few rejecting strings that `k` shifts cover, and non-members so few accepting strings
that `k` shifts cannot cover, then `L x` holds exactly when some `k` shifts make every `y`
accept. -/]
theorem iff_exists_mul_shifts_cover {X : Type*} (L : X → Prop) (A : X → G → Prop)
    [∀ x, DecidablePred (A x)] (k : ℕ)
    (hyes : ∀ x, L x → Fintype.card G * #{r | ¬ A x r} ^ k < Fintype.card G ^ k)
    (hno : ∀ x, ¬ L x → k * #{r | A x r} < Fintype.card G) (x : X) :
    L x ↔ ∃ t : Fin k → G, ∀ y : G, ∃ i, A x (y * t i) := by
  classical
  constructor
  · intro hx
    have hcompl : Fintype.card G - #({r | A x r} : Finset G) = #{r | ¬ A x r} := by
      rw [← card_compl]
      congr 1
      ext r
      simp
    have h := hyes x hx
    rw [← hcompl] at h
    obtain ⟨t, ht⟩ := exists_mul_shifts_cover _ k h
    exact ⟨t, fun y => (ht y).imp fun i hi => by simpa using hi⟩
  · rintro ⟨t, ht⟩
    by_contra hx
    obtain ⟨y, hy⟩ := exists_forall_mul_notMem _ k (hno x hx) t
    obtain ⟨i, hi⟩ := ht y
    exact hy i (by simpa using hi)

/-- The dual `∀∃` characterization over a finite group, obtained from
`iff_exists_mul_shifts_cover` by passing to complements. -/
@[to_additive /-- The dual `∀∃` characterization over a finite additive group, obtained from
`iff_exists_add_shifts_cover` by passing to complements. -/]
theorem iff_forall_exists_mul_shifts {X : Type*} (L : X → Prop) (A : X → G → Prop)
    [∀ x, DecidablePred (A x)] (k : ℕ)
    (hyes : ∀ x, L x → k * #{r | ¬ A x r} < Fintype.card G)
    (hno : ∀ x, ¬ L x → Fintype.card G * #{r | A x r} ^ k < Fintype.card G ^ k) (x : X) :
    L x ↔ ∀ t : Fin k → G, ∃ y : G, ∀ i, A x (y * t i) := by
  have h := iff_exists_mul_shifts_cover (fun x => ¬ L x) (fun x r => ¬ A x r) k
    (fun x hx => by simpa using hno x hx) (fun x hx => hyes x (not_not.1 hx)) x
  rw [← not_iff_not, h]
  simp

end Covering

/-! ## Part E: the `∃∀` and `∀∃` characterizations over `Fin m → ZMod 2` -/

section Sigma2

variable {X : Type*} {m : ℕ}

/-- The group of `m`-bit strings under bitwise XOR has `2 ^ m` elements. -/
theorem card_bitstrings (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  rw [Fintype.card_pi_const, ZMod.card]

/-- The `∃∀` characterization behind `BPP ⊆ Σ₂`.  Random strings are `m`-bit strings under
XOR and `A x r` says that input `x` is accepted with random string `r`.  If members of `L`
are rejected by fewer than half of the strings and non-members are accepted by fewer than a
`1 / m` fraction, then `L x` holds exactly when some `m` shifts `t` make every `y` accept
under one of the shifts. -/
theorem sigma2_iff (hm : 0 < m) (L : X → Prop) (A : X → (Fin m → ZMod 2) → Prop)
    [∀ x, DecidablePred (A x)]
    (hyes : ∀ x, L x → 2 * #{r | ¬ A x r} < 2 ^ m)
    (hno : ∀ x, ¬ L x → m * #{r | A x r} < 2 ^ m) (x : X) :
    L x ↔ ∃ t : Fin m → (Fin m → ZMod 2), ∀ y : Fin m → ZMod 2, ∃ i, A x (y + t i) := by
  refine iff_exists_add_shifts_cover L A m (fun x hx => ?_) (fun x hx => ?_) x
  · rw [card_bitstrings, ← mul_pow]
    exact Nat.pow_lt_pow_left (hyes x hx) hm.ne'
  · rw [card_bitstrings]
    exact hno x hx

/-- The dual `∀∃` characterization behind `BPP ⊆ Π₂`: if members of `L` are rejected by fewer
than a `1 / m` fraction of the strings and non-members are accepted by fewer than half, then
`L x` holds exactly when for all `m` shifts `t` some `y` is accepted under every shift. -/
theorem pi2_iff (hm : 0 < m) (L : X → Prop) (A : X → (Fin m → ZMod 2) → Prop)
    [∀ x, DecidablePred (A x)]
    (hyes : ∀ x, L x → m * #{r | ¬ A x r} < 2 ^ m)
    (hno : ∀ x, ¬ L x → 2 * #{r | A x r} < 2 ^ m) (x : X) :
    L x ↔ ∀ t : Fin m → (Fin m → ZMod 2), ∃ y : Fin m → ZMod 2, ∀ i, A x (y + t i) := by
  have h := sigma2_iff hm (fun x => ¬ L x) (fun x r => ¬ A x r)
    (fun x hx => by simpa using hno x hx) (fun x hx => hyes x (not_not.1 hx)) x
  rw [← not_iff_not, h]
  simp

/-- Arithmetic helper: if `a < N` and `e * N ≤ M` with `M` positive, then `a * e < M`. -/
theorem mul_lt_of_mul_le {a e N M : ℕ} (ha : a < N) (he : e * N ≤ M) (hM : 0 < M) :
    a * e < M := by
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · simpa using hM
  · calc a * e < N * e := Nat.mul_lt_mul_of_pos_right ha hpos
      _ = e * N := mul_comm _ _
      _ ≤ M := he

/-- For `n ≥ 2`, `2 < 2 ^ n`. -/
theorem two_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 < 2 ^ n :=
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

/-- The hypotheses of `sigma2_iff` follow from "error probability at most `2 ^ (-n)`" on both
sides, provided `2 ≤ n` and the number `m` of random bits satisfies `0 < m < 2 ^ n`. -/
theorem sigma2_iff_of_error_le {n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (hmn : m < 2 ^ n)
    (L : X → Prop) (A : X → (Fin m → ZMod 2) → Prop) [∀ x, DecidablePred (A x)]
    (hyes : ∀ x, L x → #{r | ¬ A x r} * 2 ^ n ≤ 2 ^ m)
    (hno : ∀ x, ¬ L x → #{r | A x r} * 2 ^ n ≤ 2 ^ m) (x : X) :
    L x ↔ ∃ t : Fin m → (Fin m → ZMod 2), ∀ y : Fin m → ZMod 2, ∃ i, A x (y + t i) := by
  have h2 : 2 < 2 ^ n := two_lt_two_pow hn
  exact sigma2_iff hm L A
    (fun x hx => mul_lt_of_mul_le h2 (hyes x hx) (by positivity))
    (fun x hx => mul_lt_of_mul_le hmn (hno x hx) (by positivity)) x

/-- The hypotheses of `pi2_iff` follow from "error probability at most `2 ^ (-n)`" on both
sides, provided `2 ≤ n` and the number `m` of random bits satisfies `0 < m < 2 ^ n`. -/
theorem pi2_iff_of_error_le {n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (hmn : m < 2 ^ n)
    (L : X → Prop) (A : X → (Fin m → ZMod 2) → Prop) [∀ x, DecidablePred (A x)]
    (hyes : ∀ x, L x → #{r | ¬ A x r} * 2 ^ n ≤ 2 ^ m)
    (hno : ∀ x, ¬ L x → #{r | A x r} * 2 ^ n ≤ 2 ^ m) (x : X) :
    L x ↔ ∀ t : Fin m → (Fin m → ZMod 2), ∃ y : Fin m → ZMod 2, ∀ i, A x (y + t i) := by
  have h2 : 2 < 2 ^ n := two_lt_two_pow hn
  exact pi2_iff hm L A
    (fun x hx => mul_lt_of_mul_le hmn (hyes x hx) (by positivity))
    (fun x hx => mul_lt_of_mul_le h2 (hno x hx) (by positivity)) x

/-- A concrete instance showing that the hypotheses of `sigma2_iff_of_error_le` (with `n = m`),
and hence those of `sigma2_iff`, are satisfiable by a predicate that really errs: for `m ≥ 2`
the acceptance predicate `L x ↔ r ≠ 0` gives the wrong answer on exactly one random string
(`r = 0`) for every input, and the `∃∀` characterization holds for it. -/
theorem sigma2_iff_flip (hm : 2 ≤ m) (L : X → Prop) (x : X) :
    L x ↔ ∃ t : Fin m → (Fin m → ZMod 2), ∀ y : Fin m → ZMod 2, ∃ i, (L x ↔ y + t i ≠ 0) := by
  classical
  refine sigma2_iff_of_error_le (n := m) (by omega) hm Nat.lt_two_pow_self L
    (fun x r => (L x ↔ r ≠ 0)) (fun x hx => ?_) (fun x hx => ?_) x
  · have : ({r | ¬ (L x ↔ r ≠ 0)} : Finset (Fin m → ZMod 2)) = {0} := by
      ext r
      simp [hx]
    rw [this, card_singleton, one_mul]
  · have : ({r | (L x ↔ r ≠ 0)} : Finset (Fin m → ZMod 2)) = {0} := by
      ext r
      simp [hx]
    rw [this, card_singleton, one_mul]

/-- The same concrete instance for the dual `∀∃` characterization `pi2_iff_of_error_le`. -/
theorem pi2_iff_flip (hm : 2 ≤ m) (L : X → Prop) (x : X) :
    L x ↔ ∀ t : Fin m → (Fin m → ZMod 2), ∃ y : Fin m → ZMod 2, ∀ i, (L x ↔ y + t i ≠ 0) := by
  classical
  refine pi2_iff_of_error_le (n := m) (by omega) hm Nat.lt_two_pow_self L
    (fun x r => (L x ↔ r ≠ 0)) (fun x hx => ?_) (fun x hx => ?_) x
  · have : ({r | ¬ (L x ↔ r ≠ 0)} : Finset (Fin m → ZMod 2)) = {0} := by
      ext r
      simp [hx]
    rw [this, card_singleton, one_mul]
  · have : ({r | (L x ↔ r ≠ 0)} : Finset (Fin m → ZMod 2)) = {0} := by
      ext r
      simp [hx]
    rw [this, card_singleton, one_mul]

end Sigma2

end PvsNP.Derand
