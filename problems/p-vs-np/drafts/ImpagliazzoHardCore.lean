import Mathlib

/-!
# Impagliazzo's hard-core lemma, finite counting form

Let `X` be a finite set of inputs, `f : X → Bool` a target function and `𝒞 : Set (X → Bool)`
an arbitrary class of functions. A *measure* is a weight `μ x ∈ [0, 1]` on every input; its
density is `(∑ μ) / |X|`. The advantage of `g` on `μ` is `adv f g μ = ∑ x, μ x * (±1)`, with
`+1` where `g x = f x` and `-1` elsewhere.

Main results (namespace `PvsNP.HardCoreLemma`):

* `pot_add_le`, `potential_cons_le`: the one-step potential inequality.
* `exists_low_density`: termination of boosting.
* `exists_majority` (boosting theorem): if `0 < ε`, `0 < δ` and on every measure of density at
  least `δ` some member of `𝒞` has advantage at least `ε` (`WeakLearnable`), then there is a
  list of at most `1 / (ε δ) ^ 2` functions from `𝒞` whose majority vote `maj` agrees with
  `f` on more than `(1 - δ) |X|` inputs.
* `exists_hardCore` (the hard-core lemma proper, the contrapositive): if every such majority
  agrees with `f` on at most `(1 - δ) |X|` inputs, there is a measure of density at least `δ`
  on which every member of `𝒞` has advantage less than `ε` (`IsHardCore`).
* `isHardCore_setMeasure_iff`, `eq_setMeasure_of_zero_one`: `{0,1}`-valued measures are sets,
  and what a hard-core set means in counting terms.
* Sanity checks: `weakLearnable_of_mem` (the weak-learner hypothesis holds when `f ∈ 𝒞`) and
  `exists_hardCore_id_const` (the hardness hypothesis holds for the identity on `Bool`
  against constant functions).

Proof idea (boosting). Keep a list of votes with margins `m x = #right - #wrong` and use the
measure `μ x = cap γ (m x)`, with `γ = ε δ`: `1` for `m ≤ 0`, then linear down to `0` at
`m = 1 / γ`. If `μ` has density below `δ`, all inputs with `m ≤ 0` (weight `1`) number fewer
than `δ |X|`, so the majority is right elsewhere. Otherwise add a vote `g` with advantage
`≥ ε` on `μ`. The potential `∑ x, pot γ (m x)` (with `pot` a piecewise-quadratic function
whose slope is `-2 γ cap γ`) starts at `|X|`, stays `≥ 0`, and drops by at least
`2 γ ε δ |X| - γ ^ 2 |X| = (ε δ) ^ 2 |X|` per round, so there are at most `1 / (ε δ) ^ 2`
rounds.

Not proved here: the version with a hard-core *set* of size `δ |X|` obtained from a measure
by random sampling, and any circuit-size statement (the overhead of a majority gate,
applications such as Yao's XOR lemma). The statement is purely combinatorial, for an
arbitrary class `𝒞`; it says nothing about P versus NP.
-/

open Finset

namespace PvsNP.HardCoreLemma

variable {X : Type*}

/-! ## Correctness signs, margins and majority votes -/

/-- The `±1` value of a bit. -/
def pm (b : Bool) : ℝ := if b then 1 else -1

/-- `corr f g x` is `1` when `g` agrees with `f` at `x` and `-1` otherwise. -/
def corr (f g : X → Bool) (x : X) : ℝ := if g x = f x then 1 else -1

/-- `corr f g x` is the product of the `±1` values of `f x` and `g x`. -/
theorem corr_eq_pm_mul (f g : X → Bool) (x : X) : corr f g x = pm (f x) * pm (g x) := by
  unfold corr pm
  cases f x <;> cases g x <;> simp

/-- A function is always correct about itself. -/
theorem corr_self (f : X → Bool) (x : X) : corr f f x = 1 := by
  simp [corr]

/-- `corr` takes the values `1` and `-1`. -/
theorem corr_eq_or (f g : X → Bool) (x : X) : corr f g x = 1 ∨ corr f g x = -1 := by
  unfold corr
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The square of `corr` is `1`. -/
theorem corr_sq (f g : X → Bool) (x : X) : corr f g x ^ 2 = 1 := by
  rcases corr_eq_or f g x with h | h <;> norm_num [h]

/-- `corr` is at most `1`. -/
theorem corr_le_one (f g : X → Bool) (x : X) : corr f g x ≤ 1 := by
  rcases corr_eq_or f g x with h | h <;> norm_num [h]

/-- The margin of the votes `gs` at `x`: the number of correct votes minus the number of
wrong votes. -/
def margin (f : X → Bool) (gs : List (X → Bool)) (x : X) : ℝ :=
  (gs.map fun g => corr f g x).sum

/-- The margin of no votes is `0`. -/
theorem margin_nil (f : X → Bool) (x : X) : margin f [] x = 0 := rfl

/-- One more vote changes the margin by `±1`. -/
theorem margin_cons (f g : X → Bool) (gs : List (X → Bool)) (x : X) :
    margin f (g :: gs) x = corr f g x + margin f gs x := by
  simp [margin]

/-- The margin is twice the number of correct votes minus the number of votes. -/
theorem margin_eq_count (f : X → Bool) (gs : List (X → Bool)) (x : X) :
    margin f gs x = 2 * (gs.countP fun g => decide (g x = f x)) - gs.length := by
  induction gs with
  | nil => simp [margin]
  | cons g gs ih =>
    rw [margin_cons, ih, List.countP_cons, List.length_cons]
    by_cases h : g x = f x
    · simp [corr, h]
      ring
    · simp [corr, h]
      ring

/-- The majority vote: `true` when more than half of the votes are `true`. -/
def maj (gs : List (X → Bool)) (x : X) : Bool :=
  decide (gs.length < 2 * gs.countP fun g => g x)

/-- **A positive margin means that the majority vote is correct.** -/
theorem maj_eq_of_margin_pos {f : X → Bool} {gs : List (X → Bool)} {x : X}
    (h : 0 < margin f gs x) : maj gs x = f x := by
  rw [margin_eq_count] at h
  have h' : gs.length < 2 * gs.countP fun g => decide (g x = f x) := by
    exact_mod_cast (by linarith : (gs.length : ℝ) < 2 * (gs.countP fun g => decide (g x = f x)))
  cases hf : f x with
  | true =>
    have : (gs.countP fun g => decide (g x = f x)) = gs.countP fun g => g x :=
      List.countP_congr fun g _ => by simp [hf]
    rw [this] at h'
    simp [maj, h']
  | false =>
    have h1 := List.length_eq_countP_add_countP (fun g : X → Bool => g x) (l := gs)
    have h2 : (gs.countP fun g => decide (g x = f x)) = gs.countP fun g => decide ¬(g x = true) :=
      List.countP_congr fun g _ => by simp [hf]
    rw [h2] at h'
    simp only [maj, decide_eq_false_iff_not, not_lt]
    omega

/-! ## Measures, advantage, weak learners and hard-core measures -/

/-- A measure on `X`: a weight in `[0, 1]` for every input. -/
def IsMeasure (μ : X → ℝ) : Prop := ∀ x, 0 ≤ μ x ∧ μ x ≤ 1

section Fintype

variable [Fintype X]

/-- The advantage of `g` on the measure `μ`, not normalized: the weight of the inputs where
`g` agrees with `f` minus the weight of the inputs where it does not. -/
def adv (f g : X → Bool) (μ : X → ℝ) : ℝ := ∑ x, μ x * corr f g x

/-- `WeakLearnable 𝒞 f ε δ`: on every measure of density at least `δ` some member of `𝒞` has
advantage at least `ε` (normalized by the total weight of the measure). -/
def WeakLearnable (𝒞 : Set (X → Bool)) (f : X → Bool) (ε δ : ℝ) : Prop :=
  ∀ μ : X → ℝ, IsMeasure μ → δ * Fintype.card X ≤ ∑ x, μ x →
    ∃ g ∈ 𝒞, ε * ∑ x, μ x ≤ adv f g μ

/-- `IsHardCore 𝒞 f ε δ μ`: `μ` is a measure of density at least `δ` on which every member
of `𝒞` has advantage less than `ε`. -/
def IsHardCore (𝒞 : Set (X → Bool)) (f : X → Bool) (ε δ : ℝ) (μ : X → ℝ) : Prop :=
  IsMeasure μ ∧ δ * Fintype.card X ≤ ∑ x, μ x ∧ ∀ g ∈ 𝒞, adv f g μ < ε * ∑ x, μ x

/-- There is a hard-core measure exactly when the weak-learner hypothesis fails. -/
theorem not_weakLearnable_iff (𝒞 : Set (X → Bool)) (f : X → Bool) (ε δ : ℝ) :
    ¬ WeakLearnable 𝒞 f ε δ ↔ ∃ μ, IsHardCore 𝒞 f ε δ μ := by
  unfold WeakLearnable IsHardCore
  push Not
  exact ⟨fun ⟨μ, h1, h2, h3⟩ => ⟨μ, h1, h2, h3⟩, fun ⟨μ, h1, h2, h3⟩ => ⟨μ, h1, h2, h3⟩⟩

end Fintype

/-! ## The cap function and the potential -/

/-- The weight given to an input with margin `u`: `1` for `u ≤ 0`, decreasing linearly with
slope `γ` to `0` at `u = 1 / γ`, and `0` from there on. -/
noncomputable def cap (γ u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if γ * u ≤ 1 then 1 - γ * u else 0

/-- The potential of an input with margin `u`: `1 - 2 γ u` for `u ≤ 0`, `(1 - γ u) ^ 2` for
`0 ≤ u ≤ 1 / γ`, and `0` from there on.  (It is `2 γ` times the area under `cap γ` to the
right of `u`; this description is not used.) -/
noncomputable def pot (γ u : ℝ) : ℝ :=
  if u ≤ 0 then 1 - 2 * γ * u else if γ * u ≤ 1 then (1 - γ * u) ^ 2 else 0

/-- The cap is `1` on nonpositive margins. -/
theorem cap_of_nonpos (γ : ℝ) {u : ℝ} (hu : u ≤ 0) : cap γ u = 1 := by
  simp [cap, hu]

/-- The cap is nonnegative. -/
theorem cap_nonneg (γ u : ℝ) : 0 ≤ cap γ u := by
  unfold cap
  split_ifs <;> linarith

/-- The cap is at most `1`. -/
theorem cap_le_one {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : cap γ u ≤ 1 := by
  unfold cap
  split_ifs with h1 h2
  · exact le_rfl
  · have := mul_nonneg hγ (le_of_not_ge h1)
    linarith
  · exact zero_le_one

/-- The cap of the margins is a measure. -/
theorem isMeasure_cap {γ : ℝ} (hγ : 0 ≤ γ) (m : X → ℝ) : IsMeasure fun x => cap γ (m x) :=
  fun x => ⟨cap_nonneg γ (m x), cap_le_one hγ (m x)⟩

/-- The potential at margin `0` is `1`. -/
theorem pot_zero (γ : ℝ) : pot γ 0 = 1 := by
  simp [pot]

/-- The potential is nonnegative. -/
theorem pot_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : 0 ≤ pot γ u := by
  unfold pot
  split_ifs with h1 h2
  · have := mul_nonneg hγ (neg_nonneg.2 h1)
    linarith
  · exact sq_nonneg _
  · exact le_rfl

/-- The potential is below the parabola `(1 - γ u) ^ 2` everywhere. -/
theorem pot_le_sq (γ u : ℝ) : pot γ u ≤ (1 - γ * u) ^ 2 := by
  unfold pot
  split_ifs with h1 h2
  · nlinarith [sq_nonneg (γ * u)]
  · exact le_rfl
  · exact sq_nonneg _

/-- **The potential has curvature at most `2 γ ^ 2`**: it lies below the parabola that
touches it at `u` with slope `-2 γ * cap γ u`. -/
theorem pot_le_quadratic {γ : ℝ} (hγ : 0 ≤ γ) (u v : ℝ) :
    pot γ v ≤ pot γ u - 2 * γ * cap γ u * (v - u) + γ ^ 2 * (v - u) ^ 2 := by
  have hsq := pot_le_sq γ v
  by_cases hu : u ≤ 0
  · have h1 : pot γ u = 1 - 2 * γ * u := by simp [pot, hu]
    rw [h1, cap_of_nonpos γ hu]
    by_cases hv : v ≤ 0
    · have h2 : pot γ v = 1 - 2 * γ * v := by simp [pot, hv]
      rw [h2]
      nlinarith [sq_nonneg (γ * (v - u))]
    · have hv' : 0 ≤ v := le_of_not_ge hv
      have h3 : 0 ≤ γ ^ 2 * ((-u) * (2 * v - u)) :=
        mul_nonneg (sq_nonneg γ) (mul_nonneg (neg_nonneg.2 hu) (by linarith))
      nlinarith
  · by_cases hu' : γ * u ≤ 1
    · have h1 : pot γ u = (1 - γ * u) ^ 2 := by simp [pot, hu, hu']
      have h2 : cap γ u = 1 - γ * u := by simp [cap, hu, hu']
      rw [h1, h2]
      have h3 : (1 - γ * u) ^ 2 - 2 * γ * (1 - γ * u) * (v - u) + γ ^ 2 * (v - u) ^ 2 =
          (1 - γ * v) ^ 2 := by ring
      rw [h3]
      exact hsq
    · have h1 : pot γ u = 0 := by simp [pot, hu, hu']
      have h2 : cap γ u = 0 := by simp [cap, hu, hu']
      rw [h1, h2]
      by_cases hv' : γ * v ≤ 1
      · have h3 : 0 ≤ (γ * u - 1) * ((γ * u - 1) + 2 * (1 - γ * v)) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have hv : ¬ v ≤ 0 := fun hv => hv' (by nlinarith)
        have h3 : pot γ v = 0 := by simp [pot, hv, hv']
        rw [h3]
        nlinarith [sq_nonneg (γ * (v - u))]

/-- **One-step potential inequality.** A vote `c = ±1` changes the potential of an input with
margin `u` by at most `-2 γ * cap γ u * c + γ ^ 2`. -/
theorem pot_add_le {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) {c : ℝ} (hc : c ^ 2 = 1) :
    pot γ (c + u) ≤ pot γ u - 2 * γ * cap γ u * c + γ ^ 2 := by
  have h := pot_le_quadratic hγ u (c + u)
  have h1 : c + u - u = c := by ring
  rw [h1, hc] at h
  linarith

/-! ## Boosting -/

section Boosting

variable [Fintype X]

/-- The potential of a list of votes: the sum of the potentials of the margins. -/
noncomputable def potential (γ : ℝ) (f : X → Bool) (gs : List (X → Bool)) : ℝ :=
  ∑ x, pot γ (margin f gs x)

/-- The potential of no votes is the number of inputs. -/
theorem potential_nil (γ : ℝ) (f : X → Bool) : potential γ f [] = Fintype.card X := by
  simp [potential, margin_nil, pot_zero]

/-- The potential is nonnegative. -/
theorem potential_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (f : X → Bool) (gs : List (X → Bool)) :
    0 ≤ potential γ f gs :=
  sum_nonneg fun _ _ => pot_nonneg hγ _

/-- **One-step potential inequality, summed.** A new vote `g` lowers the potential by `2 γ`
times its advantage on the measure `cap γ ∘ margin`, up to the error `γ ^ 2 * |X|`. -/
theorem potential_cons_le {γ : ℝ} (hγ : 0 ≤ γ) (f g : X → Bool) (gs : List (X → Bool)) :
    potential γ f (g :: gs) ≤
      potential γ f gs - 2 * γ * adv f g (fun x => cap γ (margin f gs x)) +
        γ ^ 2 * Fintype.card X := by
  unfold potential adv
  calc ∑ x, pot γ (margin f (g :: gs) x)
      ≤ ∑ x, (pot γ (margin f gs x) - 2 * γ * (cap γ (margin f gs x) * corr f g x) +
          γ ^ 2) := sum_le_sum fun x _ => by
        rw [margin_cons]
        have := pot_add_le hγ (margin f gs x) (corr_sq f g x)
        linarith
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        ring

variable {𝒞 : Set (X → Bool)} {f : X → Bool} {ε δ : ℝ}

/-- **Invariant of the boosting process.** After `T` rounds, either an earlier round has
produced votes whose measure has density below `δ`, or there are `T` votes from `𝒞` whose
potential is at most `(1 - T * (ε δ) ^ 2) * |X|`. -/
theorem boost_invariant (hε : 0 < ε) (hδ : 0 < δ) (h : WeakLearnable 𝒞 f ε δ) (T : ℕ) :
    (∃ gs : List (X → Bool), (∀ g ∈ gs, g ∈ 𝒞) ∧ gs.length < T ∧
        ∑ x, cap (ε * δ) (margin f gs x) < δ * Fintype.card X) ∨
      ∃ gs : List (X → Bool), (∀ g ∈ gs, g ∈ 𝒞) ∧ gs.length = T ∧
        potential (ε * δ) f gs ≤ (1 - T * (ε * δ) ^ 2) * Fintype.card X := by
  have hγ : 0 ≤ ε * δ := (mul_pos hε hδ).le
  induction T with
  | zero => exact Or.inr ⟨[], by simp, rfl, by simp [potential_nil]⟩
  | succ T ih =>
    rcases ih with ⟨gs, hgs, hlen, hlow⟩ | ⟨gs, hgs, hlen, hpot⟩
    · exact Or.inl ⟨gs, hgs, Nat.lt_succ_of_lt hlen, hlow⟩
    · by_cases hlow : ∑ x, cap (ε * δ) (margin f gs x) < δ * Fintype.card X
      · exact Or.inl ⟨gs, hgs, by omega, hlow⟩
      · obtain ⟨g, hg, hadv⟩ := h (fun x => cap (ε * δ) (margin f gs x))
          (isMeasure_cap hγ _) (le_of_not_gt hlow)
        refine Or.inr ⟨g :: gs, ?_, by simp [hlen], ?_⟩
        · intro g' hg'
          rcases List.mem_cons.1 hg' with rfl | hg'
          · exact hg
          · exact hgs g' hg'
        · have h1 := potential_cons_le hγ f g gs
          have h2 : ε * (δ * Fintype.card X) ≤
              adv f g (fun x => cap (ε * δ) (margin f gs x)) :=
            (mul_le_mul_of_nonneg_left (le_of_not_gt hlow) hε.le).trans hadv
          have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (ε * δ))
          push_cast
          nlinarith

/-- **Termination.** Under the weak-learner hypothesis there are at most `1 / (ε δ) ^ 2`
votes from `𝒞` whose measure `cap (ε δ) ∘ margin` has density below `δ`. -/
theorem exists_low_density [Nonempty X] (hε : 0 < ε) (hδ : 0 < δ)
    (h : WeakLearnable 𝒞 f ε δ) :
    ∃ gs : List (X → Bool), (∀ g ∈ gs, g ∈ 𝒞) ∧ (gs.length : ℝ) * (ε * δ) ^ 2 ≤ 1 ∧
      ∑ x, cap (ε * δ) (margin f gs x) < δ * Fintype.card X := by
  have hγ : 0 < ε * δ := mul_pos hε hδ
  have hγ2 : 0 < (ε * δ) ^ 2 := pow_pos hγ 2
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  obtain ⟨T, hT, hTdef⟩ : ∃ T : ℕ, 1 / (ε * δ) ^ 2 < (T : ℝ) ∧
      T = ⌊1 / (ε * δ) ^ 2⌋₊ + 1 :=
    ⟨_, by push_cast; exact Nat.lt_floor_add_one _, rfl⟩
  rcases boost_invariant hε hδ h T with ⟨gs, hgs, hlen, hlow⟩ | ⟨gs, hgs, -, hpot⟩
  · refine ⟨gs, hgs, ?_, hlow⟩
    have h0 : gs.length ≤ ⌊1 / (ε * δ) ^ 2⌋₊ := by omega
    have h1 : (gs.length : ℝ) ≤ ⌊1 / (ε * δ) ^ 2⌋₊ := by exact_mod_cast h0
    have h2 : (gs.length : ℝ) ≤ 1 / (ε * δ) ^ 2 := h1.trans (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ hγ2] at h2
  · exfalso
    have h1 := potential_nonneg hγ.le f gs
    rw [div_lt_iff₀ hγ2] at hT
    have h2 : (1 - (T : ℝ) * (ε * δ) ^ 2) * Fintype.card X < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hN
    linarith

/-- **Boosting theorem (margin form).** Under the weak-learner hypothesis there are at most
`1 / (ε δ) ^ 2` functions from `𝒞` such that on more than `(1 - δ) |X|` inputs strictly more
of them are right than wrong. -/
theorem exists_margin_pos [Nonempty X] (hε : 0 < ε) (hδ : 0 < δ)
    (h : WeakLearnable 𝒞 f ε δ) :
    ∃ gs : List (X → Bool), (∀ g ∈ gs, g ∈ 𝒞) ∧ (gs.length : ℝ) * (ε * δ) ^ 2 ≤ 1 ∧
      (1 - δ) * Fintype.card X < (#{x | 0 < margin f gs x} : ℝ) := by
  obtain ⟨gs, hgs, hlen, hlow⟩ := exists_low_density hε hδ h
  refine ⟨gs, hgs, hlen, ?_⟩
  have h1 : (#{x | ¬ 0 < margin f gs x} : ℝ) ≤ ∑ x, cap (ε * δ) (margin f gs x) := by
    calc (#{x | ¬ 0 < margin f gs x} : ℝ)
        = ∑ x ∈ {x | ¬ 0 < margin f gs x}, cap (ε * δ) (margin f gs x) := by
          rw [card_eq_sum_ones, Nat.cast_sum]
          exact sum_congr rfl fun x hx => by
            rw [cap_of_nonpos _ (not_lt.1 (mem_filter.1 hx).2)]
            norm_num
      _ ≤ ∑ x, cap (ε * δ) (margin f gs x) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => cap_nonneg _ _
  have h2 : (#{x | 0 < margin f gs x} : ℝ) + (#{x | ¬ 0 < margin f gs x} : ℝ) =
      Fintype.card X := by
    exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset X))
      (fun x => 0 < margin f gs x)
  linarith

/-- **Boosting theorem (Impagliazzo).** Let `0 < ε` and `0 < δ`, and suppose that on every
measure of density at least `δ` some member of `𝒞` has advantage at least `ε`.  Then there
are at most `1 / (ε δ) ^ 2` functions from `𝒞` whose majority vote agrees with `f` on more
than `(1 - δ) |X|` inputs. -/
theorem exists_majority [Nonempty X] (hε : 0 < ε) (hδ : 0 < δ)
    (h : WeakLearnable 𝒞 f ε δ) :
    ∃ gs : List (X → Bool), (∀ g ∈ gs, g ∈ 𝒞) ∧ (gs.length : ℝ) * (ε * δ) ^ 2 ≤ 1 ∧
      (1 - δ) * Fintype.card X < (#{x | maj gs x = f x} : ℝ) := by
  obtain ⟨gs, hgs, hlen, hcount⟩ := exists_margin_pos hε hδ h
  refine ⟨gs, hgs, hlen, hcount.trans_le ?_⟩
  exact_mod_cast card_le_card fun x hx =>
    mem_filter.2 ⟨mem_univ x, maj_eq_of_margin_pos (mem_filter.1 hx).2⟩

/-- **Hard-core lemma (Impagliazzo).** Let `0 < ε` and `0 < δ`, and suppose that `f` is
`δ`-hard for majorities of at most `1 / (ε δ) ^ 2` functions from `𝒞`: every such majority
agrees with `f` on at most `(1 - δ) |X|` inputs.  Then there is a hard-core measure: a
measure of density at least `δ` on which every member of `𝒞` has advantage less than `ε`. -/
theorem exists_hardCore [Nonempty X] (hε : 0 < ε) (hδ : 0 < δ)
    (hhard : ∀ gs : List (X → Bool), (∀ g ∈ gs, g ∈ 𝒞) → (gs.length : ℝ) * (ε * δ) ^ 2 ≤ 1 →
      (#{x | maj gs x = f x} : ℝ) ≤ (1 - δ) * Fintype.card X) :
    ∃ μ : X → ℝ, IsHardCore 𝒞 f ε δ μ := by
  rw [← not_weakLearnable_iff]
  intro h
  obtain ⟨gs, hgs, hlen, hcount⟩ := exists_majority hε hδ h
  exact absurd (hhard gs hgs hlen) (not_le.2 hcount)

end Boosting

/-! ## `{0,1}`-valued measures are sets -/

section Sets

variable [Fintype X] [DecidableEq X]

/-- The `{0,1}`-valued measure of a set `S` of inputs. -/
def setMeasure (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

/-- The measure of a set is a measure. -/
theorem isMeasure_setMeasure (S : Finset X) : IsMeasure (setMeasure S) := fun x => by
  unfold setMeasure
  split_ifs <;> norm_num

/-- The total weight of the measure of a set is its size. -/
theorem sum_setMeasure (S : Finset X) : ∑ x, setMeasure S x = #S := by
  simp [setMeasure]

/-- The advantage of `g` on the measure of a set `S`: the number of inputs of `S` on which `g`
agrees with `f`, minus the number on which it disagrees. -/
theorem adv_setMeasure (f g : X → Bool) (S : Finset X) :
    adv f g (setMeasure S) = #{x ∈ S | g x = f x} - #{x ∈ S | ¬ g x = f x} := by
  unfold adv setMeasure corr
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, sum_ite, sum_const, sum_const, filter_filter, filter_filter]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  have h1 : ({x | x ∈ S ∧ g x = f x} : Finset X) = {x ∈ S | g x = f x} := by
    ext x; simp
  have h2 : ({x | x ∈ S ∧ ¬ g x = f x} : Finset X) = {x ∈ S | ¬ g x = f x} := by
    ext x; simp
  rw [h1, h2]
  ring

/-- Every `{0,1}`-valued measure is the measure of a set. -/
theorem eq_setMeasure_of_zero_one {μ : X → ℝ} (h : ∀ x, μ x = 0 ∨ μ x = 1) :
    μ = setMeasure {x | μ x = 1} := by
  funext x
  rcases h x with hx | hx <;> simp [setMeasure, hx]

/-- **Hard-core sets.** The measure of a set `S` is hard-core exactly when `S` has at least
`δ |X|` elements and every member of `𝒞` is right on `S` at most `ε |S|` more often than it
is wrong. -/
theorem isHardCore_setMeasure_iff (𝒞 : Set (X → Bool)) (f : X → Bool) (ε δ : ℝ)
    (S : Finset X) :
    IsHardCore 𝒞 f ε δ (setMeasure S) ↔
      δ * Fintype.card X ≤ #S ∧
        ∀ g ∈ 𝒞, (#{x ∈ S | g x = f x} : ℝ) - #{x ∈ S | ¬ g x = f x} < ε * #S := by
  simp only [IsHardCore, sum_setMeasure, adv_setMeasure, isMeasure_setMeasure, true_and]

end Sets

/-! ## Sanity checks: the hypotheses are satisfiable -/

section Sanity

variable [Fintype X]

/-- If `f` itself is in the class, the weak-learner hypothesis holds for every `ε ≤ 1`. -/
theorem weakLearnable_of_mem {𝒞 : Set (X → Bool)} {f : X → Bool} (hf : f ∈ 𝒞) {ε : ℝ}
    (hε : ε ≤ 1) (δ : ℝ) : WeakLearnable 𝒞 f ε δ := by
  intro μ hμ _
  refine ⟨f, hf, ?_⟩
  have h1 : adv f f μ = ∑ x, μ x := by simp [adv, corr_self]
  have h2 : 0 ≤ ∑ x, μ x := sum_nonneg fun x _ => (hμ x).1
  rw [h1]
  nlinarith

/-- The boosting theorem applies: with `f ∈ 𝒞` and `ε = δ = 1 / 2` it yields at most `16`
functions whose majority is right on more than half of the inputs. -/
example [Nonempty X] (f : X → Bool) :
    ∃ gs : List (X → Bool), (∀ g ∈ gs, g ∈ ({f} : Set (X → Bool))) ∧
      (gs.length : ℝ) * (1 / 2 * (1 / 2)) ^ 2 ≤ 1 ∧
      (1 - 1 / 2) * Fintype.card X < (#{x | maj gs x = f x} : ℝ) :=
  exists_majority (by norm_num) (by norm_num)
    (weakLearnable_of_mem (Set.mem_singleton f) (by norm_num) _)

/-- The class of constant functions on `Bool`. -/
def constClass : Set (Bool → Bool) := {g | ∀ x y, g x = g y}

/-- A majority of constant functions is constant. -/
theorem maj_of_const {gs : List (Bool → Bool)} (h : ∀ g ∈ gs, g ∈ constClass) (x y : Bool) :
    maj gs x = maj gs y := by
  have : (gs.countP fun g => g x) = gs.countP fun g => g y :=
    List.countP_congr fun g hg => by rw [h g hg x y]
  simp only [maj, this]

/-- A majority of constant functions agrees with the identity on at most one input. -/
theorem card_maj_eq_id_le {gs : List (Bool → Bool)} (h : ∀ g ∈ gs, g ∈ constClass) :
    #{x | maj gs x = id x} ≤ 1 := by
  calc #{x | maj gs x = id x} ≤ #({maj gs true} : Finset Bool) :=
        card_le_card fun x hx => by
          have hx' : maj gs x = x := (mem_filter.1 hx).2
          rw [mem_singleton, ← hx', maj_of_const h x true]
    _ = 1 := card_singleton _

/-- **The hard-core lemma applies nontrivially.** For the identity on `Bool` and the class of
constant functions, the hardness hypothesis of `exists_hardCore` holds for every `δ ≤ 1 / 2`,
so there is a hard-core measure of density at least `δ` for every `ε > 0`. -/
theorem exists_hardCore_id_const {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ μ : Bool → ℝ, IsHardCore constClass id ε δ μ :=
  exists_hardCore hε hδ fun gs hgs _ => by
    have h1 : (#{x | maj gs x = id x} : ℝ) ≤ 1 := by exact_mod_cast card_maj_eq_id_le hgs
    rw [Fintype.card_bool]
    push_cast
    linarith

end Sanity

end PvsNP.HardCoreLemma
