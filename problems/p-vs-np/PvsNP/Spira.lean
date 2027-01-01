import PvsNP.Barrington

/-!
# Spira's theorem: formulas can be balanced

`spira`: a De Morgan formula with `s` literal leaves is equivalent to one of depth at most
`2 k` whenever `s ≤ (3/2) ^ k`, that is, of depth about `3.42 log₂ s`. Polynomial-size
formulas and logarithmic-depth formulas therefore compute the same functions; this class is
`NC¹`.

The proof: find a subformula `G` holding between a third and two thirds of the leaves, write
`F = (G ∧ F₁) ∨ F₀` where `F₁`, `F₀` are `F` with `G` replaced by `true` and `false`, and
recurse on `G`, `F₁`, `F₀`.

`formula_to_program` combines this with Barrington's theorem: a formula with `s ≤ (3/2) ^ k`
leaves has a width-5 permutation program of length `16 ^ k`, polynomial in `s`.
-/

namespace PvsNP.Spira

open PvsNP

variable {n : ℕ}

/-- A formula without literal leaves is constant. -/
theorem const_of_leaves_zero (F : Formula n) (h : F.leaves = 0) : ∃ c, ∀ x, F.eval x = c := by
  induction F with
  | const c => exact ⟨c, fun _ => rfl⟩
  | lit i c => simp [Formula.leaves] at h
  | and A B ihA ihB =>
    simp only [Formula.leaves] at h
    obtain ⟨a, ha⟩ := ihA (by omega)
    obtain ⟨b, hb⟩ := ihB (by omega)
    exact ⟨a && b, fun x => by simp [Formula.eval, ha x, hb x]⟩
  | or A B ihA ihB =>
    simp only [Formula.leaves] at h
    obtain ⟨a, ha⟩ := ihA (by omega)
    obtain ⟨b, hb⟩ := ihB (by omega)
    exact ⟨a || b, fun x => by simp [Formula.eval, ha x, hb x]⟩

/-- A formula with at most one literal leaf is equivalent to a constant or a literal. -/
theorem exists_depth_zero (F : Formula n) (h : F.leaves ≤ 1) :
    ∃ F' : Formula n, F'.depth = 0 ∧ ∀ x, F'.eval x = F.eval x := by
  induction F with
  | const c => exact ⟨.const c, rfl, fun _ => rfl⟩
  | lit i c => exact ⟨.lit i c, rfl, fun _ => rfl⟩
  | and A B ihA ihB =>
    simp only [Formula.leaves] at h
    rcases Nat.eq_zero_or_pos A.leaves with hA | hA
    · obtain ⟨a, ha⟩ := const_of_leaves_zero A hA
      cases a
      · exact ⟨.const false, rfl, fun x => by simp [Formula.eval, ha x]⟩
      · obtain ⟨B', hd, he⟩ := ihB (by omega)
        exact ⟨B', hd, fun x => by simp [Formula.eval, ha x, he x]⟩
    · obtain ⟨b, hb⟩ := const_of_leaves_zero B (by omega)
      cases b
      · exact ⟨.const false, rfl, fun x => by simp [Formula.eval, hb x]⟩
      · obtain ⟨A', hd, he⟩ := ihA (by omega)
        exact ⟨A', hd, fun x => by simp [Formula.eval, hb x, he x]⟩
  | or A B ihA ihB =>
    simp only [Formula.leaves] at h
    rcases Nat.eq_zero_or_pos A.leaves with hA | hA
    · obtain ⟨a, ha⟩ := const_of_leaves_zero A hA
      cases a
      · obtain ⟨B', hd, he⟩ := ihB (by omega)
        exact ⟨B', hd, fun x => by simp [Formula.eval, ha x, he x]⟩
      · exact ⟨.const true, rfl, fun x => by simp [Formula.eval, ha x]⟩
    · obtain ⟨b, hb⟩ := const_of_leaves_zero B (by omega)
      cases b
      · obtain ⟨A', hd, he⟩ := ihA (by omega)
        exact ⟨A', hd, fun x => by simp [Formula.eval, hb x, he x]⟩
      · exact ⟨.const true, rfl, fun x => by simp [Formula.eval, hb x]⟩

/-- **The separator.** A formula with more than `m ≥ 1` leaves contains a subformula `G` with
more than `m / 2` and at most `m` leaves; and `F = (G ∧ F₁) ∨ F₀`, where `F₁` and `F₀` are
`F` with `G` replaced by a constant. -/
theorem exists_split (m : ℕ) (hm : 1 ≤ m) (F : Formula n) (h : m < F.leaves) :
    ∃ G F₀ F₁ : Formula n, G.leaves ≤ m ∧ m < 2 * G.leaves ∧
      F₀.leaves + G.leaves = F.leaves ∧ F₁.leaves + G.leaves = F.leaves ∧
      ∀ x, F.eval x = ((G.eval x && F₁.eval x) || F₀.eval x) := by
  induction F with
  | const c => simp [Formula.leaves] at h
  | lit i c =>
    simp only [Formula.leaves] at h
    omega
  | and A B ihA ihB =>
    simp only [Formula.leaves] at h
    rcases le_total B.leaves A.leaves with hAB | hAB
    · by_cases hA : A.leaves ≤ m
      · refine ⟨A, .and (.const false) B, .and (.const true) B, hA, by omega,
          by simp only [Formula.leaves]; omega, by simp only [Formula.leaves]; omega,
          fun x => ?_⟩
        simp [Formula.eval]
      · obtain ⟨G, A₀, A₁, h1, h2, h3, h4, h5⟩ := ihA (by omega)
        refine ⟨G, .and A₀ B, .and A₁ B, h1, h2, by simp only [Formula.leaves]; omega,
          by simp only [Formula.leaves]; omega, fun x => ?_⟩
        simp only [Formula.eval, h5 x]
        cases G.eval x <;> cases A₁.eval x <;> cases A₀.eval x <;> cases B.eval x <;> rfl
    · by_cases hB : B.leaves ≤ m
      · refine ⟨B, .and A (.const false), .and A (.const true), hB, by omega,
          by simp only [Formula.leaves]; omega, by simp only [Formula.leaves]; omega,
          fun x => ?_⟩
        simp only [Formula.eval]
        cases A.eval x <;> cases B.eval x <;> rfl
      · obtain ⟨G, B₀, B₁, h1, h2, h3, h4, h5⟩ := ihB (by omega)
        refine ⟨G, .and A B₀, .and A B₁, h1, h2, by simp only [Formula.leaves]; omega,
          by simp only [Formula.leaves]; omega, fun x => ?_⟩
        simp only [Formula.eval, h5 x]
        cases G.eval x <;> cases B₁.eval x <;> cases B₀.eval x <;> cases A.eval x <;> rfl
  | or A B ihA ihB =>
    simp only [Formula.leaves] at h
    rcases le_total B.leaves A.leaves with hAB | hAB
    · by_cases hA : A.leaves ≤ m
      · refine ⟨A, .or (.const false) B, .or (.const true) B, hA, by omega,
          by simp only [Formula.leaves]; omega, by simp only [Formula.leaves]; omega,
          fun x => ?_⟩
        simp only [Formula.eval]
        cases A.eval x <;> cases B.eval x <;> rfl
      · obtain ⟨G, A₀, A₁, h1, h2, h3, h4, h5⟩ := ihA (by omega)
        refine ⟨G, .or A₀ B, .or A₁ B, h1, h2, by simp only [Formula.leaves]; omega,
          by simp only [Formula.leaves]; omega, fun x => ?_⟩
        simp only [Formula.eval, h5 x]
        cases G.eval x <;> cases A₁.eval x <;> cases A₀.eval x <;> cases B.eval x <;> rfl
    · by_cases hB : B.leaves ≤ m
      · refine ⟨B, .or A (.const false), .or A (.const true), hB, by omega,
          by simp only [Formula.leaves]; omega, by simp only [Formula.leaves]; omega,
          fun x => ?_⟩
        simp only [Formula.eval]
        cases A.eval x <;> cases B.eval x <;> rfl
      · obtain ⟨G, B₀, B₁, h1, h2, h3, h4, h5⟩ := ihB (by omega)
        refine ⟨G, .or A B₀, .or A B₁, h1, h2, by simp only [Formula.leaves]; omega,
          by simp only [Formula.leaves]; omega, fun x => ?_⟩
        simp only [Formula.eval, h5 x]
        cases G.eval x <;> cases B₁.eval x <;> cases B₀.eval x <;> cases A.eval x <;> rfl

/-- The number of leaves that depth `2 k` can handle: `1, 2, 4, 7, 11, 17, 26, …`. -/
def cap : ℕ → ℕ
  | 0 => 1
  | k + 1 => cap k + cap k / 2 + 1

theorem one_le_cap (k : ℕ) : 1 ≤ cap k := by
  cases k <;> simp [cap]

/-- `cap k ≥ (3/2) ^ k`. -/
theorem three_pow_le (k : ℕ) : 3 ^ k ≤ 2 ^ k * cap k := by
  induction k with
  | zero => simp [cap]
  | succ k ih =>
    have h : 3 * cap k ≤ 2 * cap (k + 1) := by
      simp only [cap]
      omega
    calc 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      _ ≤ 3 * (2 ^ k * cap k) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ k * (3 * cap k) := by ring
      _ ≤ 2 ^ k * (2 * cap (k + 1)) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (k + 1) * cap (k + 1) := by ring

/-- A formula with at most `cap k` leaves is equivalent to one of depth at most `2 k`. -/
theorem balance : ∀ (k : ℕ) (F : Formula n), F.leaves ≤ cap k →
    ∃ F' : Formula n, F'.depth ≤ 2 * k ∧ ∀ x, F'.eval x = F.eval x := by
  intro k
  induction k with
  | zero =>
    intro F h
    obtain ⟨F', hd, he⟩ := exists_depth_zero F (by simpa [cap] using h)
    exact ⟨F', by omega, he⟩
  | succ k ih =>
    intro F h
    by_cases hk : F.leaves ≤ cap k
    · obtain ⟨F', hd, he⟩ := ih F hk
      exact ⟨F', by omega, he⟩
    · obtain ⟨G, F₀, F₁, h1, h2, h3, h4, h5⟩ :=
        exists_split (cap k) (one_le_cap k) F (by omega)
      have hF : F.leaves ≤ cap k + cap k / 2 + 1 := h
      obtain ⟨G', hdG, heG⟩ := ih G h1
      obtain ⟨F₀', hd0, he0⟩ := ih F₀ (by omega)
      obtain ⟨F₁', hd1, he1⟩ := ih F₁ (by omega)
      refine ⟨.or (.and G' F₁') F₀', ?_, fun x => ?_⟩
      · simp only [Formula.depth]
        omega
      · simp only [Formula.eval, heG x, he0 x, he1 x, h5 x]

/-- **Spira's theorem.** A formula with `s` literal leaves, `s ≤ (3/2) ^ k`, is equivalent to
a formula of depth at most `2 k`. -/
theorem spira (F : Formula n) (k : ℕ) (h : 2 ^ k * F.leaves ≤ 3 ^ k) :
    ∃ F' : Formula n, F'.depth ≤ 2 * k ∧ ∀ x, F'.eval x = F.eval x :=
  balance k F (Nat.le_of_mul_le_mul_left (h.trans (three_pow_le k)) (by positivity))

/-- **Small formulas have short width-5 programs.** A formula with `s ≤ (3/2) ^ k` leaves is
computed by a permutation program of length at most `16 ^ k`, which is polynomial in `s`. -/
theorem formula_to_program (hn : 0 < n) (F : Formula n) (k : ℕ)
    (h : 2 ^ k * F.leaves ≤ 3 ^ k) :
    ∃ P : List (Barrington.Instr n), P.length ≤ 16 ^ k ∧
      ∀ x, F.eval x = true ↔ Barrington.run P x 0 = 1 := by
  obtain ⟨F', hd, he⟩ := spira F k h
  obtain ⟨P, hl, hP⟩ := Barrington.prog_of_formula hn F'
  refine ⟨P, hl.trans ?_, fun x => by rw [← he x]; exact hP x⟩
  calc 4 ^ F'.depth ≤ 4 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hd
    _ = 16 ^ k := by rw [pow_mul]; norm_num

end PvsNP.Spira
