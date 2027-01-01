import Mathlib

/-!
# Markov's theorem on negations (lower-bound half)

Draft.
-/

namespace PvsNP.Markov

variable {n : ℕ}

/-- An input: a point of the Boolean cube `{0,1}^n`, ordered pointwise. -/
abbrev Point (n : ℕ) := Fin n → Bool

/-- A Boolean function on `n` inputs. -/
abbrev BFun (n : ℕ) := Point n → Bool

/-- `NProg r L`: the list `L` (newest gate first) is computed by a straight-line program over
inputs, constants, fan-in-2 AND/OR and NOT gates that uses exactly `r` NOT gates. -/
inductive NProg : ℕ → List (BFun n) → Prop
  | nil : NProg 0 []
  | var {r : ℕ} {L : List (BFun n)} (i : Fin n) : NProg r L → NProg r ((fun x => x i) :: L)
  | const {r : ℕ} {L : List (BFun n)} (b : Bool) : NProg r L → NProg r ((fun _ => b) :: L)
  | and {r : ℕ} {L : List (BFun n)} {g h : BFun n} :
      NProg r L → g ∈ L → h ∈ L → NProg r ((fun x => g x && h x) :: L)
  | or {r : ℕ} {L : List (BFun n)} {g h : BFun n} :
      NProg r L → g ∈ L → h ∈ L → NProg r ((fun x => g x || h x) :: L)
  | not {r : ℕ} {L : List (BFun n)} {g : BFun n} :
      NProg r L → g ∈ L → NProg (r + 1) ((fun x => !g x) :: L)

/-- The steps `i < m` of the chain `x` at which some function of `F` drops from true to
false. -/
def decSet (F : List (BFun n)) (x : ℕ → Point n) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => ∃ g ∈ F, g (x i) = true ∧ g (x (i + 1)) = false

/-- The steps `i < m` of the chain `x` at which `g` rises from false to true. -/
def incSet (g : BFun n) (x : ℕ → Point n) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => g (x i) = false ∧ g (x (i + 1)) = true

/-- The steps `i < m` at which the chain `x` moves. -/
def moveSet (x : ℕ → Point n) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => x i ≠ x (i + 1)

/-- Hamming weight: the number of true coordinates. -/
def weight (p : Point n) : ℕ := (Finset.univ.filter fun j => p j = true).card

/-- The decrease of a tuple `F`: the largest number of true-to-false drops (of some component)
along a chain `x 0 ≤ x 1 ≤ ⋯`. -/
noncomputable def decT (F : List (BFun n)) : ℕ :=
  sSup {k | ∃ x : ℕ → Point n, ∃ m, Monotone x ∧ (decSet F x m).card = k}

/-- The decrease of a single function `f`: the decrease of the one-element tuple `[f]`. -/
noncomputable def dec (f : BFun n) : ℕ := decT [f]

/-! ### Basic counting -/

lemma card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ((Finset.range (m + 1)).filter p).card
      = ((Finset.range m).filter p).card + if p m then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

lemma bool_true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  revert h ha; cases a <;> cases b <;> decide

lemma step_le {x : ℕ → Point n} (hx : Monotone x) (i : ℕ) (j : Fin n) :
    x i j ≤ x (i + 1) j := hx (Nat.le_succ i) j

lemma weight_le (p : Point n) : weight p ≤ n := by
  unfold weight
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

lemma weight_mono {p q : Point n} (h : p ≤ q) : weight p ≤ weight q := by
  unfold weight
  apply Finset.card_le_card
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact bool_true_of_le (h j)

lemma weight_lt {p q : Point n} (h : p ≤ q) (hne : p ≠ q) : weight p < weight q := by
  unfold weight
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hpq := h j
    have key : p j = false ∧ q j = true := by
      revert hpq hj; cases p j <;> cases q j <;> simp
    refine ⟨j, ?_, ?_⟩
    · simp [key]
    · simp [key]
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact bool_true_of_le (h j)

lemma card_moveSet_add {x : ℕ → Point n} (hx : Monotone x) (m : ℕ) :
    (moveSet x m).card + weight (x 0) ≤ weight (x m) := by
  induction m with
  | zero => simp [moveSet]
  | succ m ih =>
    unfold moveSet at *
    rw [card_filter_range_succ]
    have hle : x m ≤ x (m + 1) := hx (Nat.le_succ m)
    split_ifs with hne
    · have := weight_lt hle hne; omega
    · have := weight_mono hle; omega

lemma decSet_subset_moveSet (F : List (BFun n)) (x : ℕ → Point n) (m : ℕ) :
    decSet F x m ⊆ moveSet x m := by
  intro i
  simp only [decSet, moveSet, Finset.mem_filter]
  rintro ⟨hi, g, -, h1, h2⟩
  refine ⟨hi, fun he => ?_⟩
  rw [he] at h1; rw [h1] at h2; exact Bool.noConfusion h2

/-- Along any chain, a tuple drops at most `n` times. -/
lemma card_decSet_le_n (F : List (BFun n)) {x : ℕ → Point n} (hx : Monotone x) (m : ℕ) :
    (decSet F x m).card ≤ n := by
  have h1 := Finset.card_le_card (decSet_subset_moveSet F x m)
  have h2 := card_moveSet_add hx m
  have h3 := weight_le (x m)
  omega

/-! ### The decrease as a maximum -/

lemma decT_bdd (F : List (BFun n)) :
    BddAbove {k | ∃ x : ℕ → Point n, ∃ m, Monotone x ∧ (decSet F x m).card = k} := by
  refine ⟨n, ?_⟩
  rintro _ ⟨x, m, hx, rfl⟩
  exact card_decSet_le_n F hx m

lemma decT_nonempty (F : List (BFun n)) :
    {k | ∃ x : ℕ → Point n, ∃ m, Monotone x ∧ (decSet F x m).card = k}.Nonempty :=
  ⟨_, fun _ => fun _ => false, 0, monotone_const, rfl⟩

/-- Every chain gives a lower bound on the decrease. -/
lemma le_decT (F : List (BFun n)) {x : ℕ → Point n} (hx : Monotone x) (m : ℕ) :
    (decSet F x m).card ≤ decT F :=
  le_csSup (decT_bdd F) ⟨x, m, hx, rfl⟩

/-- An upper bound valid along every chain bounds the decrease. -/
lemma decT_le (F : List (BFun n)) {k : ℕ}
    (h : ∀ x : ℕ → Point n, ∀ m, Monotone x → (decSet F x m).card ≤ k) : decT F ≤ k :=
  csSup_le (decT_nonempty F) (by rintro _ ⟨x, m, hx, rfl⟩; exact h x m hx)

/-- The decrease is attained by some chain. -/
lemma exists_decT (F : List (BFun n)) :
    ∃ x : ℕ → Point n, ∃ m, Monotone x ∧ (decSet F x m).card = decT F :=
  Nat.sSup_mem (decT_nonempty F) (decT_bdd F)

/-- The decrease of a tuple is at most `n`. -/
theorem decT_le_n (F : List (BFun n)) : decT F ≤ n :=
  decT_le F fun _ m hx => card_decSet_le_n F hx m

lemma decSet_mono {F G : List (BFun n)} (h : ∀ g ∈ F, g ∈ G) (x : ℕ → Point n) (m : ℕ) :
    decSet F x m ⊆ decSet G x m := by
  intro i
  simp only [decSet, Finset.mem_filter]
  rintro ⟨hi, g, hg, h1, h2⟩
  exact ⟨hi, g, h g hg, h1, h2⟩

/-! ### Markov's lower bound -/

lemma decSet_cons_subset {g : BFun n} {L : List (BFun n)} {x : ℕ → Point n} {m : ℕ}
    (hg : ∀ i, g (x i) = true → g (x (i + 1)) = false →
      ∃ h ∈ L, h (x i) = true ∧ h (x (i + 1)) = false) :
    decSet (g :: L) x m ⊆ decSet L x m := by
  intro i
  simp only [decSet, Finset.mem_filter, List.mem_cons]
  rintro ⟨hi, k, hk, h1, h2⟩
  rcases hk with rfl | hk
  · exact ⟨hi, hg i h1 h2⟩
  · exact ⟨hi, k, hk, h1, h2⟩

lemma decSet_not_subset {g : BFun n} {L : List (BFun n)} (x : ℕ → Point n) (m : ℕ) :
    decSet ((fun y => !g y) :: L) x m ⊆ decSet L x m ∪ incSet g x m := by
  intro i
  simp only [decSet, incSet, Finset.mem_union, Finset.mem_filter, List.mem_cons]
  rintro ⟨hi, k, hk, h1, h2⟩
  rcases hk with rfl | hk
  · right
    exact ⟨hi, by simpa using h1, by simpa using h2⟩
  · exact Or.inl ⟨hi, k, hk, h1, h2⟩

/-- Telescoping: rises minus drops of `g` along a chain is `g (x m) - g (x 0)`. -/
lemma card_incSet_add (g : BFun n) (x : ℕ → Point n) (m : ℕ) :
    (incSet g x m).card + (g (x 0)).toNat = (decSet [g] x m).card + (g (x m)).toNat := by
  induction m with
  | zero => simp [incSet, decSet]
  | succ m ih =>
    unfold incSet decSet at *
    rw [card_filter_range_succ, card_filter_range_succ]
    simp only [List.mem_singleton, exists_eq_left] at *
    revert ih
    cases g (x m) <;> cases g (x (m + 1)) <;> simp <;> omega

/-- Markov's invariant, along one fixed chain: if `NProg r L`, the tuple `L` drops at most
`2^r - 1` times along any chain. -/
theorem card_decSet_add_one_le {r : ℕ} {L : List (BFun n)} (hL : NProg r L)
    {x : ℕ → Point n} (hx : Monotone x) (m : ℕ) : (decSet L x m).card + 1 ≤ 2 ^ r := by
  induction hL with
  | nil => simp [decSet]
  | var i _ ih =>
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card (decSet_cons_subset ?_)) 1) ih
    intro k h1 h2
    have := bool_true_of_le (step_le hx k i) h1
    rw [this] at h2; exact absurd h2 (by decide)
  | const b _ ih =>
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card (decSet_cons_subset ?_)) 1) ih
    intro k h1 h2
    rw [h1] at h2; exact absurd h2 (by decide)
  | @and r L g h _ hg hh ih =>
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card (decSet_cons_subset ?_)) 1) ih
    intro k h1 h2
    simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at h1 h2
    rcases h2 with h2 | h2
    · exact ⟨g, hg, h1.1, h2⟩
    · exact ⟨h, hh, h1.2, h2⟩
  | @or r L g h _ hg hh ih =>
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card (decSet_cons_subset ?_)) 1) ih
    intro k h1 h2
    simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h2
    rcases h1 with h1 | h1
    · exact ⟨g, hg, h1, h2.1⟩
    · exact ⟨h, hh, h1, h2.2⟩
  | @not r L g _ hg ih =>
    have h1 := Finset.card_le_card (decSet_not_subset (g := g) (L := L) x m)
    have h2 := Finset.card_union_le (decSet L x m) (incSet g x m)
    have h3 := card_incSet_add g x m
    have h4 := Finset.card_le_card
      (decSet_mono (F := [g]) (G := L) (by simpa using hg) x m)
    have h5 : (g (x 0)).toNat ≤ 1 := Bool.toNat_le _
    have h6 : (g (x m)).toNat ≤ 1 := Bool.toNat_le _
    rw [pow_succ]
    omega

/-- **Markov's theorem (lower-bound half), tuple form.** If `L` is computed with `r` NOT gates,
then every sub-tuple `F` of `L` has decrease at most `2^r - 1`. -/
theorem markov_tuple {r : ℕ} {L F : List (BFun n)} (hL : NProg r L) (hF : ∀ g ∈ F, g ∈ L) :
    decT F + 1 ≤ 2 ^ r := by
  obtain ⟨x, m, hx, hxm⟩ := exists_decT F
  rw [← hxm]
  exact le_trans (Nat.add_le_add_right (Finset.card_le_card (decSet_mono hF x m)) 1)
    (card_decSet_add_one_le hL hx m)

/-- **Markov's theorem (lower-bound half).** A function computed with `r` NOT gates has
decrease at most `2^r - 1`. -/
theorem markov {r : ℕ} {L : List (BFun n)} {f : BFun n} (hL : NProg r L) (hf : f ∈ L) :
    dec f + 1 ≤ 2 ^ r :=
  markov_tuple hL (by simpa using hf)

end PvsNP.Markov
