import PvsNP.Comm

/-!
# Communication complexity: `P = NP ∩ coNP`, and `NP ≠ coNP`

A *cover* of the inputs where `f` takes the value `b` by rectangles on which `f` is `b` is a
nondeterministic protocol: a prover names a rectangle, Alice and Bob each check their side.
The logarithm of the number of rectangles is the nondeterministic cost.

* `aho_ullman_yannakakis`: if the `false` inputs are covered by fewer than `2 ^ k` rectangles
  and the `true` inputs by fewer than `2 ^ m`, there is a deterministic protocol for `f`
  exchanging at most `2 * m * k` bits. Deterministic cost is at most twice the product of the
  two nondeterministic costs: in this model `P = NP ∩ coNP`.
* `neq_zero_cover`: every cover of the `false` inputs of "the strings differ" needs `2 ^ n`
  rectangles, while `2 n` rectangles cover its `true` inputs (`Comm.neq_cover`): in this model
  `NP ≠ coNP`.

`Query/Certificates.lean` proves the same two statements for decision trees.
-/

namespace PvsNP.Comm

open Classical

variable {X Y Z : Type}

/-- The rectangles `A j × B j` cover the inputs where `f` is `b`, and `f` is `b` on each. -/
def CoverOf (f : X → Y → Z) (b : Z) {ι : Type} (A : ι → X → Prop) (B : ι → Y → Prop) : Prop :=
  (∀ j x y, A j x → B j y → f x y = b) ∧ ∀ x y, f x y = b → ∃ j, A j x ∧ B j y

theorem cover_iff_coverOf (f : X → Y → Bool) {ι : Type} (A : ι → X → Prop)
    (B : ι → Y → Prop) : Cover f A B ↔ CoverOf f true A B := Iff.rfl

/-- **Fooling sets bound covers too.** Two members of a fooling set cannot lie in the same
rectangle of a cover. -/
theorem fooling_le_cover (f : X → Y → Z) (b : Z) (S : Finset (X × Y)) (hS : Fooling f b S)
    {ι : Type} [Fintype ι] (A : ι → X → Prop) (B : ι → Y → Prop) (hc : CoverOf f b A B) :
    S.card ≤ Fintype.card ι := by
  have hex : ∀ s : S, ∃ j, A j s.1.1 ∧ B j s.1.2 := fun s => hc.2 _ _ (hS.1 s.1 s.2)
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro s t hst
    by_contra hne
    have hne' : s.1 ≠ t.1 := fun e => hne (Subtype.ext e)
    refine hS.2 s.1 s.2 t.1 t.2 hne' ⟨hc.1 (g s) _ _ (hg s).1 ?_, hc.1 (g s) _ _ ?_ (hg s).2⟩
    · rw [hst]
      exact (hg t).2
    · rw [hst]
      exact (hg t).1
  simpa using Fintype.card_le_of_injective g hinj

/-- **`NP ≠ coNP` for communication.** Covering the pairs of equal `n`-bit strings takes
`2 ^ n` rectangles, although `2 n` rectangles cover the pairs of different strings. -/
theorem neq_zero_cover (n : ℕ) {ι : Type} [Fintype ι] (A : ι → (Fin n → Bool) → Prop)
    (B : ι → (Fin n → Bool) → Prop) (hc : CoverOf (neq n) false A B) :
    2 ^ n ≤ Fintype.card ι := by
  have h := fooling_le_cover (neq n) false (diag n) (diag_fooling n) A B hc
  rwa [card_diag] at h

/-! ## Sending a value -/

/-- Alice can announce a number below `2 ^ k` with `k` bits. -/
theorem exists_alice_send (k : ℕ) : ∀ (g : X → ℕ) (q : ℕ → Prot X Y Z) (c : ℕ),
    (∀ x, g x < 2 ^ k) → (∀ j, j < 2 ^ k → (q j).cost ≤ c) →
      ∃ p : Prot X Y Z, p.cost ≤ k + c ∧ ∀ x y, p.eval x y = (q (g x)).eval x y := by
  induction k with
  | zero =>
    intro g q c hg hq
    have h0 := hq 0 (by simp)
    refine ⟨q 0, by omega, fun x y => ?_⟩
    have hx : g x = 0 := by
      have := hg x
      simpa using this
    rw [hx]
  | succ k ih =>
    intro g q c hg hq
    have hg' : ∀ x, g x / 2 < 2 ^ k := fun x => by
      have := hg x
      rw [pow_succ] at this
      omega
    obtain ⟨p₀, hc₀, he₀⟩ := ih (fun x => g x / 2) (fun j => q (2 * j)) c hg'
      (fun j hj => hq _ (by rw [pow_succ]; omega))
    obtain ⟨p₁, hc₁, he₁⟩ := ih (fun x => g x / 2) (fun j => q (2 * j + 1)) c hg'
      (fun j hj => hq _ (by rw [pow_succ]; omega))
    refine ⟨.alice (fun x => decide (g x % 2 = 1)) p₀ p₁, ?_, fun x y => ?_⟩
    · simp only [Prot.cost]
      omega
    · by_cases h : g x % 2 = 1
      · have e : 2 * (g x / 2) + 1 = g x := by omega
        simp only [Prot.eval, h, decide_true, ↓reduceIte]
        rw [he₁, e]
      · have e : 2 * (g x / 2) = g x := by omega
        simp only [Prot.eval, h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [he₀, e]

/-- Bob can announce a number below `2 ^ k` with `k` bits. -/
theorem exists_bob_send (k : ℕ) : ∀ (g : Y → ℕ) (q : ℕ → Prot X Y Z) (c : ℕ),
    (∀ y, g y < 2 ^ k) → (∀ j, j < 2 ^ k → (q j).cost ≤ c) →
      ∃ p : Prot X Y Z, p.cost ≤ k + c ∧ ∀ x y, p.eval x y = (q (g y)).eval x y := by
  induction k with
  | zero =>
    intro g q c hg hq
    have h0 := hq 0 (by simp)
    refine ⟨q 0, by omega, fun x y => ?_⟩
    have hy : g y = 0 := by
      have := hg y
      simpa using this
    rw [hy]
  | succ k ih =>
    intro g q c hg hq
    have hg' : ∀ y, g y / 2 < 2 ^ k := fun y => by
      have := hg y
      rw [pow_succ] at this
      omega
    obtain ⟨p₀, hc₀, he₀⟩ := ih (fun y => g y / 2) (fun j => q (2 * j)) c hg'
      (fun j hj => hq _ (by rw [pow_succ]; omega))
    obtain ⟨p₁, hc₁, he₁⟩ := ih (fun y => g y / 2) (fun j => q (2 * j + 1)) c hg'
      (fun j hj => hq _ (by rw [pow_succ]; omega))
    refine ⟨.bob (fun y => decide (g y % 2 = 1)) p₀ p₁, ?_, fun x y => ?_⟩
    · simp only [Prot.cost]
      omega
    · by_cases h : g y % 2 = 1
      · have e : 2 * (g y / 2) + 1 = g y := by omega
        simp only [Prot.eval, h, decide_true, ↓reduceIte]
        rw [he₁, e]
      · have e : 2 * (g y / 2) = g y := by omega
        simp only [Prot.eval, h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [he₀, e]

/-- Alice can announce an element of a type with at most `2 ^ k` elements. -/
theorem exists_alice_send_fintype {T : Type} [Fintype T] (k : ℕ) (hT : Fintype.card T ≤ 2 ^ k)
    (t₀ : T) (g : X → T) (q : T → Prot X Y Z) (c : ℕ) (hq : ∀ t, (q t).cost ≤ c) :
    ∃ p : Prot X Y Z, p.cost ≤ k + c ∧ ∀ x y, p.eval x y = (q (g x)).eval x y := by
  obtain ⟨p, hc, he⟩ := exists_alice_send (Y := Y) k
    (fun x => ((Fintype.equivFin T) (g x)).val)
    (fun j => if h : j < Fintype.card T then q ((Fintype.equivFin T).symm ⟨j, h⟩) else q t₀) c
    (fun x => lt_of_lt_of_le (Fin.isLt _) hT) (fun j _ => by split <;> exact hq _)
  refine ⟨p, hc, fun x y => ?_⟩
  rw [he]
  simp

/-- Bob can announce an element of a type with at most `2 ^ k` elements. -/
theorem exists_bob_send_fintype {T : Type} [Fintype T] (k : ℕ) (hT : Fintype.card T ≤ 2 ^ k)
    (t₀ : T) (g : Y → T) (q : T → Prot X Y Z) (c : ℕ) (hq : ∀ t, (q t).cost ≤ c) :
    ∃ p : Prot X Y Z, p.cost ≤ k + c ∧ ∀ x y, p.eval x y = (q (g y)).eval x y := by
  obtain ⟨p, hc, he⟩ := exists_bob_send (X := X) k
    (fun y => ((Fintype.equivFin T) (g y)).val)
    (fun j => if h : j < Fintype.card T then q ((Fintype.equivFin T).symm ⟨j, h⟩) else q t₀) c
    (fun y => lt_of_lt_of_le (Fin.isLt _) hT) (fun j _ => by split <;> exact hq _)
  refine ⟨p, hc, fun x y => ?_⟩
  rw [he]
  simp

/-! ## The protocol -/

/-- Among the rectangles `alive`, those whose side meets the side `C j`. -/
noncomputable def meet {I J W : Type} (A : I → W → Prop) (C : J → W → Prop) (alive : Finset I)
    (j : J) : Finset I :=
  alive.filter fun i => ∃ w, A i w ∧ C j w

/-- A player picks, if possible, a rectangle of the `true` cover that contains their input and
whose side meets at most half of the `false` rectangles still alive. -/
theorem exists_pick {I J W : Type} (A : I → W → Prop) (C : J → W → Prop) (alive : Finset I) :
    ∃ g : W → Option J,
      (∀ w j, g w = some j → C j w ∧ 2 * (meet A C alive j).card ≤ alive.card) ∧
        ∀ w, g w = none → ∀ j, C j w → ¬ 2 * (meet A C alive j).card ≤ alive.card := by
  refine ⟨fun w => if h : ∃ j, C j w ∧ 2 * (meet A C alive j).card ≤ alive.card
    then some (Classical.choose h) else none, fun w j hj => ?_, fun w hw j hj hcard => ?_⟩
  · dsimp only at hj
    split at hj
    · next h =>
      obtain rfl := Option.some.inj hj
      exact Classical.choose_spec h
    · cases hj
  · dsimp only at hw
    split at hw
    · cases hw
    · next h => exact h ⟨j, hj, hcard⟩

variable {I J : Type} [Fintype J]

/-- The induction behind the theorem: with fewer than `2 ^ k` of the `false` rectangles still
possible, `2 * m * k` more bits are enough. -/
theorem auy_aux (f : X → Y → Bool) (A : I → X → Prop) (B : I → Y → Prop) (C : J → X → Prop)
    (D : J → Y → Prop) (h0 : CoverOf f false A B) (h1 : CoverOf f true C D) (m : ℕ)
    (hm : Fintype.card J < 2 ^ m) :
    ∀ (k : ℕ) (alive : Finset I), alive.card < 2 ^ k →
      ∃ p : Prot X Y Bool, p.cost ≤ 2 * m * k ∧
        ∀ x y, (∀ i, A i x → B i y → i ∈ alive) → p.eval x y = f x y := by
  intro k
  induction k with
  | zero =>
    intro alive hcard
    refine ⟨.leaf true, by simp [Prot.cost], fun x y hv => ?_⟩
    have hempty : alive = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    cases hf : f x y
    · obtain ⟨i, hi⟩ := h0.2 x y hf
      have := hv i hi.1 hi.2
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty i)
    · rfl
  | succ k ih =>
    intro alive hcard
    -- a `false` rectangle and a `true` rectangle cannot meet on both sides
    have hsum : ∀ j, (meet A C alive j).card + (meet B D alive j).card ≤ alive.card := by
      intro j
      have hdisj : Disjoint (meet A C alive j) (meet B D alive j) := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        obtain ⟨-, x', hAx, hCx⟩ := Finset.mem_filter.mp hi₁
        obtain ⟨-, y', hBy, hDy⟩ := Finset.mem_filter.mp hi₂
        have e₀ := h0.1 i x' y' hAx hBy
        have e₁ := h1.1 j x' y' hCx hDy
        rw [e₀] at e₁
        cases e₁
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    -- the protocols to continue with
    have hrow : ∀ j, ∃ p : Prot X Y Bool, p.cost ≤ 2 * m * k ∧
        (2 * (meet A C alive j).card ≤ alive.card →
          ∀ x y, (∀ i, A i x → B i y → i ∈ meet A C alive j) → p.eval x y = f x y) := by
      intro j
      by_cases h : 2 * (meet A C alive j).card ≤ alive.card
      · obtain ⟨p, hc, he⟩ := ih (meet A C alive j) (by rw [pow_succ] at hcard; omega)
        exact ⟨p, hc, fun _ => he⟩
      · exact ⟨.leaf true, by simp [Prot.cost], fun h' => absurd h' h⟩
    have hcol : ∀ j, ∃ p : Prot X Y Bool, p.cost ≤ 2 * m * k ∧
        (2 * (meet B D alive j).card ≤ alive.card →
          ∀ x y, (∀ i, A i x → B i y → i ∈ meet B D alive j) → p.eval x y = f x y) := by
      intro j
      by_cases h : 2 * (meet B D alive j).card ≤ alive.card
      · obtain ⟨p, hc, he⟩ := ih (meet B D alive j) (by rw [pow_succ] at hcard; omega)
        exact ⟨p, hc, fun _ => he⟩
      · exact ⟨.leaf true, by simp [Prot.cost], fun h' => absurd h' h⟩
    choose pr hprc hpr using hrow
    choose pc hpcc hpc using hcol
    obtain ⟨gA, hgA₁, hgA₀⟩ := exists_pick A C alive
    obtain ⟨gB, hgB₁, hgB₀⟩ := exists_pick B D alive
    have hcardJ : Fintype.card (Option J) ≤ 2 ^ m := by
      rw [Fintype.card_option]
      omega
    -- Bob's turn, after Alice found nothing
    obtain ⟨pB, hpBc, hpBe⟩ := exists_bob_send_fintype (X := X) m hcardJ none gB
      (fun t => match t with
        | some j => pc j
        | none => .leaf false) (2 * m * k)
      (fun t => by
        cases t with
        | none => simp [Prot.cost]
        | some j => exact hpcc j)
    -- Alice's turn
    obtain ⟨pA, hpAc, hpAe⟩ := exists_alice_send_fintype (Y := Y) m hcardJ none gA
      (fun t => match t with
        | some j => pr j
        | none => pB) (m + 2 * m * k)
      (fun t => by
        cases t with
        | none => exact hpBc
        | some j => exact (hprc j).trans (Nat.le_add_left _ _))
    refine ⟨pA, ?_, fun x y hv => ?_⟩
    · have e : 2 * m * (k + 1) = 2 * m * k + 2 * m := by ring
      omega
    · rw [hpAe]
      cases hA : gA x with
      | some j =>
        obtain ⟨hCj, hhalf⟩ := hgA₁ x j hA
        refine hpr j hhalf x y fun i hi₁ hi₂ => ?_
        exact Finset.mem_filter.mpr ⟨hv i hi₁ hi₂, x, hi₁, hCj⟩
      | none =>
        change pB.eval x y = f x y
        rw [hpBe]
        cases hB : gB y with
        | some j =>
          obtain ⟨hDj, hhalf⟩ := hgB₁ y j hB
          refine hpc j hhalf x y fun i hi₁ hi₂ => ?_
          exact Finset.mem_filter.mpr ⟨hv i hi₁ hi₂, y, hi₂, hDj⟩
        | none =>
          change false = f x y
          cases hf : f x y
          · rfl
          · obtain ⟨j, hCj, hDj⟩ := h1.2 x y hf
            have h₁ := hgA₀ x hA j hCj
            have h₂ := hgB₀ y hB j hDj
            have h₃ := hsum j
            omega

/-- **Aho–Ullman–Yannakakis.** If fewer than `2 ^ k` rectangles cover the `false` inputs of
`f` and fewer than `2 ^ m` rectangles cover its `true` inputs, a deterministic protocol
computes `f` with at most `2 * m * k` bits. -/
theorem aho_ullman_yannakakis [Fintype I] (f : X → Y → Bool) (A : I → X → Prop)
    (B : I → Y → Prop) (C : J → X → Prop) (D : J → Y → Prop) (h0 : CoverOf f false A B)
    (h1 : CoverOf f true C D) (k m : ℕ) (hk : Fintype.card I < 2 ^ k)
    (hm : Fintype.card J < 2 ^ m) : ∃ p : Prot X Y Bool, p.eval = f ∧ p.cost ≤ 2 * m * k := by
  obtain ⟨p, hc, he⟩ := auy_aux f A B C D h0 h1 m hm k Finset.univ (by simpa using hk)
  exact ⟨p, funext fun x => funext fun y => he x y fun i _ _ => Finset.mem_univ i, hc⟩

end PvsNP.Comm
