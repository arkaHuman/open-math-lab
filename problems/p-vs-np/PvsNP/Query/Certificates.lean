import PvsNP.Query

/-!
# P = NP ∩ coNP in the query model

`Query.lean` shows that in the query model nondeterminism helps: OR has one-bit certificates
but needs `n` queries. Here we prove the other classical fact about that model: a function
whose `true` inputs **and** `false` inputs all have short certificates is computed by a
shallow decision tree,

  `D(f) ≤ C⁰(f) · C¹(f)`,

and conversely a decision tree of depth `d` gives certificates of size `d` for every input.
So in the query model "P = NP ∩ coNP" holds (up to squaring) while "P ≠ NP" also holds.
Whether the same two statements hold for Turing machines is open.
-/

namespace PvsNP

variable {n : ℕ}

/-- The bits of `x` at the positions in `S` determine `f x`. -/
def IsCert (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x i) → f y = f x

/-- `x` and `r` agree at the positions in `Q`. -/
def AgreeOn (Q : Finset (Fin n)) (x r : Fin n → Bool) : Prop := ∀ i ∈ Q, x i = r i

/-! ## Trees give certificates -/

/-- The positions a tree queries on input `x`. -/
def DTree.path : DTree n → (Fin n → Bool) → Finset (Fin n)
  | .leaf _, _ => ∅
  | .query i t₀ t₁, x => insert i (if x i then t₁.path x else t₀.path x)

theorem DTree.card_path_le (t : DTree n) (x : Fin n → Bool) : (t.path x).card ≤ t.depth := by
  induction t with
  | leaf b => simp [DTree.path, DTree.depth]
  | query i t₀ t₁ ih₀ ih₁ =>
    have h := Finset.card_insert_le i (if x i then t₁.path x else t₀.path x)
    have h₀ : t₀.depth ≤ max t₀.depth t₁.depth := le_max_left _ _
    have h₁ : t₁.depth ≤ max t₀.depth t₁.depth := le_max_right _ _
    simp only [DTree.path, DTree.depth]
    cases hx : x i <;> simp only [hx] at h ⊢ <;> simp at h ⊢ <;> omega

theorem DTree.eval_eq_of_agree_path (t : DTree n) (x y : Fin n → Bool)
    (h : ∀ i ∈ t.path x, y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ =>
    have hi : y i = x i := h i (by simp [DTree.path])
    cases hx : x i
    · have h' : ∀ j ∈ t₀.path x, y j = x j := fun j hj =>
        h j (by simp [DTree.path, hx, hj])
      simp [DTree.eval, hi, hx, ih₀ h']
    · have h' : ∀ j ∈ t₁.path x, y j = x j := fun j hj =>
        h j (by simp [DTree.path, hx, hj])
      simp [DTree.eval, hi, hx, ih₁ h']

/-- **C(f) ≤ D(f).** A decision tree of depth `d` gives every input a certificate of size at
most `d`: the bits the tree looked at. -/
theorem certificate_of_dtree (f : (Fin n → Bool) → Bool) (t : DTree n) (ht : t.eval = f)
    (x : Fin n → Bool) : ∃ S : Finset (Fin n), S.card ≤ t.depth ∧ IsCert f S x := by
  refine ⟨t.path x, t.card_path_le x, fun y hy => ?_⟩
  rw [← ht]
  exact t.eval_eq_of_agree_path x y hy

/-! ## Certificates give trees -/

/-- Some tree of depth at most `d` computes `f` on all inputs agreeing with `r` on `Q`. -/
def Solves (f : (Fin n → Bool) → Bool) (Q : Finset (Fin n)) (r : Fin n → Bool) (d : ℕ) : Prop :=
  ∃ t : DTree n, t.depth ≤ d ∧ ∀ x, AgreeOn Q x r → t.eval x = f x

variable {f : (Fin n → Bool) → Bool} {Q : Finset (Fin n)} {r : Fin n → Bool} {d d' : ℕ}

theorem Solves.mono (h : Solves f Q r d) (hd : d ≤ d') : Solves f Q r d' := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, le_trans ht hd, h⟩

/-- Query one more position. -/
theorem Solves.query (i : Fin n) (hi : i ∉ Q)
    (h : ∀ b, Solves f (insert i Q) (Function.update r i b) d) : Solves f Q r (d + 1) := by
  obtain ⟨t₀, hd₀, h₀⟩ := h false
  obtain ⟨t₁, hd₁, h₁⟩ := h true
  refine ⟨.query i t₀ t₁, Nat.succ_le_succ (max_le hd₀ hd₁), fun x hx => ?_⟩
  have hagree : ∀ b, x i = b → AgreeOn (insert i Q) x (Function.update r i b) := by
    intro b hb j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [hb]
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hji]
      exact hx j hj
  cases hxi : x i
  · simp only [DTree.eval, hxi]
    exact h₀ x (hagree false hxi)
  · simp only [DTree.eval, hxi]
    exact h₁ x (hagree true hxi)

/-- Query a whole set of new positions, then continue. -/
theorem Solves.querySet (T : Finset (Fin n)) :
    ∀ (Q : Finset (Fin n)) (r : Fin n → Bool), Disjoint T Q →
      (∀ r', AgreeOn Q r' r → Solves f (Q ∪ T) r' d) → Solves f Q r (d + T.card) := by
  induction T using Finset.induction_on with
  | empty =>
    intro Q r _ h
    simpa using h r fun _ _ => rfl
  | insert i T hiT ih =>
    intro Q r hdisj h
    have hiQ : i ∉ Q := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i T)
    have hTQ : Disjoint T Q := hdisj.mono_left (Finset.subset_insert i T)
    rw [Finset.card_insert_of_notMem hiT, ← Nat.add_assoc]
    refine Solves.query i hiQ fun b => ?_
    refine ih (insert i Q) (Function.update r i b) ?_ ?_
    · rw [Finset.disjoint_insert_right]
      exact ⟨hiT, hTQ⟩
    · intro r' hr'
      have hset : insert i Q ∪ T = Q ∪ insert i T := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hset]
      refine h r' fun j hj => ?_
      have hj' := hr' j (Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := by
        rintro rfl
        exact hiQ hj
      rwa [Function.update_of_ne hji] at hj'

/-- The induction behind `D ≤ C⁰ · C¹`. `k` bounds the number of not-yet-queried positions in
a certificate of any `true` input still possible. Each round queries a certificate of some
`false` input; that hits every `true` certificate in a new position. -/
theorem solves_of_certs (f : (Fin n → Bool) → Bool) (c₀ : ℕ)
    (h₀ : ∀ z, f z = false → ∃ T : Finset (Fin n), T.card ≤ c₀ ∧ IsCert f T z) :
    ∀ (k : ℕ) (Q : Finset (Fin n)) (r : Fin n → Bool),
      (∀ x, AgreeOn Q x r → f x = true →
        ∃ S : Finset (Fin n), (S \ Q).card ≤ k ∧ IsCert f S x) →
      Solves f Q r (c₀ * k) := by
  intro k
  induction k with
  | zero =>
    intro Q r h₁
    by_cases hex : ∃ x, AgreeOn Q x r ∧ f x = true
    · obtain ⟨x, hx, hfx⟩ := hex
      obtain ⟨S, hS, hcert⟩ := h₁ x hx hfx
      have hSQ : S ⊆ Q :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hS))
      refine ⟨.leaf true, Nat.zero_le _, fun y hy => ?_⟩
      have hyx : f y = f x :=
        hcert y fun i hi => (hy i (hSQ hi)).trans (hx i (hSQ hi)).symm
      rw [hyx, hfx]
      rfl
    · refine ⟨.leaf false, Nat.zero_le _, fun y hy => ?_⟩
      cases hfy : f y
      · rfl
      · exact absurd ⟨y, hy, hfy⟩ hex
  | succ k ih =>
    intro Q r h₁
    by_cases hex : ∃ z, AgreeOn Q z r ∧ f z = false
    · obtain ⟨z, hz, hfz⟩ := hex
      obtain ⟨T, hT, hcertT⟩ := h₀ z hfz
      have hstep : Solves f Q r (c₀ * k + (T \ Q).card) := by
        refine Solves.querySet (T \ Q) Q r Finset.sdiff_disjoint fun r' hr' => ?_
        refine ih (Q ∪ (T \ Q)) r' fun x hx hfx => ?_
        have hxQ : AgreeOn Q x r := fun i hi =>
          (hx i (Finset.mem_union_left _ hi)).trans (hr' i hi)
        obtain ⟨S, hS, hcertS⟩ := h₁ x hxQ hfx
        refine ⟨S, ?_, hcertS⟩
        -- the two certificates clash somewhere
        have hex2 : ∃ i ∈ S, i ∈ T ∧ x i ≠ z i := by
          by_contra hcon
          push Not at hcon
          have hy₁ : f (fun i => if i ∈ S then x i else z i) = f x :=
            hcertS _ fun i hi => by simp [hi]
          have hy₀ : f (fun i => if i ∈ S then x i else z i) = f z :=
            hcertT _ fun i hi => by
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceIte]
                exact hcon i hiS hi
              · simp [hiS]
          rw [hfx] at hy₁
          rw [hfz, hy₁] at hy₀
          cases hy₀
        obtain ⟨i, hiS, hiT, hne⟩ := hex2
        have hiQ : i ∉ Q := fun hi => hne ((hxQ i hi).trans (hz i hi).symm)
        have hsub : S \ (Q ∪ (T \ Q)) ⊆ (S \ Q).erase i := by
          intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not] at hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hj.1, hj.2.1⟩⟩
          rintro rfl
          exact hiQ (hj.2.2 hiT)
        have hmem : i ∈ S \ Q := Finset.mem_sdiff.mpr ⟨hiS, hiQ⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem] at hcard
        have hpos : 0 < (S \ Q).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      refine hstep.mono ?_
      have hTc : (T \ Q).card ≤ c₀ := (Finset.card_le_card Finset.sdiff_subset).trans hT
      rw [Nat.mul_succ]
      omega
    · refine ⟨.leaf true, Nat.zero_le _, fun y hy => ?_⟩
      cases hfy : f y
      · exact absurd ⟨y, hy, hfy⟩ hex
      · rfl

/-- **D(f) ≤ C⁰(f) · C¹(f).** If every `false` input of `f` has a certificate of size at most
`c₀` and every `true` input has one of size at most `c₁`, then `f` is computed by a decision
tree of depth at most `c₀ * c₁`. -/
theorem exists_dtree_of_certificates (f : (Fin n → Bool) → Bool) (c₀ c₁ : ℕ)
    (h₀ : ∀ z, f z = false → ∃ T : Finset (Fin n), T.card ≤ c₀ ∧ IsCert f T z)
    (h₁ : ∀ x, f x = true → ∃ S : Finset (Fin n), S.card ≤ c₁ ∧ IsCert f S x) :
    ∃ t : DTree n, t.depth ≤ c₀ * c₁ ∧ t.eval = f := by
  obtain ⟨t, hd, ht⟩ := solves_of_certs f c₀ h₀ c₁ ∅ (fun _ => false) fun x _ hfx => by
    obtain ⟨S, hS, hc⟩ := h₁ x hfx
    exact ⟨S, by simpa using hS, hc⟩
  exact ⟨t, hd, funext fun x => ht x fun i hi => absurd hi (Finset.notMem_empty i)⟩

end PvsNP
