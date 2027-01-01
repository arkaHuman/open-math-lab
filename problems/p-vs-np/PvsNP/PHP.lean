import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Tree-like resolution needs exponential size for the pigeonhole principle

`NP = coNP` holds iff some propositional proof system has polynomial-size proofs of all
tautologies. Lower bounds for specific proof systems are the restricted-model results on that
side of the question. This file proves one of the oldest.

The pigeonhole principle `PHP n` says `n + 1` pigeons do not fit injectively into `n` holes.
Its clauses over the variables `p i j` ("pigeon `i` sits in hole `j`") are

* `pigeon i`: `p i 0 ∨ … ∨ p i (n-1)`, and
* `hole i i' j` for `i ≠ i'`: `¬ p i j ∨ ¬ p i' j`.

A tree-like resolution refutation yields a *search tree*: a decision tree that queries
variables and, for every assignment, ends at a clause that the assignment falsifies
(`RTree.toSTree_solves`).

`php_search_lower_bound`: every search tree for `PHP n` has at least `2 ^ n` leaves.
`php_treelike_resolution_lower_bound`: so does every tree-like resolution refutation.

The proof is an adversary argument. Along a branch the adversary keeps the `true` variables a
partial matching. A query `p i j` is *forced* to `false` if hole `j` or pigeon `i` is already
matched; otherwise it is *free* and both answers are explored. No hole clause is ever
falsified, and a pigeon clause can only be falsified after `n` free queries, so every branch
that respects the forced answers passes at least `n` binary splits.
-/

namespace PvsNP.PHP

open Classical

variable {n : ℕ}

/-- The variable `p i j`: pigeon `i` sits in hole `j`. -/
abbrev Var (n : ℕ) := Fin (n + 1) × Fin n

/-- A total assignment. -/
abbrev Asg (n : ℕ) := Var n → Bool

/-- The clauses of the pigeonhole principle. -/
inductive Clause (n : ℕ)
  /-- pigeon `i` sits somewhere -/
  | pigeon : Fin (n + 1) → Clause n
  /-- pigeons `i` and `i'` do not share hole `j` -/
  | hole : Fin (n + 1) → Fin (n + 1) → Fin n → Clause n

/-- The assignment falsifies the clause. (A `hole i i j` is not a clause of the formula and
counts as never falsified.) -/
def Clause.Falsified : Clause n → Asg n → Prop
  | .pigeon i, α => ∀ j, α (i, j) = false
  | .hole i i' j, α => i ≠ i' ∧ α (i, j) = true ∧ α (i', j) = true

/-- A search tree: query variables, end at a clause. -/
inductive STree (n : ℕ)
  /-- stop and name a clause -/
  | leaf : Clause n → STree n
  /-- query a variable; first subtree on `false`, second on `true` -/
  | node : Var n → STree n → STree n → STree n

namespace STree

/-- The clause the tree ends at on a given assignment. -/
def find : STree n → Asg n → Clause n
  | leaf c, _ => c
  | node v t₀ t₁, α => if α v then t₁.find α else t₀.find α

/-- The number of leaves. -/
def leaves : STree n → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.leaves + t₁.leaves

theorem leaves_pos (t : STree n) : 0 < t.leaves := by
  induction t with
  | leaf c => exact Nat.one_pos
  | node v t₀ t₁ ih₀ _ => exact Nat.add_pos_left ih₀ _

/-- The tree solves the search problem: it always ends at a falsified clause. -/
def Solves (t : STree n) : Prop := ∀ α, (t.find α).Falsified α

end STree

/-! ## Partial assignments and the adversary's invariant -/

/-- A partial assignment. -/
abbrev PAsg (n : ℕ) := Var n → Option Bool

/-- The total assignment extends the partial one. -/
def Ext (α : Asg n) (ρ : PAsg n) : Prop := ∀ v b, ρ v = some b → α v = b

/-- Hole `j` is occupied. -/
def MHole (ρ : PAsg n) (j : Fin n) : Prop := ∃ i, ρ (i, j) = some true

/-- Pigeon `i` is placed. -/
def MPigeon (ρ : PAsg n) (i : Fin (n + 1)) : Prop := ∃ j, ρ (i, j) = some true

/-- The `true` variables form a partial matching. -/
def IsMatching (ρ : PAsg n) : Prop :=
  ∀ i i' j j', ρ (i, j) = some true → ρ (i', j') = some true → (i = i' ↔ j = j')

/-- The number of occupied holes. -/
noncomputable def mCount (ρ : PAsg n) : ℕ := (Finset.univ.filter fun j => MHole ρ j).card

/-- The number of free holes that pigeon `i` has been refused. -/
noncomputable def zCount (ρ : PAsg n) (i : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun j => ρ (i, j) = some false ∧ ¬ MHole ρ j).card

/-- The invariant, with `k` the number of free queries so far. -/
def Inv (ρ : PAsg n) (k : ℕ) : Prop :=
  IsMatching ρ ∧ ∀ i, ¬ MPigeon ρ i → zCount ρ i + mCount ρ ≤ k

/-- The tree is correct on all assignments extending `ρ`. -/
def Correct (t : STree n) (ρ : PAsg n) : Prop := ∀ α, Ext α ρ → (t.find α).Falsified α

/-- Complete a partial assignment with `false`. -/
def fill (ρ : PAsg n) : Asg n := fun v => (ρ v).getD false

theorem ext_fill (ρ : PAsg n) : Ext (fill ρ) ρ := fun v b h => by simp [fill, h]

theorem ext_update_fill (ρ : PAsg n) (v : Var n) (b : Bool) (h : ρ v ≠ some (!b)) :
    Ext (Function.update (fill ρ) v b) ρ := by
  intro w c hw
  by_cases hwv : w = v
  · subst hwv
    rw [Function.update_self]
    cases b <;> cases c <;> simp_all
  · rw [Function.update_of_ne hwv]
    simp [fill, hw]

/-! ## Leaves -/

/-- A pigeon clause can only be named after `n` free queries. -/
theorem leaf_pigeon (ρ : PAsg n) (k : ℕ) (i : Fin (n + 1)) (hInv : Inv ρ k)
    (hC : Correct (.leaf (.pigeon i)) ρ) : n ≤ k := by
  have hz : ∀ j, ρ (i, j) = some false := by
    intro j
    by_contra hne
    have h := hC _ (ext_update_fill ρ (i, j) true (by simpa using hne)) j
    simp at h
  have hunm : ¬ MPigeon ρ i := by
    rintro ⟨j, hj⟩
    rw [hz j] at hj
    cases hj
  have h := hInv.2 i hunm
  have hzc : zCount ρ i = (Finset.univ.filter fun j => ¬ MHole ρ j).card := by
    unfold zCount
    congr 1
    ext j
    simp [hz j]
  have hsum : mCount ρ + zCount ρ i = n := by
    rw [hzc, mCount, Finset.card_filter_add_card_filter_not]
    simp
  omega

/-- A hole clause is never falsified on all extensions of a matching. -/
theorem leaf_hole (ρ : PAsg n) (k : ℕ) (i i' : Fin (n + 1)) (j : Fin n) (hInv : Inv ρ k)
    (hC : Correct (.leaf (.hole i i' j)) ρ) : False := by
  obtain ⟨hne, -, -⟩ := hC _ (ext_fill ρ)
  have h1 : ρ (i, j) = some true := by
    by_contra h
    obtain ⟨-, h1, -⟩ := hC _ (ext_update_fill ρ (i, j) false (by simpa using h))
    simp at h1
  have h2 : ρ (i', j) = some true := by
    by_contra h
    obtain ⟨-, -, h2⟩ := hC _ (ext_update_fill ρ (i', j) false (by simpa using h))
    simp at h2
  exact hne ((hInv.1 i i' j j h1 h2).mpr rfl)

/-! ## Setting a variable to `false` -/

section SetFalse

variable {ρ : PAsg n} {i : Fin (n + 1)} {j : Fin n} (hv : ρ (i, j) = none)
include hv

theorem setFalse_true_iff (w : Var n) :
    Function.update ρ (i, j) (some false) w = some true ↔ ρ w = some true := by
  by_cases h : w = (i, j)
  · subst h
    simp [hv]
  · rw [Function.update_of_ne h]

theorem mHole_setFalse (j' : Fin n) :
    MHole (Function.update ρ (i, j) (some false)) j' ↔ MHole ρ j' := by
  unfold MHole
  simp only [setFalse_true_iff hv]

theorem mPigeon_setFalse (i' : Fin (n + 1)) :
    MPigeon (Function.update ρ (i, j) (some false)) i' ↔ MPigeon ρ i' := by
  unfold MPigeon
  simp only [setFalse_true_iff hv]

theorem isMatching_setFalse (hM : IsMatching ρ) :
    IsMatching (Function.update ρ (i, j) (some false)) := by
  intro a a' c c' h h'
  rw [setFalse_true_iff hv] at h h'
  exact hM a a' c c' h h'

theorem mCount_setFalse : mCount (Function.update ρ (i, j) (some false)) = mCount ρ := by
  unfold mCount
  congr 1
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mHole_setFalse hv j'

theorem zCount_setFalse_of_ne {i' : Fin (n + 1)} (h : i' ≠ i) :
    zCount (Function.update ρ (i, j) (some false)) i' = zCount ρ i' := by
  unfold zCount
  congr 1
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : (i', j') ≠ (i, j) := fun e => h (Prod.mk.inj e).1
  rw [Function.update_of_ne hne, mHole_setFalse hv]

theorem zCount_setFalse_le :
    zCount (Function.update ρ (i, j) (some false)) i ≤ zCount ρ i + 1 := by
  unfold zCount
  have hsub : (Finset.univ.filter fun j' =>
      Function.update ρ (i, j) (some false) (i, j') = some false ∧
        ¬ MHole (Function.update ρ (i, j) (some false)) j') ⊆
      insert j (Finset.univ.filter fun j' => ρ (i, j') = some false ∧ ¬ MHole ρ j') := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    by_cases hjj : j' = j
    · exact Finset.mem_insert.mpr (Or.inl hjj)
    · have hne : (i, j') ≠ (i, j) := fun e => hjj (Prod.mk.inj e).2
      rw [Function.update_of_ne hne, mHole_setFalse hv] at hj'
      exact Finset.mem_insert.mpr (Or.inr (by simpa using hj'))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem zCount_setFalse_of_mHole (hj : MHole ρ j) :
    zCount (Function.update ρ (i, j) (some false)) i = zCount ρ i := by
  unfold zCount
  congr 1
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mHole_setFalse hv]
  by_cases hjj : j' = j
  · subst hjj
    simp [hj]
  · have hne : (i, j') ≠ (i, j) := fun e => hjj (Prod.mk.inj e).2
    rw [Function.update_of_ne hne]

/-- A forced `false` keeps the invariant with the same count. -/
theorem inv_forced {k : ℕ} (hInv : Inv ρ k) (hf : MHole ρ j ∨ MPigeon ρ i) :
    Inv (Function.update ρ (i, j) (some false)) k := by
  refine ⟨isMatching_setFalse hv hInv.1, fun i' hi' => ?_⟩
  rw [mPigeon_setFalse hv] at hi'
  rw [mCount_setFalse hv]
  by_cases hii : i' = i
  · subst hii
    rcases hf with hj | hi
    · rw [zCount_setFalse_of_mHole hv hj]
      exact hInv.2 i' hi'
    · exact absurd hi hi'
  · rw [zCount_setFalse_of_ne hv hii]
    exact hInv.2 i' hi'

/-- A free `false` keeps the invariant with the count raised by one. -/
theorem inv_free_zero {k : ℕ} (hInv : Inv ρ k) :
    Inv (Function.update ρ (i, j) (some false)) (k + 1) := by
  refine ⟨isMatching_setFalse hv hInv.1, fun i' hi' => ?_⟩
  rw [mPigeon_setFalse hv] at hi'
  rw [mCount_setFalse hv]
  have h := hInv.2 i' hi'
  by_cases hii : i' = i
  · subst hii
    have := zCount_setFalse_le hv
    omega
  · rw [zCount_setFalse_of_ne hv hii]
    omega

end SetFalse

/-! ## Setting a free variable to `true` -/

section SetTrue

variable {ρ : PAsg n} {i : Fin (n + 1)} {j : Fin n}

theorem setTrue_true_iff (w : Var n) :
    Function.update ρ (i, j) (some true) w = some true ↔ ρ w = some true ∨ w = (i, j) := by
  by_cases h : w = (i, j)
  · subst h
    simp
  · rw [Function.update_of_ne h]
    simp [h]

theorem mHole_setTrue (hv : ρ (i, j) = none) (j' : Fin n) :
    MHole (Function.update ρ (i, j) (some true)) j' ↔ MHole ρ j' ∨ j' = j := by
  unfold MHole
  simp only [setTrue_true_iff]
  constructor
  · rintro ⟨a, h | h⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr (Prod.mk.inj h).2
  · rintro (⟨a, h⟩ | rfl)
    · exact ⟨a, Or.inl h⟩
    · exact ⟨i, Or.inr rfl⟩

theorem mPigeon_setTrue (hv : ρ (i, j) = none) (i' : Fin (n + 1)) :
    MPigeon (Function.update ρ (i, j) (some true)) i' ↔ MPigeon ρ i' ∨ i' = i := by
  unfold MPigeon
  simp only [setTrue_true_iff]
  constructor
  · rintro ⟨c, h | h⟩
    · exact Or.inl ⟨c, h⟩
    · exact Or.inr (Prod.mk.inj h).1
  · rintro (⟨c, h⟩ | rfl)
    · exact ⟨c, Or.inl h⟩
    · exact ⟨j, Or.inr rfl⟩

theorem isMatching_setTrue (hv : ρ (i, j) = none) (hM : IsMatching ρ) (hj : ¬ MHole ρ j)
    (hi : ¬ MPigeon ρ i) : IsMatching (Function.update ρ (i, j) (some true)) := by
  intro a a' c c' h h'
  rw [setTrue_true_iff] at h h'
  rcases h with h | h <;> rcases h' with h' | h'
  · exact hM a a' c c' h h'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨fun e => absurd ⟨c, e ▸ h⟩ hi, fun e => absurd ⟨a, e ▸ h⟩ hj⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨fun e => absurd ⟨c', e ▸ h'⟩ hi, fun e => absurd ⟨a', e ▸ h'⟩ hj⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem mCount_setTrue (hv : ρ (i, j) = none) (hj : ¬ MHole ρ j) :
    mCount (Function.update ρ (i, j) (some true)) = mCount ρ + 1 := by
  unfold mCount
  have hset : (Finset.univ.filter fun j' => MHole (Function.update ρ (i, j) (some true)) j') =
      insert j (Finset.univ.filter fun j' => MHole ρ j') := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [mHole_setTrue hv]
    exact or_comm
  rw [hset, Finset.card_insert_of_notMem]
  simpa using hj

theorem zCount_setTrue_le (hv : ρ (i, j) = none) {i' : Fin (n + 1)} (h : i' ≠ i) :
    zCount (Function.update ρ (i, j) (some true)) i' ≤ zCount ρ i' := by
  unfold zCount
  refine Finset.card_le_card fun j' hj' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
  have hne : (i', j') ≠ (i, j) := fun e => h (Prod.mk.inj e).1
  rw [Function.update_of_ne hne, mHole_setTrue hv] at hj'
  exact ⟨hj'.1, fun hm => hj'.2 (Or.inl hm)⟩

/-- A free `true` keeps the invariant with the count raised by one. -/
theorem inv_free_one {k : ℕ} (hv : ρ (i, j) = none) (hInv : Inv ρ k) (hj : ¬ MHole ρ j)
    (hi : ¬ MPigeon ρ i) : Inv (Function.update ρ (i, j) (some true)) (k + 1) := by
  refine ⟨isMatching_setTrue hv hInv.1 hj hi, fun i' hi' => ?_⟩
  rw [mPigeon_setTrue hv, not_or] at hi'
  rw [mCount_setTrue hv hj]
  have h := hInv.2 i' hi'.1
  have := zCount_setTrue_le hv hi'.2
  omega

end SetTrue

/-! ## The lower bound for search trees -/

theorem leaves_ge (t : STree n) :
    ∀ (ρ : PAsg n) (k : ℕ), Inv ρ k → Correct t ρ → 2 ^ (n - k) ≤ t.leaves := by
  induction t with
  | leaf c =>
    intro ρ k hInv hC
    cases c with
    | pigeon i =>
      have h := leaf_pigeon ρ k i hInv hC
      simp [STree.leaves, Nat.sub_eq_zero_of_le h]
    | hole i i' j => exact (leaf_hole ρ k i i' j hInv hC).elim
  | node v t₀ t₁ ih₀ ih₁ =>
    intro ρ k hInv hC
    have hC₀ : ∀ ρ' : PAsg n, (∀ α, Ext α ρ' → Ext α ρ ∧ α v = false) → Correct t₀ ρ' := by
      intro ρ' h α hα
      obtain ⟨h1, h2⟩ := h α hα
      have h3 := hC α h1
      simpa [STree.find, h2] using h3
    have hC₁ : ∀ ρ' : PAsg n, (∀ α, Ext α ρ' → Ext α ρ ∧ α v = true) → Correct t₁ ρ' := by
      intro ρ' h α hα
      obtain ⟨h1, h2⟩ := h α hα
      have h3 := hC α h1
      simpa [STree.find, h2] using h3
    have hp₀ := t₀.leaves_pos
    have hp₁ := t₁.leaves_pos
    cases hv : ρ v with
    | some b =>
      -- the variable was asked before: follow the old answer
      cases b with
      | false =>
        have h := ih₀ ρ k hInv (hC₀ ρ fun α hα => ⟨hα, hα v false hv⟩)
        simp only [STree.leaves]
        omega
      | true =>
        have h := ih₁ ρ k hInv (hC₁ ρ fun α hα => ⟨hα, hα v true hv⟩)
        simp only [STree.leaves]
        omega
    | none =>
      obtain ⟨i, j⟩ := v
      have hext : ∀ b α, Ext α (Function.update ρ (i, j) (some b)) →
          Ext α ρ ∧ α (i, j) = b := by
        intro b α hα
        refine ⟨fun w c hw => hα w c ?_, hα (i, j) b (Function.update_self _ _ _)⟩
        have hne : w ≠ (i, j) := by
          rintro rfl
          rw [hv] at hw
          cases hw
        rw [Function.update_of_ne hne]
        exact hw
      by_cases hfree : MHole ρ j ∨ MPigeon ρ i
      · -- forced: answer `false`
        have h := ih₀ _ k (inv_forced hv hInv hfree) (hC₀ _ (hext false))
        simp only [STree.leaves]
        omega
      · -- free: both answers are explored
        rw [not_or] at hfree
        have h₀ := ih₀ _ (k + 1) (inv_free_zero hv hInv) (hC₀ _ (hext false))
        have h₁ := ih₁ _ (k + 1) (inv_free_one hv hInv hfree.1 hfree.2) (hC₁ _ (hext true))
        simp only [STree.leaves]
        by_cases hk : k < n
        · have e : n - k = (n - (k + 1)) + 1 := by omega
          rw [e, pow_succ]
          omega
        · have e : n - k = 0 := by omega
          rw [e]
          omega

/-- **Every search tree for the pigeonhole principle has at least `2 ^ n` leaves.** -/
theorem php_search_lower_bound (t : STree n) (ht : t.Solves) : 2 ^ n ≤ t.leaves := by
  have hInv : Inv (fun _ => none : PAsg n) 0 := by
    refine ⟨fun i i' j j' h => absurd h (by simp), fun i _ => ?_⟩
    have hz : zCount (fun _ => none : PAsg n) i = 0 := by
      unfold zCount
      simp
    have hm : mCount (fun _ => none : PAsg n) = 0 := by
      unfold mCount MHole
      simp
    omega
  simpa using leaves_ge t _ 0 hInv fun α _ => ht α

/-! ## Tree-like resolution -/

/-- A literal: a variable with a sign (`true` for the positive literal). -/
abbrev Lit (n : ℕ) := Var n × Bool

/-- The literals of a clause of the pigeonhole principle. -/
def Clause.lits : Clause n → Set (Lit n)
  | .pigeon i => {l | l.1.1 = i ∧ l.2 = true}
  | .hole i i' j => {l | (l.1 = (i, j) ∨ l.1 = (i', j)) ∧ l.2 = false}

/-- An assignment falsifies a set of literals if it makes each of them false. -/
def FalsifiesLits (α : Asg n) (C : Set (Lit n)) : Prop := ∀ l ∈ C, α l.1 = !l.2

/-- A tree-like resolution derivation. -/
inductive RTree (n : ℕ)
  /-- an axiom: a clause of the formula -/
  | ax : Clause n → RTree n
  /-- resolve on a variable; the first premise has the positive literal -/
  | res : Var n → RTree n → RTree n → RTree n

namespace RTree

/-- `t` derives the clause `C`. Axioms may be weakened, and so may resolvents. An axiom
`hole i i j` is not allowed. -/
def Derives : RTree n → Set (Lit n) → Prop
  | ax (.pigeon i), C => (Clause.pigeon i).lits ⊆ C
  | ax (.hole i i' j), C => i ≠ i' ∧ (Clause.hole i i' j).lits ⊆ C
  | res v t₀ t₁, C =>
      ∃ C₀ C₁, t₀.Derives C₀ ∧ t₁.Derives C₁ ∧ C₀ ⊆ insert (v, true) C ∧
        C₁ ⊆ insert (v, false) C

/-- The number of axiom leaves. -/
def size : RTree n → ℕ
  | ax _ => 1
  | res _ t₀ t₁ => t₀.size + t₁.size

/-- Read a derivation as a search tree: at a resolution step go towards the premise whose
resolved literal is false. -/
def toSTree : RTree n → STree n
  | ax c => .leaf c
  | res v t₀ t₁ => .node v t₀.toSTree t₁.toSTree

theorem leaves_toSTree (t : RTree n) : t.toSTree.leaves = t.size := by
  induction t with
  | ax c => rfl
  | res v t₀ t₁ ih₀ ih₁ => simp [toSTree, STree.leaves, size, ih₀, ih₁]

/-- If `t` derives `C` and `α` falsifies `C`, the search tree ends at a clause of the formula
that `α` falsifies. -/
theorem toSTree_find (t : RTree n) :
    ∀ (C : Set (Lit n)) (α : Asg n), t.Derives C → FalsifiesLits α C →
      (t.toSTree.find α).Falsified α := by
  induction t with
  | ax c =>
    intro C α hD hF
    cases c with
    | pigeon i =>
      intro j
      have h := hF ((i, j), true) (hD ⟨rfl, rfl⟩)
      simpa using h
    | hole i i' j =>
      obtain ⟨hne, hsub⟩ := hD
      have h1 := hF ((i, j), false) (hsub ⟨Or.inl rfl, rfl⟩)
      have h2 := hF ((i', j), false) (hsub ⟨Or.inr rfl, rfl⟩)
      exact ⟨hne, by simpa using h1, by simpa using h2⟩
  | res v t₀ t₁ ih₀ ih₁ =>
    intro C α hD hF
    obtain ⟨C₀, C₁, hD₀, hD₁, hs₀, hs₁⟩ := hD
    cases hv : α v
    · have hF₀ : FalsifiesLits α C₀ := by
        intro l hl
        rcases Set.mem_insert_iff.mp (hs₀ hl) with rfl | hC
        · simpa using hv
        · exact hF l hC
      simpa [toSTree, STree.find, hv] using ih₀ C₀ α hD₀ hF₀
    · have hF₁ : FalsifiesLits α C₁ := by
        intro l hl
        rcases Set.mem_insert_iff.mp (hs₁ hl) with rfl | hC
        · simpa using hv
        · exact hF l hC
      simpa [toSTree, STree.find, hv] using ih₁ C₁ α hD₁ hF₁

/-- A refutation (a derivation of the empty clause) gives a search tree. -/
theorem toSTree_solves (t : RTree n) (ht : t.Derives ∅) : t.toSTree.Solves :=
  fun α => t.toSTree_find ∅ α ht fun l hl => absurd hl (Set.notMem_empty l)

end RTree

/-- **Every tree-like resolution refutation of the pigeonhole principle with `n + 1` pigeons
and `n` holes has at least `2 ^ n` leaves.** -/
theorem php_treelike_resolution_lower_bound (t : RTree n) (ht : t.Derives ∅) :
    2 ^ n ≤ t.size := by
  rw [← t.leaves_toSTree]
  exact php_search_lower_bound _ (t.toSTree_solves ht)

end PvsNP.PHP
