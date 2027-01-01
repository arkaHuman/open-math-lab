import Mathlib
import PvsNP.CSP

/-!
# Fortune's theorem: the pruned search of the self-reduction tree and its step count

Fortune (1979) proved: if the complement of SAT many-one reduces in polynomial time to a
sparse set, then P = NP.  The proof searches the self-reduction tree of a formula depth
first and prunes it.  Whenever a subtree has been searched without finding a satisfying
assignment, the value of the reduction (the *code*) at its root is remembered as known
unsatisfiable, and a node whose code is already remembered is not searched.  Sparseness
bounds the number of codes that can be remembered, and hence the work.

This file formalizes that search procedure and its step count in an abstract setting, and
instantiates it with CNF formulas.

## Setting

Nodes are partial assignments `u : List Bool`; the root is `[]`, the children of `u` are
`u ++ [false]` and `u ++ [true]`, and the leaves have length `n`.

* `SelfReducible n sat leafSat`: `sat` is tested by `leafSat` at the leaves, and an inner
  node is satisfiable exactly when one of its children is.
* `Codes n sat f S`: for nodes of depth at most `n`, `¬ sat u ↔ f u ∈ S`, where `S` is a
  finite set.  `S` is not an input of the algorithm; it appears only in the analysis.
* `search leafSat f h u m : Result C` searches the subtree of height `h` below `u` with memo
  `m` and returns `found`, the new `memo`, `steps` (the number of nodes that were not
  pruned) and `calls` (the number of all nodes visited, pruned ones included; each call
  evaluates `f` once).

## Main results

* `search_induction`: an induction principle over the six ways a call of `search` can end.
* **Invariant** `memo_subset`: a memo inside `S` stays inside `S`.
* **Correctness** `found_iff`, `found_root_iff`: started with a memo inside `S`, the search
  reports `found` exactly when the node is satisfiable.
* **Step count** `steps_add_le`: for every call at height `h`,
  `steps ≤ (h + 1) * (number of codes added) + (h + 1 if found, else 0)`.  Hence
  `steps_le`: the search from the root takes at most `(n + 1) * (|S| + 1)` steps, and
  `steps_le_of_not_sat`: at most `(n + 1) * |S|` if the root is unsatisfiable.
  `calls_le`, `calls_root_le`: `calls ≤ 2 * steps + 1 ≤ 2 * (n + 1) * (|S| + 1) + 1`.
* **Sharper count without collisions** `steps_le_of_noCollision`: if no node shares its code
  with a proper descendant (`NoCollision`), then `steps ≤ |S| + n + 1`.  Tagging codes with
  the depth removes collisions (`noCollision_length`, `Codes.withLength`,
  `steps_withLength_le`) at the price of a code set of size `(n + 1) * |S|`.
* **The bound `|S| + n + 1` is false in general.** A node that is left without a satisfying
  leaf adds its code, but a descendant with the same code may have added it already, so the
  node is not paid for by a new code.  `exists_instance_steps`: for `k ≤ n` the code
  `firstBits k` on an instance without satisfying leaves has fewer than `2 ^ (k + 1)` codes
  and takes exactly `2 ^ k * (n - k + 2) - 1` steps.  Consequences: `exists_steps_gt` (no
  bound of the form `a * |S| + n + 1` holds), `exists_instance_steps_ge`
  (`(|S| + 1) * (n - k + 2) ≤ 2 * (steps + 1)`, so for `k` small compared with `n` the bound
  `steps_le_of_not_sat` is sharp up to a factor of about `2`), and `exists_instance_tight`
  (`steps_le_of_not_sat` is attained when `|S| = 1`).
* **Contrast** `plain`, `plain_fst_iff`, `plain_snd_of_not_sat`: the same search without a
  memo is correct and takes `2 ^ (h + 1) - 1` steps on an unsatisfiable node of height `h`.
* `codes_oracle`, `steps_oracle_le`: the hypotheses are consistent for every instance (with
  a non-computable code function).
* **CNF formulas** (`PvsNP.SAT.CNF (Fin n)` from `PvsNP/CSP.lean`): `SatBelow φ u` says that
  the partial assignment `u` extends to a satisfying assignment, `selfReducible_cnf` is the
  self-reduction, `restrict φ u` is the restricted formula and `satisfiable_restrict` its
  specification.  `sat_search`, `fortune_cnf`, `fortune_cnf_of_reduction`: if `g` maps the
  restrictions of `φ` to codes so that unsatisfiable ones go exactly into a set with at most
  `p` relevant members, the search decides satisfiability of `φ` in at most
  `(n + 1) * (p + 1)` steps and at most `2 * (n + 1) * (p + 1) + 1` evaluations of `g`.

## Proof ideas

Correctness is an induction over the run: a pruned node has its code in `S`, so it is
unsatisfiable; a code is added only after both children were found unsatisfiable.  The step
count `steps_add_le` is also an induction over the run.  A node that is left without a
satisfying leaf has its code in the memo afterwards but not before.  Either the node adds
the code itself, or the code was added below it, so at least one code was added below it;
in both cases the number of added codes, multiplied by the height plus one, absorbs the
step spent at the node.  The nodes at which a satisfying leaf is found form one path of at
most `n + 1` nodes.  Under `NoCollision` the second case cannot happen and every such node
adds a new code.

## What is not proved

Turing machines, polynomial time, the classes P and NP, many-one reductions and sparse sets
are not formalized here.  So the statement "P = NP would follow from a sparse coNP-hard set"
is NOT proved in this file; only its combinatorial core is: the pruned search is correct and
visits a number of tree nodes that is polynomial in `n` and in the number of relevant codes.
The costs of evaluating the code function, of the memo operations and of the leaf test are
not measured.  No sparse coNP-hard set is known (by Fortune's theorem, which is not proved
here, one can exist only if P = NP), so no polynomial-time code function with polynomially
bounded code sets is known.  Nothing here decides or bears directly on whether P = NP.
-/

open Finset

namespace PvsNP.Fortune

variable {C : Type*} [DecidableEq C]

/-! ## Part 1: the search procedure -/

/-- What a search returns: whether a satisfying leaf was found, the memo of codes known to be
unsatisfiable, the number of searched nodes that were not pruned, and the number of all
nodes at which the search was called. -/
structure Result (C : Type*) where
  /-- A satisfying leaf was found below the node. -/
  found : Bool
  /-- The memo of codes after the search. -/
  memo : Finset C
  /-- The number of nodes that were searched and not pruned. -/
  steps : ℕ
  /-- The number of nodes at which the search was called, pruned ones included. -/
  calls : ℕ

/-- Fortune's depth-first search with pruning.  `search leafSat f h u m` searches the subtree
of height `h` below the node `u` with memo `m`.  A node whose code `f u` is in the memo is
pruned.  A leaf is tested with `leafSat`.  At an inner node the child `u ++ [false]` is
searched, then (unless a satisfying leaf was found) the child `u ++ [true]` with the updated
memo.  Whenever a node is left without a satisfying leaf its code is added to the memo. -/
def search (leafSat : List Bool → Bool) (f : List Bool → C) :
    ℕ → List Bool → Finset C → Result C
  | 0, u, m =>
    if f u ∈ m then ⟨false, m, 0, 1⟩
    else if leafSat u then ⟨true, m, 1, 1⟩
    else ⟨false, insert (f u) m, 1, 1⟩
  | h + 1, u, m =>
    if f u ∈ m then ⟨false, m, 0, 1⟩
    else
      let r₀ := search leafSat f h (u ++ [false]) m
      if r₀.found then ⟨true, r₀.memo, 1 + r₀.steps, 1 + r₀.calls⟩
      else
        let r₁ := search leafSat f h (u ++ [true]) r₀.memo
        if r₁.found then
          ⟨true, r₁.memo, 1 + r₀.steps + r₁.steps, 1 + r₀.calls + r₁.calls⟩
        else
          ⟨false, insert (f u) r₁.memo, 1 + r₀.steps + r₁.steps, 1 + r₀.calls + r₁.calls⟩

section Equations

variable {leafSat : List Bool → Bool} {f : List Bool → C} {h : ℕ} {u : List Bool}
  {m : Finset C}

/-- A node whose code is in the memo is pruned. -/
theorem search_of_mem (hp : f u ∈ m) : search leafSat f h u m = ⟨false, m, 0, 1⟩ := by
  cases h <;> simp [search, hp]

/-- A satisfying leaf that is not pruned is reported. -/
theorem search_zero_of_true (hp : f u ∉ m) (hl : leafSat u = true) :
    search leafSat f 0 u m = ⟨true, m, 1, 1⟩ := by
  simp [search, hp, hl]

/-- A non-satisfying leaf that is not pruned has its code added to the memo. -/
theorem search_zero_of_false (hp : f u ∉ m) (hl : leafSat u = false) :
    search leafSat f 0 u m = ⟨false, insert (f u) m, 1, 1⟩ := by
  simp [search, hp, hl]

/-- Inner node, satisfying leaf found below the first child. -/
theorem search_succ_of_found₀ (hp : f u ∉ m)
    (h0 : (search leafSat f h (u ++ [false]) m).found = true) :
    search leafSat f (h + 1) u m =
      ⟨true, (search leafSat f h (u ++ [false]) m).memo,
        1 + (search leafSat f h (u ++ [false]) m).steps,
        1 + (search leafSat f h (u ++ [false]) m).calls⟩ := by
  simp [search, hp, h0]

/-- Inner node, satisfying leaf found below the second child. -/
theorem search_succ_of_found₁ (hp : f u ∉ m)
    (h0 : (search leafSat f h (u ++ [false]) m).found = false)
    (h1 : (search leafSat f h (u ++ [true])
      (search leafSat f h (u ++ [false]) m).memo).found = true) :
    search leafSat f (h + 1) u m =
      ⟨true, (search leafSat f h (u ++ [true]) (search leafSat f h (u ++ [false]) m).memo).memo,
        1 + (search leafSat f h (u ++ [false]) m).steps +
          (search leafSat f h (u ++ [true]) (search leafSat f h (u ++ [false]) m).memo).steps,
        1 + (search leafSat f h (u ++ [false]) m).calls +
          (search leafSat f h (u ++ [true])
            (search leafSat f h (u ++ [false]) m).memo).calls⟩ := by
  simp [search, hp, h0, h1]

/-- Inner node, no satisfying leaf below either child: the code of the node is added. -/
theorem search_succ_of_notFound (hp : f u ∉ m)
    (h0 : (search leafSat f h (u ++ [false]) m).found = false)
    (h1 : (search leafSat f h (u ++ [true])
      (search leafSat f h (u ++ [false]) m).memo).found = false) :
    search leafSat f (h + 1) u m =
      ⟨false, insert (f u)
        (search leafSat f h (u ++ [true]) (search leafSat f h (u ++ [false]) m).memo).memo,
        1 + (search leafSat f h (u ++ [false]) m).steps +
          (search leafSat f h (u ++ [true]) (search leafSat f h (u ++ [false]) m).memo).steps,
        1 + (search leafSat f h (u ++ [false]) m).calls +
          (search leafSat f h (u ++ [true])
            (search leafSat f h (u ++ [false]) m).memo).calls⟩ := by
  simp [search, hp, h0, h1]

end Equations

/-- Induction along a run of `search`: to prove a property `P h u m r` of every call
(height `h`, node `u`, memo `m`, result `r`) it is enough to treat the six ways a call can
end, assuming the property for the recursive calls. -/
theorem search_induction (leafSat : List Bool → Bool) (f : List Bool → C)
    {P : ℕ → List Bool → Finset C → Result C → Prop}
    (pruned : ∀ h u m, f u ∈ m → P h u m ⟨false, m, 0, 1⟩)
    (leafTrue : ∀ u m, f u ∉ m → leafSat u = true → P 0 u m ⟨true, m, 1, 1⟩)
    (leafFalse : ∀ u m, f u ∉ m → leafSat u = false →
      P 0 u m ⟨false, insert (f u) m, 1, 1⟩)
    (found₀ : ∀ h u m r₀, f u ∉ m → P h (u ++ [false]) m r₀ → r₀.found = true →
      P (h + 1) u m ⟨true, r₀.memo, 1 + r₀.steps, 1 + r₀.calls⟩)
    (found₁ : ∀ h u m r₀ r₁, f u ∉ m → P h (u ++ [false]) m r₀ → r₀.found = false →
      P h (u ++ [true]) r₀.memo r₁ → r₁.found = true →
      P (h + 1) u m ⟨true, r₁.memo, 1 + r₀.steps + r₁.steps, 1 + r₀.calls + r₁.calls⟩)
    (notFound : ∀ h u m r₀ r₁, f u ∉ m → P h (u ++ [false]) m r₀ → r₀.found = false →
      P h (u ++ [true]) r₀.memo r₁ → r₁.found = false →
      P (h + 1) u m
        ⟨false, insert (f u) r₁.memo, 1 + r₀.steps + r₁.steps, 1 + r₀.calls + r₁.calls⟩) :
    ∀ h u m, P h u m (search leafSat f h u m) := by
  intro h
  induction h with
  | zero =>
    intro u m
    by_cases hp : f u ∈ m
    · rw [search_of_mem hp]
      exact pruned 0 u m hp
    · cases hl : leafSat u
      · rw [search_zero_of_false hp hl]
        exact leafFalse u m hp hl
      · rw [search_zero_of_true hp hl]
        exact leafTrue u m hp hl
  | succ h ih =>
    intro u m
    by_cases hp : f u ∈ m
    · rw [search_of_mem hp]
      exact pruned _ u m hp
    · cases h0 : (search leafSat f h (u ++ [false]) m).found
      · cases h1 : (search leafSat f h (u ++ [true])
          (search leafSat f h (u ++ [false]) m).memo).found
        · rw [search_succ_of_notFound hp h0 h1]
          exact notFound h u m _ _ hp (ih _ _) h0 (ih _ _) h1
        · rw [search_succ_of_found₁ hp h0 h1]
          exact found₁ h u m _ _ hp (ih _ _) h0 (ih _ _) h1
      · rw [search_succ_of_found₀ hp h0]
        exact found₀ h u m _ hp (ih _ _) h0

/-- The memo only grows. -/
theorem subset_memo (leafSat : List Bool → Bool) (f : List Bool → C) (h : ℕ) (u : List Bool)
    (m : Finset C) : m ⊆ (search leafSat f h u m).memo := by
  refine search_induction leafSat f (P := fun _ _ m r => m ⊆ r.memo) ?_ ?_ ?_ ?_ ?_ ?_ h u m
  · intro h u m _
    exact Subset.rfl
  · intro u m _ _
    exact Subset.rfl
  · intro u m _ _
    exact subset_insert _ _
  · intro h u m r₀ _ h0 _
    exact h0
  · intro h u m r₀ r₁ _ h0 _ h1 _
    exact h0.trans h1
  · intro h u m r₀ r₁ _ h0 _ h1 _
    exact (h0.trans h1).trans (subset_insert _ _)

/-- Every call is counted, and a call costs at most one step: `steps ≤ calls`. -/
theorem steps_le_calls (leafSat : List Bool → Bool) (f : List Bool → C) (h : ℕ)
    (u : List Bool) (m : Finset C) :
    (search leafSat f h u m).steps ≤ (search leafSat f h u m).calls := by
  refine search_induction leafSat f (P := fun _ _ _ r => r.steps ≤ r.calls)
    ?_ ?_ ?_ ?_ ?_ ?_ h u m
  · intro h u m _
    exact Nat.zero_le _
  · intro u m _ _
    exact le_rfl
  · intro u m _ _
    exact le_rfl
  · intro h u m r₀ _ h0 _
    show 1 + r₀.steps ≤ 1 + r₀.calls
    omega
  · intro h u m r₀ r₁ _ h0 _ h1 _
    show 1 + r₀.steps + r₁.steps ≤ 1 + r₀.calls + r₁.calls
    omega
  · intro h u m r₀ r₁ _ h0 _ h1 _
    show 1 + r₀.steps + r₁.steps ≤ 1 + r₀.calls + r₁.calls
    omega

/-- A node that is not pruned calls the search on at most two children, so the number of
calls is at most twice the number of steps, plus one. -/
theorem calls_le (leafSat : List Bool → Bool) (f : List Bool → C) (h : ℕ) (u : List Bool)
    (m : Finset C) :
    (search leafSat f h u m).calls ≤ 2 * (search leafSat f h u m).steps + 1 := by
  refine search_induction leafSat f (P := fun _ _ _ r => r.calls ≤ 2 * r.steps + 1)
    ?_ ?_ ?_ ?_ ?_ ?_ h u m
  · intro h u m _
    exact le_rfl
  · intro u m _ _
    show 1 ≤ 2 * 1 + 1
    omega
  · intro u m _ _
    show 1 ≤ 2 * 1 + 1
    omega
  · intro h u m r₀ _ h0 _
    show 1 + r₀.calls ≤ 2 * (1 + r₀.steps) + 1
    omega
  · intro h u m r₀ r₁ _ h0 _ h1 _
    show 1 + r₀.calls + r₁.calls ≤ 2 * (1 + r₀.steps + r₁.steps) + 1
    omega
  · intro h u m r₀ r₁ _ h0 _ h1 _
    show 1 + r₀.calls + r₁.calls ≤ 2 * (1 + r₀.steps + r₁.steps) + 1
    omega

/-! ## Part 2: correctness and the step count -/

/-- `sat` is a self-reducible property of the nodes of the binary tree of depth `n`: at a
leaf it is tested by `leafSat`, and an inner node has it exactly when one of its two
children has it. -/
structure SelfReducible (n : ℕ) (sat : List Bool → Prop) (leafSat : List Bool → Bool) :
    Prop where
  /-- At depth `n` the property is tested by `leafSat`. -/
  leaf : ∀ u, u.length = n → (sat u ↔ leafSat u = true)
  /-- Above depth `n` the property holds exactly when it holds at one of the children. -/
  branch : ∀ u, u.length < n → (sat u ↔ sat (u ++ [false]) ∨ sat (u ++ [true]))

/-- The code function `f` reduces unsatisfiability of the nodes of depth at most `n` to
membership in the finite set `S`. -/
def Codes (n : ℕ) (sat : List Bool → Prop) (f : List Bool → C) (S : Finset C) : Prop :=
  ∀ u, u.length ≤ n → (¬ sat u ↔ f u ∈ S)

section Correct

variable {n : ℕ} {sat : List Bool → Prop} {leafSat : List Bool → Bool} {f : List Bool → C}
  {S : Finset C}

/-- Invariant and correctness together: started at a node of depth `n - h` with a memo
inside `S`, the search ends with a memo inside `S` and reports `found` exactly when the node
is satisfiable. -/
theorem search_spec (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) (h : ℕ)
    (u : List Bool) (m : Finset C) (hu : u.length + h = n) (hm : m ⊆ S) :
    (search leafSat f h u m).memo ⊆ S ∧ ((search leafSat f h u m).found = true ↔ sat u) := by
  refine search_induction leafSat f (P := fun h u m r => u.length + h = n → m ⊆ S →
    r.memo ⊆ S ∧ (r.found = true ↔ sat u)) ?_ ?_ ?_ ?_ ?_ ?_ h u m hu hm
  · intro h u m hp hu hm
    have hns : ¬ sat u := (hS u (by omega)).2 (hm hp)
    exact ⟨hm, by simp [hns]⟩
  · intro u m _ hl hu hm
    exact ⟨hm, by simp [(H.leaf u (by omega)).2 hl]⟩
  · intro u m _ hl hu hm
    have hns : ¬ sat u := fun hs => by
      have := (H.leaf u (by omega)).1 hs
      simp [hl] at this
    exact ⟨insert_subset ((hS u (by omega)).1 hns) hm, by simp [hns]⟩
  · intro h u m r₀ _ ih0 h0 hu hm
    have hl : (u ++ [false]).length + h = n := by
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨hm0, hs0⟩ := ih0 hl hm
    exact ⟨hm0, by simp [(H.branch u (by omega)).2 (Or.inl (hs0.1 h0))]⟩
  · intro h u m r₀ r₁ _ ih0 h0 ih1 h1 hu hm
    have hl : ∀ b : Bool, (u ++ [b]).length + h = n := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨hm0, -⟩ := ih0 (hl false) hm
    obtain ⟨hm1, hs1⟩ := ih1 (hl true) hm0
    exact ⟨hm1, by simp [(H.branch u (by omega)).2 (Or.inr (hs1.1 h1))]⟩
  · intro h u m r₀ r₁ _ ih0 h0 ih1 h1 hu hm
    have hl : ∀ b : Bool, (u ++ [b]).length + h = n := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨hm0, hs0⟩ := ih0 (hl false) hm
    obtain ⟨hm1, hs1⟩ := ih1 (hl true) hm0
    have hns : ¬ sat u := by
      rw [H.branch u (by omega)]
      rintro (hs | hs)
      · rw [← hs0, h0] at hs
        exact Bool.false_ne_true hs
      · rw [← hs1, h1] at hs
        exact Bool.false_ne_true hs
    exact ⟨insert_subset ((hS u (by omega)).1 hns) hm1, by simp [hns]⟩

/-- **Invariant.** If the memo is inside `S` before a search, it is inside `S` after it:
only codes of unsatisfiable nodes are ever added. -/
theorem memo_subset (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) {h : ℕ}
    {u : List Bool} {m : Finset C} (hu : u.length + h = n) (hm : m ⊆ S) :
    (search leafSat f h u m).memo ⊆ S :=
  (search_spec H hS h u m hu hm).1

/-- **Correctness.** Started with a memo inside `S`, the search reports `found` exactly when
the node is satisfiable. -/
theorem found_iff (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) {h : ℕ}
    {u : List Bool} {m : Finset C} (hu : u.length + h = n) (hm : m ⊆ S) :
    (search leafSat f h u m).found = true ↔ sat u :=
  (search_spec H hS h u m hu hm).2

/-- **Correctness at the root.** The search from the root with the empty memo decides
whether the root is satisfiable. -/
theorem found_root_iff (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) :
    (search leafSat f n [] ∅).found = true ↔ sat [] :=
  found_iff H hS (by simp) (empty_subset S)

end Correct

/-- **Step count against memo growth.** Every search at height `h` satisfies
`steps ≤ (h + 1) * (number of codes added) + (h + 1 if found, else 0)`; written without
subtraction.  No hypothesis on `f` or the memo is needed. -/
theorem steps_add_le (leafSat : List Bool → Bool) (f : List Bool → C) (h : ℕ) (u : List Bool)
    (m : Finset C) :
    (search leafSat f h u m).steps + (h + 1) * #m ≤
      (h + 1) * #(search leafSat f h u m).memo +
        if (search leafSat f h u m).found = true then h + 1 else 0 := by
  refine (search_induction leafSat f (P := fun h _ m r => m ⊆ r.memo ∧
    r.steps + (h + 1) * #m ≤ (h + 1) * #r.memo + if r.found = true then h + 1 else 0)
    ?_ ?_ ?_ ?_ ?_ ?_ h u m).2
  · intro h u m _
    exact ⟨Subset.rfl, by simp⟩
  · intro u m _ _
    refine ⟨Subset.rfl, ?_⟩
    simp only [↓reduceIte]
    omega
  · intro u m hp _
    refine ⟨subset_insert _ _, ?_⟩
    simp only [card_insert_of_notMem hp, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro h u m r₀ _ ih0 h0
    obtain ⟨hsub0, hle0⟩ := ih0
    have hc0 := card_le_card hsub0
    simp only [h0, ↓reduceIte] at hle0
    refine ⟨hsub0, ?_⟩
    simp only [↓reduceIte]
    nlinarith
  · intro h u m r₀ r₁ _ ih0 h0 ih1 h1
    obtain ⟨hsub0, hle0⟩ := ih0
    obtain ⟨hsub1, hle1⟩ := ih1
    have hc := card_le_card (hsub0.trans hsub1)
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hle0
    simp only [h1, ↓reduceIte] at hle1
    refine ⟨hsub0.trans hsub1, ?_⟩
    simp only [↓reduceIte]
    nlinarith
  · intro h u m r₀ r₁ hp ih0 h0 ih1 h1
    obtain ⟨hsub0, hle0⟩ := ih0
    obtain ⟨hsub1, hle1⟩ := ih1
    have hsub : m ⊆ r₁.memo := hsub0.trans hsub1
    have hk1 : #m + 1 ≤ #(insert (f u) r₁.memo) := by
      rw [← card_insert_of_notMem hp]
      exact card_le_card (insert_subset_insert _ hsub)
    have hk2 : #r₁.memo ≤ #(insert (f u) r₁.memo) := card_le_card (subset_insert _ _)
    have hk3 := Nat.mul_le_mul_left (h + 1) hk2
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hle0
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle1
    refine ⟨hsub.trans (subset_insert _ _), ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith

section Bounds

variable {n : ℕ} {sat : List Bool → Prop} {leafSat : List Bool → Bool} {f : List Bool → C}
  {S : Finset C}

/-- Step bound from an arbitrary node: with a memo `m ⊆ S` at height `h`,
`steps ≤ (h + 1) * (|S| - |m| + 1)`; written without subtraction. -/
theorem steps_add_le_of_subset (H : SelfReducible n sat leafSat) (hS : Codes n sat f S)
    {h : ℕ} {u : List Bool} {m : Finset C} (hu : u.length + h = n) (hm : m ⊆ S) :
    (search leafSat f h u m).steps + (h + 1) * #m ≤ (h + 1) * (#S + 1) := by
  have h1 := steps_add_le leafSat f h u m
  have h2 := Nat.mul_le_mul_left (h + 1) (card_le_card (memo_subset H hS hu hm))
  split_ifs at h1 <;> nlinarith

/-- **Step bound.** The search from the root with the empty memo works on at most
`(n + 1) * (|S| + 1)` nodes. -/
theorem steps_le (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) :
    (search leafSat f n [] ∅).steps ≤ (n + 1) * (#S + 1) := by
  simpa using steps_add_le_of_subset H hS (h := n) (u := []) (m := ∅) (by simp)
    (empty_subset S)

/-- **Step bound, unsatisfiable case.** If the root is unsatisfiable the search works on at
most `(n + 1) * |S|` nodes. -/
theorem steps_le_of_not_sat (H : SelfReducible n sat leafSat) (hS : Codes n sat f S)
    (hns : ¬ sat []) : (search leafSat f n [] ∅).steps ≤ (n + 1) * #S := by
  have h1 := steps_add_le leafSat f n [] ∅
  have h2 := Nat.mul_le_mul_left (n + 1)
    (card_le_card (memo_subset H hS (h := n) (u := []) (m := ∅) (by simp) (empty_subset S)))
  have hf : ¬ (search leafSat f n [] ∅).found = true := by
    rwa [found_root_iff H hS]
  simp only [hf, card_empty, mul_zero, add_zero] at h1
  exact h1.trans h2

/-- **Call bound.** Counting pruned nodes as well, the search from the root is called on at
most `2 * (n + 1) * (|S| + 1) + 1` nodes; each call evaluates `f` once. -/
theorem calls_root_le (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) :
    (search leafSat f n [] ∅).calls ≤ 2 * ((n + 1) * (#S + 1)) + 1 := by
  have h1 := calls_le leafSat f n [] ∅
  have h2 := steps_le H hS
  omega

end Bounds

/-! ### The sharper bound when a node never shares its code with a descendant -/

/-- No node shares its code with one of its proper descendants of depth at most `n`. -/
def NoCollision (n : ℕ) (f : List Bool → C) : Prop :=
  ∀ u v : List Bool, u <+: v → u ≠ v → v.length ≤ n → f u ≠ f v

/-- Under `NoCollision` every node that is left without a satisfying leaf adds a code that
is new, so `steps ≤ (number of codes added) + (h + 1 if found, else 0)`. -/
theorem steps_add_card_le_of_noCollision {n : ℕ} {f : List Bool → C} (hf : NoCollision n f)
    (leafSat : List Bool → Bool) (h : ℕ) (u : List Bool) (m : Finset C)
    (hu : u.length + h = n) :
    (search leafSat f h u m).steps + #m ≤ #(search leafSat f h u m).memo +
      if (search leafSat f h u m).found = true then h + 1 else 0 := by
  refine (search_induction leafSat f (P := fun h u m r => u.length + h = n →
    (∀ c ∈ r.memo, c ∈ m ∨ ∃ v, u <+: v ∧ v.length ≤ n ∧ f v = c) ∧
    r.steps + #m ≤ #r.memo + if r.found = true then h + 1 else 0)
    ?_ ?_ ?_ ?_ ?_ ?_ h u m hu).2
  · intro h u m _ _
    exact ⟨fun c hc => Or.inl hc, by simp⟩
  · intro u m _ _ _
    refine ⟨fun c hc => Or.inl hc, ?_⟩
    simp only [↓reduceIte]
    omega
  · intro u m hp _ hu
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases mem_insert.1 hc with rfl | hc
      · exact Or.inr ⟨u, List.prefix_refl u, by omega, rfl⟩
      · exact Or.inl hc
    · simp only [card_insert_of_notMem hp, Bool.false_eq_true, ↓reduceIte]
      omega
  · intro h u m r₀ _ ih0 h0 hu
    have hl : (u ++ [false]).length + h = n := by
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨ho0, hle0⟩ := ih0 hl
    simp only [h0, ↓reduceIte] at hle0
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases ho0 c hc with hc | ⟨v, hv, hvn, rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨v, (List.prefix_append u _).trans hv, hvn, rfl⟩
    · simp only [↓reduceIte]
      omega
  · intro h u m r₀ r₁ _ ih0 h0 ih1 h1 hu
    have hl : ∀ b : Bool, (u ++ [b]).length + h = n := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨ho0, hle0⟩ := ih0 (hl false)
    obtain ⟨ho1, hle1⟩ := ih1 (hl true)
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hle0
    simp only [h1, ↓reduceIte] at hle1
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases ho1 c hc with hc | ⟨v, hv, hvn, rfl⟩
      · rcases ho0 c hc with hc | ⟨v, hv, hvn, rfl⟩
        · exact Or.inl hc
        · exact Or.inr ⟨v, (List.prefix_append u _).trans hv, hvn, rfl⟩
      · exact Or.inr ⟨v, (List.prefix_append u _).trans hv, hvn, rfl⟩
    · simp only [↓reduceIte]
      omega
  · intro h u m r₀ r₁ hp ih0 h0 ih1 h1 hu
    have hl : ∀ b : Bool, (u ++ [b]).length + h = n := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨ho0, hle0⟩ := ih0 (hl false)
    obtain ⟨ho1, hle1⟩ := ih1 (hl true)
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hle0
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle1
    have hbelow : ∀ (b : Bool) (v : List Bool), (u ++ [b]) <+: v → v.length ≤ n →
        f v ≠ f u := by
      intro b v hv hvn heq
      have hlen := hv.length_le
      rw [List.length_append, List.length_singleton] at hlen
      refine hf u v ((List.prefix_append u _).trans hv) ?_ hvn heq.symm
      rintro rfl
      omega
    have hnew : f u ∉ r₁.memo := by
      intro hc
      rcases ho1 _ hc with hc | ⟨v, hv, hvn, heq⟩
      · rcases ho0 _ hc with hc | ⟨v, hv, hvn, heq⟩
        · exact hp hc
        · exact hbelow false v hv hvn heq
      · exact hbelow true v hv hvn heq
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases mem_insert.1 hc with rfl | hc
      · exact Or.inr ⟨u, List.prefix_refl u, by omega, rfl⟩
      · rcases ho1 c hc with hc | ⟨v, hv, hvn, rfl⟩
        · rcases ho0 c hc with hc | ⟨v, hv, hvn, rfl⟩
          · exact Or.inl hc
          · exact Or.inr ⟨v, (List.prefix_append u _).trans hv, hvn, rfl⟩
        · exact Or.inr ⟨v, (List.prefix_append u _).trans hv, hvn, rfl⟩
    · simp only [card_insert_of_notMem hnew, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Sharper step bound.** If no node shares its code with a proper descendant, the search
from the root works on at most `|S| + n + 1` nodes. -/
theorem steps_le_of_noCollision {n : ℕ} {sat : List Bool → Prop}
    {leafSat : List Bool → Bool} {f : List Bool → C} {S : Finset C}
    (H : SelfReducible n sat leafSat) (hS : Codes n sat f S) (hf : NoCollision n f) :
    (search leafSat f n [] ∅).steps ≤ #S + n + 1 := by
  have h1 := steps_add_card_le_of_noCollision hf leafSat n [] ∅ (by simp)
  have h2 := card_le_card
    (memo_subset H hS (h := n) (u := []) (m := ∅) (by simp) (empty_subset S))
  split_ifs at h1 <;> simp only [card_empty] at h1 <;> omega

omit [DecidableEq C] in
/-- Pairing a code with the depth of its node removes all collisions. -/
theorem noCollision_length (n : ℕ) (f : List Bool → C) :
    NoCollision n fun u => (u.length, f u) := by
  intro u v huv hne _ heq
  exact hne (huv.eq_of_length (congrArg Prod.fst heq))

omit [DecidableEq C] in
/-- Pairing codes with depths turns a code set `S` into the code set
`{0, …, n} × S`, of size `(n + 1) * |S|`. -/
theorem Codes.withLength {n : ℕ} {sat : List Bool → Prop} {f : List Bool → C} {S : Finset C}
    (hS : Codes n sat f S) :
    Codes n sat (fun u => (u.length, f u)) (range (n + 1) ×ˢ S) := by
  intro u hu
  show ¬ sat u ↔ (u.length, f u) ∈ range (n + 1) ×ˢ S
  rw [hS u hu, mem_product, mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le hu, h⟩, fun h => h.2⟩

/-- With depth-tagged codes the search from the root works on at most
`(n + 1) * |S| + n + 1` nodes: the number of `steps_le`, obtained here from the sharper
bound applied to the depth-tagged code function. -/
theorem steps_withLength_le {n : ℕ} {sat : List Bool → Prop} {leafSat : List Bool → Bool}
    {f : List Bool → C} {S : Finset C} (H : SelfReducible n sat leafSat)
    (hS : Codes n sat f S) :
    (search leafSat (fun u => (u.length, f u)) n [] ∅).steps ≤ (n + 1) * #S + n + 1 := by
  have h := steps_le_of_noCollision H hS.withLength (noCollision_length n f)
  rwa [card_product, card_range] at h

/-! ### The general bound cannot be improved to `|S| + n + 1` -/

section LowerBound

/-- If all nodes below `u` carry the same code `c`, no leaf below `u` is satisfying and `c`
is not in the memo, the search walks down the leftmost path and prunes the second child of
every node on it: `h + 1` steps for a single new code. -/
theorem search_of_const {leafSat : List Bool → Bool} {f : List Bool → C} {c : C} :
    ∀ (h : ℕ) (u : List Bool) (m : Finset C), (∀ v, u <+: v → f v = c) →
      (∀ v, u <+: v → leafSat v = false) → c ∉ m →
      (search leafSat f h u m).found = false ∧ (search leafSat f h u m).memo = insert c m ∧
        (search leafSat f h u m).steps = h + 1
  | 0, u, m, hf, hl, hc => by
    have hfu := hf u (List.prefix_refl u)
    have hp : f u ∉ m := by rwa [hfu]
    rw [search_zero_of_false hp (hl u (List.prefix_refl u)), hfu]
    exact ⟨rfl, rfl, rfl⟩
  | h + 1, u, m, hf, hl, hc => by
    have hfu := hf u (List.prefix_refl u)
    have hp : f u ∉ m := by rwa [hfu]
    have hsub : ∀ (b : Bool) (v : List Bool), (u ++ [b]) <+: v → u <+: v :=
      fun b v hv => (List.prefix_append u [b]).trans hv
    obtain ⟨h0f, h0m, h0s⟩ := search_of_const h (u ++ [false]) m
      (fun v hv => hf v (hsub _ v hv)) (fun v hv => hl v (hsub _ v hv)) hc
    have h1 : search leafSat f h (u ++ [true]) (search leafSat f h (u ++ [false]) m).memo =
        ⟨false, insert c m, 0, 1⟩ := by
      rw [h0m]
      refine search_of_mem ?_
      rw [hf _ (List.prefix_append u [true])]
      exact mem_insert_self c m
    rw [search_succ_of_notFound hp h0f (by rw [h1]), h1, h0s, hfu]
    refine ⟨rfl, by simp, ?_⟩
    show 1 + (h + 1) + 0 = h + 1 + 1
    omega

/-- The code function of the slow instances: the first `k` decisions of a node. -/
def firstBits (k : ℕ) (v : List Bool) : List Bool := v.take k

/-- The search with the code `firstBits k` (the first `k` decisions) on an instance without
satisfying leaves: below a node `u` of depth `k - j`, with no code extending `u` in the memo,
it takes exactly `2 ^ j * (h + 2) - 1` steps, where `h` is the height below depth `k`. -/
theorem search_take (k h : ℕ) :
    ∀ (j : ℕ) (u : List Bool) (m : Finset (List Bool)), u.length + j = k →
      (∀ c ∈ m, ¬ u <+: c) →
      (search (fun _ => false) (firstBits k) (h + j) u m).found = false ∧
      (search (fun _ => false) (firstBits k) (h + j) u m).steps + 1 =
        2 ^ j * (h + 2) ∧
      ∀ c ∈ (search (fun _ => false) (firstBits k) (h + j) u m).memo,
        c ∈ m ∨ u <+: c
  | 0, u, m, hu, hm => by
    have hk : u.length = k := by omega
    obtain ⟨hf, hmemo, hs⟩ := search_of_const (leafSat := fun _ => false)
      (f := firstBits k) (c := u) h u m
      (fun v hv => by
        show v.take k = u
        rw [← hk]
        exact (List.prefix_iff_eq_take.1 hv).symm)
      (fun _ _ => rfl) (fun hc => hm u hc (List.prefix_refl u))
    refine ⟨hf, ?_, fun c hc => ?_⟩
    · show (search (fun _ => false) (firstBits k) h u m).steps + 1 =
        2 ^ 0 * (h + 2)
      rw [hs]
      omega
    · have hc' : c ∈ insert u m := by
        rw [← hmemo]
        exact hc
      rcases mem_insert.1 hc' with rfl | hc'
      · exact Or.inr (List.prefix_refl _)
      · exact Or.inl hc'
  | j + 1, u, m, hu, hm => by
    have hfu : firstBits k u = u := List.take_of_length_le (by omega)
    have hp : firstBits k u ∉ m := by
      rw [hfu]
      exact fun hc => hm u hc (List.prefix_refl u)
    have hl : ∀ b : Bool, (u ++ [b]).length + j = k := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    obtain ⟨h0f, h0s, h0m⟩ := search_take k h j (u ++ [false]) m (hl false)
      (fun c hc hpre => hm c hc ((List.prefix_append u _).trans hpre))
    obtain ⟨h1f, h1s, h1m⟩ := search_take k h j (u ++ [true])
      (search (fun _ => false) (firstBits k) (h + j) (u ++ [false]) m).memo
      (hl true) (fun c hc hpre => by
        rcases h0m c hc with hc | hc
        · exact hm c hc ((List.prefix_append u _).trans hpre)
        · have h2 := List.prefix_of_prefix_length_le hc hpre (by simp)
          rw [List.prefix_append_right_inj] at h2
          simp at h2)
    show (search (fun _ => false) (firstBits k) (h + j + 1) u m).found =
        false ∧
      (search (fun _ => false) (firstBits k) (h + j + 1) u m).steps + 1 =
        2 ^ (j + 1) * (h + 2) ∧
      ∀ c ∈ (search (fun _ => false) (firstBits k) (h + j + 1) u m).memo,
        c ∈ m ∨ u <+: c
    rw [search_succ_of_notFound hp h0f h1f]
    refine ⟨rfl, ?_, fun c hc => ?_⟩
    · have e : 2 ^ (j + 1) * (h + 2) = 2 ^ j * (h + 2) + 2 ^ j * (h + 2) := by ring
      show 1 + _ + _ + 1 = _
      omega
    · rcases mem_insert.1 hc with rfl | hc
      · rw [hfu]
        exact Or.inr (List.prefix_refl _)
      · rcases h1m c hc with hc | hc
        · rcases h0m c hc with hc | hc
          · exact Or.inl hc
          · exact Or.inr ((List.prefix_append u _).trans hc)
        · exact Or.inr ((List.prefix_append u _).trans hc)

/-- Exact step count for the code `firstBits k` on an instance without satisfying leaves:
`2 ^ k * (n - k + 2) - 1` steps. -/
theorem steps_take (n k : ℕ) (hk : k ≤ n) :
    (search (fun _ => false) (firstBits k) n [] ∅).steps + 1 =
      2 ^ k * (n - k + 2) := by
  have h := (search_take k (n - k) k [] ∅ (by simp) (by simp)).2.1
  rwa [Nat.sub_add_cancel hk] at h

/-- All Boolean lists of length at most `k`. -/
def shortLists (k : ℕ) : Finset (List Bool) :=
  (range (k + 1)).biUnion fun j => (univ : Finset (List.Vector Bool j)).image Subtype.val

/-- Every Boolean list of length at most `k` is in `shortLists k`. -/
theorem mem_shortLists {k : ℕ} {w : List Bool} (hw : w.length ≤ k) : w ∈ shortLists k := by
  refine mem_biUnion.2 ⟨w.length, mem_range.2 (by omega), mem_image.2 ?_⟩
  exact ⟨(⟨w, rfl⟩ : List.Vector Bool w.length),
    mem_univ (α := List.Vector Bool w.length) _, rfl⟩

/-- `1 + 2 + … + 2 ^ (k - 1) < 2 ^ k`. -/
theorem sum_two_pow_lt (k : ℕ) : ∑ j ∈ range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

/-- There are fewer than `2 ^ (k + 1)` Boolean lists of length at most `k`. -/
theorem card_shortLists_lt (k : ℕ) : #(shortLists k) < 2 ^ (k + 1) := by
  calc #(shortLists k)
      ≤ ∑ j ∈ range (k + 1), #((univ : Finset (List.Vector Bool j)).image Subtype.val) :=
        card_biUnion_le
    _ ≤ ∑ j ∈ range (k + 1), 2 ^ j := by
        refine sum_le_sum fun j _ => ?_
        calc #((univ : Finset (List.Vector Bool j)).image Subtype.val)
            ≤ #(univ : Finset (List.Vector Bool j)) := card_image_le
          _ = 2 ^ j := by rw [card_univ, card_vector, Fintype.card_bool]
    _ < 2 ^ (k + 1) := sum_two_pow_lt (k + 1)

/-- **A family of slow instances.** For `k ≤ n` there is an instance of depth `n` whose code
set has fewer than `2 ^ (k + 1)` elements and on which the search from the root takes
exactly `2 ^ k * (n - k + 2) - 1` steps. -/
theorem exists_instance_steps (n k : ℕ) (hk : k ≤ n) :
    ∃ S : Finset (List Bool), #S < 2 ^ (k + 1) ∧
      SelfReducible n (fun _ => False) (fun _ => false) ∧
      Codes n (fun _ => False) (firstBits k) S ∧
      (search (fun _ => false) (firstBits k) n [] ∅).steps + 1 =
        2 ^ k * (n - k + 2) := by
  refine ⟨shortLists k, card_shortLists_lt k, ⟨by simp, by simp⟩, fun u _ => ?_,
    steps_take n k hk⟩
  simp only [not_false_eq_true, true_iff]
  exact mem_shortLists (List.length_take_le _ _)

/-- The slow instances show that the factor `n` in `steps_le_of_not_sat` is needed: for
`k ≤ n` there is an instance without satisfying leaves with
`(|S| + 1) * (n - k + 2) ≤ 2 * (steps + 1)`. -/
theorem exists_instance_steps_ge (n k : ℕ) (hk : k ≤ n) :
    ∃ (f : List Bool → List Bool) (S : Finset (List Bool)),
      SelfReducible n (fun _ => False) (fun _ => false) ∧
      Codes n (fun _ => False) f S ∧
      (#S + 1) * (n - k + 2) ≤ 2 * ((search (fun _ => false) f n [] ∅).steps + 1) := by
  obtain ⟨S, hcard, hself, hcodes, hsteps⟩ := exists_instance_steps n k hk
  refine ⟨firstBits k, S, hself, hcodes, ?_⟩
  rw [hsteps]
  calc (#S + 1) * (n - k + 2) ≤ 2 ^ (k + 1) * (n - k + 2) := Nat.mul_le_mul_right _ hcard
    _ = 2 * (2 ^ k * (n - k + 2)) := by ring

/-- The bound `steps_le_of_not_sat` is attained: for every `n` there is an instance without
satisfying leaves on which the search takes exactly `(n + 1) * |S|` steps (with `|S| = 1`). -/
theorem exists_instance_tight (n : ℕ) :
    ∃ (f : List Bool → List Bool) (S : Finset (List Bool)),
      SelfReducible n (fun _ => False) (fun _ => false) ∧
      Codes n (fun _ => False) f S ∧
      (search (fun _ => false) f n [] ∅).steps = (n + 1) * #S := by
  obtain ⟨S, hcard, hself, hcodes, hsteps⟩ := exists_instance_steps n 0 (Nat.zero_le n)
  refine ⟨firstBits 0, S, hself, hcodes, ?_⟩
  have hpos : 0 < #S := card_pos.2 ⟨_, (hcodes [] (Nat.zero_le n)).1 not_false⟩
  have hone : #S = 1 := by
    have : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    omega
  rw [hone]
  have h2 : (2 : ℕ) ^ 0 * (n - 0 + 2) = n + 2 := by simp
  omega

/-- **No bound `a * |S| + n + 1`.** For every constant `a` there is an instance on which the
search from the root takes more than `a * |S| + n + 1` steps.  With `a = 1` this refutes the
bound `|S| + n + 1` for code functions with collisions. -/
theorem exists_steps_gt (a : ℕ) :
    ∃ (n : ℕ) (f : List Bool → List Bool) (S : Finset (List Bool)),
      SelfReducible n (fun _ => False) (fun _ => false) ∧
      Codes n (fun _ => False) f S ∧
      a * #S + n + 1 < (search (fun _ => false) f n [] ∅).steps := by
  obtain ⟨S, hcard, hself, hcodes, hsteps⟩ := exists_instance_steps (3 * a + 1) 1 (by omega)
  refine ⟨3 * a + 1, firstBits 1, S, hself, hcodes, ?_⟩
  have h3 : #S ≤ 3 := by
    have : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
    omega
  have h4 := Nat.mul_le_mul_left a h3
  have h5 : (2 : ℕ) ^ 1 * (3 * a + 1 - 1 + 2) = 6 * a + 4 := by
    have : 3 * a + 1 - 1 = 3 * a := by omega
    rw [this]
    ring
  omega

end LowerBound

/-! ### Contrast: the search without a memo -/

/-- Depth-first search without a memo, returning `(found, steps)`. -/
def plain (leafSat : List Bool → Bool) : ℕ → List Bool → Bool × ℕ
  | 0, u => (leafSat u, 1)
  | h + 1, u =>
    let r₀ := plain leafSat h (u ++ [false])
    if r₀.1 then (true, 1 + r₀.2)
    else
      let r₁ := plain leafSat h (u ++ [true])
      (r₁.1, 1 + r₀.2 + r₁.2)

/-- The search without a memo is correct. -/
theorem plain_fst_iff {n : ℕ} {sat : List Bool → Prop} {leafSat : List Bool → Bool}
    (H : SelfReducible n sat leafSat) :
    ∀ (h : ℕ) (u : List Bool), u.length + h = n → ((plain leafSat h u).1 = true ↔ sat u)
  | 0, u, hu => by
    rw [H.leaf u (by omega)]
    rfl
  | h + 1, u, hu => by
    have hl : ∀ b : Bool, (u ++ [b]).length + h = n := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    have h0 := plain_fst_iff H h (u ++ [false]) (hl false)
    have h1 := plain_fst_iff H h (u ++ [true]) (hl true)
    rw [H.branch u (by omega), ← h0, ← h1]
    cases hr : (plain leafSat h (u ++ [false])).1 <;> simp [plain, hr]

/-- **Contrast.** Without a memo, the search of an unsatisfiable node of height `h` visits
the whole subtree: `2 ^ (h + 1) - 1` steps. -/
theorem plain_snd_of_not_sat {n : ℕ} {sat : List Bool → Prop} {leafSat : List Bool → Bool}
    (H : SelfReducible n sat leafSat) :
    ∀ (h : ℕ) (u : List Bool), u.length + h = n → ¬ sat u →
      (plain leafSat h u).2 = 2 ^ (h + 1) - 1
  | 0, u, _, _ => rfl
  | h + 1, u, hu, hns => by
    have hl : ∀ b : Bool, (u ++ [b]).length + h = n := by
      intro b
      rw [List.length_append, List.length_singleton]
      omega
    rw [H.branch u (by omega), not_or] at hns
    have h0 := plain_snd_of_not_sat H h (u ++ [false]) (hl false) hns.1
    have h1 := plain_snd_of_not_sat H h (u ++ [true]) (hl true) hns.2
    have hr : (plain leafSat h (u ++ [false])).1 = false := by
      rw [← Bool.not_eq_true, plain_fst_iff H h _ (hl false)]
      exact hns.1
    have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    have e : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
    simp only [plain, hr, Bool.false_eq_true, ↓reduceIte, h0, h1]
    omega

/-! ### The hypotheses are satisfiable for every instance -/

open Classical in
/-- For every `sat` a code set of size one exists: code a node by the truth value of its
unsatisfiability.  (This code function is not computable; it only shows that the hypotheses
of the theorems above are consistent for every instance.) -/
theorem codes_oracle (n : ℕ) (sat : List Bool → Prop) :
    Codes n sat (fun u => decide (¬ sat u)) {true} := by
  intro u _
  simp

open Classical in
/-- With the one-element code set of `codes_oracle` the search works on at most `2 * (n + 1)`
nodes. -/
theorem steps_oracle_le {n : ℕ} {sat : List Bool → Prop} {leafSat : List Bool → Bool}
    (H : SelfReducible n sat leafSat) :
    (search leafSat (fun u => decide (¬ sat u)) n [] ∅).steps ≤ 2 * (n + 1) := by
  have h := steps_le H (codes_oracle n sat)
  rw [card_singleton] at h
  omega

/-! ## Part 3: the instance of CNF formulas -/

section SATInstance

open SAT

variable {n : ℕ}

/-- Boolean evaluation of a CNF under a total assignment. -/
def evalCNF {V : Type} (a : V → Bool) (φ : CNF V) : Bool :=
  φ.all fun c => c.any fun l => a l.1 == l.2

/-- `evalCNF` computes `satCNF`. -/
theorem evalCNF_eq_true {V : Type} (a : V → Bool) (φ : CNF V) :
    evalCNF a φ = true ↔ satCNF a φ := by
  simp [evalCNF, satCNF, satClause]

/-- A node `u` fixes the values of the first `u.length` variables.  `SatBelow φ u` says that
some total assignment that agrees with `u` satisfies `φ`. -/
def SatBelow (φ : CNF (Fin n)) (u : List Bool) : Prop :=
  ∃ a : Fin n → Bool, u <+: List.ofFn a ∧ satCNF a φ

/-- The leaf test: read a node of depth `n` as a total assignment and evaluate `φ`. -/
def leafTest (φ : CNF (Fin n)) (u : List Bool) : Bool :=
  evalCNF (fun i : Fin n => u.getD i false) φ

/-- A node is a prefix of the value list of `a` exactly when it has depth at most `n` and
agrees with `a` on the variables it fixes. -/
theorem prefix_ofFn_iff {u : List Bool} {a : Fin n → Bool} :
    u <+: List.ofFn a ↔
      u.length ≤ n ∧ ∀ (i : Fin n) (h : (i : ℕ) < u.length), u[(i : ℕ)] = a i := by
  rw [List.prefix_iff_getElem?]
  simp only [List.getElem?_ofFn]
  constructor
  · intro H
    have hle : u.length ≤ n := by
      by_contra hlt
      have := H n (by omega)
      simp at this
    refine ⟨hle, fun i h => ?_⟩
    have := H i h
    simp only [i.2, ↓reduceDIte] at this
    exact (Option.some.inj this).symm
  · rintro ⟨hle, H⟩ i h
    have hi : i < n := by omega
    simp only [hi, ↓reduceDIte]
    rw [H ⟨i, hi⟩ h]

/-- At the root nothing is fixed: `SatBelow φ []` is satisfiability of `φ`. -/
theorem satBelow_nil (φ : CNF (Fin n)) : SatBelow φ [] ↔ Satisfiable φ := by
  simp [SatBelow, Satisfiable]

/-- **Self-reduction of CNF satisfiability.** `SatBelow φ` is self-reducible along the tree
of partial assignments, with `leafTest φ` at the leaves. -/
theorem selfReducible_cnf (φ : CNF (Fin n)) : SelfReducible n (SatBelow φ) (leafTest φ) where
  leaf := by
    intro u hu
    rw [leafTest, evalCNF_eq_true]
    constructor
    · rintro ⟨a, hpre, hsat⟩
      obtain ⟨-, hval⟩ := prefix_ofFn_iff.1 hpre
      have hfun : (fun i : Fin n => u.getD i false) = a := by
        funext i
        have hi : (i : ℕ) < u.length := by omega
        rw [List.getD_eq_getElem _ _ hi]
        exact hval i hi
      rwa [hfun]
    · intro hsat
      exact ⟨fun i => u.getD i false,
        prefix_ofFn_iff.2 ⟨hu.le, fun i h => (List.getD_eq_getElem _ _ h).symm⟩, hsat⟩
  branch := by
    intro u hu
    constructor
    · rintro ⟨a, ⟨t, ht⟩, hsat⟩
      cases t with
      | nil =>
        have hlen := congrArg List.length ht
        simp at hlen
        omega
      | cons b t =>
        cases b
        · exact Or.inl ⟨a, ⟨t, by simpa using ht⟩, hsat⟩
        · exact Or.inr ⟨a, ⟨t, by simpa using ht⟩, hsat⟩
    · rintro (⟨a, hpre, hsat⟩ | ⟨a, hpre, hsat⟩)
      · exact ⟨a, (List.prefix_append u _).trans hpre, hsat⟩
      · exact ⟨a, (List.prefix_append u _).trans hpre, hsat⟩

/-- **The search decides CNF satisfiability.** Let `f` code the nodes of the tree of partial
assignments of `φ` so that a node cannot be extended to a satisfying assignment exactly when
its code is in `S`.  Then the search from the root decides satisfiability of `φ`, works on at
most `(n + 1) * (|S| + 1)` nodes and is called on at most `2 * (n + 1) * (|S| + 1) + 1`
nodes. -/
theorem sat_search (φ : CNF (Fin n)) (f : List Bool → C) (S : Finset C)
    (hS : ∀ u : List Bool, u.length ≤ n → (¬ SatBelow φ u ↔ f u ∈ S)) :
    ((search (leafTest φ) f n [] ∅).found = true ↔ Satisfiable φ) ∧
      (search (leafTest φ) f n [] ∅).steps ≤ (n + 1) * (#S + 1) ∧
      (search (leafTest φ) f n [] ∅).calls ≤ 2 * ((n + 1) * (#S + 1)) + 1 := by
  have H := selfReducible_cnf φ
  have hS' : Codes n (SatBelow φ) f S := hS
  exact ⟨(found_root_iff H hS').trans (satBelow_nil φ), steps_le H hS', calls_root_le H hS'⟩

/-- The formula `φ` restricted by the partial assignment `u`: the clauses containing a
literal that `u` makes true are removed, and from the other clauses the literals on the
variables fixed by `u` are removed. -/
def restrict (φ : CNF (Fin n)) (u : List Bool) : CNF (Fin n) :=
  (φ.filter fun c => !(c.any fun l => u[(l.1 : ℕ)]? == some l.2)).map
    fun c => c.filter fun l => decide (u.length ≤ (l.1 : ℕ))

/-- The restricted formula is satisfiable exactly when the partial assignment extends to a
satisfying assignment of the original formula. -/
theorem satisfiable_restrict (φ : CNF (Fin n)) {u : List Bool} (hu : u.length ≤ n) :
    Satisfiable (restrict φ u) ↔ SatBelow φ u := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => if h : (i : ℕ) < u.length then u[(i : ℕ)] else a i,
      prefix_ofFn_iff.2 ⟨hu, fun i h => by simp [h]⟩, fun c hc => ?_⟩
    by_cases hany : (c.any fun l => u[(l.1 : ℕ)]? == some l.2) = true
    · obtain ⟨l, hl, hl2⟩ := List.any_eq_true.1 hany
      obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.1 (beq_iff_eq.1 hl2)
      exact ⟨l, hl, by simp [hlt, hval]⟩
    · have hmem : (c.filter fun l => decide (u.length ≤ (l.1 : ℕ))) ∈ restrict φ u :=
        List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using hany⟩, rfl⟩
      obtain ⟨l, hl, hal⟩ := ha _ hmem
      obtain ⟨hlc, hlen⟩ := List.mem_filter.1 hl
      have hlen' : ¬ (l.1 : ℕ) < u.length := by simpa using hlen
      exact ⟨l, hlc, by simp [hlen', hal]⟩
  · rintro ⟨a, hpre, hsat⟩
    obtain ⟨-, hval⟩ := prefix_ofFn_iff.1 hpre
    refine ⟨a, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨hcφ, hnone⟩ := List.mem_filter.1 hc
    obtain ⟨l, hl, hal⟩ := hsat c hcφ
    refine ⟨l, List.mem_filter.2 ⟨hl, ?_⟩, hal⟩
    by_contra hlen
    have hlt : (l.1 : ℕ) < u.length := by simpa using hlen
    have hany : (c.any fun l => u[(l.1 : ℕ)]? == some l.2) = true :=
      List.any_eq_true.2 ⟨l, hl, beq_iff_eq.2 (by
        rw [List.getElem?_eq_getElem hlt, hval l.1 hlt, hal])⟩
    simp [hany] at hnone

/-- **Combinatorial core of Fortune's theorem for CNF formulas.** Let `g` map formulas to
codes and let `S` be a finite set such that, for every restriction `ψ` of `φ` by a partial
assignment, `ψ` is unsatisfiable exactly when `g ψ ∈ S`.  Then the pruned search with the
codes `g (restrict φ u)` decides satisfiability of `φ`, works on at most
`(n + 1) * (|S| + 1)` nodes and evaluates `g` at most `2 * (n + 1) * (|S| + 1) + 1` times. -/
theorem fortune_cnf (g : CNF (Fin n) → C) (φ : CNF (Fin n)) (S : Finset C)
    (hg : ∀ u : List Bool, u.length ≤ n →
      (¬ Satisfiable (restrict φ u) ↔ g (restrict φ u) ∈ S)) :
    ((search (leafTest φ) (fun u => g (restrict φ u)) n [] ∅).found = true ↔
        Satisfiable φ) ∧
      (search (leafTest φ) (fun u => g (restrict φ u)) n [] ∅).steps ≤
        (n + 1) * (#S + 1) ∧
      (search (leafTest φ) (fun u => g (restrict φ u)) n [] ∅).calls ≤
        2 * ((n + 1) * (#S + 1)) + 1 :=
  sat_search φ (fun u => g (restrict φ u)) S fun u hu => by
    rw [← satisfiable_restrict φ hu]
    exact hg u hu

/-- **The same with a reduction to a set `T`.** Let `g` reduce unsatisfiability of CNF
formulas on `n` variables to membership in a set `T` (`T` may be infinite), and let the
finite set `S ⊆ T` contain every member of `T` that `g` produces on the restrictions of `φ`,
with `|S| ≤ p`.  Then the pruned search decides satisfiability of `φ` on at most
`(n + 1) * (p + 1)` nodes, evaluating `g` at most `2 * (n + 1) * (p + 1) + 1` times. -/
theorem fortune_cnf_of_reduction (g : CNF (Fin n) → C) (T : Set C)
    (hg : ∀ ψ : CNF (Fin n), ¬ Satisfiable ψ ↔ g ψ ∈ T) (φ : CNF (Fin n)) (S : Finset C)
    (hST : ∀ c ∈ S, c ∈ T)
    (hTS : ∀ u : List Bool, u.length ≤ n → g (restrict φ u) ∈ T → g (restrict φ u) ∈ S)
    (p : ℕ) (hp : #S ≤ p) :
    ((search (leafTest φ) (fun u => g (restrict φ u)) n [] ∅).found = true ↔
        Satisfiable φ) ∧
      (search (leafTest φ) (fun u => g (restrict φ u)) n [] ∅).steps ≤
        (n + 1) * (p + 1) ∧
      (search (leafTest φ) (fun u => g (restrict φ u)) n [] ∅).calls ≤
        2 * ((n + 1) * (p + 1)) + 1 := by
  obtain ⟨h1, h2, h3⟩ := fortune_cnf g φ S fun u hu =>
    (hg (restrict φ u)).trans ⟨hTS u hu, hST _⟩
  have hmul : (n + 1) * (#S + 1) ≤ (n + 1) * (p + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hp)
  exact ⟨h1, h2.trans hmul, by omega⟩

end SATInstance

end PvsNP.Fortune
