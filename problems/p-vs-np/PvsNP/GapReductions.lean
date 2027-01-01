import Mathlib
import PvsNP.CSP
import PvsNP.HadamardPCP

/-!
# Gap-preserving reductions from a PCP verifier

A non-adaptive verifier with `q` queries (`Verifier Ω Pos q`) has a finite type `Ω` of coins,
a type `Pos` of proof positions, `query : Ω → Fin q → Pos` and
`dec : Ω → (Fin q → Bool) → Bool`. A proof `π : Pos → Bool` is accepted on `ω` when
`dec ω (fun i => π (query ω i)) = true` (`Verifier.Accepts`), and `Verifier.acc π` is the
number of accepting coins. This file contains three classical constructions that turn the gap
between "some proof is always accepted" and "every proof is accepted on few coins" into a gap
for a combinatorial optimisation problem.

## Part 1: the FGLSS graph (independent set, clique)

`Verifier.fglss`: the vertices are the accepting local views `(ω, a)` (`dec ω a = true`) that
are consistent with themselves (if `ω` reads a position twice, `a` answers the same both
times); two views are joined when they are inconsistent, that is, they answer differently at
a position that both read.
* `Verifier.exists_isNIndepSet_acc`: the accepting views of a proof `π` form an independent
  set of size `acc π`.
* `Verifier.exists_card_le_acc`: every independent set has size at most `acc π` for some `π`.
* `Verifier.isGreatest_indepNum`: the independence number is the maximum of `acc π`
  (`isGreatest_cliqueNum_compl`: the same for cliques of the complement).
* `Verifier.indepNum_eq_card`, `Verifier.indepNum_le`: it is `|Ω|` if some proof is always
  accepted, and `N * α ≤ M * |Ω|` if `N * acc π ≤ M * |Ω|` for all `π`.
* `Verifier.card_fvertex_le`: at most `|Ω| * 2 ^ q` vertices.

## Part 2: MAX-SAT and MAX-3SAT

`numUnsat a φ` is the number of clauses of the CNF `φ`, counted with multiplicity, that the
assignment `a` does not satisfy.
* `Verifier.toCNF`: for each coin `ω` and each rejecting view, the clause of width `q` that
  forbids this view. `satCNF_toCNF`: a proof satisfies it iff it is accepted on all coins.
  `numUnsat_toCNF`: the number of unsatisfied clauses is exactly the number of rejecting coins.
  `length_toCNF_le`: at most `2 ^ q * |Ω|` clauses. `gap_toCNF`: the gap.
* `width3`: every clause with `m` literals is replaced by `m + 2` clauses of width at most
  three, with auxiliary variables `y (k, j)` private to the `k`-th clause.
  `numUnsat_le_width3`: for every assignment of the new CNF, the number of unsatisfied clauses
  is at least the number of original clauses that its restriction does not satisfy.
  `exists_satCNF_width3`, `satisfiable_width3`: satisfying assignments extend.
* `Verifier.to3CNF` and `Verifier.max3sat_gap`: a 3-CNF with at most `(q + 2) * 2 ^ q * |Ω|`
  clauses, satisfiable if some proof is always accepted, and in which every assignment leaves
  at least `(N - M) / N * |Ω|` clauses unsatisfied if `N * acc π ≤ M * |Ω|` for all `π`
  (`gap_to3CNF_fraction`: a `(N - M) / (N * 2 ^ q * (q + 2))` fraction of the clauses).

## Part 3: amplification by graph products

* `strongProd`, `cliqueNum_strongProd`: the clique number is multiplicative for the strong
  product. `strongPow`, `cliqueNum_strongPow`: `ω(G ^ t) = ω(G) ^ t`.
* `orProd`, `indepNum_orProd`, `orPow`, `indepNum_orPow`: the same for independent sets and
  the disjunctive product (the complement of the strong product of the complements).
* `clique_gap_pow`, `indep_gap_pow`, `card_pow_vertices`: a gap `c` versus `M / N * K` becomes
  `c ^ t` versus `(M / N) ^ t * K ^ t` on a graph with `|V| ^ t` vertices.
* `Verifier.indepNum_orPow_fglss_eq`, `Verifier.indepNum_orPow_fglss_le`: the amplified FGLSS
  graph.

## An instance

`hadamardVerifier` is the verifier of `PvsNP.HadamardPCP` as a `Verifier` with `14` queries
(`hadamardVerifier_accepts`, `hadamardVerifier_complete`, `hadamardVerifier_sound`). Applied to
the quadratic system of a 3-CNF `φ` it gives `fglss_gap_of_cnf` (independence number `|Ω|`
versus at most `63/64 * |Ω|`) and `max3sat_gap_of_cnf` (a 3-CNF that is satisfiable, or has at
least a `2 ^ (-24)` fraction of its clauses unsatisfied by every assignment). These instances
have size exponential in the size of `φ`, so they are illustrations that the hypotheses of the
constructions can be met with a real gap, and nothing more.

## What is not proved

These are gap-preserving constructions with proved gaps. Combined with the PCP theorem
(polynomial-size proofs, logarithmic randomness, a constant number of queries), they give
NP-hardness of approximating MAX-3SAT, clique and independent set. The PCP theorem is NOT
proved in this project; only the exponential-length Hadamard PCP is. No NP-hardness of
approximation is claimed as a theorem here, no running times are formalized, and nothing here
says anything about P versus NP by itself.
-/

namespace PvsNP.Gap

open Finset

/-! ## Non-adaptive verifiers -/

/-- A non-adaptive verifier with `q` queries: on the coins `ω` it reads the proof at the `q`
positions `query ω` and decides from the coins and the `q` answers. -/
structure Verifier (Ω Pos : Type*) (q : ℕ) where
  /-- the positions of the proof read on the coins `ω` -/
  query : Ω → Fin q → Pos
  /-- the decision from the coins and the `q` answers -/
  dec : Ω → (Fin q → Bool) → Bool

namespace Verifier

variable {Ω Pos : Type*} {q : ℕ} (v : Verifier Ω Pos q)

/-- The local view of the proof `π` on the coins `ω`: the answers to the `q` queries. -/
def view (π : Pos → Bool) (ω : Ω) : Fin q → Bool := fun i => π (v.query ω i)

/-- The proof `π` is accepted on the coins `ω`. -/
def Accepts (π : Pos → Bool) (ω : Ω) : Prop := v.dec ω (v.view π ω) = true

instance (π : Pos → Bool) (ω : Ω) : Decidable (v.Accepts π ω) :=
  inferInstanceAs (Decidable (v.dec ω (v.view π ω) = true))

/-- The number of coins on which the proof `π` is accepted. -/
def acc [Fintype Ω] (π : Pos → Bool) : ℕ := #{ω | v.Accepts π ω}

/-- A proof is accepted on at most all coins. -/
theorem acc_le_card [Fintype Ω] (π : Pos → Bool) : v.acc π ≤ Fintype.card Ω :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Accepting and rejecting coins together are all coins. -/
theorem acc_add_card_rejecting [Fintype Ω] (π : Pos → Bool) :
    v.acc π + #{ω | ¬ v.Accepts π ω} = Fintype.card Ω := by
  unfold acc
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-! ## Part 1: the FGLSS graph -/

/-- Two local views `(ω, a)` and `(ω', a')` are consistent: they give the same answer
wherever they read the same position of the proof. -/
def Consistent (x y : Ω × (Fin q → Bool)) : Prop :=
  ∀ i j, v.query x.1 i = v.query y.1 j → x.2 i = y.2 j

/-- Consistency is symmetric. -/
theorem consistent_symm {x y : Ω × (Fin q → Bool)} (h : v.Consistent x y) :
    v.Consistent y x := fun i j hij => (h j i hij.symm).symm

/-- A vertex of the FGLSS graph: an accepting local view `(ω, a)` that is consistent with
itself (if `ω` reads a position twice, `a` answers the same both times). -/
def IsVertex (x : Ω × (Fin q → Bool)) : Prop := v.dec x.1 x.2 = true ∧ v.Consistent x x

/-- The type of vertices of the FGLSS graph. -/
abbrev FVertex : Type _ := {x : Ω × (Fin q → Bool) // v.IsVertex x}

/-- **The FGLSS graph** of a verifier: the vertices are the accepting self-consistent local
views, and two views are joined when they are inconsistent. -/
def fglss : SimpleGraph v.FVertex where
  Adj x y := ¬ v.Consistent x.1 y.1
  symm := ⟨fun _ _ h hc => h (v.consistent_symm hc)⟩
  loopless := ⟨fun x h => h x.2.2⟩

/-- Adjacency in the FGLSS graph is inconsistency. -/
theorem fglss_adj (x y : v.FVertex) : v.fglss.Adj x y ↔ ¬ v.Consistent x.1 y.1 := Iff.rfl

/-- The vertex given by a proof `π` on coins `ω` where it is accepted. -/
def vertexOf (π : Pos → Bool) (ω : Ω) (h : v.Accepts π ω) : v.FVertex :=
  ⟨(ω, v.view π ω), h, fun _ _ hij => congrArg π hij⟩

/-- The local views of one proof are pairwise consistent. -/
theorem consistent_view (π : Pos → Bool) (ω ω' : Ω) :
    v.Consistent (ω, v.view π ω) (ω', v.view π ω') := fun _ _ hij => congrArg π hij

/-- Two vertices on the same coins with consistent views are equal. -/
theorem eq_of_consistent_of_fst_eq {x y : v.FVertex} (hc : v.Consistent x.1 y.1)
    (hω : x.1.1 = y.1.1) : x = y := by
  apply Subtype.ext
  refine Prod.ext hω (funext fun i => hc i i ?_)
  rw [hω]

/-- **FGLSS, first half.** The accepting local views of a proof `π` form an independent set
of the FGLSS graph, of size `acc π`. -/
theorem exists_isNIndepSet_acc [Fintype Ω] (π : Pos → Bool) :
    ∃ s : Finset v.FVertex, v.fglss.IsNIndepSet (v.acc π) s := by
  classical
  refine ⟨(univ.filter fun ω => v.Accepts π ω).attach.image
    fun ω => v.vertexOf π ω.1 (mem_filter.mp ω.2).2, ?_, ?_⟩
  · intro x hx y hy _
    rw [mem_coe, mem_image] at hx hy
    obtain ⟨ω, -, rfl⟩ := hx
    obtain ⟨ω', -, rfl⟩ := hy
    rw [fglss_adj, not_not]
    exact v.consistent_view π ω.1 ω'.1
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    · rfl
    · intro ω ω' h
      exact Subtype.ext (congrArg (fun x : v.FVertex => x.1.1) h)

/-- **FGLSS, second half.** Every independent set of the FGLSS graph is contained in the
accepting local views of one proof: its size is at most `acc π` for some proof `π`. -/
theorem exists_card_le_acc [Fintype Ω] (s : Finset v.FVertex) (hs : v.fglss.IsIndepSet s) :
    ∃ π : Pos → Bool, #s ≤ v.acc π := by
  classical
  -- all pairs in `s` are consistent
  have hcons : ∀ x ∈ s, ∀ y ∈ s, v.Consistent x.1 y.1 := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      exact x.2.2
    · exact not_not.mp (hs (mem_coe.mpr hx) (mem_coe.mpr hy) hxy)
  -- the partial proof defined by `s`, extended by `false`
  let π : Pos → Bool := fun p =>
    if h : ∃ x ∈ s, ∃ i, v.query x.1.1 i = p then h.choose.1.2 h.choose_spec.2.choose else false
  have hπ : ∀ x ∈ s, v.view π x.1.1 = x.1.2 := by
    intro x hx
    funext i
    have h : ∃ y ∈ s, ∃ j, v.query y.1.1 j = v.query x.1.1 i := ⟨x, hx, i, rfl⟩
    change (if h : ∃ y ∈ s, ∃ j, v.query y.1.1 j = v.query x.1.1 i
      then h.choose.1.2 h.choose_spec.2.choose else false) = x.1.2 i
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact hcons _ h.choose_spec.1 x hx _ i h.choose_spec.2.choose_spec
  refine ⟨π, Finset.card_le_card_of_injOn (fun x => x.1.1) ?_ ?_⟩
  · intro x hx
    rw [mem_coe] at hx
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    change v.dec x.1.1 (v.view π x.1.1) = true
    rw [hπ x hx]
    exact x.2.1
  · intro x hx y hy hxy
    exact v.eq_of_consistent_of_fst_eq (hcons x hx y hy) hxy

/-- Every proof gives an independent set: `acc π ≤ α(G)`. -/
theorem acc_le_indepNum [Fintype Ω] (π : Pos → Bool) : v.acc π ≤ v.fglss.indepNum := by
  obtain ⟨s, hs⟩ := v.exists_isNIndepSet_acc π
  rw [← hs.card_eq]
  exact hs.isIndepSet.card_le_indepNum

/-- Some proof attains the independence number. -/
theorem exists_acc_eq_indepNum [Fintype Ω] : ∃ π : Pos → Bool, v.acc π = v.fglss.indepNum := by
  obtain ⟨s, hs⟩ := v.fglss.exists_isNIndepSet_indepNum
  obtain ⟨π, hπ⟩ := v.exists_card_le_acc s hs.isIndepSet
  rw [hs.card_eq] at hπ
  exact ⟨π, le_antisymm (v.acc_le_indepNum π) hπ⟩

/-- **FGLSS.** The independence number of the FGLSS graph is the largest number of coins on
which a proof is accepted: it is `acc π` for some proof `π` and at least `acc π` for all. -/
theorem isGreatest_indepNum [Fintype Ω] :
    IsGreatest (Set.range (v.acc : (Pos → Bool) → ℕ)) v.fglss.indepNum :=
  ⟨v.exists_acc_eq_indepNum, by
    rintro _ ⟨π, rfl⟩
    exact v.acc_le_indepNum π⟩

/-- **FGLSS, clique form.** In the complement of the FGLSS graph, whose edges join the
different consistent views, the clique number is the largest number of coins on which a proof
is accepted. -/
theorem isGreatest_cliqueNum_compl [Fintype Ω] :
    IsGreatest (Set.range (v.acc : (Pos → Bool) → ℕ)) v.fglssᶜ.cliqueNum := by
  rw [SimpleGraph.cliqueNum_compl]
  exact v.isGreatest_indepNum

/-- **FGLSS, completeness.** If some proof is accepted on all coins, the independence number
of the FGLSS graph is the number of coins. -/
theorem indepNum_eq_card [Fintype Ω] (π : Pos → Bool) (h : ∀ ω, v.Accepts π ω) :
    v.fglss.indepNum = Fintype.card Ω := by
  obtain ⟨π', hπ'⟩ := v.exists_acc_eq_indepNum
  refine le_antisymm (hπ' ▸ v.acc_le_card π') ?_
  refine le_trans (le_of_eq ?_) (v.acc_le_indepNum π)
  unfold acc
  rw [Finset.filter_true_of_mem fun ω _ => h ω, Finset.card_univ]

/-- **FGLSS, soundness.** If every proof is accepted on at most an `M / N` fraction of the
coins, the independence number of the FGLSS graph is at most that fraction of the number of
coins. -/
theorem indepNum_le [Fintype Ω] (N M : ℕ)
    (h : ∀ π : Pos → Bool, N * v.acc π ≤ M * Fintype.card Ω) :
    N * v.fglss.indepNum ≤ M * Fintype.card Ω := by
  obtain ⟨π, hπ⟩ := v.exists_acc_eq_indepNum
  rw [← hπ]
  exact h π

/-- The FGLSS graph has at most `|Ω| * 2 ^ q` vertices. -/
theorem card_fvertex_le [Fintype Ω] : Nat.card v.FVertex ≤ Fintype.card Ω * 2 ^ q := by
  calc Nat.card v.FVertex ≤ Nat.card (Ω × (Fin q → Bool)) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = Fintype.card Ω * 2 ^ q := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]

end Verifier

/-! ## Part 2: from a verifier to MAX-SAT and MAX-3SAT -/

section CNF

open PvsNP.SAT

variable {V : Type}

open Classical in
/-- The number of clauses of `φ`, counted with multiplicity, that the assignment `a` does not
satisfy. -/
noncomputable def numUnsat (a : V → Bool) (φ : CNF V) : ℕ :=
  φ.countP fun cl => decide (¬ satClause a cl)

/-- The empty CNF has no unsatisfied clause. -/
theorem numUnsat_nil (a : V → Bool) : numUnsat a [] = 0 := rfl

/-- Unsatisfied clauses of a concatenation. -/
theorem numUnsat_append (a : V → Bool) (φ ψ : CNF V) :
    numUnsat a (φ ++ ψ) = numUnsat a φ + numUnsat a ψ := by
  unfold numUnsat
  rw [List.countP_append]

open Classical in
/-- Unsatisfied clauses after adding one clause. -/
theorem numUnsat_cons (a : V → Bool) (cl : Clause V) (φ : CNF V) :
    numUnsat a (cl :: φ) = numUnsat a φ + if satClause a cl then 0 else 1 := by
  unfold numUnsat
  rw [List.countP_cons]
  by_cases h : satClause a cl <;> simp [h]

/-- At most all clauses are unsatisfied. -/
theorem numUnsat_le_length (a : V → Bool) (φ : CNF V) : numUnsat a φ ≤ φ.length :=
  List.countP_le_length

/-- No clause is unsatisfied exactly when the CNF is satisfied. -/
theorem numUnsat_eq_zero_iff (a : V → Bool) (φ : CNF V) : numUnsat a φ = 0 ↔ satCNF a φ := by
  classical
  unfold numUnsat satCNF
  rw [List.countP_eq_zero]
  simp

/-- An unsatisfied CNF has at least one unsatisfied clause. -/
theorem one_le_numUnsat (a : V → Bool) (φ : CNF V) (h : ¬ satCNF a φ) : 1 ≤ numUnsat a φ := by
  rw [Nat.one_le_iff_ne_zero, Ne, numUnsat_eq_zero_iff]
  exact h

/-- Unsatisfied clauses of a concatenation indexed by a finite set. -/
theorem numUnsat_flatMap_toList {α : Type*} (a : V → Bool) (s : Finset α) (F : α → CNF V) :
    numUnsat a (s.toList.flatMap F) = ∑ x ∈ s, numUnsat a (F x) := by
  unfold numUnsat
  rw [List.countP_flatMap, ← Finset.sum_map_toList]
  rfl

/-! ### Width three, with auxiliary variables private to each clause -/

/-- The chain of clause number `k` from position `j` on: `¬y (k, j) ∨ l ∨ y (k, j + 1)` for
each literal `l`, and `¬y (k, j)` at the end. -/
def chain3 (k : ℕ) : ℕ → List (Lit V) → CNF (V ⊕ ℕ × ℕ)
  | j, [] => [[(Sum.inr (k, j), false)]]
  | j, l :: ls =>
    [(Sum.inr (k, j), false), (Sum.inl l.1, l.2), (Sum.inr (k, j + 1), true)] ::
      chain3 k (j + 1) ls

/-- The block of clause number `k`: the unit clause `y (k, 0)` and the chain. A clause with
`m` literals becomes `m + 2` clauses of width at most three. -/
def block3 (k : ℕ) (cl : Clause V) : CNF (V ⊕ ℕ × ℕ) :=
  [(Sum.inr (k, 0), true)] :: chain3 k 0 cl

/-- The blocks of the clauses of `φ`, numbered from `k` on. -/
def width3From : ℕ → CNF V → CNF (V ⊕ ℕ × ℕ)
  | _, [] => []
  | k, cl :: φ => block3 k cl ++ width3From (k + 1) φ

/-- **Width reduction.** Every clause is replaced by its block; the auxiliary variables
`y (k, j)` of the `k`-th clause occur in no other block. -/
def width3 (φ : CNF V) : CNF (V ⊕ ℕ × ℕ) := width3From 0 φ

/-- The clauses of a chain have at most three literals. -/
theorem width_chain3 (k j : ℕ) (ls : List (Lit V)) : ∀ cl ∈ chain3 k j ls, cl.length ≤ 3 := by
  induction ls generalizing j with
  | nil =>
    intro cl hcl
    rw [chain3, List.mem_singleton] at hcl
    subst hcl
    simp
  | cons l ls ih =>
    intro cl hcl
    rw [chain3, List.mem_cons] at hcl
    rcases hcl with rfl | hcl
    · simp
    · exact ih (j + 1) cl hcl

/-- A chain over `m` literals has `m + 1` clauses. -/
theorem length_chain3 (k j : ℕ) (ls : List (Lit V)) :
    (chain3 k j ls).length = ls.length + 1 := by
  induction ls generalizing j with
  | nil => rfl
  | cons l ls ih => rw [chain3, List.length_cons, ih, List.length_cons]

/-- The block of a clause with `m` literals has `m + 2` clauses. -/
theorem length_block3 (k : ℕ) (cl : Clause V) : (block3 k cl).length = cl.length + 2 := by
  rw [block3, List.length_cons, length_chain3]

/-- Every clause of `width3 φ` has at most three literals. -/
theorem width_width3From (k : ℕ) (φ : CNF V) : ∀ cl ∈ width3From k φ, cl.length ≤ 3 := by
  induction φ generalizing k with
  | nil =>
    intro cl hcl
    simp [width3From] at hcl
  | cons c φ ih =>
    intro cl hcl
    rw [width3From, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · rw [block3, List.mem_cons] at hcl
      rcases hcl with rfl | hcl
      · simp
      · exact width_chain3 k 0 c cl hcl
    · exact ih (k + 1) cl hcl

/-- `width3` makes at most `w + 2` clauses from each clause of width at most `w`. -/
theorem length_width3From_le (k : ℕ) (φ : CNF V) (w : ℕ) (hw : ∀ cl ∈ φ, cl.length ≤ w) :
    (width3From k φ).length ≤ φ.length * (w + 2) := by
  induction φ generalizing k with
  | nil => simp [width3From]
  | cons c φ ih =>
    rw [width3From, List.length_append, length_block3, List.length_cons]
    have h1 := hw c (by simp)
    have h2 := ih (k + 1) fun cl hcl => hw cl (List.mem_cons_of_mem _ hcl)
    calc c.length + 2 + (width3From (k + 1) φ).length ≤ (w + 2) + φ.length * (w + 2) := by
          omega
      _ = (φ.length + 1) * (w + 2) := by ring

/-- If a chain is satisfied and its first link variable is true, one of the literals is
true. -/
theorem chain3_sound (a : V ⊕ ℕ × ℕ → Bool) (k j : ℕ) (ls : List (Lit V))
    (h : satCNF a (chain3 k j ls)) (hy : a (Sum.inr (k, j)) = true) :
    ∃ l ∈ ls, a (Sum.inl l.1) = l.2 := by
  induction ls generalizing j with
  | nil =>
    obtain ⟨lit, hlit, hl⟩ := h [(Sum.inr (k, j), false)] (by simp [chain3])
    rw [List.mem_singleton] at hlit
    subst hlit
    simp [hy] at hl
  | cons l ls ih =>
    have hmem : ([(Sum.inr (k, j), false), (Sum.inl l.1, l.2), (Sum.inr (k, j + 1), true)] :
        Clause (V ⊕ ℕ × ℕ)) ∈ chain3 k j (l :: ls) := by simp [chain3]
    have h2 : satCNF a (chain3 k (j + 1) ls) := fun cl hcl => h cl (by
      rw [chain3]
      exact List.mem_cons_of_mem _ hcl)
    obtain ⟨lit, hlit, hl⟩ := h _ hmem
    obtain rfl | rfl | rfl : lit = (Sum.inr (k, j), false) ∨ lit = (Sum.inl l.1, l.2) ∨
        lit = (Sum.inr (k, j + 1), true) := by simpa using hlit
    · simp [hy] at hl
    · exact ⟨l, by simp, hl⟩
    · obtain ⟨l', hl', h'⟩ := ih (j + 1) h2 hl
      exact ⟨l', List.mem_cons_of_mem _ hl', h'⟩

/-- If the restriction of `a` to the original variables falsifies a clause, then `a` leaves
at least one clause of its block unsatisfied. -/
theorem not_satCNF_block3 (a : V ⊕ ℕ × ℕ → Bool) (k : ℕ) (cl : Clause V)
    (h : ¬ satClause (fun x => a (Sum.inl x)) cl) : ¬ satCNF a (block3 k cl) := by
  intro hsat
  have hunit : satClause a [(Sum.inr (k, 0), true)] := hsat _ (by simp [block3])
  obtain ⟨lit, hlit, hl⟩ := hunit
  rw [List.mem_singleton] at hlit
  subst hlit
  exact h (chain3_sound a k 0 cl (fun c hc => hsat c (by
    rw [block3]
    exact List.mem_cons_of_mem _ hc)) hl)

/-- **Soundness of the width reduction, counting form.** For every assignment `a` of the new
CNF, the number of unsatisfied clauses is at least the number of clauses of `φ` that the
restriction of `a` to the original variables does not satisfy. -/
theorem numUnsat_le_width3From (a : V ⊕ ℕ × ℕ → Bool) (k : ℕ) (φ : CNF V) :
    numUnsat (fun x => a (Sum.inl x)) φ ≤ numUnsat a (width3From k φ) := by
  classical
  induction φ generalizing k with
  | nil => simp [numUnsat_nil]
  | cons c φ ih =>
    rw [width3From, numUnsat_append, numUnsat_cons, add_comm]
    refine Nat.add_le_add ?_ (ih (k + 1))
    split_ifs with hc
    · exact Nat.zero_le _
    · exact one_le_numUnsat a _ (not_satCNF_block3 a k c hc)

/-- A chain is satisfied when every link variable is the disjunction of the literals after
it. -/
theorem chain3_complete (a : V ⊕ ℕ × ℕ → Bool) (k j : ℕ) (ls : List (Lit V))
    (hy : ∀ i, a (Sum.inr (k, j + i)) = (ls.drop i).any fun l => a (Sum.inl l.1) == l.2) :
    satCNF a (chain3 k j ls) := by
  induction ls generalizing j with
  | nil =>
    intro cl hcl
    rw [chain3, List.mem_singleton] at hcl
    subst hcl
    refine ⟨(Sum.inr (k, j), false), by simp, ?_⟩
    have h0 := hy 0
    simpa using h0
  | cons l ls ih =>
    have h0 : a (Sum.inr (k, j)) = (a (Sum.inl l.1) == l.2 ||
        ls.any fun l' => a (Sum.inl l'.1) == l'.2) := by
      have h := hy 0
      simpa using h
    have h1 : a (Sum.inr (k, j + 1)) = ls.any fun l' => a (Sum.inl l'.1) == l'.2 := by
      have h := hy 1
      simpa using h
    intro cl hcl
    rw [chain3, List.mem_cons] at hcl
    rcases hcl with rfl | hcl
    · by_cases hl : a (Sum.inl l.1) = l.2
      · exact ⟨(Sum.inl l.1, l.2), by simp, hl⟩
      · by_cases hrest : (ls.any fun l' => a (Sum.inl l'.1) == l'.2) = true
        · exact ⟨(Sum.inr (k, j + 1), true), by simp, h1.trans hrest⟩
        · refine ⟨(Sum.inr (k, j), false), by simp, ?_⟩
          rw [h0]
          simp only [Bool.not_eq_true] at hrest
          simp [hl, hrest]
    · refine ih (j + 1) (fun i => ?_) cl hcl
      have h := hy (i + 1)
      rw [List.drop_succ_cons] at h
      rw [← h]
      congr 3
      omega

/-- The blocks are satisfied by an assignment that satisfies `φ` on the original variables
and makes every link variable the disjunction of the literals after it. -/
theorem width3From_complete (a : V ⊕ ℕ × ℕ → Bool) (k : ℕ) (φ : CNF V)
    (hy : ∀ i j, a (Sum.inr (k + i, j)) =
      ((φ.getD i []).drop j).any fun l => a (Sum.inl l.1) == l.2)
    (hφ : satCNF (fun x => a (Sum.inl x)) φ) : satCNF a (width3From k φ) := by
  induction φ generalizing k with
  | nil =>
    intro cl hcl
    simp [width3From] at hcl
  | cons c φ ih =>
    intro cl hcl
    rw [width3From, List.mem_append] at hcl
    have hy0 : ∀ j, a (Sum.inr (k, j)) = (c.drop j).any fun l => a (Sum.inl l.1) == l.2 := by
      intro j
      have h := hy 0 j
      simpa using h
    rcases hcl with hcl | hcl
    · rw [block3, List.mem_cons] at hcl
      rcases hcl with rfl | hcl
      · refine ⟨(Sum.inr (k, 0), true), by simp, ?_⟩
        obtain ⟨l, hl, hal⟩ := hφ c (by simp)
        have h := hy0 0
        rw [List.drop_zero] at h
        change a (Sum.inr (k, 0)) = true
        rw [h]
        exact List.any_eq_true.mpr ⟨l, hl, by simpa using hal⟩
      · refine chain3_complete a k 0 c (fun i => ?_) cl hcl
        rw [Nat.zero_add]
        exact hy0 i
    · refine ih (k + 1) (fun i j => ?_) (fun c' hc' => hφ c' (List.mem_cons_of_mem _ hc')) cl hcl
      have h := hy (i + 1) j
      rw [List.getD_cons_succ] at h
      rw [← h]
      congr 3
      omega

/-- **Completeness of the width reduction.** A satisfying assignment of `φ` extends to a
satisfying assignment of `width3 φ`. -/
theorem exists_satCNF_width3 (π : V → Bool) (φ : CNF V) (h : satCNF π φ) :
    ∃ a : V ⊕ ℕ × ℕ → Bool, (∀ x, a (Sum.inl x) = π x) ∧ satCNF a (width3 φ) := by
  refine ⟨Sum.elim π fun p => ((φ.getD p.1 []).drop p.2).any fun l => π l.1 == l.2,
    fun x => rfl, ?_⟩
  refine width3From_complete _ 0 φ (fun i j => ?_) h
  simp

/-- **Soundness of the width reduction** for `width3`. -/
theorem numUnsat_le_width3 (a : V ⊕ ℕ × ℕ → Bool) (φ : CNF V) :
    numUnsat (fun x => a (Sum.inl x)) φ ≤ numUnsat a (width3 φ) :=
  numUnsat_le_width3From a 0 φ

/-- The width reduction preserves satisfiability. -/
theorem satisfiable_width3 (φ : CNF V) : Satisfiable (width3 φ) ↔ Satisfiable φ := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun x => a (Sum.inl x), (numUnsat_eq_zero_iff _ _).mp ?_⟩
    have h := numUnsat_le_width3 a φ
    rw [(numUnsat_eq_zero_iff a _).mpr ha] at h
    exact Nat.le_zero.mp h
  · rintro ⟨π, hπ⟩
    obtain ⟨a, -, ha⟩ := exists_satCNF_width3 π φ hπ
    exact ⟨a, ha⟩

namespace Verifier

variable {Ω : Type*} {Pos : Type} {q : ℕ} (v : Verifier Ω Pos q)

/-- The clauses of the coins `ω`: one clause of width `q` for each rejecting local view,
forbidding that view at the positions read on `ω`. -/
noncomputable def coinCNF (ω : Ω) : CNF Pos := ofRel (v.query ω) fun a => v.dec ω a = true

/-- **The CNF of a verifier**: the clauses of all coins. -/
noncomputable def toCNF [Fintype Ω] : CNF Pos := (univ : Finset Ω).toList.flatMap v.coinCNF

/-- A proof satisfies the clauses of `ω` exactly when it is accepted on `ω`. -/
theorem satCNF_coinCNF (π : Pos → Bool) (ω : Ω) : satCNF π (v.coinCNF ω) ↔ v.Accepts π ω :=
  satCNF_ofRel π (v.query ω) _

/-- A rejected coin has exactly one unsatisfied clause, an accepted coin none. -/
theorem numUnsat_coinCNF (π : Pos → Bool) (ω : Ω) :
    numUnsat π (v.coinCNF ω) = if v.Accepts π ω then 0 else 1 := by
  classical
  unfold numUnsat coinCNF ofRel
  rw [List.countP_map]
  have hcongr : ∀ β : Fin q → Bool,
      ((fun cl => decide (¬ satClause π cl)) ∘ exclude (v.query ω)) β = true ↔
        (β == v.view π ω) = true := by
    intro β
    simp only [Function.comp_apply, decide_eq_true_eq, beq_iff_eq]
    rw [satClause_exclude, not_not]
    exact eq_comm
  rw [List.countP_congr fun β _ => hcongr β, ← List.count_eq_countP,
    (Finset.nodup_toList _).count]
  simp only [Finset.mem_toList, mem_filter, mem_univ, true_and]
  by_cases h : v.Accepts π ω
  · have h' : v.dec ω (v.view π ω) = true := h
    simp [h, h']
  · have h' : ¬ v.dec ω (v.view π ω) = true := h
    simp [h, h']

/-- **Completeness.** A proof satisfies the CNF of the verifier exactly when it is accepted
on all coins. -/
theorem satCNF_toCNF [Fintype Ω] (π : Pos → Bool) :
    satCNF π v.toCNF ↔ ∀ ω, v.Accepts π ω := by
  unfold toCNF
  constructor
  · intro h ω
    refine (v.satCNF_coinCNF π ω).mp fun cl hcl => ?_
    exact h cl (List.mem_flatMap.mpr ⟨ω, Finset.mem_toList.mpr (mem_univ _), hcl⟩)
  · intro h cl hcl
    obtain ⟨ω, -, hcl'⟩ := List.mem_flatMap.mp hcl
    exact (v.satCNF_coinCNF π ω).mpr (h ω) cl hcl'

/-- **Soundness, exact form.** The number of clauses of the CNF of the verifier that a proof
does not satisfy is the number of coins on which it is rejected. -/
theorem numUnsat_toCNF [Fintype Ω] (π : Pos → Bool) :
    numUnsat π v.toCNF = #{ω | ¬ v.Accepts π ω} := by
  unfold toCNF
  rw [numUnsat_flatMap_toList, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [numUnsat_coinCNF]
  by_cases h : v.Accepts π ω <;> simp [h]

/-- The CNF of a verifier has at most `2 ^ q` clauses per coin. -/
theorem length_toCNF_le [Fintype Ω] : v.toCNF.length ≤ Fintype.card Ω * 2 ^ q := by
  unfold toCNF
  rw [List.length_flatMap, Finset.sum_map_toList]
  calc ∑ ω, (v.coinCNF ω).length ≤ ∑ _ω : Ω, 2 ^ q :=
        Finset.sum_le_sum fun ω _ => length_ofRel _ _
    _ = Fintype.card Ω * 2 ^ q := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Every clause of the CNF of a verifier has width `q`. -/
theorem width_toCNF [Fintype Ω] : ∀ cl ∈ v.toCNF, cl.length = q := by
  intro cl hcl
  unfold toCNF at hcl
  obtain ⟨ω, -, hcl'⟩ := List.mem_flatMap.mp hcl
  exact width_ofRel _ _ cl hcl'

/-- **The 3-CNF of a verifier**: the width reduction of its CNF. -/
noncomputable def to3CNF [Fintype Ω] : CNF (Pos ⊕ ℕ × ℕ) := width3 v.toCNF

/-- Every clause of the 3-CNF of a verifier has at most three literals. -/
theorem width_to3CNF [Fintype Ω] : ∀ cl ∈ v.to3CNF, cl.length ≤ 3 :=
  width_width3From 0 v.toCNF

/-- The 3-CNF of a verifier has at most `(q + 2) * 2 ^ q` clauses per coin. -/
theorem length_to3CNF_le [Fintype Ω] :
    v.to3CNF.length ≤ Fintype.card Ω * 2 ^ q * (q + 2) :=
  (length_width3From_le 0 v.toCNF q fun cl hcl => (v.width_toCNF cl hcl).le).trans
    (Nat.mul_le_mul_right _ v.length_toCNF_le)

/-- **Completeness.** The 3-CNF of a verifier is satisfiable exactly when some proof is
accepted on all coins. -/
theorem satisfiable_to3CNF_iff [Fintype Ω] :
    Satisfiable v.to3CNF ↔ ∃ π : Pos → Bool, ∀ ω, v.Accepts π ω := by
  unfold to3CNF
  rw [satisfiable_width3]
  exact exists_congr fun π => v.satCNF_toCNF π

/-- **Soundness, counting form.** Every assignment of the 3-CNF of a verifier leaves at
least as many clauses unsatisfied as there are coins rejecting the proof that the assignment
defines on the original variables. -/
theorem card_rejecting_le_numUnsat [Fintype Ω] (a : Pos ⊕ ℕ × ℕ → Bool) :
    #{ω | ¬ v.Accepts (fun p => a (Sum.inl p)) ω} ≤ numUnsat a v.to3CNF := by
  rw [← v.numUnsat_toCNF]
  exact numUnsat_le_width3 a v.toCNF

/-- **The gap for the CNF of width `q`.** If every proof is accepted on at most an `M / N`
fraction of the coins, every assignment leaves at least a `(N - M) / N` fraction of `|Ω|`
clauses unsatisfied. -/
theorem gap_toCNF [Fintype Ω] (N M : ℕ)
    (h : ∀ π : Pos → Bool, N * v.acc π ≤ M * Fintype.card Ω) (π : Pos → Bool) :
    (N - M) * Fintype.card Ω ≤ N * numUnsat π v.toCNF := by
  rw [v.numUnsat_toCNF, Nat.sub_mul]
  have h1 := v.acc_add_card_rejecting π
  have h2 := h π
  have h3 : N * Fintype.card Ω = N * v.acc π + N * #{ω | ¬ v.Accepts π ω} := by
    rw [← h1, Nat.mul_add]
  omega

/-- **The gap for the 3-CNF.** If every proof is accepted on at most an `M / N` fraction of
the coins, every assignment of the 3-CNF leaves at least `(N - M) / N * |Ω|` clauses
unsatisfied. -/
theorem gap_to3CNF [Fintype Ω] (N M : ℕ)
    (h : ∀ π : Pos → Bool, N * v.acc π ≤ M * Fintype.card Ω) (a : Pos ⊕ ℕ × ℕ → Bool) :
    (N - M) * Fintype.card Ω ≤ N * numUnsat a v.to3CNF :=
  (v.gap_toCNF N M h fun p => a (Sum.inl p)).trans
    (Nat.mul_le_mul_left N (numUnsat_le_width3 a v.toCNF))

/-- **The gap for the 3-CNF as a fraction of its clauses.** If every proof is accepted on at
most an `M / N` fraction of the coins, every assignment leaves at least a
`(N - M) / (N * 2 ^ q * (q + 2))` fraction of the clauses of the 3-CNF unsatisfied. -/
theorem gap_to3CNF_fraction [Fintype Ω] (N M : ℕ)
    (h : ∀ π : Pos → Bool, N * v.acc π ≤ M * Fintype.card Ω) (a : Pos ⊕ ℕ × ℕ → Bool) :
    (N - M) * v.to3CNF.length ≤ N * (2 ^ q * (q + 2)) * numUnsat a v.to3CNF := by
  calc (N - M) * v.to3CNF.length ≤ (N - M) * (Fintype.card Ω * 2 ^ q * (q + 2)) :=
        Nat.mul_le_mul_left _ v.length_to3CNF_le
    _ = (N - M) * Fintype.card Ω * (2 ^ q * (q + 2)) := by ring
    _ ≤ N * numUnsat a v.to3CNF * (2 ^ q * (q + 2)) :=
        Nat.mul_le_mul_right _ (v.gap_to3CNF N M h a)
    _ = N * (2 ^ q * (q + 2)) * numUnsat a v.to3CNF := by ring

/-- **From a verifier to MAX-3SAT.** The 3-CNF of a verifier with `q` queries has clauses of
width at most three, at most `(q + 2) * 2 ^ q * |Ω|` of them; it is satisfiable if some proof
is accepted on all coins; and if every proof is accepted on at most an `M / N` fraction of
the coins, every assignment leaves at least `(N - M) / N * |Ω|` clauses unsatisfied. -/
theorem max3sat_gap [Fintype Ω] (N M : ℕ) :
    (∀ cl ∈ v.to3CNF, cl.length ≤ 3) ∧
    v.to3CNF.length ≤ Fintype.card Ω * 2 ^ q * (q + 2) ∧
    ((∃ π : Pos → Bool, ∀ ω, v.Accepts π ω) → Satisfiable v.to3CNF) ∧
    ((∀ π : Pos → Bool, N * v.acc π ≤ M * Fintype.card Ω) →
      ∀ a : Pos ⊕ ℕ × ℕ → Bool, (N - M) * Fintype.card Ω ≤ N * numUnsat a v.to3CNF) :=
  ⟨v.width_to3CNF, v.length_to3CNF_le, v.satisfiable_to3CNF_iff.mpr, v.gap_to3CNF N M⟩

end Verifier

end CNF

/-! ## Part 3: amplification by products of graphs -/

section Products

variable {α β : Type*}

/-- The strong product of two graphs: two different pairs are joined when both coordinates
are equal or adjacent. -/
def strongProd (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ x.1 = y.1) ∧ (H.Adj x.2 y.2 ∨ x.2 = y.2)
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, h.2.1.imp (fun h' => h'.symm) Eq.symm, h.2.2.imp (fun h' => h'.symm) Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The product of two cliques is a clique of the strong product. -/
theorem isClique_strongProd {G : SimpleGraph α} {H : SimpleGraph β} {s : Finset α}
    {t : Finset β} (hs : G.IsClique s) (ht : H.IsClique t) :
    (strongProd G H).IsClique (s ×ˢ t : Finset (α × β)) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_product] at hx hy
  refine ⟨hxy, ?_, ?_⟩
  · by_cases h : x.1 = y.1
    · exact Or.inr h
    · exact Or.inl (hs (mem_coe.mpr hx.1) (mem_coe.mpr hy.1) h)
  · by_cases h : x.2 = y.2
    · exact Or.inr h
    · exact Or.inl (ht (mem_coe.mpr hx.2) (mem_coe.mpr hy.2) h)

/-- A clique of the strong product has at most `ω(G) * ω(H)` vertices: its first coordinates
form a clique of `G` and each fibre is a clique of `H`. -/
theorem card_le_of_isClique_strongProd [Finite α] [Finite β] {G : SimpleGraph α}
    {H : SimpleGraph β} {S : Finset (α × β)} (hS : (strongProd G H).IsClique S) :
    #S ≤ G.cliqueNum * H.cliqueNum := by
  classical
  have hfib : ∀ b ∈ S.image Prod.fst, #{x ∈ S | x.1 = b} ≤ H.cliqueNum := by
    intro b _
    have hinj : Set.InjOn Prod.snd
        ((S.filter fun x => x.1 = b : Finset (α × β)) : Set (α × β)) := by
      intro x hx y hy hxy
      rw [mem_coe, mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    rw [← Finset.card_image_of_injOn hinj]
    refine SimpleGraph.IsClique.card_le_cliqueNum ?_
    intro c hc d hd hcd
    rw [mem_coe, mem_image] at hc hd
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨y, hy, rfl⟩ := hd
    rw [mem_filter] at hx hy
    have hxy : x ≠ y := fun h => hcd (congrArg Prod.snd h)
    exact (hS (mem_coe.mpr hx.1) (mem_coe.mpr hy.1) hxy).2.2.resolve_right hcd
  have himg : #(S.image Prod.fst) ≤ G.cliqueNum := by
    refine SimpleGraph.IsClique.card_le_cliqueNum ?_
    intro c hc d hd hcd
    rw [mem_coe, mem_image] at hc hd
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨y, hy, rfl⟩ := hd
    have hxy : x ≠ y := fun h => hcd (congrArg Prod.fst h)
    exact (hS (mem_coe.mpr hx) (mem_coe.mpr hy) hxy).2.1.resolve_right hcd
  calc #S ≤ H.cliqueNum * #(S.image Prod.fst) := Finset.card_le_mul_card_image S _ hfib
    _ ≤ H.cliqueNum * G.cliqueNum := Nat.mul_le_mul_left _ himg
    _ = G.cliqueNum * H.cliqueNum := Nat.mul_comm _ _

/-- **The clique number is multiplicative for the strong product.** -/
theorem cliqueNum_strongProd [Finite α] [Finite β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (strongProd G H).cliqueNum = G.cliqueNum * H.cliqueNum := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (strongProd G H).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    exact card_le_of_isClique_strongProd hS.isClique
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, ht⟩ := H.exists_isNClique_cliqueNum
    have h := (isClique_strongProd hs.isClique ht.isClique).card_le_cliqueNum
    rwa [Finset.card_product, hs.card_eq, ht.card_eq] at h

/-- The `t`-th strong power of a graph, on `t`-tuples of vertices: two different tuples are
joined when all coordinates are equal or adjacent. -/
def strongPow (G : SimpleGraph α) (t : ℕ) : SimpleGraph (Fin t → α) where
  Adj x y := x ≠ y ∧ ∀ i, G.Adj (x i) (y i) ∨ x i = y i
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp (fun h' => h'.symm) Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The tuples over a clique form a clique of the strong power. -/
theorem isClique_strongPow {G : SimpleGraph α} {s : Finset α} (hs : G.IsClique s) (t : ℕ) :
    (strongPow G t).IsClique (Fintype.piFinset fun _ : Fin t => s : Finset (Fin t → α)) := by
  intro x hx y hy hxy
  rw [mem_coe, Fintype.mem_piFinset] at hx hy
  refine ⟨hxy, fun i => ?_⟩
  by_cases h : x i = y i
  · exact Or.inr h
  · exact Or.inl (hs (mem_coe.mpr (hx i)) (mem_coe.mpr (hy i)) h)

/-- A clique of the `t`-th strong power has at most `ω(G) ^ t` vertices. -/
theorem card_le_of_isClique_strongPow [Finite α] (G : SimpleGraph α) (t : ℕ)
    {S : Finset (Fin t → α)} (hS : (strongPow G t).IsClique S) : #S ≤ G.cliqueNum ^ t := by
  classical
  induction t with
  | zero => exact Finset.card_le_one_of_subsingleton S
  | succ t ih =>
    have hfib : ∀ b ∈ S.image (fun x => x 0), #{x ∈ S | x 0 = b} ≤ G.cliqueNum ^ t := by
      intro b _
      have hinj : Set.InjOn (Fin.tail : (Fin (t + 1) → α) → Fin t → α)
          ((S.filter fun x => x 0 = b : Finset (Fin (t + 1) → α)) : Set (Fin (t + 1) → α)) := by
        intro x hx y hy hxy
        rw [mem_coe, mem_filter] at hx hy
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hxy, hx.2, hy.2]
      rw [← Finset.card_image_of_injOn hinj]
      refine ih ?_
      intro c hc d hd hcd
      rw [mem_coe, mem_image] at hc hd
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := hd
      rw [mem_filter] at hx hy
      have hxy : x ≠ y := fun h => hcd (congrArg Fin.tail h)
      exact ⟨hcd, fun i => (hS (mem_coe.mpr hx.1) (mem_coe.mpr hy.1) hxy).2 i.succ⟩
    have himg : #(S.image fun x => x 0) ≤ G.cliqueNum := by
      refine SimpleGraph.IsClique.card_le_cliqueNum ?_
      intro c hc d hd hcd
      rw [mem_coe, mem_image] at hc hd
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := hd
      have hxy : x ≠ y := fun h => hcd (congrFun h 0)
      exact ((hS (mem_coe.mpr hx) (mem_coe.mpr hy) hxy).2 0).resolve_right hcd
    calc #S ≤ G.cliqueNum ^ t * #(S.image fun x => x 0) :=
          Finset.card_le_mul_card_image S _ hfib
      _ ≤ G.cliqueNum ^ t * G.cliqueNum := Nat.mul_le_mul_left _ himg
      _ = G.cliqueNum ^ (t + 1) := (pow_succ _ _).symm

/-- **The clique number of the `t`-th strong power is the `t`-th power of the clique
number.** -/
theorem cliqueNum_strongPow [Finite α] (G : SimpleGraph α) (t : ℕ) :
    (strongPow G t).cliqueNum = G.cliqueNum ^ t := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (strongPow G t).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    exact card_le_of_isClique_strongPow G t hS.isClique
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have h := (isClique_strongPow hs.isClique t).card_le_cliqueNum
    rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hs.card_eq] at h

/-- The disjunctive ("or") product of two graphs: two pairs are joined when their first
coordinates are adjacent or their second coordinates are adjacent. -/
def orProd (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := G.Adj x.1 y.1 ∨ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => h.imp (fun h' => h'.symm) fun h' => h'.symm⟩
  loopless :=
    ⟨fun _ h => h.elim (fun h' => G.loopless.irrefl _ h') fun h' => H.loopless.irrefl _ h'⟩

/-- The disjunctive product is the complement of the strong product of the complements. -/
theorem orProd_eq_compl (G : SimpleGraph α) (H : SimpleGraph β) :
    orProd G H = (strongProd Gᶜ Hᶜ)ᶜ := by
  ext x y
  change G.Adj x.1 y.1 ∨ H.Adj x.2 y.2 ↔
    x ≠ y ∧ ¬ (x ≠ y ∧ ((x.1 ≠ y.1 ∧ ¬ G.Adj x.1 y.1) ∨ x.1 = y.1) ∧
      ((x.2 ≠ y.2 ∧ ¬ H.Adj x.2 y.2) ∨ x.2 = y.2))
  constructor
  · rintro (h | h)
    · have hne : x.1 ≠ y.1 := G.ne_of_adj h
      exact ⟨fun hxy => hne (congrArg Prod.fst hxy),
        fun hc => hc.2.1.elim (fun h' => h'.2 h) fun h' => hne h'⟩
    · have hne : x.2 ≠ y.2 := H.ne_of_adj h
      exact ⟨fun hxy => hne (congrArg Prod.snd hxy),
        fun hc => hc.2.2.elim (fun h' => h'.2 h) fun h' => hne h'⟩
  · rintro ⟨hxy, hc⟩
    by_contra hno
    rw [not_or] at hno
    refine hc ⟨hxy, ?_, ?_⟩
    · by_cases h : x.1 = y.1
      · exact Or.inr h
      · exact Or.inl ⟨h, hno.1⟩
    · by_cases h : x.2 = y.2
      · exact Or.inr h
      · exact Or.inl ⟨h, hno.2⟩

/-- **The independence number is multiplicative for the disjunctive product.** -/
theorem indepNum_orProd [Finite α] [Finite β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (orProd G H).indepNum = G.indepNum * H.indepNum := by
  rw [orProd_eq_compl, SimpleGraph.indepNum_compl, cliqueNum_strongProd,
    SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_compl]

/-- The `t`-th disjunctive power of a graph, on `t`-tuples of vertices: two tuples are joined
when some coordinates are adjacent. -/
def orPow (G : SimpleGraph α) (t : ℕ) : SimpleGraph (Fin t → α) where
  Adj x y := ∃ i, G.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => G.loopless.irrefl _ h⟩

/-- The disjunctive power is the complement of the strong power of the complement. -/
theorem orPow_eq_compl (G : SimpleGraph α) (t : ℕ) : orPow G t = (strongPow Gᶜ t)ᶜ := by
  ext x y
  change (∃ i, G.Adj (x i) (y i)) ↔
    x ≠ y ∧ ¬ (x ≠ y ∧ ∀ i, (x i ≠ y i ∧ ¬ G.Adj (x i) (y i)) ∨ x i = y i)
  constructor
  · rintro ⟨i, h⟩
    have hne : x i ≠ y i := G.ne_of_adj h
    exact ⟨fun hxy => hne (congrFun hxy i),
      fun hc => (hc.2 i).elim (fun h' => h'.2 h) fun h' => hne h'⟩
  · rintro ⟨hxy, hc⟩
    by_contra hno
    rw [not_exists] at hno
    refine hc ⟨hxy, fun i => ?_⟩
    by_cases h : x i = y i
    · exact Or.inr h
    · exact Or.inl ⟨h, hno i⟩

/-- **The independence number of the `t`-th disjunctive power is the `t`-th power of the
independence number.** -/
theorem indepNum_orPow [Finite α] (G : SimpleGraph α) (t : ℕ) :
    (orPow G t).indepNum = G.indepNum ^ t := by
  rw [orPow_eq_compl, SimpleGraph.indepNum_compl, cliqueNum_strongPow,
    SimpleGraph.cliqueNum_compl]

/-- The powers have `|V| ^ t` vertices. -/
theorem card_pow_vertices [Finite α] (t : ℕ) : Nat.card (Fin t → α) = Nat.card α ^ t := by
  rw [Nat.card_fun, Nat.card_fin]

/-- **Amplification of a clique gap.** A clique of size `c` in `G` gives one of size `c ^ t`
in the `t`-th strong power, and a bound `N * ω(G) ≤ M * K` becomes
`N ^ t * ω(G ^ t) ≤ M ^ t * K ^ t`. -/
theorem clique_gap_pow [Finite α] (G : SimpleGraph α) (t : ℕ) :
    (∀ c, c ≤ G.cliqueNum → c ^ t ≤ (strongPow G t).cliqueNum) ∧
    (∀ N M K, N * G.cliqueNum ≤ M * K →
      N ^ t * (strongPow G t).cliqueNum ≤ M ^ t * K ^ t) := by
  rw [cliqueNum_strongPow]
  refine ⟨fun c hc => Nat.pow_le_pow_left hc t, fun N M K h => ?_⟩
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left h t

/-- **Amplification of an independent set gap.** An independent set of size `c` in `G` gives
one of size `c ^ t` in the `t`-th disjunctive power, and a bound `N * α(G) ≤ M * K` becomes
`N ^ t * α(G ^ t) ≤ M ^ t * K ^ t`. -/
theorem indep_gap_pow [Finite α] (G : SimpleGraph α) (t : ℕ) :
    (∀ c, c ≤ G.indepNum → c ^ t ≤ (orPow G t).indepNum) ∧
    (∀ N M K, N * G.indepNum ≤ M * K →
      N ^ t * (orPow G t).indepNum ≤ M ^ t * K ^ t) := by
  rw [indepNum_orPow]
  refine ⟨fun c hc => Nat.pow_le_pow_left hc t, fun N M K h => ?_⟩
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left h t

end Products

/-! ## The amplified FGLSS graph -/

namespace Verifier

variable {Ω Pos : Type*} {q : ℕ} (v : Verifier Ω Pos q)

/-- **Amplified FGLSS, completeness.** If some proof is accepted on all coins, the `t`-th
disjunctive power of the FGLSS graph has independence number `|Ω| ^ t`. -/
theorem indepNum_orPow_fglss_eq [Fintype Ω] (π : Pos → Bool) (h : ∀ ω, v.Accepts π ω)
    (t : ℕ) : (orPow v.fglss t).indepNum = Fintype.card Ω ^ t := by
  rw [indepNum_orPow, v.indepNum_eq_card π h]

/-- **Amplified FGLSS, soundness.** If every proof is accepted on at most an `M / N` fraction
of the coins, the `t`-th disjunctive power of the FGLSS graph has independence number at most
`(M / N) ^ t * |Ω| ^ t`. -/
theorem indepNum_orPow_fglss_le [Fintype Ω] (N M : ℕ)
    (h : ∀ π : Pos → Bool, N * v.acc π ≤ M * Fintype.card Ω) (t : ℕ) :
    N ^ t * (orPow v.fglss t).indepNum ≤ M ^ t * Fintype.card Ω ^ t :=
  (indep_gap_pow v.fglss t).2 N M _ (v.indepNum_le N M h)

/-- The `t`-th power of the FGLSS graph has at most `(|Ω| * 2 ^ q) ^ t` vertices. -/
theorem card_pow_fvertex_le [Fintype Ω] (t : ℕ) :
    Nat.card (Fin t → v.FVertex) ≤ (Fintype.card Ω * 2 ^ q) ^ t := by
  rw [card_pow_vertices]
  exact Nat.pow_le_pow_left v.card_fvertex_le t

end Verifier



/-! ## The Hadamard verifier as an instance -/

section Hadamard

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A bit as an element of `ZMod 2`. -/
def toZ (x : Bool) : ZMod 2 := if x then 1 else 0

/-- An element of `ZMod 2` as a bit. -/
def ofZ (z : ZMod 2) : Bool := decide (z = 1)

/-- Converting an element of `ZMod 2` to a bit and back gives the same element. -/
theorem toZ_ofZ (z : ZMod 2) : toZ (ofZ z) = z := by
  revert z
  decide

/-- The positions of a proof `(f, g)` of the Hadamard verifier: the arguments of `f` and the
arguments of `g`. -/
abbrev HPos (ι : Type) : Type := (ι → ZMod 2) ⊕ (ι → ι → ZMod 2)

instance (b : κ → ZMod 2) (ω : HadamardPCP.Coins ι κ) (a c : Fin 7 → ZMod 2) :
    Decidable (HadamardPCP.Decision b ω a c) := by
  unfold HadamardPCP.Decision
  infer_instance

/-- The verifier of `PvsNP.HadamardPCP` for the system `(A, b)` as a non-adaptive verifier
with fourteen queries: seven to `f` and seven to `g`. -/
def hadamardVerifier (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) :
    Verifier (HadamardPCP.Coins ι κ) (HPos ι) 14 where
  query ω := Fin.append (fun i : Fin 7 => Sum.inl (HadamardPCP.fQueries ω i))
    (fun i : Fin 7 => Sum.inr (HadamardPCP.gQueries A ω i))
  dec ω a := decide (HadamardPCP.Decision b ω (fun i => toZ (a (Fin.castAdd 7 i)))
    (fun i => toZ (a (Fin.natAdd 7 i))))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- A proof `π` is accepted by the abstract verifier exactly when the pair of tables it
encodes is accepted by the Hadamard verifier. -/
theorem hadamardVerifier_accepts (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (π : HPos ι → Bool) (ω : HadamardPCP.Coins ι κ) :
    (hadamardVerifier A b).Accepts π ω ↔
      HadamardPCP.VAccepts A b (fun x => toZ (π (Sum.inl x))) (fun X => toZ (π (Sum.inr X)))
        ω := by
  rw [HadamardPCP.vaccepts_iff_decision]
  unfold Verifier.Accepts Verifier.view hadamardVerifier
  simp only [decide_eq_true_eq, Fin.append_left, Fin.append_right]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Completeness of the Hadamard verifier**, as an abstract verifier. -/
theorem hadamardVerifier_complete (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (h : ∃ u, QuadPCP.IsSolution A b u) :
    ∃ π : HPos ι → Bool, ∀ ω, (hadamardVerifier A b).Accepts π ω := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Sum.elim (fun x => ofZ (QuadPCP.lin u x))
    (fun X => ofZ (QuadPCP.linMat (QuadPCP.tensor u) X)), fun ω => ?_⟩
  rw [hadamardVerifier_accepts]
  simp only [Sum.elim_inl, Sum.elim_inr, toZ_ofZ]
  exact HadamardPCP.pcp_completeness A b u hu ω

/-- **Soundness of the Hadamard verifier**, as an abstract verifier: for a system without a
solution every proof is accepted on at most `63/64` of the coins. -/
theorem hadamardVerifier_sound (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, QuadPCP.IsSolution A b u) (π : HPos ι → Bool) :
    64 * (hadamardVerifier A b).acc π ≤ 63 * Fintype.card (HadamardPCP.Coins ι κ) := by
  have h := HadamardPCP.pcp_soundness A b hno (fun x => toZ (π (Sum.inl x)))
    (fun X => toZ (π (Sum.inr X)))
  unfold Verifier.acc
  simpa only [hadamardVerifier_accepts] using h

end Hadamard

/-! ## Gap instances from 3-CNF formulas (of exponential size) -/

section ThreeCNF

open PvsNP.SAT

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The Hadamard verifier for the system of quadratic equations of a CNF `φ`. -/
abbrev cnfVerifier (φ : CNF V) :
    Verifier (HadamardPCP.Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))
      (HPos (V ⊕ Fin φ.length)) 14 :=
  hadamardVerifier (QuadPCP.cnfA φ) (QuadPCP.cnfB φ)

/-- For a satisfiable CNF with at most three literals per clause some proof is accepted on
all coins. -/
theorem cnfVerifier_complete (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) (hsat : Satisfiable φ) :
    ∃ π, ∀ ω, (cnfVerifier φ).Accepts π ω :=
  hadamardVerifier_complete _ _ (QuadPCP.exists_isSolution_of_satisfiable φ h3 hsat)

/-- For an unsatisfiable CNF every proof is accepted on at most `63/64` of the coins. -/
theorem cnfVerifier_sound (φ : CNF V) (hunsat : ¬ Satisfiable φ)
    (π : HPos (V ⊕ Fin φ.length) → Bool) :
    64 * (cnfVerifier φ).acc π ≤
      63 * Fintype.card (HadamardPCP.Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length)) :=
  hadamardVerifier_sound _ _
    (fun ⟨u, hu⟩ => hunsat (QuadPCP.satisfiable_of_isSolution φ u hu)) π

/-- **An independent-set gap from 3-SAT (exponential size).** The FGLSS graph of the Hadamard
verifier of a 3-CNF `φ` has independence number `|Ω|` if `φ` is satisfiable and at most
`63/64 * |Ω|` if it is not, where `Ω` is the set of coins. -/
theorem fglss_gap_of_cnf (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (Satisfiable φ → (cnfVerifier φ).fglss.indepNum =
      Fintype.card (HadamardPCP.Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))) ∧
    (¬ Satisfiable φ → 64 * (cnfVerifier φ).fglss.indepNum ≤
      63 * Fintype.card (HadamardPCP.Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))) := by
  refine ⟨fun hsat => ?_, fun hunsat => ?_⟩
  · obtain ⟨π, hπ⟩ := cnfVerifier_complete φ h3 hsat
    exact (cnfVerifier φ).indepNum_eq_card π hπ
  · exact (cnfVerifier φ).indepNum_le 64 63 (cnfVerifier_sound φ hunsat)

/-- **A MAX-3SAT gap from 3-SAT (exponential size).** The 3-CNF `ψ` of the Hadamard verifier
of a 3-CNF `φ` has clauses of width at most three; it is satisfiable if `φ` is; and if `φ` is
not satisfiable, every assignment leaves at least a `2 ^ (-24)` fraction of the clauses of `ψ`
unsatisfied. -/
theorem max3sat_gap_of_cnf (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (∀ cl ∈ (cnfVerifier φ).to3CNF, cl.length ≤ 3) ∧
    (Satisfiable φ → Satisfiable (cnfVerifier φ).to3CNF) ∧
    (¬ Satisfiable φ → ∀ a,
      (cnfVerifier φ).to3CNF.length ≤ 2 ^ 24 * numUnsat a (cnfVerifier φ).to3CNF) := by
  refine ⟨(cnfVerifier φ).width_to3CNF, fun hsat => ?_, fun hunsat a => ?_⟩
  · exact (cnfVerifier φ).satisfiable_to3CNF_iff.mpr (cnfVerifier_complete φ h3 hsat)
  · have h := (cnfVerifier φ).gap_to3CNF_fraction 64 63 (cnfVerifier_sound φ hunsat) a
    norm_num at h
    exact h

/-- The hypotheses of the soundness statements can be met with a real gap: for the
unsatisfiable CNF with one empty clause, every proof is accepted on at most `63/64` of the
coins, so the FGLSS graph has independence number at most `63/64 * |Ω|` and every assignment
of the 3-CNF leaves a `2 ^ (-24)` fraction of its clauses unsatisfied. -/
example : ∃ φ : CNF (Fin 1), ¬ Satisfiable φ ∧ (∀ c ∈ φ, c.length ≤ 3) ∧
    (∀ π, 64 * (cnfVerifier φ).acc π ≤ 63 * Fintype.card
      (HadamardPCP.Coins (Fin 1 ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))) ∧
    64 * (cnfVerifier φ).fglss.indepNum ≤ 63 * Fintype.card
      (HadamardPCP.Coins (Fin 1 ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length)) ∧
    ∀ a, (cnfVerifier φ).to3CNF.length ≤ 2 ^ 24 * numUnsat a (cnfVerifier φ).to3CNF := by
  have hunsat : ¬ Satisfiable ([[]] : CNF (Fin 1)) := by
    rintro ⟨a, ha⟩
    obtain ⟨l, hl, -⟩ := ha [] (by simp)
    simp at hl
  have h3 : ∀ c ∈ ([[]] : CNF (Fin 1)), c.length ≤ 3 := by simp
  exact ⟨[[]], hunsat, h3, cnfVerifier_sound _ hunsat, (fglss_gap_of_cnf _ h3).2 hunsat,
    (max3sat_gap_of_cnf _ h3).2.2 hunsat⟩

end ThreeCNF

end PvsNP.Gap
