import Mathlib
import PvsNP.CSP
import PvsNP.ThreeSAT

/-!
# Reductions from satisfiability to graph and number problems

Classical many-one reductions in the style of Karp, each as an explicit construction with a
correctness proof and a size bound. A CNF is a `SAT.CNF V` as in `CSP.lean`.

## Independent Set, Clique, Vertex Cover

`conflictGraph φ` is a `SimpleGraph` on the literal occurrences `Occ φ` of `φ`; two
occurrences are adjacent if they lie in the same clause or are opposite literals
(`SAT.Conflict` of `ThreeSAT.lean`). It has `(φ.map List.length).sum` vertices (`card_occ`).

* `sat_iff_indepSet`: `φ` is satisfiable iff the graph has an independent set of size
  `φ.length` (Mathlib's `SimpleGraph.IsNIndepSet`).
* `indepSet_iff_clique_compl`, `indepSet_iff_vertexCover`, `indepSet_iff_vertexCover_sub`:
  for any finite graph with `n` vertices, an independent set of size `m` exists iff the
  complement graph has a clique of size `m`, iff there is a vertex cover `c` with
  `c.card + m = n` (of size `n - m`, when `m ≤ n`).
* `sat_iff_clique`, `sat_iff_vertexCover`, `sat_iff_vertexCover_sub`: the corollaries for
  `φ`. The version with the size `N - m` needs that no clause is empty.

## Subset Sum

For a CNF `φ` over the variables `Fin n` with `m = φ.length` clauses of at most three
literals, the items are `Item n m`: one for every variable and truth value, and two slack
items for every clause. `itemVec φ` gives every item a digit vector with one digit per
variable and per clause; the literal item of `(v, s)` has digit `1` in the column of `v` and
in the column of every clause that contains `(v, s)` (so a literal repeated in a clause
counts once). The target `targetVec` has digit `1` in variable columns and `3` in clause
columns.

* `sat_iff_subsetSum_vec`: `φ` is satisfiable iff some set of items has digit vectors
  summing coordinatewise to the target (the vector form, no carries involved).
* `sat_iff_subsetSum`: the same for the numbers `itemNat b φ` and `targetNat b n m` obtained
  by reading the digit vectors in a base `b ≥ 6`. Every digit sum is at most `5`
  (`sum_itemVec_lt`), and numbers with digits below `b` are determined by their digits
  (`baseVal_inj`), so the number form follows from the vector form.
* `sat_iff_sublist_sum`: the same with the instance given as the list `itemList b φ` of
  `2 n + 2 m` numbers (`length_itemList`), each below `b ^ (n + m)` (`lt_of_mem_itemList`),
  and sublists in place of sets of items.

## 3-Colouring

For a CNF `φ` over any variables `V`, `colourGraph φ` has the vertices `Vtx V φ.length`:
a palette triangle "true", "false", "base"; two vertices for every variable, adjacent to
each other and to "base"; and six vertices for every clause, forming two OR-gadgets in a row
whose output is adjacent to "false" and "base". Missing literals of a short clause are
replaced by the vertex "false". There are `3 + 2 |V| + 6 * φ.length` vertices (`card_vtx`).

* `or_gadget`: in any 3-colouring of any graph, an OR-gadget whose two inputs have the same
  colour `f` has output colour `f`.
* `sat_of_colorable`: a 3-colouring gives a satisfying assignment (any clause width).
* `colorable_of_sat`, `sat_iff_colorable`: if every clause has at most three literals, `φ`
  is satisfiable iff `colourGraph φ` is 3-colourable (Mathlib's `SimpleGraph.Colorable`).
* `sat_iff_colorable_to3`: for any CNF, through `SAT.to3`.

## From a verifier

`verifier_iff_clique` and `verifier_iff_colorable` apply these to the three-literal form of
the Cook–Levin formula of `CookLevin.lean`: some witness makes a one-tape machine accept iff
an explicit graph has a clique of a given size, or is 3-colourable.

## What is not proved here

These are reductions as explicit constructions with correctness proofs and size bounds. That
they can be computed by a Turing machine in polynomial time is not formalized, so
NP-completeness of Independent Set, Clique, Vertex Cover, Subset Sum or 3-Colouring is not
claimed as a theorem about the machine-based classes of this project. Subset Sum is not
chained with the Cook–Levin formula, because `SAT.to3` uses an infinite type of variables.
Nothing here says anything about P versus NP by itself.
-/

namespace PvsNP.Karp

open PvsNP.SAT

variable {V : Type}

/-! ## Independent Set, Clique, Vertex Cover -/

/-- The occurrences of literals in `φ`: a clause number and a position in that clause. -/
abbrev Occ (φ : CNF V) : Type := Σ i : Fin φ.length, Fin φ[i.1].length

/-- An occurrence as a pair of numbers, as used by `SAT.litAt` and `SAT.Conflict`. -/
def pos {φ : CNF V} (p : Occ φ) : ℕ × ℕ := (p.1.1, p.2.1)

/-- Different occurrences have different positions. -/
theorem pos_injective (φ : CNF V) : Function.Injective (pos : Occ φ → ℕ × ℕ) := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  have h1 : i.1 = i'.1 := congrArg Prod.fst h
  have h2 : k.1 = k'.1 := congrArg Prod.snd h
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : k = k' := Fin.ext h2
  rfl

/-- At the position of an occurrence there is a literal. -/
theorem litAt_pos {φ : CNF V} (p : Occ φ) : litAt φ (pos p) = some (φ[p.1.1][p.2.1]) := by
  rw [litAt_eq_some]
  exact ⟨φ[p.1.1], List.getElem?_eq_getElem p.1.2, List.getElem?_eq_getElem p.2.2⟩

/-- Every position with a literal is the position of an occurrence. -/
theorem exists_pos_of_litAt {φ : CNF V} {q : ℕ × ℕ} {l : Lit V} (h : litAt φ q = some l) :
    ∃ p : Occ φ, pos p = q := by
  obtain ⟨cl, hcl, hl⟩ := litAt_eq_some.mp h
  have h1 : q.1 < φ.length := lt_of_getElem?_eq_some hcl
  have hcl' : φ[q.1] = cl := by
    rw [List.getElem?_eq_getElem h1] at hcl
    exact Option.some.inj hcl
  have h2 : q.2 < φ[q.1].length := by
    rw [hcl']
    exact lt_of_getElem?_eq_some hl
  exact ⟨⟨⟨q.1, h1⟩, ⟨q.2, h2⟩⟩, rfl⟩

/-- The conflict graph of a CNF: the vertices are the occurrences of literals; two
occurrences are adjacent if they lie in the same clause or are opposite literals. -/
def conflictGraph (φ : CNF V) : SimpleGraph (Occ φ) where
  Adj p q := Conflict φ (pos p) (pos q)
  symm := ⟨fun _ _ h => conflict_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of vertices of the conflict graph is the total number of literal
occurrences. -/
theorem card_occ (φ : CNF V) : Fintype.card (Occ φ) = (φ.map List.length).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_fun_getElem φ List.length

/-- **SAT reduces to Independent Set.** A CNF with `m` clauses is satisfiable exactly when
its conflict graph has an independent set of size `m`. -/
theorem sat_iff_indepSet (φ : CNF V) :
    Satisfiable φ ↔ ∃ s : Finset (Occ φ), (conflictGraph φ).IsNIndepSet φ.length s := by
  classical
  rw [sat_iff_indep]
  constructor
  · rintro ⟨S, hcard, hvert, hindep⟩
    refine ⟨Finset.univ.filter fun p => pos p ∈ S, ?_, ?_⟩
    · intro p hp q hq _ hadj
      have hp' : pos p ∈ S := (Finset.mem_filter.mp hp).2
      have hq' : pos q ∈ S := (Finset.mem_filter.mp hq).2
      exact hindep _ hp' _ hq' hadj
    · refine Eq.trans ?_ hcard
      rw [← Finset.card_map ⟨pos, pos_injective φ⟩]
      congr 1
      ext q
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · intro hq
        obtain ⟨l, hl⟩ := hvert q hq
        obtain ⟨p, rfl⟩ := exists_pos_of_litAt hl
        exact ⟨p, hq, rfl⟩
  · rintro ⟨s, hs⟩
    refine ⟨s.map ⟨pos, pos_injective φ⟩, ?_, ?_, ?_⟩
    · rw [Finset.card_map]
      exact hs.card_eq
    · intro q hq
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hq
      exact ⟨_, litAt_pos p⟩
    · intro q hq q' hq' hconf
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hq'
      have hne : p ≠ p' := fun h => hconf.1 (by rw [h])
      exact hs.isIndepSet hp hp' hne hconf

/-- An independent set of size `m` is a clique of size `m` in the complement graph. -/
theorem indepSet_iff_clique_compl {α : Type} (G : SimpleGraph α) (m : ℕ) :
    (∃ s : Finset α, G.IsNIndepSet m s) ↔ ∃ s : Finset α, Gᶜ.IsNClique m s := by
  simp only [SimpleGraph.isNClique_compl]

/-- In a finite graph, an independent set of size `m` is the complement of a vertex cover
`c` with `c.card + m` equal to the number of vertices. -/
theorem indepSet_iff_vertexCover {α : Type} [Fintype α] (G : SimpleGraph α) (m : ℕ) :
    (∃ s : Finset α, G.IsNIndepSet m s) ↔
      ∃ c : Finset α, c.card + m = Fintype.card α ∧ G.IsVertexCover (c : Set α) := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨sᶜ, ?_, ?_⟩
    · rw [← hs.card_eq]
      exact Finset.card_compl_add_card s
    · rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl]
      exact hs.isIndepSet
  · rintro ⟨c, hcard, hc⟩
    refine ⟨cᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
      exact hc
    · have h := Finset.card_add_card_compl c
      omega

/-- In a finite graph with `n` vertices and for `m ≤ n`, an independent set of size `m`
exists exactly when a vertex cover of size `n - m` does. -/
theorem indepSet_iff_vertexCover_sub {α : Type} [Fintype α] (G : SimpleGraph α) (m : ℕ)
    (hm : m ≤ Fintype.card α) :
    (∃ s : Finset α, G.IsNIndepSet m s) ↔
      ∃ c : Finset α, c.card = Fintype.card α - m ∧ G.IsVertexCover (c : Set α) := by
  rw [indepSet_iff_vertexCover]
  refine exists_congr fun c => and_congr_left fun _ => ?_
  omega

/-- A CNF without empty clauses has at least as many literal occurrences as clauses. -/
theorem length_le_sum_length (φ : CNF V) (hne : ∀ c ∈ φ, c ≠ []) :
    φ.length ≤ (φ.map List.length).sum := by
  induction φ with
  | nil => simp
  | cons c φ ih =>
    have h1 : 0 < c.length := List.length_pos_iff.mpr (hne c (by simp))
    have h2 := ih fun c' hc' => hne c' (List.mem_cons_of_mem _ hc')
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- **SAT reduces to Clique.** A CNF with `m` clauses is satisfiable exactly when the
complement of its conflict graph has a clique of size `m`. -/
theorem sat_iff_clique (φ : CNF V) :
    Satisfiable φ ↔ ∃ s : Finset (Occ φ), (conflictGraph φ)ᶜ.IsNClique φ.length s := by
  rw [sat_iff_indepSet, indepSet_iff_clique_compl]

/-- **SAT reduces to Vertex Cover.** A CNF with `m` clauses is satisfiable exactly when its
conflict graph has a vertex cover `c` with `c.card + m` equal to the number of literal
occurrences. -/
theorem sat_iff_vertexCover (φ : CNF V) :
    Satisfiable φ ↔ ∃ c : Finset (Occ φ), c.card + φ.length = (φ.map List.length).sum ∧
      (conflictGraph φ).IsVertexCover (c : Set (Occ φ)) := by
  rw [sat_iff_indepSet, indepSet_iff_vertexCover, card_occ]

/-- **SAT reduces to Vertex Cover**, with the size written as a difference. If no clause is
empty, a CNF with `m` clauses and `N` literal occurrences is satisfiable exactly when its
conflict graph has a vertex cover of size `N - m`. (With an empty clause the formula is
unsatisfiable while `N - m` may be `0`, so the hypothesis is needed.) -/
theorem sat_iff_vertexCover_sub (φ : CNF V) (hne : ∀ c ∈ φ, c ≠ []) :
    Satisfiable φ ↔ ∃ c : Finset (Occ φ), c.card = (φ.map List.length).sum - φ.length ∧
      (conflictGraph φ).IsVertexCover (c : Set (Occ φ)) := by
  have hle : φ.length ≤ (φ.map List.length).sum := length_le_sum_length φ hne
  rw [sat_iff_indepSet, indepSet_iff_vertexCover_sub _ _ (by rw [card_occ]; exact hle),
    card_occ]

/-! ## Subset Sum -/

section SubsetSum

variable {n : ℕ}

/-- The items of the Subset Sum instance: one for every variable and truth value, and two
slack items for every clause. -/
abbrev Item (n m : ℕ) : Type := (Fin n × Bool) ⊕ (Fin m × Bool)

/-- The digit columns: one for every variable and one for every clause. -/
abbrev Col (n m : ℕ) : Type := Fin n ⊕ Fin m

/-- The digit vector of an item. The item of the literal `(v, s)` has a `1` in the column of
`v` and in the column of every clause that contains the literal `(v, s)`. A slack item of a
clause has a `1` in the column of that clause. All other digits are `0`. -/
def itemVec (φ : CNF (Fin n)) : Item n φ.length → Col n φ.length → ℕ
  | Sum.inl p, Sum.inl v => if v = p.1 then 1 else 0
  | Sum.inl p, Sum.inr j => if p ∈ φ[j.1] then 1 else 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr q, Sum.inr j => if j = q.1 then 1 else 0

/-- The target digit vector: `1` in every variable column, `3` in every clause column. -/
def targetVec (n m : ℕ) : Col n m → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 3

/-- The sum of a set of items in a variable column: how many of the two items of that
variable are in the set. -/
theorem sum_itemVec_var (φ : CNF (Fin n)) (S : Finset (Item n φ.length)) (v : Fin n) :
    ∑ i ∈ S, itemVec φ i (Sum.inl v) =
      (if Sum.inl (v, true) ∈ S then 1 else 0) + (if Sum.inl (v, false) ∈ S then 1 else 0) := by
  rw [← Fintype.sum_ite_mem S, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [itemVec, Fintype.sum_bool, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single v]
  · simp
  · intro v' _ hv'
    simp [Ne.symm hv']
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- The sum of a set of items in a clause column: the number of chosen literal items whose
literal is in the clause, plus how many of the two slack items of the clause are chosen. -/
theorem sum_itemVec_clause (φ : CNF (Fin n)) (S : Finset (Item n φ.length))
    (j : Fin φ.length) :
    ∑ i ∈ S, itemVec φ i (Sum.inr j) =
      (∑ p : Fin n × Bool, if Sum.inl p ∈ S ∧ p ∈ φ[j.1] then 1 else 0) +
        ((if Sum.inr (j, true) ∈ S then 1 else 0) +
          (if Sum.inr (j, false) ∈ S then 1 else 0)) := by
  rw [← Fintype.sum_ite_mem S, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [itemVec]
    by_cases h1 : Sum.inl p ∈ S <;> by_cases h2 : p ∈ φ[j.1] <;> simp [h1, h2]
  · rw [Fintype.sum_prod_type]
    simp only [itemVec, Fintype.sum_bool]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro h
      exact absurd (Finset.mem_univ j) h

/-- The literals of the clause `cl` that the assignment `a` makes true, as a set. -/
def trueLits (a : Fin n → Bool) (cl : Clause (Fin n)) : Finset (Fin n × Bool) :=
  Finset.univ.filter fun p => p.2 = a p.1 ∧ p ∈ cl

/-- A clause has at most as many true literals as literals. -/
theorem card_trueLits_le (a : Fin n → Bool) (cl : Clause (Fin n)) :
    (trueLits a cl).card ≤ cl.length :=
  (Finset.card_le_card fun _ hp =>
    List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2.2).trans (List.toFinset_card_le cl)

/-- A satisfied clause has a true literal. -/
theorem card_trueLits_pos (a : Fin n → Bool) (cl : Clause (Fin n)) (h : satClause a cl) :
    0 < (trueLits a cl).card := by
  obtain ⟨l, hl, hal⟩ := h
  exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal.symm, hl⟩⟩

/-- Whether an item is chosen for the assignment `a`: the literal items of the true
literals, and for a clause with `k` true literals the first slack item if `k ≤ 2` and the
second if `k ≤ 1`. -/
def isChosen (φ : CNF (Fin n)) (a : Fin n → Bool) : Item n φ.length → Bool
  | Sum.inl p => p.2 == a p.1
  | Sum.inr q =>
    if q.2 then decide ((trueLits a φ[q.1.1]).card ≤ 1)
    else decide ((trueLits a φ[q.1.1]).card ≤ 2)

/-- The set of items chosen for the assignment `a`. -/
def chosen (φ : CNF (Fin n)) (a : Fin n → Bool) : Finset (Item n φ.length) :=
  Finset.univ.filter fun i => isChosen φ a i = true

/-- Membership in the chosen set. -/
theorem mem_chosen (φ : CNF (Fin n)) (a : Fin n → Bool) (i : Item n φ.length) :
    i ∈ chosen φ a ↔ isChosen φ a i = true := by
  simp [chosen]

/-- A literal item is chosen iff its literal is true. -/
theorem mem_chosen_inl (φ : CNF (Fin n)) (a : Fin n → Bool) (p : Fin n × Bool) :
    Sum.inl p ∈ chosen φ a ↔ p.2 = a p.1 := by
  rw [mem_chosen]
  change (p.2 == a p.1) = true ↔ _
  exact beq_iff_eq

/-- The second slack item of a clause is chosen iff at most one literal is true. -/
theorem mem_chosen_inr_true (φ : CNF (Fin n)) (a : Fin n → Bool) (j : Fin φ.length) :
    Sum.inr (j, true) ∈ chosen φ a ↔ (trueLits a φ[j.1]).card ≤ 1 := by
  rw [mem_chosen]
  change decide ((trueLits a φ[j.1]).card ≤ 1) = true ↔ _
  exact decide_eq_true_iff

/-- The first slack item of a clause is chosen iff at most two literals are true. -/
theorem mem_chosen_inr_false (φ : CNF (Fin n)) (a : Fin n → Bool) (j : Fin φ.length) :
    Sum.inr (j, false) ∈ chosen φ a ↔ (trueLits a φ[j.1]).card ≤ 2 := by
  rw [mem_chosen]
  change decide ((trueLits a φ[j.1]).card ≤ 2) = true ↔ _
  exact decide_eq_true_iff

/-- The items chosen for a satisfying assignment sum to the target, digit by digit. -/
theorem sum_chosen (φ : CNF (Fin n)) (hw : ∀ c ∈ φ, c.length ≤ 3) (a : Fin n → Bool)
    (ha : satCNF a φ) : ∑ i ∈ chosen φ a, itemVec φ i = targetVec n φ.length := by
  funext c
  rw [Finset.sum_apply]
  rcases c with v | j
  · rw [sum_itemVec_var]
    simp only [mem_chosen_inl, targetVec]
    cases a v <;> simp
  · rw [sum_itemVec_clause]
    simp only [mem_chosen_inl, mem_chosen_inr_true, mem_chosen_inr_false, targetVec]
    have hk : (∑ p : Fin n × Bool, if p.2 = a p.1 ∧ p ∈ φ[j.1] then 1 else 0) =
        (trueLits a φ[j.1]).card := by
      rw [trueLits, Finset.card_filter]
    rw [hk]
    have h1 := card_trueLits_pos a _ (ha _ (List.getElem_mem j.2))
    have h2 := (card_trueLits_le a φ[j.1]).trans (hw _ (List.getElem_mem j.2))
    split_ifs <;> omega

/-- A set of items that sums to the target, digit by digit, gives a satisfying assignment:
a variable is true if its `true` item is in the set. -/
theorem sat_of_sum (φ : CNF (Fin n)) (S : Finset (Item n φ.length))
    (h : ∑ i ∈ S, itemVec φ i = targetVec n φ.length) : Satisfiable φ := by
  classical
  refine ⟨fun v => decide (Sum.inl (v, true) ∈ S), fun cl hcl => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  have hc := congrFun h (Sum.inr ⟨j, hj⟩)
  rw [Finset.sum_apply, sum_itemVec_clause] at hc
  simp only [targetVec] at hc
  have hex : ∃ p : Fin n × Bool, Sum.inl p ∈ S ∧ p ∈ φ[j] := by
    by_contra hne
    have hz : (∑ p : Fin n × Bool, if Sum.inl p ∈ S ∧ p ∈ φ[j] then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        rw [ite_eq_right_iff]
        intro hp
        exact absurd ⟨p, hp⟩ hne
    rw [hz] at hc
    split_ifs at hc <;> omega
  obtain ⟨⟨v, s⟩, hpS, hpc⟩ := hex
  refine ⟨(v, s), hpc, ?_⟩
  have hv := congrFun h (Sum.inl v)
  rw [Finset.sum_apply, sum_itemVec_var] at hv
  simp only [targetVec] at hv
  cases s
  · change decide (Sum.inl (v, true) ∈ S) = false
    rw [decide_eq_false_iff_not]
    intro ht
    simp [ht, hpS] at hv
  · exact decide_eq_true hpS

/-- **3-SAT reduces to Subset Sum, vector form.** A CNF with at most three literals per
clause is satisfiable exactly when some set of items has digit vectors summing, coordinate
by coordinate, to the target vector. -/
theorem sat_iff_subsetSum_vec (φ : CNF (Fin n)) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔
      ∃ S : Finset (Item n φ.length), ∑ i ∈ S, itemVec φ i = targetVec n φ.length := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨chosen φ a, sum_chosen φ hw a ha⟩
  · rintro ⟨S, hS⟩
    exact sat_of_sum φ S hS

/-! ### From digit vectors to numbers -/

/-- Numbers with digits below `b` are determined by their digits. -/
theorem baseVal_inj (b : ℕ) : ∀ (k : ℕ) (d d' : Fin k → ℕ), (∀ i, d i < b) → (∀ i, d' i < b) →
    ∑ i, d i * b ^ (i : ℕ) = ∑ i, d' i * b ^ (i : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | k + 1, d, d', hd, hd', h => by
    have e : ∀ f : Fin (k + 1) → ℕ, ∑ i, f i * b ^ (i : ℕ) =
        f 0 + b * ∑ i : Fin k, f i.succ * b ^ (i : ℕ) := by
      intro f
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e d, e d'] at h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have h0 : d 0 = d' 0 := by
      have h1 := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left] at h1
      rwa [Nat.mod_eq_of_lt (hd 0), Nat.mod_eq_of_lt (hd' 0)] at h1
    have hrest : ∑ i : Fin k, d i.succ * b ^ (i : ℕ) = ∑ i : Fin k, d' i.succ * b ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have ih := baseVal_inj b k (fun i => d i.succ) (fun i => d' i.succ) (fun i => hd _)
      (fun i => hd' _) hrest
    funext i
    exact Fin.cases h0 (fun i => congrFun ih i) i

/-- A number with `k` digits below `b` is below `b ^ k`. -/
theorem baseVal_lt (b : ℕ) : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, d i < b) →
    ∑ i, d i * b ^ (i : ℕ) < b ^ k
  | 0, _, _ => by simp
  | k + 1, d, hd => by
    have ih := baseVal_lt b k (fun i => d i.succ) fun i => hd _
    have e : ∑ i, d i * b ^ (i : ℕ) = d 0 + b * ∑ i : Fin k, d i.succ * b ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, pow_succ]
    have h0 := hd 0
    have h1 : b * (∑ i : Fin k, d i.succ * b ^ (i : ℕ) + 1) ≤ b * b ^ k :=
      Nat.mul_le_mul_left b ih
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [Nat.mul_comm (b ^ k) b]
    omega

variable {m : ℕ}

/-- The number with the digit vector `d` in base `b`: the column `c` has weight `b ^ k`,
where `k` is the position of `c` among the `n + m` columns. -/
def digitVal (b : ℕ) (d : Col n m → ℕ) : ℕ :=
  ∑ c : Col n m, d c * b ^ (finSumFinEquiv c : ℕ)

/-- The value as a sum over the digit positions `0, …, n + m - 1`. -/
theorem digitVal_eq (b : ℕ) (d : Col n m → ℕ) :
    digitVal b d = ∑ k : Fin (n + m), d (finSumFinEquiv.symm k) * b ^ (k : ℕ) :=
  Fintype.sum_equiv finSumFinEquiv _ _ fun c => by simp

/-- Digit vectors with digits below `b` are determined by their value in base `b`. -/
theorem digitVal_inj (b : ℕ) (d d' : Col n m → ℕ) (hd : ∀ c, d c < b) (hd' : ∀ c, d' c < b)
    (h : digitVal b d = digitVal b d') : d = d' := by
  rw [digitVal_eq, digitVal_eq] at h
  have h1 := baseVal_inj b _ _ _ (fun k => hd _) (fun k => hd' _) h
  funext c
  have h2 := congrFun h1 (finSumFinEquiv c)
  simpa using h2

/-- The value of a digit vector with digits below `b` is below `b ^ (n + m)`. -/
theorem digitVal_lt (b : ℕ) (d : Col n m → ℕ) (hd : ∀ c, d c < b) :
    digitVal b d < b ^ (n + m) := by
  rw [digitVal_eq]
  exact baseVal_lt b _ _ fun k => hd _

/-- The value of a coordinatewise sum is the sum of the values. -/
theorem digitVal_sum {ι : Type} (b : ℕ) (S : Finset ι) (f : ι → Col n m → ℕ) :
    digitVal b (∑ i ∈ S, f i) = ∑ i ∈ S, digitVal b (f i) := by
  unfold digitVal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_apply, Finset.sum_mul]

/-- No carries: every set of items has all digit sums at most `5`. -/
theorem sum_itemVec_lt (φ : CNF (Fin n)) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (S : Finset (Item n φ.length)) (c : Col n φ.length) : (∑ i ∈ S, itemVec φ i) c < 6 := by
  rw [Finset.sum_apply]
  rcases c with v | j
  · rw [sum_itemVec_var]
    split_ifs <;> omega
  · rw [sum_itemVec_clause]
    have h1 : (∑ p : Fin n × Bool, if Sum.inl p ∈ S ∧ p ∈ φ[j.1] then 1 else 0) ≤ 3 := by
      calc (∑ p : Fin n × Bool, if Sum.inl p ∈ S ∧ p ∈ φ[j.1] then 1 else 0)
          = (Finset.univ.filter fun p : Fin n × Bool => Sum.inl p ∈ S ∧ p ∈ φ[j.1]).card :=
            (Finset.card_filter _ _).symm
        _ ≤ φ[j.1].toFinset.card := Finset.card_le_card fun p hp =>
            List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2.2
        _ ≤ φ[j.1].length := List.toFinset_card_le _
        _ ≤ 3 := hw _ (List.getElem_mem j.2)
    split_ifs <;> omega

/-- The digits of the target are at most `3`. -/
theorem targetVec_lt (c : Col n m) : targetVec n m c < 4 := by
  rcases c with v | j <;> simp [targetVec]

/-- The digits of an item are `0` or `1`. -/
theorem itemVec_le_one (φ : CNF (Fin n)) (i : Item n φ.length) (c : Col n φ.length) :
    itemVec φ i c ≤ 1 := by
  rcases i with p | q <;> rcases c with v | j <;> simp only [itemVec]
  · split_ifs <;> omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

/-- The number of an item: its digit vector read in base `b`. -/
def itemNat (b : ℕ) (φ : CNF (Fin n)) (i : Item n φ.length) : ℕ := digitVal b (itemVec φ i)

/-- The target number: the target digit vector read in base `b`. -/
def targetNat (b n m : ℕ) : ℕ := digitVal b (targetVec n m)

/-- **3-SAT reduces to Subset Sum.** For a base `b ≥ 6`, a CNF over `n` variables with at
most three literals per clause is satisfiable exactly when some subset of the `2 n + 2 m`
items has numbers summing to the target number. -/
theorem sat_iff_subsetSum (b : ℕ) (hb : 6 ≤ b) (φ : CNF (Fin n))
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔
      ∃ S : Finset (Item n φ.length), ∑ i ∈ S, itemNat b φ i = targetNat b n φ.length := by
  rw [sat_iff_subsetSum_vec φ hw]
  refine exists_congr fun S => ?_
  unfold itemNat targetNat
  rw [← digitVal_sum]
  constructor
  · intro h
    rw [h]
  · intro h
    exact digitVal_inj b _ _ (fun c => (sum_itemVec_lt φ hw S c).trans_le hb)
      (fun c => (targetVec_lt c).trans_le (by omega)) h

/-- There are `2 n + 2 m` items. -/
theorem card_item (n m : ℕ) : Fintype.card (Item n m) = 2 * n + 2 * m := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Every item number has at most `n + m` digits in base `b`. -/
theorem itemNat_lt (b : ℕ) (hb : 2 ≤ b) (φ : CNF (Fin n)) (i : Item n φ.length) :
    itemNat b φ i < b ^ (n + φ.length) :=
  digitVal_lt b _ fun c => lt_of_le_of_lt (itemVec_le_one φ i c) (by omega)

/-- The target number has at most `n + m` digits in base `b`. -/
theorem targetNat_lt (b : ℕ) (hb : 4 ≤ b) (n m : ℕ) : targetNat b n m < b ^ (n + m) :=
  digitVal_lt b _ fun c => (targetVec_lt c).trans_le hb

/-! ### The instance as a list of numbers -/

/-- Sublists of the list of values of a duplicate-free enumeration correspond to sets of
indices, with the same sums. -/
theorem exists_sublist_sum_iff {ι : Type} [DecidableEq ι] (L : List ι) (hL : L.Nodup)
    (hmem : ∀ i, i ∈ L) (f : ι → ℕ) (t : ℕ) :
    (∃ l : List ℕ, l.Sublist (L.map f) ∧ l.sum = t) ↔ ∃ S : Finset ι, ∑ i ∈ S, f i = t := by
  constructor
  · rintro ⟨l, hl, hsum⟩
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
    refine ⟨l'.toFinset, ?_⟩
    rw [List.sum_toFinset f (hL.sublist hl')]
    exact hsum
  · rintro ⟨S, hS⟩
    refine ⟨(L.filter fun i => decide (i ∈ S)).map f, List.Sublist.map f List.filter_sublist, ?_⟩
    rw [← List.sum_toFinset f (hL.filter _)]
    have hset : (L.filter fun i => decide (i ∈ S)).toFinset = S := by
      ext i
      simp [hmem i]
    rw [hset]
    exact hS

/-- All items, in a fixed order: the literal items, then the slack items. -/
def allItems (n m : ℕ) : List (Item n m) :=
  (List.finRange n ×ˢ [true, false]).map Sum.inl ++
    (List.finRange m ×ˢ [true, false]).map Sum.inr

/-- The list of all items has no repetitions. -/
theorem nodup_allItems (n m : ℕ) : (allItems n m).Nodup := by
  have hb : [true, false].Nodup := by decide
  refine List.Nodup.append
    (((List.nodup_finRange n).product hb).map Sum.inl_injective)
    (((List.nodup_finRange m).product hb).map Sum.inr_injective) ?_
  intro i h1 h2
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp h1
  obtain ⟨q, -, hq⟩ := List.mem_map.mp h2
  cases hq

/-- The list of all items contains every item. -/
theorem mem_allItems (n m : ℕ) (i : Item n m) : i ∈ allItems n m := by
  rcases i with ⟨v, s⟩ | ⟨j, s⟩
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨(v, s), ?_, rfl⟩)
    rw [List.mem_product]
    exact ⟨List.mem_finRange v, by cases s <;> simp⟩
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨(j, s), ?_, rfl⟩)
    rw [List.mem_product]
    exact ⟨List.mem_finRange j, by cases s <;> simp⟩

/-- The Subset Sum instance as a list of `2 n + 2 m` numbers. -/
def itemList (b : ℕ) (φ : CNF (Fin n)) : List ℕ := (allItems n φ.length).map (itemNat b φ)

/-- The list has `2 n + 2 m` entries. -/
theorem length_itemList (b : ℕ) (φ : CNF (Fin n)) :
    (itemList b φ).length = 2 * n + 2 * φ.length := by
  simp only [itemList, allItems, List.length_map, List.length_append, List.length_product,
    List.length_finRange, List.length_cons, List.length_nil]
  omega

/-- Every entry of the list is below `b ^ (n + m)`. -/
theorem lt_of_mem_itemList (b : ℕ) (hb : 2 ≤ b) (φ : CNF (Fin n)) {x : ℕ}
    (hx : x ∈ itemList b φ) : x < b ^ (n + φ.length) := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact itemNat_lt b hb φ i

/-- **3-SAT reduces to Subset Sum, list form.** For a base `b ≥ 6`, a CNF with at most three
literals per clause is satisfiable exactly when some sublist of the list of item numbers
sums to the target number. -/
theorem sat_iff_sublist_sum (b : ℕ) (hb : 6 ≤ b) (φ : CNF (Fin n))
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔
      ∃ l : List ℕ, l.Sublist (itemList b φ) ∧ l.sum = targetNat b n φ.length := by
  rw [sat_iff_subsetSum b hb φ hw, itemList,
    exists_sublist_sum_iff _ (nodup_allItems n φ.length) (mem_allItems n φ.length)]

end SubsetSum

/-! ## 3-Colouring -/

section Colouring

/-- **The OR-gadget, for an arbitrary 3-colouring.** Let `a`, `b`, `o` form a triangle, with
`a` adjacent to the input `x` and `b` adjacent to the input `y`. If both inputs have the
colour `f`, then the output `o` has the colour `f`. -/
theorem or_gadget {W : Type} {G : SimpleGraph W} (C : G.Coloring (Fin 3)) {x y a b o : W}
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hab : G.Adj a b) (hao : G.Adj a o) (hbo : G.Adj b o)
    {f : Fin 3} (hx : C x = f) (hy : C y = f) : C o = f := by
  have key : ∀ f ca cb co : Fin 3, f ≠ ca → f ≠ cb → ca ≠ cb → ca ≠ co → cb ≠ co → co = f := by
    intro f ca cb co h1 h2 h3 h4 h5
    rw [Ne, Fin.ext_iff] at h1 h2 h3 h4 h5
    rw [Fin.ext_iff]
    omega
  exact key f (C a) (C b) (C o) (hx ▸ C.valid hxa) (hy ▸ C.valid hyb) (C.valid hab)
    (C.valid hao) (C.valid hbo)

/-- With three colours, a colour different from two of three distinct colours is the third. -/
theorem third_colour : ∀ cT cF cB x : Fin 3, cT ≠ cF → cT ≠ cB → cF ≠ cB → x ≠ cF → x ≠ cB →
    x = cT := by
  intro cT cF cB x h1 h2 h3 h4 h5
  rw [Ne, Fin.ext_iff] at h1 h2 h3 h4 h5
  rw [Fin.ext_iff]
  omega

/-- The vertices of the colouring graph of a CNF with `m` clauses over the variables `V`:
three palette vertices (`pal 0` "true", `pal 1` "false", `pal 2` "base"), two vertices for
every variable (its two literals), and six gadget vertices for every clause. -/
inductive Vtx (V : Type) (m : ℕ) : Type
  | pal (c : Fin 3) : Vtx V m
  | lit (v : V) (s : Bool) : Vtx V m
  | gad (j : Fin m) (k : Fin 6) : Vtx V m

/-- The `k`-th input vertex of the clause `j`: the vertex of its `k`-th literal, or the
palette vertex "false" if the clause has no `k`-th literal. -/
def inp (φ : CNF V) (j : Fin φ.length) (k : ℕ) : Vtx V φ.length :=
  match φ[j.1][k]? with
  | some l => Vtx.lit l.1 l.2
  | none => Vtx.pal 1

/-- The edges of the colouring graph, each listed in one direction. The palette is a
triangle. The two literals of a variable are joined to each other and to "base". For a
clause `j` with inputs `x₀, x₁, x₂`, the gadget vertices `0, 1, 2` form an OR-gadget for
`x₀, x₁` with output `2`, the gadget vertices `3, 4, 5` form an OR-gadget for the vertex `2`
and `x₂` with output `5`, and the vertex `5` is joined to "false" and "base". -/
inductive Edge (φ : CNF V) : Vtx V φ.length → Vtx V φ.length → Prop
  | pal {c c' : Fin 3} (h : c ≠ c') : Edge φ (Vtx.pal c) (Vtx.pal c')
  | var (v : V) : Edge φ (Vtx.lit v true) (Vtx.lit v false)
  | base (v : V) (s : Bool) : Edge φ (Vtx.lit v s) (Vtx.pal 2)
  | in1 (j : Fin φ.length) : Edge φ (inp φ j 0) (Vtx.gad j 0)
  | in2 (j : Fin φ.length) : Edge φ (inp φ j 1) (Vtx.gad j 1)
  | g01 (j : Fin φ.length) : Edge φ (Vtx.gad j 0) (Vtx.gad j 1)
  | g02 (j : Fin φ.length) : Edge φ (Vtx.gad j 0) (Vtx.gad j 2)
  | g12 (j : Fin φ.length) : Edge φ (Vtx.gad j 1) (Vtx.gad j 2)
  | mid (j : Fin φ.length) : Edge φ (Vtx.gad j 2) (Vtx.gad j 3)
  | in3 (j : Fin φ.length) : Edge φ (inp φ j 2) (Vtx.gad j 4)
  | g34 (j : Fin φ.length) : Edge φ (Vtx.gad j 3) (Vtx.gad j 4)
  | g35 (j : Fin φ.length) : Edge φ (Vtx.gad j 3) (Vtx.gad j 5)
  | g45 (j : Fin φ.length) : Edge φ (Vtx.gad j 4) (Vtx.gad j 5)
  | outF (j : Fin φ.length) : Edge φ (Vtx.gad j 5) (Vtx.pal 1)
  | outB (j : Fin φ.length) : Edge φ (Vtx.gad j 5) (Vtx.pal 2)

/-- The colouring graph of a CNF. -/
def colourGraph (φ : CNF V) : SimpleGraph (Vtx V φ.length) := SimpleGraph.fromRel (Edge φ)

/-- An input vertex is not a gadget vertex. -/
theorem inp_ne_gad (φ : CNF V) (j : Fin φ.length) (k : ℕ) (j' : Fin φ.length) (k' : Fin 6) :
    inp φ j k ≠ Vtx.gad j' k' := by
  unfold inp
  split <;> simp

/-- The two ends of an edge are different vertices. -/
theorem edge_ne {φ : CNF V} {x y : Vtx V φ.length} (h : Edge φ x y) : x ≠ y := by
  cases h with
  | pal h => exact fun e => h (Vtx.pal.inj e)
  | var v => simp
  | base v s => simp
  | in1 j => exact inp_ne_gad φ j 0 j 0
  | in2 j => exact inp_ne_gad φ j 1 j 1
  | g01 j => simp
  | g02 j => simp
  | g12 j => simp
  | mid j => simp
  | in3 j => exact inp_ne_gad φ j 2 j 4
  | g34 j => simp
  | g35 j => simp
  | g45 j => simp
  | outF j => simp
  | outB j => simp

/-- Every listed edge is an edge of the colouring graph. -/
theorem adj_of_edge {φ : CNF V} {x y : Vtx V φ.length} (h : Edge φ x y) :
    (colourGraph φ).Adj x y :=
  ⟨edge_ne h, Or.inl h⟩

/-! ### From a 3-colouring to a satisfying assignment -/

/-- **A 3-colouring gives a satisfying assignment**: a variable is true if its positive
literal has the colour of the palette vertex "true". -/
theorem sat_of_colorable (φ : CNF V) (h : (colourGraph φ).Colorable 3) : Satisfiable φ := by
  classical
  obtain ⟨C⟩ := h
  have hTF : C (Vtx.pal 0) ≠ C (Vtx.pal 1) := C.valid (adj_of_edge (Edge.pal (by decide)))
  have hTB : C (Vtx.pal 0) ≠ C (Vtx.pal 2) := C.valid (adj_of_edge (Edge.pal (by decide)))
  have hFB : C (Vtx.pal 1) ≠ C (Vtx.pal 2) := C.valid (adj_of_edge (Edge.pal (by decide)))
  refine ⟨fun v => decide (C (Vtx.lit v true) = C (Vtx.pal 0)), fun cl hcl => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  obtain ⟨jj, hjj⟩ : ∃ jj : Fin φ.length, jj.1 = j := ⟨⟨j, hj⟩, rfl⟩
  have hex : ∃ k, C (inp φ jj k) ≠ C (Vtx.pal 1) := by
    by_contra hall
    have hall' : ∀ k, C (inp φ jj k) = C (Vtx.pal 1) := fun k => by
      by_contra hk
      exact hall ⟨k, hk⟩
    have h1 : C (Vtx.gad jj 2) = C (Vtx.pal 1) :=
      or_gadget C (adj_of_edge (Edge.in1 jj)) (adj_of_edge (Edge.in2 jj))
        (adj_of_edge (Edge.g01 jj)) (adj_of_edge (Edge.g02 jj)) (adj_of_edge (Edge.g12 jj))
        (hall' 0) (hall' 1)
    have h2 : C (Vtx.gad jj 5) = C (Vtx.pal 1) :=
      or_gadget C (adj_of_edge (Edge.mid jj)) (adj_of_edge (Edge.in3 jj))
        (adj_of_edge (Edge.g34 jj)) (adj_of_edge (Edge.g35 jj)) (adj_of_edge (Edge.g45 jj))
        h1 (hall' 2)
    exact C.valid (adj_of_edge (Edge.outF jj)) h2
  obtain ⟨k, hk⟩ := hex
  subst hjj
  cases hlk : φ[jj.1][k]? with
  | none =>
    have hinp : inp φ jj k = Vtx.pal 1 := by
      unfold inp
      rw [hlk]
    rw [hinp] at hk
    exact absurd rfl hk
  | some l =>
    have hinp : inp φ jj k = Vtx.lit l.1 l.2 := by
      unfold inp
      rw [hlk]
    rw [hinp] at hk
    have hB : C (Vtx.lit l.1 l.2) ≠ C (Vtx.pal 2) := C.valid (adj_of_edge (Edge.base l.1 l.2))
    have hT : C (Vtx.lit l.1 l.2) = C (Vtx.pal 0) := third_colour _ _ _ _ hTF hTB hFB hk hB
    refine ⟨l, List.mem_of_getElem? hlk, ?_⟩
    obtain ⟨v, s⟩ := l
    cases s
    · change decide (C (Vtx.lit v true) = C (Vtx.pal 0)) = false
      rw [decide_eq_false_iff_not]
      intro h
      exact C.valid (adj_of_edge (Edge.var v)) (h.trans hT.symm)
    · exact decide_eq_true hT

/-! ### From a satisfying assignment to a 3-colouring -/

/-- The truth value of the `k`-th input of the clause `j` under the assignment `a`. -/
def tv (φ : CNF V) (a : V → Bool) (j : Fin φ.length) (k : ℕ) : Bool :=
  match φ[j.1][k]? with
  | some l => a l.1 == l.2
  | none => false

/-- The colours of the six gadget vertices of a clause, from the truth values of its three
inputs (colour `0` is "true", `1` is "false", `2` is "base"). -/
def gcol (t1 t2 t3 : Bool) : Fin 6 → Fin 3 :=
  ![if t1 then 1 else if t2 then 2 else 0,
    if t1 then 2 else if t2 then 1 else 2,
    if t1 || t2 then 0 else 1,
    if t1 || t2 then 1 else if t3 then 2 else 0,
    if t1 || t2 then 2 else if t3 then 1 else 2,
    if t1 || t2 || t3 then 0 else 1]

/-- The gadget colours are a proper colouring of the gadget whatever the inputs are, and the
output is "true" as soon as one input is. -/
theorem gcol_ok : ∀ t1 t2 t3 : Bool,
    (if t1 then 0 else 1 : Fin 3) ≠ gcol t1 t2 t3 0 ∧
    (if t2 then 0 else 1 : Fin 3) ≠ gcol t1 t2 t3 1 ∧
    gcol t1 t2 t3 0 ≠ gcol t1 t2 t3 1 ∧
    gcol t1 t2 t3 0 ≠ gcol t1 t2 t3 2 ∧
    gcol t1 t2 t3 1 ≠ gcol t1 t2 t3 2 ∧
    gcol t1 t2 t3 2 ≠ gcol t1 t2 t3 3 ∧
    (if t3 then 0 else 1 : Fin 3) ≠ gcol t1 t2 t3 4 ∧
    gcol t1 t2 t3 3 ≠ gcol t1 t2 t3 4 ∧
    gcol t1 t2 t3 3 ≠ gcol t1 t2 t3 5 ∧
    gcol t1 t2 t3 4 ≠ gcol t1 t2 t3 5 ∧
    gcol t1 t2 t3 5 ≠ 2 ∧
    ((t1 || t2 || t3) = true → gcol t1 t2 t3 5 ≠ 1) := by
  decide

/-- The colouring given by an assignment: a literal vertex gets "true" or "false" according
to the assignment, and the gadget vertices get the colours `gcol`. -/
def colOf (φ : CNF V) (a : V → Bool) : Vtx V φ.length → Fin 3
  | Vtx.pal c => c
  | Vtx.lit v s => if a v = s then 0 else 1
  | Vtx.gad j k => gcol (tv φ a j 0) (tv φ a j 1) (tv φ a j 2) k

/-- An input vertex gets "true" or "false" according to its truth value. -/
theorem colOf_inp (φ : CNF V) (a : V → Bool) (j : Fin φ.length) (k : ℕ) :
    colOf φ a (inp φ j k) = if tv φ a j k then 0 else 1 := by
  unfold inp tv
  cases h : φ[j.1][k]? with
  | none => rfl
  | some l => simp [colOf]

/-- A satisfied clause with at most three literals has a true input. -/
theorem tv_of_sat (φ : CNF V) (a : V → Bool) (j : Fin φ.length) (hsat : satClause a φ[j.1])
    (hw : φ[j.1].length ≤ 3) : (tv φ a j 0 || tv φ a j 1 || tv φ a j 2) = true := by
  obtain ⟨l, hl, hal⟩ := hsat
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hk3 : k < 3 := lt_of_lt_of_le hk hw
  have htv : tv φ a j k = true := by
    unfold tv
    rw [List.getElem?_eq_getElem hk]
    simp [hal]
  interval_cases k <;> simp [htv]

/-- The colouring given by a satisfying assignment is proper on every listed edge. -/
theorem edge_colOf (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3) (a : V → Bool) (ha : satCNF a φ)
    {x y : Vtx V φ.length} (h : Edge φ x y) : colOf φ a x ≠ colOf φ a y := by
  cases h with
  | pal h => exact h
  | var v =>
    simp only [colOf]
    cases a v <;> decide
  | base v s =>
    simp only [colOf]
    split_ifs <;> decide
  | in1 j =>
    rw [colOf_inp]
    exact (gcol_ok _ _ _).1
  | in2 j =>
    rw [colOf_inp]
    exact (gcol_ok _ _ _).2.1
  | g01 j => exact (gcol_ok _ _ _).2.2.1
  | g02 j => exact (gcol_ok _ _ _).2.2.2.1
  | g12 j => exact (gcol_ok _ _ _).2.2.2.2.1
  | mid j => exact (gcol_ok _ _ _).2.2.2.2.2.1
  | in3 j =>
    rw [colOf_inp]
    exact (gcol_ok _ _ _).2.2.2.2.2.2.1
  | g34 j => exact (gcol_ok _ _ _).2.2.2.2.2.2.2.1
  | g35 j => exact (gcol_ok _ _ _).2.2.2.2.2.2.2.2.1
  | g45 j => exact (gcol_ok _ _ _).2.2.2.2.2.2.2.2.2.1
  | outF j =>
    exact (gcol_ok _ _ _).2.2.2.2.2.2.2.2.2.2.2
      (tv_of_sat φ a j (ha _ (List.getElem_mem j.2)) (hw _ (List.getElem_mem j.2)))
  | outB j => exact (gcol_ok _ _ _).2.2.2.2.2.2.2.2.2.2.1

/-- **A satisfying assignment gives a 3-colouring.** -/
theorem colorable_of_sat (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3) (h : Satisfiable φ) :
    (colourGraph φ).Colorable 3 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (colOf φ a) ?_⟩
  intro x y hxy
  obtain ⟨-, h | h⟩ := hxy
  · exact edge_colOf φ hw a ha h
  · exact (edge_colOf φ hw a ha h).symm

/-- **3-SAT reduces to 3-Colouring.** A CNF with at most three literals per clause is
satisfiable exactly when its colouring graph is 3-colourable. -/
theorem sat_iff_colorable (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ (colourGraph φ).Colorable 3 :=
  ⟨colorable_of_sat φ hw, sat_of_colorable φ⟩

/-- **SAT reduces to 3-Colouring**, through `SAT.to3`. -/
theorem sat_iff_colorable_to3 (φ : CNF V) :
    Satisfiable φ ↔ (colourGraph (to3 φ)).Colorable 3 := by
  rw [← satisfiable_to3, sat_iff_colorable _ (width_to3 φ)]

/-- The vertices, sorted by kind. -/
def vtxEquiv (V : Type) (m : ℕ) : Vtx V m ≃ Fin 3 ⊕ (V × Bool) ⊕ (Fin m × Fin 6) where
  toFun
    | Vtx.pal c => Sum.inl c
    | Vtx.lit v s => Sum.inr (Sum.inl (v, s))
    | Vtx.gad j k => Sum.inr (Sum.inr (j, k))
  invFun
    | Sum.inl c => Vtx.pal c
    | Sum.inr (Sum.inl p) => Vtx.lit p.1 p.2
    | Sum.inr (Sum.inr q) => Vtx.gad q.1 q.2
  left_inv := by
    rintro (c | ⟨v, s⟩ | ⟨j, k⟩) <;> rfl
  right_inv := by
    rintro (c | ⟨v, s⟩ | ⟨j, k⟩) <;> rfl

/-- For finitely many variables the colouring graph has finitely many vertices. -/
instance (V : Type) [Fintype V] (m : ℕ) : Fintype (Vtx V m) :=
  Fintype.ofEquiv _ (vtxEquiv V m).symm

/-- The colouring graph has `3 + 2 |V| + 6 m` vertices. -/
theorem card_vtx (V : Type) [Fintype V] (m : ℕ) :
    Fintype.card (Vtx V m) = 3 + 2 * Fintype.card V + 6 * m := by
  rw [Fintype.card_congr (vtxEquiv V m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

end Colouring

/-! ## From a verifier -/

section Verifier

open PvsNP.OneTape

variable {Q Γ : Type} (M : Machine Q Γ)

/-- **From a verifier to Clique.** Some witness of length `m` makes the machine accept `x`
within `T` steps exactly when the complement of the conflict graph of the three-literal form
of the Cook–Levin formula has a clique with one vertex for every clause. -/
theorem verifier_iff_clique {b : ℕ} (code : Cell Q Γ → Fin b → Bool)
    (hcode : Function.Injective code) (x : List Bool) (m T : ℕ) :
    (∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (x ++ w)) T) ↔
      ∃ s, (conflictGraph (to3 (cookLevin M code (initOf M x m) T)))ᶜ.IsNClique
        (to3 (cookLevin M code (initOf M x m) T)).length s := by
  rw [← sat_iff_clique, satisfiable_to3, cook_levin_verifier M code hcode]

/-- **From a verifier to 3-Colouring.** Some witness of length `m` makes the machine accept
`x` within `T` steps exactly when the colouring graph of the three-literal form of the
Cook–Levin formula is 3-colourable. -/
theorem verifier_iff_colorable {b : ℕ} (code : Cell Q Γ → Fin b → Bool)
    (hcode : Function.Injective code) (x : List Bool) (m T : ℕ) :
    (∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (x ++ w)) T) ↔
      (colourGraph (to3 (cookLevin M code (initOf M x m) T))).Colorable 3 := by
  rw [← sat_iff_colorable_to3, cook_levin_verifier M code hcode]

end Verifier

end PvsNP.Karp
