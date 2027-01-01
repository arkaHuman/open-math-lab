import Mathlib
import PvsNP.CSP
import PvsNP.ThreeSAT
import PvsNP.Karp

/-!
# More reductions in the style of Karp

Further classical many-one reductions, each as an explicit construction with a correctness
proof and a size count. They continue `Karp.lean`: a CNF is a `SAT.CNF V`, the conflict graph
and the Subset Sum numbers are the ones defined there. For a CNF `φ` we write `m` for the
number of clauses and `N` for the number of literal occurrences `(φ.map List.length).sum`.

## Set Cover, Hitting Set, Dominating Set

`SetCover F m` and `HittingSet F m` are stated for any family `F : ι → Finset U`;
`HasVertexCover G m` and `HasDominatingSet H m` for simple graphs (size at most `m`).

* `setCover_iff_hittingSet_dual`, `hittingSet_iff_setCover_dual`, `dualFamily_dualFamily`:
  Set Cover and Hitting Set are the same problem after swapping elements and sets
  (`dualFamily`). `setCover_iff_biUnion` restates Set Cover with a union.
* `hasVertexCover_iff_setCover`, `hasVertexCover_iff_hittingSet`: a graph has a vertex cover
  of size at most `m` iff `m` of the sets `incident G v` (the edges at `v`) cover the set of
  edges, iff `m` vertices meet every set `ends G e` (the two ends of `e`, `card_ends`).
* `hasVertexCover_iff_dominating`: for a graph without isolated vertices, a vertex cover of
  size at most `m` exists iff `edgeGadget G` (one new vertex per edge, joined to its two
  ends) has a dominating set of size at most `m`.
* `sat_iff_hasVertexCover`, `sat_iff_setCover`, `sat_iff_hittingSet`, `sat_iff_dominating`,
  `sat_iff_dominating_double`: the corollaries for the conflict graph of a CNF, with the
  bound `N - m`. Set Cover and Hitting Set need that no clause is empty; Dominating Set
  needs at least two literal occurrences per clause, which writing every clause twice
  achieves. Sizes: `N` sets and at most `N choose 2` elements (`card_conflict_edgeSet_le`),
  at most `N + (N choose 2)` vertices (`card_dominating_le`).

## Partition, Knapsack, Bin Packing

* `subsetSum_iff_partition`: for weights `w : ι → ℕ` with sum `S` and any target `t`, some
  set of indices has weight `t` iff the weights `partW w t` (the old ones, `2 S - t` and
  `S + t`) can be split into two halves of equal weight (`Partition`,
  `partition_iff_compl`). `sublist_sum_iff_partitionList` is the same for lists of numbers
  and sublists.
* `subsetSum_iff_knapsack`: Subset Sum is Knapsack with values equal to weights.
* `partition_iff_binPacking`: Partition is Bin Packing with two bins of capacity half the
  total, which is also scheduling on two machines.
* `sat_iff_partition`, `sat_iff_partition_list`, `sat_iff_knapsack`, `sat_iff_binPacking`:
  the corollaries for a CNF over `Fin n` with at most three literals per clause, through
  `Karp.sat_iff_subsetSum`. The Partition instance has `2 n + 2 m + 2` numbers
  (`card_partition_items`), each at most `(4 n + 4 m + 1) * b ^ (n + m)`
  (`partW_itemNat_le`).

## Not-all-equal satisfiability and Max-Cut

`NAESatisfiable φ` says that some assignment gives every clause a true and a false literal.

* `naeSat_naeAdd`: `φ` is satisfiable iff `naeAdd φ` (one new variable added to every
  clause) is NAE-satisfiable. For a 3-CNF this is NAE-4SAT.
* `naeSat_naeSplit`: `naeSplit φ` (clauses with four or more literals are split with a new
  variable, shorter ones are padded) is NAE-satisfiable iff `φ` is. `width_naeSplit`: if
  every clause had one to four literals, every new clause has exactly three.
* `naeSat_nae3`, `width_nae3`, `length_nae3_le`, `card_nae3_vars`: the composition, from
  3-SAT to NAE-3SAT, with at most `2 m` clauses and `|V| + 1 + m` variables.
* `naeSat_iff_maxCut`: an NAE instance with exactly three literals per clause is
  NAE-satisfiable iff the weighted graph `cutWt M φ` on the literals has a cut of weight at
  least `cutGoal M φ = M |V| + 2 m`, for any `M ≥ 1`. Weights are natural numbers indexed by
  `Sym2`; coinciding edges add their weights, and weights on pairs `s(u, u)` never count.
  `cutWeight_le_cutGoal`: no cut is heavier. `cutWt_le`: every weight is at most `M + 3 m`.
* `sat_iff_maxCut`: the composition from 3-SAT, on `2 (|V| + 1 + m)` vertices
  (`card_nae3_lits`, `cutGoal_nae3`).

## Exact Cover

* `sat_iff_exactCover`, `sat_iff_exactCover_rel`: a CNF `φ` (any clause width) is
  satisfiable iff some of the sets `xFamily φ i` contain every element exactly once
  (`ExactCover`). The elements are the variables, the clauses and the literal occurrences
  (`card_xElem`); there is a set for every variable and truth value and two sets for every
  occurrence (`card_xSet`).

## What is not proved here

These are reductions as explicit constructions with correctness proofs and size counts. That
they can be computed by a Turing machine in polynomial time is not formalized, so
NP-completeness of any of these problems is not claimed as a theorem about the machine-based
classes of this project. Membership of these problems in NP is not treated either. The
reduction from Exact Cover to Subset Sum and the reduction to Hamiltonian Cycle are not
done. Max-Cut is treated with edge weights only, not for simple unweighted graphs. Nothing
here says anything about P versus NP by itself.
-/

namespace PvsNP.Karp

open PvsNP.SAT

/-! ## Set Cover and Hitting Set -/

section Cover

variable {ι U α V : Type}

/-- **Set Cover.** At most `m` sets of the family `F` together contain every element. -/
def SetCover (F : ι → Finset U) (m : ℕ) : Prop :=
  ∃ J : Finset ι, J.card ≤ m ∧ ∀ u : U, ∃ i ∈ J, u ∈ F i

/-- **Hitting Set.** At most `m` elements together meet every set of the family `F`. -/
def HittingSet (F : ι → Finset U) (m : ℕ) : Prop :=
  ∃ H : Finset U, H.card ≤ m ∧ ∀ i : ι, ∃ u ∈ H, u ∈ F i

/-- Set Cover says that some subfamily of at most `m` sets has union the whole universe. -/
theorem setCover_iff_biUnion [Fintype U] [DecidableEq U] (F : ι → Finset U) (m : ℕ) :
    SetCover F m ↔ ∃ J : Finset ι, J.card ≤ m ∧ J.biUnion F = Finset.univ := by
  simp [SetCover, Finset.eq_univ_iff_forall]

/-- The dual family: elements and sets swap roles. The set of the element `u` consists of
the indices of the sets of `F` that contain `u`. -/
def dualFamily [Fintype ι] [DecidableEq U] (F : ι → Finset U) (u : U) : Finset ι :=
  Finset.univ.filter fun i => u ∈ F i

theorem mem_dualFamily [Fintype ι] [DecidableEq U] (F : ι → Finset U) (u : U) (i : ι) :
    i ∈ dualFamily F u ↔ u ∈ F i := by
  simp [dualFamily]

/-- Taking the dual family twice gives the family back. -/
theorem dualFamily_dualFamily [Fintype ι] [Fintype U] [DecidableEq ι] [DecidableEq U]
    (F : ι → Finset U) : dualFamily (dualFamily F) = F := by
  funext i
  ext u
  simp [dualFamily]

/-- **Duality of Set Cover and Hitting Set.** A set cover of `F` is a hitting set of the
dual family, of the same size. -/
theorem setCover_iff_hittingSet_dual [Fintype ι] [DecidableEq U] (F : ι → Finset U) (m : ℕ) :
    SetCover F m ↔ HittingSet (dualFamily F) m := by
  simp [SetCover, HittingSet, mem_dualFamily]

/-- **Duality of Hitting Set and Set Cover.** A hitting set of `F` is a set cover of the
dual family, of the same size. -/
theorem hittingSet_iff_setCover_dual [Fintype ι] [DecidableEq U] (F : ι → Finset U) (m : ℕ) :
    HittingSet F m ↔ SetCover (dualFamily F) m := by
  simp [SetCover, HittingSet, mem_dualFamily]

/-! ### From Vertex Cover -/

/-- The graph `G` has a vertex cover with at most `m` vertices. -/
def HasVertexCover (G : SimpleGraph α) (m : ℕ) : Prop :=
  ∃ c : Finset α, c.card ≤ m ∧ G.IsVertexCover (c : Set α)

/-- The set of the vertex `v` in the Set Cover instance of a graph: the edges at `v`. -/
def incident (G : SimpleGraph α) [Fintype G.edgeSet] [DecidableEq α] (v : α) :
    Finset G.edgeSet :=
  Finset.univ.filter fun e => v ∈ e.1

/-- The set of the edge `e` in the Hitting Set instance of a graph: its two ends. -/
def ends (G : SimpleGraph α) [DecidableEq α] (e : G.edgeSet) : Finset α := e.1.toFinset

theorem mem_incident (G : SimpleGraph α) [Fintype G.edgeSet] [DecidableEq α] (v : α)
    (e : G.edgeSet) : e ∈ incident G v ↔ v ∈ e.1 := by
  simp [incident]

theorem mem_ends (G : SimpleGraph α) [DecidableEq α] (e : G.edgeSet) (v : α) :
    v ∈ ends G e ↔ v ∈ e.1 := by
  simp [ends]

/-- Every set of the Hitting Set instance of a graph has exactly two elements. -/
theorem card_ends (G : SimpleGraph α) [DecidableEq α] (e : G.edgeSet) : (ends G e).card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.2)

/-- The two instances made from a graph are dual to each other. -/
theorem dualFamily_incident (G : SimpleGraph α) [Fintype α] [Fintype G.edgeSet]
    [DecidableEq α] : dualFamily (ends G) = incident G := by
  funext v
  ext e
  simp [dualFamily, mem_incident, mem_ends]

/-- A set of vertices covers all edges exactly when the sets of its vertices contain every
edge. -/
theorem isVertexCover_iff_forall_edge (G : SimpleGraph α) (c : Finset α) :
    G.IsVertexCover (c : Set α) ↔ ∀ e : G.edgeSet, ∃ v ∈ c, v ∈ e.1 := by
  constructor
  · rintro hcov ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases hcov ((SimpleGraph.mem_edgeSet G).1 he) with h | h
      · exact ⟨a, h, Sym2.mem_mk_left a b⟩
      · exact ⟨b, h, Sym2.mem_mk_right a b⟩
  · intro h a b hab
    obtain ⟨v, hv, hmem⟩ := h ⟨s(a, b), (SimpleGraph.mem_edgeSet G).2 hab⟩
    rcases Sym2.mem_iff.1 hmem with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv

/-- **Vertex Cover reduces to Set Cover.** The universe is the set of edges, and every
vertex gives the set of its edges. -/
theorem hasVertexCover_iff_setCover (G : SimpleGraph α) [Fintype G.edgeSet] [DecidableEq α]
    (m : ℕ) : HasVertexCover G m ↔ SetCover (incident G) m := by
  simp only [HasVertexCover, SetCover, isVertexCover_iff_forall_edge, mem_incident]

/-- **Vertex Cover reduces to Hitting Set.** The universe is the set of vertices, and every
edge gives the set of its two ends. -/
theorem hasVertexCover_iff_hittingSet (G : SimpleGraph α) [DecidableEq α] (m : ℕ) :
    HasVertexCover G m ↔ HittingSet (ends G) m := by
  simp only [HasVertexCover, HittingSet, isVertexCover_iff_forall_edge, mem_ends]

/-- The number of edges, which is the size of the universe of the Set Cover instance, is at
most `n choose 2` for a graph with `n` vertices. -/
theorem card_edgeSet_le (G : SimpleGraph α) [Fintype α] [Fintype G.edgeSet] :
    Fintype.card G.edgeSet ≤ (Fintype.card α).choose 2 := by
  classical
  rw [← SimpleGraph.edgeFinset_card]
  exact SimpleGraph.card_edgeFinset_le_card_choose_two

/-! ### Dominating Set -/

/-- `D` is a dominating set of `H`: every vertex is in `D` or has a neighbour in `D`. -/
def IsDominating {β : Type} (H : SimpleGraph β) (D : Set β) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj u v

/-- The graph `H` has a dominating set with at most `m` vertices. -/
def HasDominatingSet {β : Type} (H : SimpleGraph β) (m : ℕ) : Prop :=
  ∃ D : Finset β, D.card ≤ m ∧ IsDominating H (D : Set β)

/-- Adjacency in `edgeGadget G`: the edges of `G`, and every new vertex `e` is joined to the
two ends of the edge `e`. -/
def gadgetAdj (G : SimpleGraph α) : α ⊕ G.edgeSet → α ⊕ G.edgeSet → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr e => u ∈ e.1
  | .inr e, .inl u => u ∈ e.1
  | .inr _, .inr _ => False

/-- The graph `G` with one new vertex for every edge, adjacent to the two ends of that
edge. -/
def edgeGadget (G : SimpleGraph α) : SimpleGraph (α ⊕ G.edgeSet) where
  Adj := gadgetAdj G
  symm := ⟨fun x y h => by
    rcases x with u | e <;> rcases y with v | e'
    · exact SimpleGraph.Adj.symm (G := G) h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    rcases x with u | e
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- The new graph has one vertex for every vertex and every edge of `G`. -/
theorem card_edgeGadget (G : SimpleGraph α) [Fintype α] [Fintype G.edgeSet] :
    Fintype.card (α ⊕ G.edgeSet) = Fintype.card α + Fintype.card G.edgeSet :=
  Fintype.card_sum

/-- **Vertex Cover reduces to Dominating Set.** If `G` has no isolated vertex, then `G` has
a vertex cover of size at most `m` iff `edgeGadget G` has a dominating set of size at most
`m`. -/
theorem hasVertexCover_iff_dominating (G : SimpleGraph α) (hiso : ∀ v, ∃ u, G.Adj v u)
    (m : ℕ) : HasVertexCover G m ↔ HasDominatingSet (edgeGadget G) m := by
  classical
  constructor
  · rintro ⟨c, hc, hcov⟩
    refine ⟨c.map Function.Embedding.inl, by rwa [Finset.card_map], ?_⟩
    rintro (v | ⟨e, he⟩)
    · obtain ⟨u, hu⟩ := hiso v
      rcases hcov hu with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨Sum.inl u, by simpa using h, hu.symm⟩
    · induction e using Sym2.ind with
      | _ a b =>
        rcases hcov ((SimpleGraph.mem_edgeSet G).1 he) with h | h
        · exact Or.inr ⟨Sum.inl a, by simpa using h, Sym2.mem_mk_left a b⟩
        · exact Or.inr ⟨Sum.inl b, by simpa using h, Sym2.mem_mk_right a b⟩
  · rintro ⟨D, hD, hdom⟩
    refine ⟨D.image (Sum.elim id fun e => e.1.out.1),
      Finset.card_image_le.trans hD, ?_⟩
    intro a b hab
    have key : ∀ x ∈ D, x = Sum.inr ⟨s(a, b), (SimpleGraph.mem_edgeSet G).2 hab⟩ ∨
        (edgeGadget G).Adj x (Sum.inr ⟨s(a, b), (SimpleGraph.mem_edgeSet G).2 hab⟩) →
        a ∈ D.image (Sum.elim id fun e => e.1.out.1) ∨
          b ∈ D.image (Sum.elim id fun e => e.1.out.1) := by
      rintro x hx (rfl | hadj)
      · have hmem := Finset.mem_image_of_mem (Sum.elim id fun e : G.edgeSet => e.1.out.1) hx
        rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(a, b)) with h | h
        · exact Or.inl (h ▸ hmem)
        · exact Or.inr (h ▸ hmem)
      · rcases x with u | e'
        · have hmem := Finset.mem_image_of_mem (Sum.elim id fun e : G.edgeSet => e.1.out.1) hx
          rcases Sym2.mem_iff.1 (show u ∈ s(a, b) from hadj) with rfl | rfl
          · exact Or.inl hmem
          · exact Or.inr hmem
        · exact absurd hadj id
    rcases hdom (Sum.inr ⟨s(a, b), (SimpleGraph.mem_edgeSet G).2 hab⟩) with h | ⟨x, hx, hadj⟩
    · exact key _ h (Or.inl rfl)
    · exact key x hx (Or.inr hadj)

/-! ### From satisfiability -/

/-- The conflict graph has finitely many edges. -/
noncomputable instance conflictEdgeFintype (φ : CNF V) : Fintype (conflictGraph φ).edgeSet :=
  Fintype.ofFinite _

/-- **SAT reduces to Vertex Cover**, with "at most" in place of "exactly": if `k` is the
number of literal occurrences minus the number of clauses, then `φ` is satisfiable iff the
conflict graph has a vertex cover of size at most `k`. -/
theorem sat_iff_hasVertexCover (φ : CNF V) (k : ℕ)
    (hk : k + φ.length = (φ.map List.length).sum) :
    Satisfiable φ ↔ HasVertexCover (conflictGraph φ) k := by
  rw [sat_iff_vertexCover]
  constructor
  · rintro ⟨c, hc, hcov⟩
    exact ⟨c, by omega, hcov⟩
  · rintro ⟨c, hc, hcov⟩
    obtain ⟨c', hsub, -, hcard⟩ := Finset.exists_subsuperset_card_eq c.subset_univ hc
      (by rw [Finset.card_univ, card_occ]; omega)
    refine ⟨c', by omega, ?_⟩
    intro v w hvw
    rcases hcov hvw with h | h
    · exact Or.inl (hsub h)
    · exact Or.inr (hsub h)

/-- The same with the size written as a difference, for a CNF without empty clauses. -/
theorem sat_iff_hasVertexCover_sub (φ : CNF V) (hne : ∀ c ∈ φ, c ≠ []) :
    Satisfiable φ ↔
      HasVertexCover (conflictGraph φ) ((φ.map List.length).sum - φ.length) :=
  sat_iff_hasVertexCover φ _ (Nat.sub_add_cancel (length_le_sum_length φ hne))

/-- **SAT reduces to Set Cover.** For a CNF with `N` literal occurrences and `m` clauses,
none of them empty: `φ` is satisfiable iff `N - m` of the `N` sets `incident _ p` cover the
set of edges of the conflict graph. -/
theorem sat_iff_setCover (φ : CNF V) [Fintype (conflictGraph φ).edgeSet]
    (hne : ∀ c ∈ φ, c ≠ []) :
    Satisfiable φ ↔
      SetCover (incident (conflictGraph φ)) ((φ.map List.length).sum - φ.length) := by
  rw [sat_iff_hasVertexCover_sub φ hne, hasVertexCover_iff_setCover]

/-- **SAT reduces to Hitting Set**, with sets of two elements: `φ` is satisfiable iff
`N - m` literal occurrences meet every edge of the conflict graph. -/
theorem sat_iff_hittingSet (φ : CNF V) (hne : ∀ c ∈ φ, c ≠ []) :
    Satisfiable φ ↔
      HittingSet (ends (conflictGraph φ)) ((φ.map List.length).sum - φ.length) := by
  rw [sat_iff_hasVertexCover_sub φ hne, hasVertexCover_iff_hittingSet]

/-- The universe of the Set Cover instance of `φ` has at most `N choose 2` elements. -/
theorem card_conflict_edgeSet_le (φ : CNF V) [Fintype (conflictGraph φ).edgeSet] :
    Fintype.card (conflictGraph φ).edgeSet ≤ ((φ.map List.length).sum).choose 2 := by
  rw [← card_occ]
  exact card_edgeSet_le _

/-- If every clause has at least two literal occurrences, the conflict graph has no isolated
vertex. -/
theorem conflictGraph_no_isolated (φ : CNF V) (h2 : ∀ c ∈ φ, 2 ≤ c.length) (p : Occ φ) :
    ∃ q, (conflictGraph φ).Adj p q := by
  obtain ⟨i, k⟩ := p
  have hlen : 2 ≤ φ[i.1].length := h2 _ (List.getElem_mem i.2)
  refine ⟨⟨i, ⟨if k.1 = 0 then 1 else 0, by split_ifs <;> omega⟩⟩, ?_, Or.inl rfl⟩
  intro h
  have h' := congrArg Prod.snd h
  simp only [pos] at h'
  split_ifs at h' <;> omega

/-- **SAT reduces to Dominating Set.** For a CNF with `N` literal occurrences and `m`
clauses, each with at least two literal occurrences: `φ` is satisfiable iff the conflict
graph with one new vertex per edge has a dominating set of size at most `N - m`. -/
theorem sat_iff_dominating (φ : CNF V) (h2 : ∀ c ∈ φ, 2 ≤ c.length) :
    Satisfiable φ ↔ HasDominatingSet (edgeGadget (conflictGraph φ))
      ((φ.map List.length).sum - φ.length) := by
  rw [sat_iff_hasVertexCover_sub φ fun c hc h => by
    have := h2 c hc
    simp [h] at this]
  exact hasVertexCover_iff_dominating _ (conflictGraph_no_isolated φ h2) _

/-- The Dominating Set instance of `φ` has at most `N + (N choose 2)` vertices. -/
theorem card_dominating_le (φ : CNF V) [Fintype (conflictGraph φ).edgeSet] :
    Fintype.card (Occ φ ⊕ (conflictGraph φ).edgeSet) ≤
      (φ.map List.length).sum + ((φ.map List.length).sum).choose 2 := by
  rw [Fintype.card_sum, card_occ]
  exact Nat.add_le_add_left (card_conflict_edgeSet_le φ) _

/-- Writing every clause twice does not change which assignments satisfy a CNF, and makes
every non-empty clause have at least two literal occurrences. -/
theorem satCNF_double (a : V → Bool) (φ : CNF V) :
    satCNF a (φ.map fun c => c ++ c) ↔ satCNF a φ := by
  simp [satCNF, satClause]

/-- **SAT reduces to Dominating Set**, for any CNF without empty clauses, by first writing
every clause twice. -/
theorem sat_iff_dominating_double (φ : CNF V) (hne : ∀ c ∈ φ, c ≠ []) :
    Satisfiable φ ↔ HasDominatingSet (edgeGadget (conflictGraph (φ.map fun c => c ++ c)))
      ((((φ.map fun c => c ++ c).map List.length).sum) - (φ.map fun c => c ++ c).length) := by
  rw [← sat_iff_dominating]
  · exact exists_congr fun a => (satCNF_double a φ).symm
  · intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    have : c0.length ≠ 0 := fun h => hne c0 hc0 (List.length_eq_zero_iff.1 h)
    rw [List.length_append]
    omega

end Cover

/-! ## Partition, Knapsack, Bin Packing -/

section Numbers

variable {ι : Type}

/-- **Partition.** Some set of indices carries exactly half of the total weight. -/
def Partition [Fintype ι] (w : ι → ℕ) : Prop := ∃ B : Finset ι, 2 * ∑ i ∈ B, w i = ∑ i, w i

/-- Partition says that the indices split into two parts of equal weight. -/
theorem partition_iff_compl [Fintype ι] [DecidableEq ι] (w : ι → ℕ) :
    Partition w ↔ ∃ B : Finset ι, ∑ i ∈ B, w i = ∑ i ∈ Bᶜ, w i := by
  refine exists_congr fun B => ?_
  have := Finset.sum_add_sum_compl B w
  omega

/-- The weights of the Partition instance made from the Subset Sum instance `(w, t)`: the
old weights and two new ones, `2 S - t` and `S + t`, where `S` is the sum of all old
weights. -/
def partW [Fintype ι] (w : ι → ℕ) (t : ℕ) : ι ⊕ Bool → ℕ
  | .inl i => w i
  | .inr false => 2 * (∑ i, w i) - t
  | .inr true => (∑ i, w i) + t

/-- The total weight of the new instance. It is `4 S` when `t ≤ 2 S`. -/
theorem sum_partW_univ [Fintype ι] (w : ι → ℕ) (t : ℕ) :
    ∑ x, partW w t x = ∑ i, w i + ((∑ i, w i) + t + (2 * (∑ i, w i) - t)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  rfl

/-- The weight of a set of indices of the new instance. -/
theorem sum_partW [Fintype ι] (w : ι → ℕ) (t : ℕ) (B : Finset (ι ⊕ Bool)) :
    ∑ x ∈ B, partW w t x = ∑ i ∈ B.toLeft, w i +
      ((if true ∈ B.toRight then (∑ i, w i) + t else 0) +
        (if false ∈ B.toRight then 2 * (∑ i, w i) - t else 0)) := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, ← Fintype.sum_ite_mem B.toRight,
    Fintype.sum_bool]
  rfl

/-- **Subset Sum reduces to Partition.** Some set of indices has weight exactly `t` iff the
instance with the two new weights `2 S - t` and `S + t` can be split into two halves of
equal weight. No assumption on `t` is needed: for `t > S` both sides are false. -/
theorem subsetSum_iff_partition [Fintype ι] (w : ι → ℕ) (t : ℕ) :
    (∃ A : Finset ι, ∑ i ∈ A, w i = t) ↔ Partition (partW w t) := by
  classical
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A.disjSum {false}, ?_⟩
    have hle : ∑ i ∈ A, w i ≤ ∑ i, w i := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    rw [sum_partW_univ, Finset.sum_disjSum, Finset.sum_singleton]
    show 2 * (∑ i ∈ A, w i + (2 * (∑ i, w i) - t)) = _
    omega
  · rintro ⟨B, hB⟩
    rw [sum_partW_univ, sum_partW] at hB
    have hsplit := Finset.sum_add_sum_compl B.toLeft w
    by_cases h1 : true ∈ B.toRight <;> by_cases h0 : false ∈ B.toRight <;>
      simp only [h1, h0, ↓reduceIte] at hB
    · exact ⟨∅, by rw [Finset.sum_empty]; omega⟩
    · exact ⟨B.toLeftᶜ, by omega⟩
    · exact ⟨B.toLeft, by omega⟩
    · exact ⟨∅, by rw [Finset.sum_empty]; omega⟩

/-- Every weight of the new instance is at most `2 S + t`. -/
theorem partW_le [Fintype ι] (w : ι → ℕ) (t : ℕ) (x : ι ⊕ Bool) :
    partW w t x ≤ 2 * (∑ i, w i) + t := by
  rcases x with i | (_ | _)
  · have : w i ≤ ∑ i, w i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    show w i ≤ _
    omega
  · show 2 * (∑ i, w i) - t ≤ _
    omega
  · show (∑ i, w i) + t ≤ _
    omega

/-- **Knapsack.** Some set of items has total weight at most `W` and total value at least
`K`. -/
def Knapsack (w v : ι → ℕ) (W K : ℕ) : Prop :=
  ∃ A : Finset ι, ∑ i ∈ A, w i ≤ W ∧ K ≤ ∑ i ∈ A, v i

/-- **Subset Sum reduces to Knapsack**: values equal to weights, capacity and value target
both equal to `t`. -/
theorem subsetSum_iff_knapsack (w : ι → ℕ) (t : ℕ) :
    (∃ A : Finset ι, ∑ i ∈ A, w i = t) ↔ Knapsack w w t t :=
  exists_congr fun _ => ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- **Bin Packing.** The items can be put into `k` bins so that every bin has total weight
at most `C`. With jobs for items and machines for bins, this is scheduling on `k` machines
with makespan at most `C`. -/
def BinPacking [Fintype ι] (w : ι → ℕ) (k C : ℕ) : Prop :=
  ∃ f : ι → Fin k, ∀ j, ∑ i with f i = j, w i ≤ C

/-- Two bins hold all the items. -/
theorem sum_two_bins [Fintype ι] (w : ι → ℕ) (f : ι → Fin 2) :
    ∑ i with f i = 0, w i + ∑ i with f i = 1, w i = ∑ i, w i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => f i = 0) w]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h h'
    rw [h] at h'
    exact absurd h' (by decide)
  · exact Fin.eq_one_of_ne_zero _

/-- **Partition reduces to Bin Packing with two bins** of capacity half the total weight
(rounded down). The same statement is scheduling on two machines. -/
theorem partition_iff_binPacking [Fintype ι] (w : ι → ℕ) :
    Partition w ↔ BinPacking w 2 ((∑ i, w i) / 2) := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun i => if i ∈ B then 0 else 1, ?_⟩
    have hs := sum_two_bins w fun i => if i ∈ B then 0 else 1
    have h0 : ∑ i with (if i ∈ B then (0 : Fin 2) else 1) = 0, w i = ∑ i ∈ B, w i := by
      congr 1
      ext i
      by_cases hi : i ∈ B <;> simp [hi]
    rw [Fin.forall_fin_two]
    beta_reduce
    constructor <;> omega
  · rintro ⟨f, hf⟩
    have hs := sum_two_bins w f
    have h0 := hf 0
    have h1 := hf 1
    exact ⟨Finset.univ.filter fun i => f i = 0, by omega⟩

/-! ### Lists of numbers -/

/-- A sublist of a list of numbers has a complementary sublist. -/
theorem exists_sublist_compl {s l : List ℕ} (h : s.Sublist l) :
    ∃ s' : List ℕ, s'.Sublist l ∧ s.sum + s'.sum = l.sum := by
  induction h with
  | slnil => exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons a _ ih =>
    obtain ⟨s', hs', hsum⟩ := ih
    exact ⟨a :: s', hs'.cons_cons a, by simp only [List.sum_cons]; omega⟩
  | cons_cons a _ ih =>
    obtain ⟨s', hs', hsum⟩ := ih
    exact ⟨s', hs'.cons a, by simp only [List.sum_cons]; omega⟩

/-- The possible sums of a sublist of a list of two numbers. -/
theorem sum_sublist_pair {a b : ℕ} {s : List ℕ} (h : s.Sublist [a, b]) :
    s.sum = 0 ∨ s.sum = a ∨ s.sum = b ∨ s.sum = a + b := by
  rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    cases h <;> simp

/-- The Partition instance, as a list: the numbers `2 S - t` and `S + t` are appended to
the list `l` with sum `S`. -/
def partitionList (l : List ℕ) (t : ℕ) : List ℕ := l ++ [2 * l.sum - t, l.sum + t]

theorem length_partitionList (l : List ℕ) (t : ℕ) :
    (partitionList l t).length = l.length + 2 := by
  simp [partitionList]

theorem sum_partitionList (l : List ℕ) (t : ℕ) :
    (partitionList l t).sum = l.sum + ((2 * l.sum - t) + (l.sum + t)) := by
  simp [partitionList]

/-- **Subset Sum reduces to Partition**, for lists: some sublist of `l` has sum `t` iff
some sublist of `partitionList l t` has half of the total sum. -/
theorem sublist_sum_iff_partitionList (l : List ℕ) (t : ℕ) :
    (∃ s : List ℕ, s.Sublist l ∧ s.sum = t) ↔
      ∃ s : List ℕ, s.Sublist (partitionList l t) ∧ 2 * s.sum = (partitionList l t).sum := by
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨s', -, hc⟩ := exists_sublist_compl hs
    refine ⟨s ++ [2 * l.sum - t], hs.append (by simp), ?_⟩
    rw [sum_partitionList, List.sum_append, List.sum_singleton]
    omega
  · rintro ⟨s, hs, hsum⟩
    rw [sum_partitionList] at hsum
    obtain ⟨s1, s2, rfl, h1, h2⟩ := List.sublist_append_iff.1 hs
    obtain ⟨s1', h1', hc⟩ := exists_sublist_compl h1
    rw [List.sum_append] at hsum
    rcases sum_sublist_pair h2 with h | h | h | h <;> rw [h] at hsum
    · exact ⟨[], List.nil_sublist _, by rw [List.sum_nil]; omega⟩
    · exact ⟨s1, h1, by omega⟩
    · exact ⟨s1', h1', by omega⟩
    · exact ⟨[], List.nil_sublist _, by rw [List.sum_nil]; omega⟩

/-! ### From satisfiability -/

variable {n : ℕ}

/-- **3-SAT reduces to Partition.** A CNF over `Fin n` with `m` clauses of at most three
literals is satisfiable iff the `2 n + 2 m + 2` numbers `partW (itemNat b φ) (targetNat ..)`
split into two halves of equal sum. -/
theorem sat_iff_partition (b : ℕ) (hb : 6 ≤ b) (φ : CNF (Fin n))
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ Partition (partW (itemNat b φ) (targetNat b n φ.length)) := by
  rw [sat_iff_subsetSum b hb φ hw, subsetSum_iff_partition]

/-- The Partition instance of `φ` has `2 n + 2 m + 2` numbers. -/
theorem card_partition_items (n m : ℕ) : Fintype.card (Item n m ⊕ Bool) = 2 * n + 2 * m + 2 := by
  rw [Fintype.card_sum, card_item, Fintype.card_bool]

/-- Every number of the Partition instance of `φ` is at most
`(4 n + 4 m + 1) * b ^ (n + m)`. -/
theorem partW_itemNat_le (b : ℕ) (hb : 4 ≤ b) (φ : CNF (Fin n))
    (x : Item n φ.length ⊕ Bool) :
    partW (itemNat b φ) (targetNat b n φ.length) x ≤
      (4 * n + 4 * φ.length + 1) * b ^ (n + φ.length) := by
  have h1 := partW_le (itemNat b φ) (targetNat b n φ.length) x
  have h2 : ∑ i, itemNat b φ i ≤ (2 * n + 2 * φ.length) * b ^ (n + φ.length) := by
    have := Finset.sum_le_card_nsmul Finset.univ (itemNat b φ) (b ^ (n + φ.length))
      (fun i _ => (itemNat_lt b (by omega) φ i).le)
    rwa [Finset.card_univ, card_item, smul_eq_mul] at this
  have h3 := targetNat_lt b hb n φ.length
  have h4 : (4 * n + 4 * φ.length + 1) * b ^ (n + φ.length) =
      2 * ((2 * n + 2 * φ.length) * b ^ (n + φ.length)) + b ^ (n + φ.length) := by ring
  omega

/-- **3-SAT reduces to Partition**, with the instance given as a list of `2 n + 2 m + 2`
numbers. -/
theorem sat_iff_partition_list (b : ℕ) (hb : 6 ≤ b) (φ : CNF (Fin n))
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ ∃ s : List ℕ,
      s.Sublist (partitionList (itemList b φ) (targetNat b n φ.length)) ∧
        2 * s.sum = (partitionList (itemList b φ) (targetNat b n φ.length)).sum := by
  rw [sat_iff_sublist_sum b hb φ hw, sublist_sum_iff_partitionList]

/-- The list form of the Partition instance of `φ` has `2 n + 2 m + 2` numbers. -/
theorem length_partitionList_itemList (b : ℕ) (φ : CNF (Fin n)) (t : ℕ) :
    (partitionList (itemList b φ) t).length = 2 * n + 2 * φ.length + 2 := by
  rw [length_partitionList, length_itemList]

/-- **3-SAT reduces to Knapsack**: the `2 n + 2 m` numbers `itemNat b φ` are both the
weights and the values; the capacity and the value target are both `targetNat b n m`. -/
theorem sat_iff_knapsack (b : ℕ) (hb : 6 ≤ b) (φ : CNF (Fin n))
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ Knapsack (itemNat b φ) (itemNat b φ) (targetNat b n φ.length)
      (targetNat b n φ.length) := by
  rw [sat_iff_subsetSum b hb φ hw, subsetSum_iff_knapsack]

/-- **3-SAT reduces to Bin Packing with two bins** (or scheduling on two machines): the
items are those of the Partition instance, the capacity is half of their total. -/
theorem sat_iff_binPacking (b : ℕ) (hb : 6 ≤ b) (φ : CNF (Fin n))
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ BinPacking (partW (itemNat b φ) (targetNat b n φ.length)) 2
      ((∑ x, partW (itemNat b φ) (targetNat b n φ.length) x) / 2) := by
  rw [sat_iff_partition b hb φ hw, partition_iff_binPacking]

end Numbers

/-! ## Not-all-equal satisfiability -/

section NAE

variable {V U W : Type}

/-- A clause is not-all-equal under `a`: some literal is true and some literal is false. -/
def naeClause (a : V → Bool) (c : Clause V) : Prop :=
  (∃ l ∈ c, a l.1 = l.2) ∧ ∃ l ∈ c, a l.1 ≠ l.2

/-- Every clause is not-all-equal under `a`. -/
def naeCNF (a : V → Bool) (φ : CNF V) : Prop := ∀ c ∈ φ, naeClause a c

/-- **NAE-SAT.** Some assignment makes every clause not-all-equal. -/
def NAESatisfiable (φ : CNF V) : Prop := ∃ a, naeCNF a φ

theorem bnot_eq_of_ne : ∀ {x y : Bool}, x ≠ y → (!x) = y := by decide

theorem ne_of_bnot_eq : ∀ {x y : Bool}, (!x) = y → x ≠ y := by decide

/-- A clause is not-all-equal under `a` iff both `a` and its complement satisfy it. -/
theorem naeClause_iff (a : V → Bool) (c : Clause V) :
    naeClause a c ↔ satClause a c ∧ satClause (fun v => !a v) c :=
  and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl ⟨bnot_eq_of_ne, ne_of_bnot_eq⟩)

/-- The truth value of a literal under an assignment. -/
def litVal (a : V → Bool) (l : Lit V) : Bool := a l.1 == l.2

theorem litVal_eq_true (a : V → Bool) (l : Lit V) : litVal a l = true ↔ a l.1 = l.2 := by
  simp [litVal]

theorem litVal_eq_false (a : V → Bool) (l : Lit V) : litVal a l = false ↔ a l.1 ≠ l.2 := by
  simp [litVal]

/-- Not-all-equal, in terms of truth values of literals. -/
theorem naeClause_iff_litVal (a : V → Bool) (c : Clause V) :
    naeClause a c ↔ (∃ l ∈ c, litVal a l = true) ∧ ∃ l ∈ c, litVal a l = false := by
  simp only [naeClause, litVal_eq_true, litVal_eq_false]

/-- The NAE instance of a CNF: a new variable `none` is added, as a positive literal, to
every clause. Clauses of width at most `w` become clauses of width at most `w + 1`. -/
def naeAdd (φ : CNF V) : CNF (Option V) :=
  φ.map fun c => (none, true) :: c.map fun l => (some l.1, l.2)

theorem length_naeAdd (φ : CNF V) : (naeAdd φ).length = φ.length := by
  simp [naeAdd]

theorem width_naeAdd (φ : CNF V) (w : ℕ) (hw : ∀ c ∈ φ, c.length ≤ w) :
    ∀ c ∈ naeAdd φ, 1 ≤ c.length ∧ c.length ≤ w + 1 := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  have := hw c0 hc0
  simp only [List.length_cons, List.length_map]
  omega

/-- **SAT reduces to NAE-SAT**: `φ` is satisfiable iff `naeAdd φ` has an assignment under
which every clause is not-all-equal. For a 3-CNF this is an instance of NAE-4SAT. -/
theorem naeSat_naeAdd (φ : CNF V) : NAESatisfiable (naeAdd φ) ↔ Satisfiable φ := by
  constructor
  · rintro ⟨a, ha⟩
    cases hz : a none
    · refine ⟨fun v => a (some v), fun c hc => ?_⟩
      obtain ⟨⟨l, hl, hl'⟩, -⟩ := ha _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      rcases List.mem_cons.1 hl with rfl | hl
      · rw [hz] at hl'
        exact absurd hl' Bool.false_ne_true
      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact ⟨l0, hl0, hl'⟩
    · refine ⟨fun v => !a (some v), fun c hc => ?_⟩
      obtain ⟨-, ⟨l, hl, hl'⟩⟩ := ha _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      rcases List.mem_cons.1 hl with rfl | hl
      · exact absurd hz hl'
      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact ⟨l0, hl0, bnot_eq_of_ne hl'⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun o => o.elim false a, fun c hc => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l, hl, hl'⟩ := ha c0 hc0
    exact ⟨⟨(some l.1, l.2), List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩), hl'⟩,
      ⟨(none, true), List.mem_cons_self, Bool.false_ne_true⟩⟩

/-- A literal over `U`, as a literal over `U ⊕ W`. -/
def inlLit (l : Lit U) : Lit (U ⊕ W) := (Sum.inl l.1, l.2)

theorem litVal_inlLit (a : U ⊕ W → Bool) (l : Lit U) :
    litVal a (inlLit l) = litVal (fun u => a (Sum.inl u)) l := rfl

theorem litVal_pos (a : V → Bool) (v : V) : litVal a (v, true) = a v := by
  simp [litVal]

theorem litVal_neg (a : V → Bool) (v : V) : litVal a (v, false) = !a v := by
  simp [litVal]

/-- Splitting one clause with the new variable `w`: a clause `l₁ l₂ l₃ l₄ …` with at least
four literals becomes the two clauses `l₁ l₂ w` and `¬w l₃ l₄ …`. Shorter non-empty clauses
are padded to three literals by repeating a literal. -/
def splitClause (w : W) : Clause U → CNF (U ⊕ W)
  | [] => [[]]
  | [l1] => [[inlLit l1, inlLit l1, inlLit l1]]
  | [l1, l2] => [[inlLit l1, inlLit l2, inlLit l2]]
  | [l1, l2, l3] => [[inlLit l1, inlLit l2, inlLit l3]]
  | l1 :: l2 :: l3 :: l4 :: r =>
    [[inlLit l1, inlLit l2, (Sum.inr w, true)],
      (Sum.inr w, false) :: inlLit l3 :: inlLit l4 :: r.map inlLit]

theorem length_splitClause_le (w : W) (c : Clause U) : (splitClause w c).length ≤ 2 := by
  rcases c with _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, r⟩⟩⟩⟩ <;> simp [splitClause]

theorem width_splitClause (w : W) (c : Clause U) (h1 : 1 ≤ c.length) (h4 : c.length ≤ 4) :
    ∀ c' ∈ splitClause w c, c'.length = 3 := by
  rcases c with _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, r⟩⟩⟩⟩⟩
  · simp at h1
  · simp [splitClause]
  · simp [splitClause]
  · simp [splitClause]
  · simp [splitClause]
  · simp only [List.length_cons] at h4
    omega

/-- The value of the new variable of a clause, for an assignment that makes the clause
not-all-equal. -/
def wit (a : U → Bool) : Clause U → Bool
  | l1 :: l2 :: l3 :: _ => if litVal a l1 = litVal a l2 then !litVal a l1 else litVal a l3
  | _ => false

/-- Splitting is sound: from the split clauses one gets the original clause. -/
theorem nae_of_splitClause (a : U ⊕ W → Bool) (w : W) (c : Clause U)
    (h : naeCNF a (splitClause w c)) : naeClause (fun u => a (Sum.inl u)) c := by
  rcases c with _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, r⟩⟩⟩⟩ <;>
    simp only [naeCNF, naeClause_iff_litVal, splitClause, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left, exists_exists_and_eq_and, litVal_inlLit, litVal_pos, litVal_neg,
      exists_false, and_false, false_and, or_self] at h ⊢
  · exact h
  · exact h
  · exact h
  · cases hb : a (Sum.inr w) <;> simp only [hb, Bool.not_false, Bool.not_true] at h <;> tauto

/-- Splitting is complete: if the clause is not-all-equal under `a`, the split clauses are
not-all-equal once the new variable gets the value `wit a c`. -/
theorem splitClause_of_nae (a : U → Bool) (c : Clause U) (h : naeClause a c) (w : W)
    (a' : U ⊕ W → Bool) (hl : (fun u => a' (Sum.inl u)) = a) (hw : a' (Sum.inr w) = wit a c) :
    naeCNF a' (splitClause w c) := by
  subst hl
  rcases c with _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, r⟩⟩⟩⟩ <;>
    simp only [naeCNF, naeClause_iff_litVal, splitClause, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left, exists_exists_and_eq_and, litVal_inlLit, litVal_pos, litVal_neg,
      exists_false, and_false, false_and, or_self, wit] at h hw ⊢
  · exact h
  · exact h
  · exact h
  · rw [hw]
    cases h1 : litVal (fun u => a' (Sum.inl u)) l1 <;>
      cases h2 : litVal (fun u => a' (Sum.inl u)) l2 <;>
      cases h3 : litVal (fun u => a' (Sum.inl u)) l3 <;> simp_all

/-- The NAE instance with clauses of three literals: the clause `φ[j]` is split with its own
new variable `j`. -/
def naeSplit (φ : CNF U) : CNF (U ⊕ Fin φ.length) :=
  (List.finRange φ.length).flatMap fun j => splitClause j φ[j]

/-- **NAE-SAT reduces to NAE-3SAT** (for clauses of width at most four; the equivalence
holds for every width). -/
theorem naeSat_naeSplit (φ : CNF U) : NAESatisfiable (naeSplit φ) ↔ NAESatisfiable φ := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun u => a (Sum.inl u), fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact nae_of_splitClause a (⟨j, hj⟩ : Fin φ.length) _ fun c' hc' =>
      ha c' (List.mem_flatMap.2 ⟨⟨j, hj⟩, List.mem_finRange _, hc'⟩)
  · rintro ⟨a, ha⟩
    refine ⟨Sum.elim a fun j => wit a φ[j], fun c' hc' => ?_⟩
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hc'
    exact splitClause_of_nae a φ[j] (ha _ (List.getElem_mem _)) j _ rfl rfl c' hj

/-- Splitting at most doubles the number of clauses. -/
theorem length_naeSplit_le (φ : CNF U) : (naeSplit φ).length ≤ 2 * φ.length := by
  have := length_flatMap_le (List.finRange φ.length) (fun j => splitClause j φ[j]) 2
    fun j _ => length_splitClause_le j _
  rw [List.length_finRange] at this
  unfold naeSplit
  omega

/-- If every clause has between one and four literals, every clause of the split instance
has exactly three literals. -/
theorem width_naeSplit (φ : CNF U) (hw : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 4) :
    ∀ c ∈ naeSplit φ, c.length = 3 := by
  intro c hc
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hc
  have h := hw φ[j] (List.getElem_mem _)
  exact width_splitClause j φ[j] h.1 h.2 c hj

/-- The NAE-3SAT instance of a 3-CNF: first the new variable `none` is added to every
clause, then every clause is split or padded to three literals. -/
def nae3 (φ : CNF V) : CNF (Option V ⊕ Fin (naeAdd φ).length) := naeSplit (naeAdd φ)

/-- **3-SAT reduces to NAE-3SAT**: `φ` is satisfiable iff some assignment makes every clause
of `nae3 φ` not-all-equal. (The equivalence holds for every CNF `φ`.) -/
theorem naeSat_nae3 (φ : CNF V) : NAESatisfiable (nae3 φ) ↔ Satisfiable φ := by
  rw [nae3, naeSat_naeSplit, naeSat_naeAdd]

/-- For a CNF with at most three literals per clause, every clause of `nae3 φ` has exactly
three literals. -/
theorem width_nae3 (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3) : ∀ c ∈ nae3 φ, c.length = 3 :=
  width_naeSplit _ (width_naeAdd φ 3 hw)

/-- `nae3 φ` has at most twice as many clauses as `φ`. -/
theorem length_nae3_le (φ : CNF V) : (nae3 φ).length ≤ 2 * φ.length := by
  have h1 := length_naeSplit_le (naeAdd φ)
  have h2 := length_naeAdd φ
  unfold nae3
  omega

/-- `nae3 φ` has `|V| + 1 + m` variables, where `m` is the number of clauses of `φ`. -/
theorem card_nae3_vars [Fintype V] (φ : CNF V) :
    Fintype.card (Option V ⊕ Fin (naeAdd φ).length) = Fintype.card V + 1 + φ.length := by
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, length_naeAdd]

end NAE

/-! ## Max-Cut -/

section MaxCut

variable {W : Type}

/-- Whether the pair `e` crosses the cut given by the side function `σ`: its two ends lie on
different sides. A pair `s(u, u)` never crosses. -/
def crosses (σ : W → Bool) : Sym2 W → Bool :=
  Sym2.lift ⟨fun u v => σ u != σ v, fun u v => by dsimp only; cases σ u <;> cases σ v <;> rfl⟩

theorem crosses_mk (σ : W → Bool) (u v : W) : crosses σ s(u, v) = (σ u != σ v) := rfl

variable [Fintype W]

/-- The weight of the cut `σ` in the graph with edge weights `wt`: the total weight of the
pairs that cross. -/
def cutWeight (wt : Sym2 W → ℕ) (σ : W → Bool) : ℕ :=
  ∑ e : Sym2 W, if crosses σ e then wt e else 0

/-- **Max-Cut.** Some cut of the weighted graph `wt` has weight at least `k`. -/
def MaxCut (wt : Sym2 W → ℕ) (k : ℕ) : Prop := ∃ σ : W → Bool, k ≤ cutWeight wt σ

/-- The weights of the graph with the single edge `u — v` of weight `k`. -/
def edgeW [DecidableEq W] (u v : W) (k : ℕ) (e : Sym2 W) : ℕ := if e = s(u, v) then k else 0

theorem cutWeight_edgeW [DecidableEq W] (u v : W) (k : ℕ) (σ : W → Bool) :
    cutWeight (edgeW u v k) σ = if σ u = σ v then 0 else k := by
  unfold cutWeight edgeW
  rw [Finset.sum_eq_single s(u, v)]
  · rw [crosses_mk]
    cases σ u <;> cases σ v <;> simp
  · intro e _ he
    simp [he]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cutWeight_add (wt₁ wt₂ : Sym2 W → ℕ) (σ : W → Bool) :
    cutWeight (fun e => wt₁ e + wt₂ e) σ = cutWeight wt₁ σ + cutWeight wt₂ σ := by
  unfold cutWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

theorem cutWeight_sum {κ : Type} (S : Finset κ) (wt : κ → Sym2 W → ℕ) (σ : W → Bool) :
    cutWeight (fun e => ∑ x ∈ S, wt x e) σ = ∑ x ∈ S, cutWeight (wt x) σ := by
  unfold cutWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · simp

theorem cutWeight_list_sum {κ : Type} (L : List κ) (wt : κ → Sym2 W → ℕ) (σ : W → Bool) :
    cutWeight (fun e => (L.map fun c => wt c e).sum) σ =
      (L.map fun c => cutWeight (wt c) σ).sum := by
  induction L with
  | nil => simp [cutWeight]
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [cutWeight_add, ih]

end MaxCut

section NAECut

variable {V : Type}

/-- The weights of the triangle of a clause with exactly three literals: weight `1` on each
of the three pairs of its literals. Other clauses give weight zero. -/
def triW [DecidableEq V] : Clause V → Sym2 (Lit V) → ℕ
  | [l0, l1, l2] => fun e => edgeW l0 l1 1 e + edgeW l0 l2 1 e + edgeW l1 l2 1 e
  | _ => fun _ => 0

/-- The number of pairs of literal positions of a three-literal clause that cross a cut. -/
def triCut (σ : Lit V → Bool) : Clause V → ℕ
  | [l0, l1, l2] =>
    (if σ l0 = σ l1 then 0 else 1) + (if σ l0 = σ l2 then 0 else 1) +
      (if σ l1 = σ l2 then 0 else 1)
  | _ => 0

theorem cutWeight_triW [Fintype V] [DecidableEq V] (σ : Lit V → Bool) (c : Clause V) :
    cutWeight (triW c) σ = triCut σ c := by
  rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, r⟩⟩⟩⟩
  · simp [triW, triCut, cutWeight]
  · simp [triW, triCut, cutWeight]
  · simp [triW, triCut, cutWeight]
  · simp only [triW, triCut]
    rw [cutWeight_add, cutWeight_add, cutWeight_edgeW, cutWeight_edgeW, cutWeight_edgeW]
  · simp [triW, triCut, cutWeight]

theorem triCut_le (σ : Lit V → Bool) (c : Clause V) : triCut σ c ≤ 2 := by
  rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, r⟩⟩⟩⟩
  · simp [triCut]
  · simp [triCut]
  · simp [triCut]
  · simp only [triCut]
    cases σ l0 <;> cases σ l1 <;> cases σ l2 <;> simp
  · simp [triCut]

/-- A triangle has two crossing pairs exactly when its three vertices are not all on the
same side. -/
theorem triCut_eq_two_iff (σ : Lit V → Bool) (l0 l1 l2 : Lit V) :
    triCut σ [l0, l1, l2] = 2 ↔ (σ l0 = true ∨ σ l1 = true ∨ σ l2 = true) ∧
      (σ l0 = false ∨ σ l1 = false ∨ σ l2 = false) := by
  simp only [triCut]
  cases σ l0 <;> cases σ l1 <;> cases σ l2 <;> simp

/-- The Max-Cut instance of an NAE-3SAT instance. The vertices are the literals. Every
variable `x` gives an edge `x — ¬x` of weight `M`, and every clause gives a triangle of
weight-`1` edges on its three literals. Weights of coinciding edges add up. -/
def cutWt [Fintype V] [DecidableEq V] (M : ℕ) (φ : CNF V) (e : Sym2 (Lit V)) : ℕ :=
  (∑ x : V, edgeW (x, true) (x, false) M e) + (φ.map fun c => triW c e).sum

/-- The threshold of the Max-Cut instance: `M` for every variable and `2` for every
clause. -/
def cutGoal [Fintype V] (M : ℕ) (φ : CNF V) : ℕ := M * Fintype.card V + 2 * φ.length

/-- The weight of a cut, as a sum over the variables and over the clauses. -/
theorem cutWeight_cutWt [Fintype V] [DecidableEq V] (M : ℕ) (φ : CNF V)
    (σ : Lit V → Bool) :
    cutWeight (cutWt M φ) σ =
      (∑ x : V, if σ (x, true) = σ (x, false) then 0 else M) + (φ.map (triCut σ)).sum := by
  unfold cutWt
  rw [cutWeight_add, cutWeight_sum, cutWeight_list_sum]
  simp only [cutWeight_edgeW, cutWeight_triW]

theorem sum_map_le_mul {κ : Type} (f : κ → ℕ) (k : ℕ) (L : List κ) (h : ∀ c ∈ L, f c ≤ k) :
    (L.map f).sum ≤ k * L.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem sum_map_eq_mul {κ : Type} (f : κ → ℕ) (k : ℕ) (L : List κ) (h : ∀ c ∈ L, f c = k) :
    (L.map f).sum = k * L.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem forall_eq_of_mul_le_sum {κ : Type} (f : κ → ℕ) (k : ℕ) (L : List κ)
    (h : ∀ c ∈ L, f c ≤ k) (hs : k * L.length ≤ (L.map f).sum) : ∀ c ∈ L, f c = k := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c List.mem_cons_self
    have h2 := sum_map_le_mul f k L fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at hs
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · omega
    · exact ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) (by omega) c' hc'

/-- The variable edges contribute at most `M` each. -/
theorem varCut_le [Fintype V] (M : ℕ) (σ : Lit V → Bool) :
    (∑ x : V, if σ (x, true) = σ (x, false) then 0 else M) ≤ M * Fintype.card V := by
  have := Finset.sum_le_card_nsmul Finset.univ
    (fun x : V => if σ (x, true) = σ (x, false) then 0 else M) M
    (fun x _ => by split_ifs <;> omega)
  rwa [Finset.card_univ, smul_eq_mul, mul_comm] at this

/-- No cut is heavier than the threshold: the threshold is the maximum conceivable weight. -/
theorem cutWeight_le_cutGoal [Fintype V] [DecidableEq V] (M : ℕ) (φ : CNF V)
    (σ : Lit V → Bool) : cutWeight (cutWt M φ) σ ≤ cutGoal M φ := by
  rw [cutWeight_cutWt, cutGoal]
  have h1 := varCut_le M σ
  have h2 := sum_map_le_mul (triCut σ) 2 φ fun c _ => triCut_le σ c
  omega

/-- **NAE-3SAT reduces to Max-Cut.** For an instance `φ` with exactly three literals in
every clause and any weight `M ≥ 1` of the variable edges: some assignment makes every
clause not-all-equal iff the weighted graph `cutWt M φ` on the `2 |V|` literals has a cut of
weight at least `cutGoal M φ = M |V| + 2 m`. -/
theorem naeSat_iff_maxCut [Fintype V] [DecidableEq V] (M : ℕ) (hM : 0 < M) (φ : CNF V)
    (h3 : ∀ c ∈ φ, c.length = 3) :
    NAESatisfiable φ ↔ MaxCut (cutWt M φ) (cutGoal M φ) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨litVal a, ?_⟩
    rw [cutWeight_cutWt, cutGoal]
    have h1 : (∑ x : V, if litVal a (x, true) = litVal a (x, false) then 0 else M) =
        M * Fintype.card V := by
      rw [Finset.sum_congr rfl fun x _ => ?_, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
      rw [litVal_pos, litVal_neg]
      cases a x <;> simp
    have h2 : (φ.map (triCut (litVal a))).sum = 2 * φ.length := by
      refine sum_map_eq_mul _ _ _ fun c hc => ?_
      obtain ⟨l0, l1, l2, rfl⟩ := List.length_eq_three.1 (h3 c hc)
      have := (naeClause_iff_litVal a _).1 (ha _ hc)
      rw [triCut_eq_two_iff]
      simpa using this
    omega
  · rintro ⟨σ, hσ⟩
    rw [cutWeight_cutWt, cutGoal] at hσ
    have h1 := varCut_le M σ
    have h2 := sum_map_le_mul (triCut σ) 2 φ fun c _ => triCut_le σ c
    have hvar : ∀ x : V, σ (x, true) ≠ σ (x, false) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x0, hx0⟩ := hcon
      have hlt : (∑ x : V, if σ (x, true) = σ (x, false) then 0 else M) < ∑ _x : V, M :=
        Finset.sum_lt_sum (fun x _ => by split_ifs <;> omega)
          ⟨x0, Finset.mem_univ _, by simp [hx0, hM]⟩
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
      omega
    have hcl := forall_eq_of_mul_le_sum (triCut σ) 2 φ (fun c _ => triCut_le σ c) (by omega)
    have hval : ∀ l : Lit V, litVal (fun x => σ (x, true)) l = σ l := by
      rintro ⟨x, b⟩
      cases b
      · rw [litVal_neg]
        exact bnot_eq_of_ne (hvar x)
      · rw [litVal_pos]
    refine ⟨fun x => σ (x, true), fun c hc => ?_⟩
    obtain ⟨l0, l1, l2, rfl⟩ := List.length_eq_three.1 (h3 c hc)
    have := (triCut_eq_two_iff σ l0 l1 l2).1 (hcl _ hc)
    rw [naeClause_iff_litVal]
    simpa [hval] using this

/-- At most one variable edge lies on a given pair. -/
theorem sum_varEdge_le [Fintype V] [DecidableEq V] (M : ℕ) (e : Sym2 (Lit V)) :
    ∑ x : V, edgeW (x, true) (x, false) M e ≤ M := by
  by_cases h : ∃ x : V, e = s((x, true), (x, false))
  · obtain ⟨x0, rfl⟩ := h
    rw [Finset.sum_eq_single x0]
    · simp [edgeW]
    · intro x _ hx
      simp [edgeW, hx.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · push Not at h
    simp [edgeW, h]

theorem triW_le [DecidableEq V] (c : Clause V) (e : Sym2 (Lit V)) : triW c e ≤ 3 := by
  rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, r⟩⟩⟩⟩
  · simp [triW]
  · simp [triW]
  · simp [triW]
  · simp only [triW, edgeW]
    split_ifs <;> omega
  · simp [triW]

/-- Every edge weight of the Max-Cut instance is at most `M + 3 m`. -/
theorem cutWt_le [Fintype V] [DecidableEq V] (M : ℕ) (φ : CNF V) (e : Sym2 (Lit V)) :
    cutWt M φ e ≤ M + 3 * φ.length := by
  have h1 := sum_varEdge_le M e
  have h2 := sum_map_le_mul (fun c => triW c e) 3 φ fun c _ => triW_le c e
  unfold cutWt
  omega

/-- **3-SAT reduces to Max-Cut.** A CNF `φ` with at most three literals per clause is
satisfiable iff the weighted graph of the NAE-3SAT instance `nae3 φ` has a cut of weight at
least `cutGoal M (nae3 φ)`. Here `M ≥ 1` is arbitrary. -/
theorem sat_iff_maxCut [Fintype V] [DecidableEq V] (M : ℕ) (hM : 0 < M) (φ : CNF V)
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Satisfiable φ ↔ MaxCut (cutWt M (nae3 φ)) (cutGoal M (nae3 φ)) := by
  rw [← naeSat_nae3, naeSat_iff_maxCut M hM _ (width_nae3 φ hw)]

/-- The threshold of the Max-Cut instance of a 3-CNF `φ` with `m` clauses over `V`. -/
theorem cutGoal_nae3 [Fintype V] (M : ℕ) (φ : CNF V) :
    cutGoal M (nae3 φ) = M * (Fintype.card V + 1 + φ.length) + 2 * (nae3 φ).length := by
  rw [cutGoal, card_nae3_vars]

/-- The Max-Cut instance of a 3-CNF `φ` has `2 (|V| + 1 + m)` vertices. -/
theorem card_nae3_lits [Fintype V] (φ : CNF V) :
    Fintype.card (Lit (Option V ⊕ Fin (naeAdd φ).length)) =
      2 * (Fintype.card V + 1 + φ.length) := by
  rw [Fintype.card_prod, card_nae3_vars, Fintype.card_bool, mul_comm]

end NAECut

/-! ## Exact Cover -/

section ExactCover

variable {V : Type}

/-- **Exact Cover.** Some subfamily of `F` contains every element exactly once. -/
def ExactCover {ι U : Type} (F : ι → Finset U) : Prop :=
  ∃ J : Finset ι, ∀ u : U, ∃! i, i ∈ J ∧ u ∈ F i

/-- The literal at an occurrence. -/
def occLit {φ : CNF V} (p : Occ φ) : Lit V := φ[p.1.1][p.2.1]

/-- The elements of the Exact Cover instance of `φ`: the variables, the clauses and the
literal occurrences. -/
abbrev XElem (φ : CNF V) : Type := V ⊕ Fin φ.length ⊕ Occ φ

/-- The sets of the Exact Cover instance of `φ`: one for every variable and truth value, and
two for every literal occurrence. -/
abbrev XSet (φ : CNF V) : Type := (V × Bool) ⊕ Occ φ ⊕ Occ φ

/-- Membership in the sets of the Exact Cover instance. The set of `(x, b)` ("`x` gets the
value `b`") contains `x` and the occurrences of the literal that `b` makes false. The first
set of an occurrence `p` contains `p` and its clause. The second set of `p` contains only
`p`. -/
def xMem (φ : CNF V) : XSet φ → XElem φ → Prop
  | .inl l, .inl y => l.1 = y
  | .inl _, .inr (.inl _) => False
  | .inl l, .inr (.inr q) => occLit q = (l.1, !l.2)
  | .inr (.inl _), .inl _ => False
  | .inr (.inl p), .inr (.inl j) => p.1 = j
  | .inr (.inl p), .inr (.inr q) => p = q
  | .inr (.inr _), .inl _ => False
  | .inr (.inr _), .inr (.inl _) => False
  | .inr (.inr p), .inr (.inr q) => p = q

/-- The sets chosen for an assignment `a` and a choice `pick` of one occurrence in every
clause: the set of `(x, a x)` for every variable, the first set of every picked occurrence,
and the second set of every other true occurrence. -/
def xChosen (φ : CNF V) (a : V → Bool) (pick : (j : Fin φ.length) → Fin φ[j.1].length) :
    XSet φ → Prop
  | .inl l => a l.1 = l.2
  | .inr (.inl p) => p.2 = pick p.1
  | .inr (.inr p) => a (occLit p).1 = (occLit p).2 ∧ p.2 ≠ pick p.1

theorem eq_bnot_of_ne : ∀ {x y : Bool}, x ≠ y → x = !y := by decide

/-- A satisfying assignment gives an exact cover. -/
theorem exactCover_of_sat (φ : CNF V) (a : V → Bool) (ha : satCNF a φ) :
    ∃ J : Set (XSet φ), ∀ u : XElem φ, ∃! i, i ∈ J ∧ xMem φ i u := by
  have hpick : ∀ j : Fin φ.length, ∃ k : Fin φ[j.1].length,
      a (φ[j.1][k.1]).1 = (φ[j.1][k.1]).2 := by
    intro j
    obtain ⟨l, hl, hal⟩ := ha _ (List.getElem_mem j.2)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact ⟨⟨k, hk⟩, hal⟩
  choose pick hpick using hpick
  refine ⟨{i | xChosen φ a pick i}, ?_⟩
  rintro (y | j | q)
  · refine ⟨.inl (y, a y), ⟨rfl, rfl⟩, ?_⟩
    rintro (l | p | p) ⟨hJ, hm⟩
    · obtain ⟨x, b⟩ := l
      have h1 : x = y := hm
      have h2 : a x = b := hJ
      subst h1
      subst h2
      rfl
    · exact hm.elim
    · exact hm.elim
  · refine ⟨.inr (.inl ⟨j, pick j⟩), ⟨rfl, rfl⟩, ?_⟩
    rintro (l | p | p) ⟨hJ, hm⟩
    · exact hm.elim
    · obtain ⟨j', k⟩ := p
      have h1 : j' = j := hm
      have h2 : k = pick j' := hJ
      subst h1
      subst h2
      rfl
    · exact hm.elim
  · have hfalse : ∀ l : Lit V, a l.1 = l.2 → occLit q = (l.1, !l.2) →
        ¬ a (occLit q).1 = (occLit q).2 := by
      intro l h1 h2 h3
      rw [h2] at h3
      have h4 : a l.1 = !l.2 := h3
      rw [h1] at h4
      revert h4
      cases l.2 <;> decide
    by_cases hq : a (occLit q).1 = (occLit q).2
    · by_cases hk : q.2 = pick q.1
      · refine ⟨.inr (.inl q), ⟨hk, rfl⟩, ?_⟩
        rintro (l | p | p) ⟨hJ, hm⟩
        · exact absurd hq (hfalse l hJ hm)
        · have h1 : p = q := hm
          rw [h1]
        · have h1 : p = q := hm
          subst h1
          exact absurd hk hJ.2
      · refine ⟨.inr (.inr q), ⟨⟨hq, hk⟩, rfl⟩, ?_⟩
        rintro (l | p | p) ⟨hJ, hm⟩
        · exact absurd hq (hfalse l hJ hm)
        · have h1 : p = q := hm
          subst h1
          exact absurd hJ hk
        · have h1 : p = q := hm
          rw [h1]
    · refine ⟨.inl ((occLit q).1, !(occLit q).2), ⟨eq_bnot_of_ne hq, ?_⟩, ?_⟩
      · show occLit q = ((occLit q).1, !!(occLit q).2)
        rw [Bool.not_not]
      · rintro (l | p | p) ⟨hJ, hm⟩
        · have h1 : occLit q = (l.1, !l.2) := hm
          rw [h1]
          simp
        · have h1 : p = q := hm
          subst h1
          have h2 : p.2 = pick p.1 := hJ
          have h3 := hpick p.1
          rw [← h2] at h3
          exact absurd h3 hq
        · have h1 : p = q := hm
          subst h1
          exact absurd hJ.1 hq

/-- An exact cover gives a satisfying assignment. -/
theorem sat_of_exactCover (φ : CNF V) (J : Set (XSet φ))
    (hJ : ∀ u : XElem φ, ∃! i, i ∈ J ∧ xMem φ i u) : Satisfiable φ := by
  classical
  refine ⟨fun x => decide (Sum.inl (x, true) ∈ J), fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨i, ⟨hiJ, him⟩, -⟩ := hJ (.inr (.inl ⟨j, hj⟩))
  rcases i with l | p | p
  · exact him.elim
  · obtain ⟨j', k⟩ := p
    have h1 : j' = ⟨j, hj⟩ := him
    subst h1
    obtain ⟨i2, -, huniq⟩ := hJ (.inr (.inr ⟨⟨j, hj⟩, k⟩))
    have e1 := huniq (.inr (.inl ⟨⟨j, hj⟩, k⟩)) ⟨hiJ, rfl⟩
    have hnot : (Sum.inl ((φ[j][k.1]).1, !(φ[j][k.1]).2) : XSet φ) ∉ J := by
      intro hmem
      have e2 := huniq (.inl ((φ[j][k.1]).1, !(φ[j][k.1]).2))
        ⟨hmem, show φ[j][k.1] = ((φ[j][k.1]).1, !!(φ[j][k.1]).2) by rw [Bool.not_not]⟩
      rw [← e1] at e2
      cases e2
    obtain ⟨i3, ⟨hi3J, hi3m⟩, -⟩ := hJ (.inl (φ[j][k.1]).1)
    rcases i3 with l | p' | p'
    · refine ⟨φ[j][k.1], List.getElem_mem _, ?_⟩
      obtain ⟨x, b⟩ := l
      have h2 : x = (φ[j][k.1]).1 := hi3m
      subst h2
      generalize φ[j][k.1] = lit at hnot hi3J ⊢
      obtain ⟨x, s⟩ := lit
      cases b <;> cases s <;> simp_all
    · exact hi3m.elim
    · exact hi3m.elim
  · exact him.elim

/-- **SAT reduces to Exact Cover**, with the sets given by the relation `xMem φ`: `φ` is
satisfiable iff some collection of sets contains every element exactly once. -/
theorem sat_iff_exactCover_rel (φ : CNF V) :
    Satisfiable φ ↔ ∃ J : Set (XSet φ), ∀ u : XElem φ, ∃! i, i ∈ J ∧ xMem φ i u :=
  ⟨fun ⟨a, ha⟩ => exactCover_of_sat φ a ha, fun ⟨J, hJ⟩ => sat_of_exactCover φ J hJ⟩

/-- Membership in the sets of the Exact Cover instance is decidable. -/
instance xMemDecidable [DecidableEq V] (φ : CNF V) (i : XSet φ) (u : XElem φ) :
    Decidable (xMem φ i u) :=
  match i, u with
  | .inl l, .inl y => inferInstanceAs (Decidable (l.1 = y))
  | .inl _, .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inl l, .inr (.inr q) => inferInstanceAs (Decidable (occLit q = (l.1, !l.2)))
  | .inr (.inl _), .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inl p), .inr (.inl j) => inferInstanceAs (Decidable (p.1 = j))
  | .inr (.inl p), .inr (.inr q) => inferInstanceAs (Decidable (p = q))
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inr p), .inr (.inr q) => inferInstanceAs (Decidable (p = q))

/-- The sets of the Exact Cover instance of `φ`, as finite sets. -/
def xFamily [Fintype V] [DecidableEq V] (φ : CNF V) (i : XSet φ) : Finset (XElem φ) :=
  Finset.univ.filter fun u => xMem φ i u

theorem mem_xFamily [Fintype V] [DecidableEq V] (φ : CNF V) (i : XSet φ) (u : XElem φ) :
    u ∈ xFamily φ i ↔ xMem φ i u := by
  simp [xFamily]

/-- **SAT reduces to Exact Cover.** A CNF `φ` over a finite type of variables is satisfiable
iff some of the sets `xFamily φ i` contain every element exactly once. -/
theorem sat_iff_exactCover [Fintype V] [DecidableEq V] (φ : CNF V) :
    Satisfiable φ ↔ ExactCover (xFamily φ) := by
  classical
  rw [sat_iff_exactCover_rel]
  constructor
  · rintro ⟨J, hJ⟩
    refine ⟨Finset.univ.filter (· ∈ J), fun u => ?_⟩
    simpa [mem_xFamily] using hJ u
  · rintro ⟨J, hJ⟩
    refine ⟨(J : Set (XSet φ)), fun u => ?_⟩
    simpa [mem_xFamily] using hJ u

/-- The Exact Cover instance has `2 |V| + 2 N` sets, for `N` literal occurrences. -/
theorem card_xSet [Fintype V] (φ : CNF V) :
    Fintype.card (XSet φ) = 2 * Fintype.card V + 2 * (φ.map List.length).sum := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, card_occ]
  omega

/-- The Exact Cover instance has `|V| + m + N` elements, for `m` clauses and `N` literal
occurrences. -/
theorem card_xElem [Fintype V] (φ : CNF V) :
    Fintype.card (XElem φ) = Fintype.card V + φ.length + (φ.map List.length).sum := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_occ]
  omega

end ExactCover

end PvsNP.Karp
