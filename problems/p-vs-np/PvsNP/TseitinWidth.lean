import Mathlib
import PvsNP.ResWidth

/-!
# Tseitin formulas need wide resolution refutations

For a graph with a charge `χ v` in `ZMod 2` at every vertex, the Tseitin formula has one variable
for each edge and says, for every vertex `v`, that the parity of the edges at `v` is `χ v`. This
file proves the width lower bound of Ben-Sasson and Wigderson for these formulas from the
expansion of the graph, proves the needed expansion for the square grid, and combines the two
with the size-width relation of `PvsNP.ResWidth`. The result is an exponential lower bound for
**tree-like** resolution: every tree-like refutation of the Tseitin formula of the `n × n` grid
has at least `2 ^ (n - 4)` leaves, while the formula has `2 * n * (n - 1)` variables and at most
`8 * n ^ 2` clauses of width at most `4`.

## Definitions

* The graph is an incidence structure `inc : W → Finset E`, the set of edges at each vertex,
  on finite types `W` of vertices and `E` of edges.
* `par a s`: the parity of the number of variables of `s` that are true under `a`.
* `tseitin inc χ : CNF E`: for every vertex `v` and every set `T` of edges at `v` of the wrong
  parity, the clause `forbid (inc v) T` on the edges at `v` that excludes the assignment "true
  exactly on `T`".
* `Implies inc χ S C`: the parity equations of the vertices in `S` imply the clause `C`.
* `boundary inc S`: the edges at exactly one vertex of `S`.
* The grid with side `k + 1`: `GridVertex k`, `GridEdge k`, `gridInc k`, and the formula
  `gridTseitin k` with the charge `gridCharge k` that is odd at one corner.

## Main results

* `satCNF_tseitin`: an assignment satisfies `tseitin inc χ` exactly when it satisfies all the
  parity equations. `tseitin_unsat`: if every edge lies at exactly two vertices and the total
  charge is odd, the formula is unsatisfiable.
* `boundary_subset_vars` (boundary lemma): if `S` is a smallest set with `Implies inc χ S C`,
  the variable of every boundary edge of `S` occurs in `C`.
* `not_resW_tseitin` (width from expansion): let `2 ≤ m`; if every nonempty set of fewer than
  `m` vertices has a boundary edge and every set of `m` to `2 * m - 2` vertices has more than
  `w` boundary edges, then `tseitin inc χ` has no resolution refutation of width `w`.
  `tseitin_leaves_of_expansion`: the resulting bound for tree-like refutations.
* `grid_isoperimetric`: a set with between a quarter and three quarters of the vertices of the
  `(k + 1) × (k + 1)` grid has at least `k + 1` boundary edges. `grid_boundary_nonempty`: the
  grid is connected.
* `grid_not_resW`: for `k ≥ 2` the grid formula (with any charges) has no refutation of width
  `k`, that is, of width less than the side of the grid.
* `gridTseitin_leaves`: every tree-like refutation of `gridTseitin k` has at least `2 ^ (k - 3)`
  leaves. The formula is unsatisfiable (`gridTseitin_unsat`), so such refutations exist
  (`gridTseitin_refutable`); it has `2 * k * (k + 1)` variables (`card_gridEdge`), clauses of
  width at most `4` (`width_gridTseitin`) and at most `8 * (k + 1) ^ 2` clauses
  (`length_gridTseitin_le`).

## Idea of the proof

Call the least size of a set `S` with `Implies inc χ S C` the measure of `C`. It is at most `1`
for a clause of the formula, it does not grow under weakening, and the measure of a resolvent is
at most the sum of the measures of the two premises. By the boundary lemma a clause of measure
between `m` and `2 * m - 2` contains the variables of all boundary edges of a set of that size,
so it has more than `w` literals. Hence in a derivation of width `w` every clause has measure
less than `m` (`small_of_resW`; the measure is never needed as a number, only the statement
"some set of fewer than `m` vertices implies `C`"). For the empty clause this gives a smallest
unsatisfiable set of equations with fewer than `m` vertices; by the boundary lemma it has no
boundary edge, which contradicts the first expansion hypothesis.

For the grid, a row that meets both `S` and its complement contains a horizontal boundary
edge, and the same holds for columns and vertical edges. If no row and no column lies inside
`S`, then `S` is contained in (mixed rows) × (mixed columns), so `4 * |S| ≤ (r + c) ^ 2`. If
`S` contains a full row but no full column, every column is mixed; and if it contains a full
row and a full column, the first case applies to the complement.

## What is not proved

Only tree-like resolution is treated. No size lower bound for general (DAG-like) resolution is
proved here. The bound for the grid is exponential in the side `n`, that is, in the square root
of the number of variables, not in the number of variables; expander graphs, where the same
method gives more, are not constructed. Tree-like resolution is a weak proof system, and
nothing here says anything about P versus NP.
-/

namespace PvsNP.TseitinFormula

open PvsNP.SAT PvsNP.ResWidth

set_option linter.unusedSectionVars false

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-! ## Tseitin formulas -/

/-- The parity of the number of variables in `s` that are true under `a`. -/
def par (a : E → Bool) (s : Finset E) : ZMod 2 := ∑ e ∈ s, if a e then 1 else 0

/-- The clause on the variables `s` that is falsified exactly by the assignments that are true
on `T` and false on the rest of `s`. -/
noncomputable def forbid (s T : Finset E) : Clause E := s.toList.map fun e => (e, decide (e ∉ T))

/-- The clauses of the vertex `v`: they say that the parity of the edges at `v` is `χ v`, by
forbidding every assignment of these edges with the wrong parity. -/
noncomputable def vertexClauses (inc : W → Finset E) (χ : W → ZMod 2) (v : W) : CNF E :=
  ((inc v).powerset.filter fun T => (T.card : ZMod 2) ≠ χ v).toList.map (forbid (inc v))

/-- The Tseitin formula of the incidence structure `inc` (the edges at each vertex) with the
charges `χ`: one variable for each edge, and for each vertex the clauses saying that the
parity of its edges is its charge. -/
noncomputable def tseitin (inc : W → Finset E) (χ : W → ZMod 2) : CNF E :=
  (Finset.univ : Finset W).toList.flatMap (vertexClauses inc χ)

variable {inc : W → Finset E} {χ : W → ZMod 2}

/-- The parity is the number of true variables modulo `2`. -/
theorem par_eq_card (a : E → Bool) (s : Finset E) :
    par a s = ((s.filter fun e => a e = true).card : ZMod 2) := by
  unfold par
  exact Finset.sum_boole _ _

/-- The clauses of the Tseitin formula. -/
theorem mem_tseitin {c : Clause E} : c ∈ tseitin inc χ ↔
    ∃ v, ∃ T, T ⊆ inc v ∧ (T.card : ZMod 2) ≠ χ v ∧ c = forbid (inc v) T := by
  simp only [tseitin, vertexClauses, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_map, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨v, T, ⟨hT, hw⟩, rfl⟩
    exact ⟨v, T, hT, hw, rfl⟩
  · rintro ⟨v, T, hT, hw, rfl⟩
    exact ⟨v, T, ⟨hT, hw⟩, rfl⟩

/-- The clause `forbid s T` is falsified exactly when the true variables of `s` are `T`. -/
theorem satClause_forbid_iff (a : E → Bool) {s T : Finset E} (hT : T ⊆ s) :
    satClause a (forbid s T) ↔ T ≠ s.filter fun e => a e = true := by
  constructor
  · rintro ⟨l, hl, hal⟩ rfl
    simp only [forbid, List.mem_map, Finset.mem_toList] at hl
    obtain ⟨e, he, rfl⟩ := hl
    simp only [Finset.mem_filter, he, true_and] at hal
    cases h : a e <;> simp [h] at hal
  · intro hne
    obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ T ↔ e ∈ s.filter fun e => a e = true) := by
      by_contra hall
      exact hne (Finset.ext fun e => not_not.mp fun h => hall ⟨e, h⟩)
    by_cases heT : e ∈ T
    · have hes : e ∈ s := hT heT
      have hae : a e = false := by
        cases h : a e
        · rfl
        · exact absurd (iff_of_true heT (Finset.mem_filter.mpr ⟨hes, h⟩)) he
      exact ⟨(e, decide (e ∉ T)), List.mem_map.mpr ⟨e, Finset.mem_toList.mpr hes, rfl⟩,
        by simp [heT, hae]⟩
    · have hef : e ∈ s.filter fun e => a e = true := by
        by_contra hnot
        exact he (iff_of_false heT hnot)
      rw [Finset.mem_filter] at hef
      exact ⟨(e, decide (e ∉ T)), List.mem_map.mpr ⟨e, Finset.mem_toList.mpr hef.1, rfl⟩,
        by simp [heT, hef.2]⟩

/-- An assignment satisfies the Tseitin formula exactly when it satisfies all the parity
equations of the vertices. -/
theorem satCNF_tseitin (a : E → Bool) :
    satCNF a (tseitin inc χ) ↔ ∀ v, par a (inc v) = χ v := by
  constructor
  · intro h v
    by_contra hne
    have hT : ((inc v).filter fun e => a e = true) ⊆ inc v := Finset.filter_subset _ _
    have hmem : forbid (inc v) ((inc v).filter fun e => a e = true) ∈ tseitin inc χ :=
      mem_tseitin.mpr ⟨v, _, hT, by rw [← par_eq_card]; exact hne, rfl⟩
    exact (satClause_forbid_iff a hT).mp (h _ hmem) rfl
  · intro h c hc
    obtain ⟨v, T, hT, hw, rfl⟩ := mem_tseitin.mp hc
    refine (satClause_forbid_iff a hT).mpr fun hTeq => hw ?_
    rw [hTeq, ← par_eq_card]
    exact h v

/-- Each clause of the Tseitin formula follows from the parity equation of one vertex. -/
theorem exists_vertex_of_mem_tseitin {c : Clause E} (hc : c ∈ tseitin inc χ) :
    ∃ v, ∀ a : E → Bool, par a (inc v) = χ v → satClause a c := by
  obtain ⟨v, T, hT, hw, rfl⟩ := mem_tseitin.mp hc
  refine ⟨v, fun a ha => (satClause_forbid_iff a hT).mpr fun hTeq => hw ?_⟩
  rw [hTeq, ← par_eq_card]
  exact ha

/-- The clauses of a vertex of degree at most `Δ` have width at most `Δ`. -/
theorem width_tseitin_le {Δ : ℕ} (hΔ : ∀ v, (inc v).card ≤ Δ) :
    ∀ c ∈ tseitin inc χ, width c ≤ Δ := by
  intro c hc
  obtain ⟨v, T, -, -, rfl⟩ := mem_tseitin.mp hc
  refine (width_le_length _).trans ?_
  simp only [forbid, List.length_map, Finset.length_toList]
  exact hΔ v

/-- Summing the parities of all vertices counts every edge twice. -/
theorem sum_par_eq_zero (h2 : ∀ e, (Finset.univ.filter fun v => e ∈ inc v).card = 2)
    (a : E → Bool) : ∑ v, par a (inc v) = 0 := by
  have h1 : ∀ v, par a (inc v) =
      ∑ e, if e ∈ inc v then (if a e then (1 : ZMod 2) else 0) else 0 := by
    intro v
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, h2 e]
  exact CharTwo.two_nsmul _

/-- **Tseitin formulas with odd total charge are unsatisfiable**, when every edge lies at
exactly two vertices. -/
theorem tseitin_unsat (h2 : ∀ e, (Finset.univ.filter fun v => e ∈ inc v).card = 2)
    (hχ : ∑ v, χ v = 1) : ¬ Satisfiable (tseitin inc χ) := by
  rintro ⟨a, ha⟩
  rw [satCNF_tseitin] at ha
  have h := sum_par_eq_zero h2 a
  simp_rw [ha] at h
  rw [hχ] at h
  exact one_ne_zero h

/-! ## Flipping one variable -/

/-- Changing a variable outside `s` does not change the parity on `s`. -/
theorem par_update_of_notMem (a : E → Bool) {e : E} (b : Bool) {s : Finset E} (h : e ∉ s) :
    par (Function.update a e b) s = par a s := by
  unfold par
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (fun hxe : x = e => h (hxe ▸ hx))]

/-- Flipping a variable of `s` changes the parity on `s`. -/
theorem par_flip_of_mem (a : E → Bool) {e : E} {s : Finset E} (h : e ∈ s) :
    par (Function.update a e (!a e)) s = par a s + 1 := by
  unfold par
  rw [← Finset.add_sum_erase s _ h, ← Finset.add_sum_erase s (fun x => if a x then 1 else 0) h]
  have hrest : ∑ x ∈ s.erase e, (if Function.update a e (!a e) x = true then (1 : ZMod 2) else 0)
      = ∑ x ∈ s.erase e, if a x = true then 1 else 0 :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have key : ∀ b : Bool, (if (!b) = true then (1 : ZMod 2) else 0)
      = (if b = true then 1 else 0) + 1 := by decide
  rw [hrest, Function.update_self, key]
  ring

/-- In `ZMod 2`, two different elements differ by `1`. -/
theorem zmod2_add_one_of_ne : ∀ {x y : ZMod 2}, x ≠ y → x + 1 = y := by decide

/-! ## The measure of a clause and the boundary lemma -/

/-- `Implies inc χ S C`: every assignment that satisfies the parity equations of the vertices
in `S` satisfies the clause `C`. The *measure* of `C` is the least size of such an `S`. -/
def Implies (inc : W → Finset E) (χ : W → ZMod 2) (S : Finset W) (C : Finset (Lit E)) : Prop :=
  ∀ a : E → Bool, (∀ v ∈ S, par a (inc v) = χ v) → satSet a C

/-- The boundary of a set `S` of vertices: the edges that lie at exactly one vertex of `S`. -/
def boundary (inc : W → Finset E) (S : Finset W) : Finset E :=
  Finset.univ.filter fun e => (S.filter fun v => e ∈ inc v).card = 1

/-- Among the sets of vertices whose equations imply `C` there is one of least size. -/
theorem exists_min_implies {C : Finset (Lit E)} (h : ∃ S, Implies inc χ S C) :
    ∃ S, Implies inc χ S C ∧ ∀ S', Implies inc χ S' C → S.card ≤ S'.card := by
  classical
  have h' : ∃ n, ∃ S : Finset W, S.card = n ∧ Implies inc χ S C :=
    let ⟨S, hS⟩ := h
    ⟨S.card, S, rfl, hS⟩
  obtain ⟨S, hcard, hS⟩ := Nat.find_spec h'
  refine ⟨S, hS, fun S' hS' => ?_⟩
  rw [hcard]
  exact Nat.find_min' h' ⟨S', rfl, hS'⟩

/-- **Boundary lemma.** If `S` is a set of least size whose equations imply `C`, then the
variable of every boundary edge of `S` occurs in `C`. Otherwise take the vertex `v` of `S` at
the edge, and an assignment that falsifies `C` and satisfies the equations of `S` except at `v`;
flipping the edge repairs the equation at `v`, keeps the others, and still falsifies `C`. -/
theorem boundary_subset_vars {S : Finset W} {C : Finset (Lit E)} (hS : Implies inc χ S C)
    (hmin : ∀ S' : Finset W, Implies inc χ S' C → S.card ≤ S'.card) :
    boundary inc S ⊆ C.image Prod.fst := by
  intro e he
  unfold boundary at he
  rw [Finset.mem_filter] at he
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp he.2
  have hvmem : v ∈ S.filter fun v => e ∈ inc v := by
    rw [hv]
    exact Finset.mem_singleton_self v
  rw [Finset.mem_filter] at hvmem
  obtain ⟨hvS, hev⟩ := hvmem
  have huniq : ∀ u ∈ S, e ∈ inc u → u = v := by
    intro u hu heu
    have hmem : u ∈ S.filter fun v => e ∈ inc v := Finset.mem_filter.mpr ⟨hu, heu⟩
    rw [hv] at hmem
    exact Finset.mem_singleton.mp hmem
  have hnot : ¬ Implies inc χ (S.erase v) C := by
    intro h
    have h1 := hmin _ h
    have h2 := Finset.card_erase_lt_of_mem hvS
    omega
  obtain ⟨a, ha, haC⟩ : ∃ a : E → Bool, (∀ u ∈ S.erase v, par a (inc u) = χ u) ∧ ¬ satSet a C := by
    by_contra hall
    exact hnot fun a ha => not_not.mp fun hC => hall ⟨a, ha, hC⟩
  have hav : par a (inc v) ≠ χ v := by
    intro h
    refine haC (hS a fun u hu => ?_)
    by_cases huv : u = v
    · rw [huv]
      exact h
    · exact ha u (Finset.mem_erase.mpr ⟨huv, hu⟩)
  have hflip : ∀ u ∈ S, par (Function.update a e (!a e)) (inc u) = χ u := by
    intro u hu
    by_cases huv : u = v
    · rw [huv, par_flip_of_mem a hev]
      exact zmod2_add_one_of_ne hav
    · rw [par_update_of_notMem a _ (fun heu => huv (huniq u hu heu))]
      exact ha u (Finset.mem_erase.mpr ⟨huv, hu⟩)
  obtain ⟨l, hl, hal⟩ := hS _ hflip
  have hle : l.1 = e := by
    by_contra hne
    rw [Function.update_of_ne hne] at hal
    exact haC ⟨l, hl, hal⟩
  exact Finset.mem_image.mpr ⟨l, hl, hle⟩

/-! ## The width lower bound from expansion -/

/-- The measure of every clause derived in small width is small. Assume that every set of
vertices of size between `m` and `2 * m - 2` has more than `w` boundary edges. Then every clause
derived in width `w` is implied by the equations of fewer than `m` vertices: the measure is at
most `1` for the clauses of the formula, does not grow under weakening, is at most the sum of
the measures of the premises for a resolvent, and cannot lie between `m` and `2 * m - 2` by the
boundary lemma. -/
theorem small_of_resW {m w : ℕ} (hm : 2 ≤ m)
    (hexp : ∀ S : Finset W, m ≤ S.card → S.card ≤ 2 * m - 2 → w < (boundary inc S).card)
    {c : Finset (Lit E)} (h : ResW (tseitin inc χ) w c) :
    ∃ S : Finset W, S.card < m ∧ Implies inc χ S c := by
  induction h with
  | @ax c hc hw =>
    obtain ⟨v, hv⟩ := exists_vertex_of_mem_tseitin hc
    refine ⟨{v}, by rw [Finset.card_singleton]; omega, fun a ha => ?_⟩
    exact (satSet_toFinset a c).mpr (hv a (ha v (Finset.mem_singleton_self v)))
  | @weaken c c' _ hsub hw ih =>
    obtain ⟨S, hS, hImp⟩ := ih
    refine ⟨S, hS, fun a ha => ?_⟩
    obtain ⟨l, hl, hal⟩ := hImp a ha
    exact ⟨l, hsub hl, hal⟩
  | @res c d v _ _ hw ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, hI₁⟩ := ih₁
    obtain ⟨S₂, hS₂, hI₂⟩ := ih₂
    have hI : Implies inc χ (S₁ ∪ S₂) (c ∪ d) := by
      intro a ha
      obtain ⟨l₁, hl₁, hal₁⟩ := hI₁ a fun u hu => ha u (Finset.mem_union_left _ hu)
      obtain ⟨l₂, hl₂, hal₂⟩ := hI₂ a fun u hu => ha u (Finset.mem_union_right _ hu)
      rcases Finset.mem_insert.mp hl₁ with h₁ | h₁
      · rcases Finset.mem_insert.mp hl₂ with h₂ | h₂
        · rw [h₁] at hal₁
          rw [h₂] at hal₂
          have e₁ : a v = true := hal₁
          have e₂ : a v = false := hal₂
          rw [e₁] at e₂
          cases e₂
        · exact ⟨l₂, Finset.mem_union_right _ h₂, hal₂⟩
      · exact ⟨l₁, Finset.mem_union_left _ h₁, hal₁⟩
    obtain ⟨S, hS, hmin⟩ := exists_min_implies ⟨_, hI⟩
    have hle : S.card ≤ 2 * m - 2 := by
      have h1 := hmin _ hI
      have h2 := Finset.card_union_le S₁ S₂
      omega
    by_cases hsmall : S.card < m
    · exact ⟨S, hsmall, hS⟩
    · exfalso
      have h1 := hexp S (not_lt.mp hsmall) hle
      have h2 := Finset.card_le_card (boundary_subset_vars hS hmin)
      have h3 : ((c ∪ d).image Prod.fst).card ≤ (c ∪ d).card := Finset.card_image_le
      omega

/-- **Width lower bound from expansion** (Ben-Sasson and Wigderson). Let `2 ≤ m`. If every
nonempty set of fewer than `m` vertices has a boundary edge, and every set of vertices of size
between `m` and `2 * m - 2` has more than `w` boundary edges, then the Tseitin formula has no
resolution refutation of width `w`. -/
theorem not_resW_tseitin {m w : ℕ} (hm : 2 ≤ m)
    (hconn : ∀ S : Finset W, S.Nonempty → S.card < m → (boundary inc S).Nonempty)
    (hexp : ∀ S : Finset W, m ≤ S.card → S.card ≤ 2 * m - 2 → w < (boundary inc S).card) :
    ¬ ResW (tseitin inc χ) w ∅ := by
  intro h
  obtain ⟨S₀, hS₀, hI₀⟩ := small_of_resW hm hexp h
  obtain ⟨S, hS, hmin⟩ := exists_min_implies ⟨S₀, hI₀⟩
  have hcard : S.card < m := (hmin _ hI₀).trans_lt hS₀
  have hne : S.Nonempty := by
    apply Finset.nonempty_of_ne_empty
    rintro rfl
    exact not_satSet_empty _
      (hS (fun _ => false) fun v hv => absurd hv (Finset.notMem_empty v))
  obtain ⟨e, he⟩ := hconn S hne hcard
  have hmem := boundary_subset_vars hS hmin he
  simp at hmem

/-- **Tree-like size lower bound from expansion.** If moreover every vertex has at most `Δ`
edges and the sets of `m` to `2 * m - 2` vertices have more than `Δ + d` boundary edges, then
every tree-like resolution refutation of the Tseitin formula has at least `2 ^ (d + 1)`
leaves. -/
theorem tseitin_leaves_of_expansion {m Δ d : ℕ} (hm : 2 ≤ m) (hΔ : ∀ v, (inc v).card ≤ Δ)
    (hconn : ∀ S : Finset W, S.Nonempty → S.card < m → (boundary inc S).Nonempty)
    (hexp : ∀ S : Finset W, m ≤ S.card → S.card ≤ 2 * m - 2 → Δ + d < (boundary inc S).card)
    (t : TreeRes (tseitin inc χ) ∅) : 2 ^ (d + 1) ≤ t.leaves :=
  two_pow_succ_le_leaves (width_tseitin_le hΔ) (not_resW_tseitin hm hconn hexp) t

/-! ## Counting the clauses -/

/-- At most half of the subsets of a nonempty set have a given parity (flip one fixed
element), so a vertex of degree `δ ≥ 1` has at most `2 ^ (δ - 1)` clauses. -/
theorem card_wrongParity_le (s : Finset E) (x : ZMod 2) :
    (s.powerset.filter fun T => (T.card : ZMod 2) ≠ x).card ≤ 2 ^ (s.card - 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · have hAB := Finset.card_filter_add_card_filter_not (s := s.powerset)
      (fun T => (T.card : ZMod 2) ≠ x)
    rw [Finset.card_powerset] at hAB
    let φ : Finset E → Finset E := fun T => if e₀ ∈ T then T.erase e₀ else insert e₀ T
    have hφφ : ∀ T, φ (φ T) = T := by
      intro T
      by_cases h : e₀ ∈ T
      · simp only [φ, h, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase h]
      · simp only [φ, h, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert h]
    have hφcard : ∀ T, ((φ T).card : ZMod 2) = (T.card : ZMod 2) + 1 := by
      intro T
      by_cases h : e₀ ∈ T
      · simp only [φ, h, ↓reduceIte]
        rw [← Finset.card_erase_add_one h]
        push_cast
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · simp only [φ, h, ↓reduceIte]
        rw [Finset.card_insert_of_notMem h]
        push_cast
        rfl
    have hφsub : ∀ T, T ⊆ s → φ T ⊆ s := by
      intro T hT
      by_cases h : e₀ ∈ T
      · simp only [φ, h, ↓reduceIte]
        exact (Finset.erase_subset _ _).trans hT
      · simp only [φ, h, ↓reduceIte]
        exact Finset.insert_subset he₀ hT
    have hle : (s.powerset.filter fun T => (T.card : ZMod 2) ≠ x).card ≤
        (s.powerset.filter fun T => ¬ (T.card : ZMod 2) ≠ x).card := by
      refine Finset.card_le_card_of_injOn φ (fun T hT => ?_)
        (fun T₁ _ T₂ _ h => by rw [← hφφ T₁, h, hφφ])
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact ⟨hφsub T hT.1, by rw [hφcard, zmod2_add_one_of_ne hT.2]; exact fun h => h rfl⟩
    have hpow : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
      have hpos := Finset.card_pos.mpr ⟨e₀, he₀⟩
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- The Tseitin formula of a structure of maximum degree `Δ` has at most `2 ^ (Δ - 1)` clauses
for each vertex. -/
theorem length_tseitin_le {Δ : ℕ} (hΔ : ∀ v, (inc v).card ≤ Δ) :
    (tseitin inc χ).length ≤ Fintype.card W * 2 ^ (Δ - 1) := by
  unfold tseitin
  rw [List.length_flatMap, Finset.sum_map_toList, ← Finset.card_univ, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
  simp only [vertexClauses, List.length_map, Finset.length_toList]
  exact (card_wrongParity_le (inc v) (χ v)).trans
    (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (hΔ v) 1))

/-! ## The grid -/

/-- The vertices of the `(k + 1) × (k + 1)` grid: row and column. -/
abbrev GridVertex (k : ℕ) : Type := Fin (k + 1) × Fin (k + 1)

/-- The edges of the grid. The horizontal edge `inl (i, j)` joins `(i, j)` and `(i, j + 1)`;
the vertical edge `inr (i, j)` joins `(i, j)` and `(i + 1, j)`. -/
abbrev GridEdge (k : ℕ) : Type := (Fin (k + 1) × Fin k) ⊕ (Fin k × Fin (k + 1))

/-- The two endpoints of an edge of the grid. -/
def gridEnds (k : ℕ) : GridEdge k → GridVertex k × GridVertex k
  | .inl (i, j) => ((i, j.castSucc), (i, j.succ))
  | .inr (i, j) => ((i.castSucc, j), (i.succ, j))

/-- The edges at a vertex of the grid. -/
def gridInc (k : ℕ) (v : GridVertex k) : Finset (GridEdge k) :=
  Finset.univ.filter fun e => (gridEnds k e).1 = v ∨ (gridEnds k e).2 = v

/-- The charge that is odd exactly at the corner `(0, 0)`. -/
def gridCharge (k : ℕ) (v : GridVertex k) : ZMod 2 := if v = (0, 0) then 1 else 0

/-- The Tseitin formula of the `(k + 1) × (k + 1)` grid with one odd vertex. -/
noncomputable def gridTseitin (k : ℕ) : CNF (GridEdge k) := tseitin (gridInc k) (gridCharge k)

variable {k : ℕ}

/-- The edges at `v` are those with `v` as an endpoint. -/
theorem mem_gridInc {e : GridEdge k} {v : GridVertex k} :
    e ∈ gridInc k v ↔ (gridEnds k e).1 = v ∨ (gridEnds k e).2 = v := by
  simp [gridInc]

/-- The two endpoints of an edge are different. -/
theorem gridEnds_ne (e : GridEdge k) : (gridEnds k e).1 ≠ (gridEnds k e).2 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · intro h
    exact (Fin.castSucc_lt_succ (i := j)).ne (congrArg Prod.snd h)
  · intro h
    exact (Fin.castSucc_lt_succ (i := i)).ne (congrArg Prod.fst h)

/-- Every edge of the grid lies at exactly two vertices. -/
theorem grid_two (e : GridEdge k) :
    (Finset.univ.filter fun v => e ∈ gridInc k v).card = 2 := by
  have h : (Finset.univ.filter fun v => e ∈ gridInc k v) =
      {(gridEnds k e).1, (gridEnds k e).2} := by
    ext v
    simp [mem_gridInc, eq_comm]
  rw [h, Finset.card_pair (gridEnds_ne e)]

/-- An edge is in the boundary of `S` exactly when one of its two endpoints is in `S`. -/
theorem mem_boundary_grid {S : Finset (GridVertex k)} {e : GridEdge k} :
    e ∈ boundary (gridInc k) S ↔ ((gridEnds k e).1 ∈ S ↔ (gridEnds k e).2 ∉ S) := by
  have hne := gridEnds_ne e
  have hcard : (S.filter fun v => e ∈ gridInc k v).card =
      (if (gridEnds k e).1 ∈ S then 1 else 0) + (if (gridEnds k e).2 ∈ S then 1 else 0) := by
    have h : (S.filter fun v => e ∈ gridInc k v) =
        S.filter (Eq (gridEnds k e).1) ∪ S.filter (Eq (gridEnds k e).2) := by
      rw [← Finset.filter_or]
      exact Finset.filter_congr fun v _ => mem_gridInc
    have hdisj : Disjoint (S.filter (Eq (gridEnds k e).1)) (S.filter (Eq (gridEnds k e).2)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    rw [h, Finset.card_union_of_disjoint hdisj, Finset.filter_eq, Finset.filter_eq]
    split_ifs <;> simp
  unfold boundary
  rw [Finset.mem_filter, hcard]
  by_cases h1 : (gridEnds k e).1 ∈ S <;> by_cases h2 : (gridEnds k e).2 ∈ S <;> simp [h1, h2]

/-- Every vertex of the grid has at most four edges. -/
theorem card_gridInc_le (v : GridVertex k) : (gridInc k v).card ≤ 4 := by
  have h : (gridInc k v).card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => (e.isLeft, decide ((gridEnds k e).1 = v))) (fun _ _ => Finset.mem_univ _) ?_
    intro e₁ h₁ e₂ h₂ heq
    rw [Finset.mem_coe, mem_gridInc] at h₁ h₂
    simp only [Prod.mk.injEq, decide_eq_decide] at heq
    obtain ⟨hl, hd⟩ := heq
    rcases e₁ with ⟨i₁, j₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, j₂⟩ | ⟨i₂, j₂⟩ <;>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, Bool.false_eq_true] at hl
    · by_cases hv : (gridEnds k (Sum.inl (i₁, j₁))).1 = v
      · have hv' := hd.mp hv
        have := hv.trans hv'.symm
        simp only [gridEnds, Prod.mk.injEq] at this
        rw [this.1, Fin.castSucc_injective _ this.2]
      · have hw := h₁.resolve_left hv
        have hw' := h₂.resolve_left (fun h => hv (hd.mpr h))
        have := hw.trans hw'.symm
        simp only [gridEnds, Prod.mk.injEq] at this
        rw [this.1, Fin.succ_injective _ this.2]
    · by_cases hv : (gridEnds k (Sum.inr (i₁, j₁))).1 = v
      · have hv' := hd.mp hv
        have := hv.trans hv'.symm
        simp only [gridEnds, Prod.mk.injEq] at this
        rw [this.2, Fin.castSucc_injective _ this.1]
      · have hw := h₁.resolve_left hv
        have hw' := h₂.resolve_left (fun h => hv (hd.mpr h))
        have := hw.trans hw'.symm
        simp only [gridEnds, Prod.mk.injEq] at this
        rw [this.2, Fin.succ_injective _ this.1]
  simpa using h

/-! ## Mixed rows and columns: the boundary of a set of vertices of the grid -/

/-- A sequence of propositions that is not constant changes at some step. -/
theorem exists_step (P : Fin (k + 1) → Prop) {x y : Fin (k + 1)} (hx : P x) (hy : ¬ P y) :
    ∃ j : Fin k, ¬ (P j.castSucc ↔ P j.succ) := by
  by_contra hall
  have hall' : ∀ j : Fin k, (P j.castSucc ↔ P j.succ) :=
    fun j => not_not.mp fun h => hall ⟨j, h⟩
  have hconst : ∀ i : Fin (k + 1), P i ↔ P 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (hall' j).symm.trans ih
  exact hy ((hconst y).mpr ((hconst x).mp hx))

/-- The rows that meet both `S` and its complement. -/
def mixedRows (S : Finset (GridVertex k)) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i => (∃ j, (i, j) ∈ S) ∧ ∃ j, (i, j) ∉ S

/-- The columns that meet both `S` and its complement. -/
def mixedCols (S : Finset (GridVertex k)) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun j => (∃ i, (i, j) ∈ S) ∧ ∃ i, (i, j) ∉ S

/-- Every mixed row contains a horizontal boundary edge and every mixed column a vertical one,
so the boundary has at least as many edges as there are mixed rows and columns. -/
theorem card_mixed_le_boundary (S : Finset (GridVertex k)) :
    (mixedRows S).card + (mixedCols S).card ≤ (boundary (gridInc k) S).card := by
  let Hb : Finset (Fin (k + 1) × Fin k) :=
    Finset.univ.filter fun p => Sum.inl p ∈ boundary (gridInc k) S
  let Vb : Finset (Fin k × Fin (k + 1)) :=
    Finset.univ.filter fun p => Sum.inr p ∈ boundary (gridInc k) S
  have hsub : Hb.disjSum Vb ⊆ boundary (gridInc k) S := by
    intro e he
    rcases Finset.mem_disjSum.mp he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (Finset.mem_filter.mp hp).2
    · exact (Finset.mem_filter.mp hp).2
  have hrows : mixedRows S ⊆ Hb.image Prod.fst := by
    intro i hi
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j₀, hj₀⟩ := exists_step (fun j => (i, j) ∈ S) hj hj'
    refine Finset.mem_image.mpr ⟨(i, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [mem_boundary_grid]
    show ((i, j₀.castSucc) ∈ S ↔ (i, j₀.succ) ∉ S)
    tauto
  have hcols : mixedCols S ⊆ Vb.image Prod.snd := by
    intro j hj
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨i₀, hi₀⟩ := exists_step (fun i => (i, j) ∈ S) hi hi'
    refine Finset.mem_image.mpr ⟨(i₀, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [mem_boundary_grid]
    show ((i₀.castSucc, j) ∈ S ↔ (i₀.succ, j) ∉ S)
    tauto
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_disjSum] at h1
  have h2 := (Finset.card_le_card hrows).trans Finset.card_image_le
  have h3 := (Finset.card_le_card hcols).trans Finset.card_image_le
  omega

/-- If no row and no column lies entirely in `S`, then `S` is contained in the product of the
mixed rows and the mixed columns, so `4 * |S| ≤ (r + c) ^ 2`. -/
theorem four_mul_card_le (S : Finset (GridVertex k)) (hrow : ∀ i, ∃ j, (i, j) ∉ S)
    (hcol : ∀ j, ∃ i, (i, j) ∉ S) :
    4 * S.card ≤ ((mixedRows S).card + (mixedCols S).card) ^ 2 := by
  have hsub : S ⊆ mixedRows S ×ˢ mixedCols S := by
    rintro ⟨i, j⟩ h
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h⟩, hrow i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, h⟩, hcol j⟩⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_product] at h
  calc 4 * S.card ≤ 4 * ((mixedRows S).card * (mixedCols S).card) := Nat.mul_le_mul_left 4 h
    _ = 4 * (mixedRows S).card * (mixedCols S).card := by ring
    _ ≤ ((mixedRows S).card + (mixedCols S).card) ^ 2 := four_mul_le_sq_add _ _

/-- A set and its complement have the same mixed rows. -/
theorem mixedRows_compl (S : Finset (GridVertex k)) : mixedRows Sᶜ = mixedRows S := by
  ext i
  simp only [mixedRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
  exact and_comm

/-- A set and its complement have the same mixed columns. -/
theorem mixedCols_compl (S : Finset (GridVertex k)) : mixedCols Sᶜ = mixedCols S := by
  ext j
  simp only [mixedCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
  exact and_comm

/-- The number of vertices of the grid. -/
theorem card_gridVertex (k : ℕ) : Fintype.card (GridVertex k) = (k + 1) ^ 2 := by
  simp [sq]

/-- A set that contains between a quarter and three quarters of the vertices of the
`(k + 1) × (k + 1)` grid has at least `k + 1` mixed rows and columns. -/
theorem le_card_mixed (S : Finset (GridVertex k)) (h1 : (k + 1) ^ 2 ≤ 4 * S.card)
    (h2 : 4 * S.card ≤ 3 * (k + 1) ^ 2) :
    k + 1 ≤ (mixedRows S).card + (mixedCols S).card := by
  have hsq : ∀ x : ℕ, (k + 1) ^ 2 ≤ x ^ 2 → k + 1 ≤ x := by
    intro x hx
    by_contra hlt
    exact absurd hx (not_le.mpr (Nat.pow_lt_pow_left (not_le.mp hlt) (by norm_num)))
  have hfull : ∀ {P : Fin (k + 1) → Fin (k + 1) → Prop},
      (¬ ∀ i, ∃ j, ¬ P i j) → ∃ i, ∀ j, P i j := by
    intro P h
    by_contra hno
    exact h fun i => by_contra fun hi => hno ⟨i, fun j => by_contra fun hj => hi ⟨j, hj⟩⟩
  by_cases hrow : ∀ i, ∃ j, (i, j) ∉ S
  · by_cases hcol : ∀ j, ∃ i, (i, j) ∉ S
    · exact hsq _ (h1.trans (four_mul_card_le S hrow hcol))
    · obtain ⟨j₀, hj₀⟩ := hfull (P := fun j i => (i, j) ∈ S) hcol
      have hall : mixedRows S = Finset.univ := Finset.eq_univ_of_forall fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₀, hj₀ i⟩, hrow i⟩
      rw [hall, Finset.card_univ, Fintype.card_fin]
      exact Nat.le_add_right _ _
  · obtain ⟨i₀, hi₀⟩ := hfull (P := fun i j => (i, j) ∈ S) hrow
    by_cases hcol : ∀ j, ∃ i, (i, j) ∉ S
    · have hall : mixedCols S = Finset.univ := Finset.eq_univ_of_forall fun j =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, hi₀ j⟩, hcol j⟩
      rw [hall, Finset.card_univ, Fintype.card_fin]
      exact Nat.le_add_left _ _
    · obtain ⟨j₀, hj₀⟩ := hfull (P := fun j i => (i, j) ∈ S) hcol
      have hc := four_mul_card_le Sᶜ
        (fun i => ⟨j₀, by rw [Finset.mem_compl, not_not]; exact hj₀ i⟩)
        (fun j => ⟨i₀, by rw [Finset.mem_compl, not_not]; exact hi₀ j⟩)
      rw [mixedRows_compl, mixedCols_compl, Finset.card_compl, card_gridVertex] at hc
      have hS : S.card ≤ (k + 1) ^ 2 := by
        rw [← card_gridVertex]
        exact Finset.card_le_univ S
      refine hsq _ (le_trans ?_ hc)
      obtain ⟨N, hN⟩ : ∃ N, N = (k + 1) ^ 2 := ⟨_, rfl⟩
      rw [← hN] at h2 hS ⊢
      omega

/-- **Isoperimetric inequality for the grid.** A set that contains between a quarter and three
quarters of the vertices of the `(k + 1) × (k + 1)` grid has at least `k + 1` boundary edges. -/
theorem grid_isoperimetric (S : Finset (GridVertex k)) (h1 : (k + 1) ^ 2 ≤ 4 * S.card)
    (h2 : 4 * S.card ≤ 3 * (k + 1) ^ 2) : k + 1 ≤ (boundary (gridInc k) S).card :=
  (le_card_mixed S h1 h2).trans (card_mixed_le_boundary S)

/-- **The grid is connected**: a nonempty set of vertices that is not everything has a boundary
edge. -/
theorem grid_boundary_nonempty (S : Finset (GridVertex k)) (hne : S.Nonempty)
    (hne' : S ≠ Finset.univ) : (boundary (gridInc k) S).Nonempty := by
  rw [← Finset.card_pos]
  refine lt_of_lt_of_le ?_ (card_mixed_le_boundary S)
  by_contra hzero
  have hR : mixedRows S = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  have hC : mixedCols S = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  obtain ⟨⟨i, j⟩, hij⟩ := hne
  obtain ⟨⟨i', j'⟩, hij'⟩ : ∃ v, v ∉ S := by
    by_contra hall
    exact hne' (Finset.eq_univ_of_forall fun v => by_contra fun hv => hall ⟨v, hv⟩)
  have h1 : (i, j') ∈ S := by
    by_contra hnot
    have hmem : i ∈ mixedRows S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩, ⟨j', hnot⟩⟩
    rw [hR] at hmem
    exact Finset.notMem_empty _ hmem
  have hmem : j' ∈ mixedCols S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, h1⟩, ⟨i', hij'⟩⟩
  rw [hC] at hmem
  exact Finset.notMem_empty _ hmem

/-! ## The lower bounds for the grid -/

/-- **Width lower bound for the grid.** For `k ≥ 2`, the Tseitin formula of the
`(k + 1) × (k + 1)` grid, with any charges, has no resolution refutation of width `k`. -/
theorem grid_not_resW (hk : 2 ≤ k) (χ : GridVertex k → ZMod 2) :
    ¬ ResW (tseitin (gridInc k) χ) k ∅ := by
  obtain ⟨N, hN⟩ : ∃ N, N = (k + 1) ^ 2 := ⟨_, rfl⟩
  have hN9 : 9 ≤ N := by
    rw [hN]
    exact Nat.pow_le_pow_left (by omega : 3 ≤ k + 1) 2
  have hcardW : Fintype.card (GridVertex k) = N := by rw [hN, card_gridVertex]
  refine not_resW_tseitin (m := (N + 3) / 4) (by omega) (fun S hne hlt => ?_)
    (fun S hlo hhi => ?_)
  · refine grid_boundary_nonempty S hne fun hS => ?_
    rw [hS, Finset.card_univ, hcardW] at hlt
    omega
  · have h := grid_isoperimetric S (by rw [← hN]; omega) (by rw [← hN]; omega)
    omega

/-- The clauses of the grid formula have width at most `4`. -/
theorem width_gridTseitin : ∀ c ∈ gridTseitin k, width c ≤ 4 :=
  width_tseitin_le card_gridInc_le

/-- The grid formula is unsatisfiable. -/
theorem gridTseitin_unsat (k : ℕ) : ¬ Satisfiable (gridTseitin k) :=
  tseitin_unsat grid_two (by simp [gridCharge])

/-- The grid formula has tree-like resolution refutations. -/
theorem gridTseitin_refutable (k : ℕ) : ∃ s, TreeRefutes (gridTseitin k) s :=
  (unsat_iff_exists_treeRefutes _).mp (gridTseitin_unsat k)

/-- **Exponential lower bound for tree-like resolution.** Every tree-like resolution refutation
of the Tseitin formula of the `(k + 1) × (k + 1)` grid has at least `2 ^ (k - 3)` leaves. -/
theorem gridTseitin_leaves (t : TreeRes (gridTseitin k) ∅) : 2 ^ (k - 3) ≤ t.leaves := by
  by_cases hk : k ≤ 3
  · have h0 : k - 3 = 0 := by omega
    rw [h0, pow_zero]
    exact t.leaves_pos
  · have hno : ¬ ResW (gridTseitin k) (4 + (k - 4)) ∅ := by
      have e : 4 + (k - 4) = k := by omega
      rw [e]
      exact grid_not_resW (by omega) _
    have h := two_pow_succ_le_leaves width_gridTseitin hno t
    have e : k - 4 + 1 = k - 3 := by omega
    rw [e] at h
    exact h

/-- The same bound for the number of nodes of the refutation tree. -/
theorem gridTseitin_size (t : TreeRes (gridTseitin k) ∅) : 2 ^ (k - 3) ≤ t.size :=
  (gridTseitin_leaves t).trans t.leaves_le_size

/-- The same bound for the least number of leaves. -/
theorem two_pow_le_minLeaves_grid (k : ℕ) : 2 ^ (k - 3) ≤ minLeaves (gridTseitin k) := by
  obtain ⟨t, ht⟩ := treeRefutes_minLeaves (gridTseitin_unsat k)
  exact (gridTseitin_leaves t).trans ht

/-- The least width of a refutation of the grid formula is more than `k`. -/
theorem lt_minWidth_grid (hk : 2 ≤ k) : k < minWidth (gridTseitin k) := by
  by_contra hle
  exact grid_not_resW hk _ ((resW_minWidth (gridTseitin_unsat k)).mono (not_lt.mp hle))

/-- The grid formula has `2 * k * (k + 1)` variables. -/
theorem card_gridEdge (k : ℕ) : Fintype.card (GridEdge k) = 2 * k * (k + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The grid formula has at most `8 * (k + 1) ^ 2` clauses. -/
theorem length_gridTseitin_le (k : ℕ) : (gridTseitin k).length ≤ 8 * (k + 1) ^ 2 := by
  have h := length_tseitin_le (χ := gridCharge k) (card_gridInc_le (k := k))
  rw [card_gridVertex] at h
  calc (gridTseitin k).length ≤ (k + 1) ^ 2 * 2 ^ (4 - 1) := h
    _ = 8 * (k + 1) ^ 2 := by ring

end PvsNP.TseitinFormula
