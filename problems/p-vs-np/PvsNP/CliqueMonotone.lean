import Mathlib
import PvsNP.MonotoneSwitch

/-!
# Razborov's theorem: the clique function needs superpolynomially many monotone gates

The variables are the unordered pairs of vertices of a graph on `Fin n`, so an input is a set
`x : Finset (Sym2 (Fin n))` of edges. `clique k x` holds when `x` contains all pairs of
different vertices of some set of `k` vertices. This is a monotone function in NP: the set of
vertices is the witness. The loops `s(a, a)` are dummy variables. `clique` never looks at
them, so a bound for circuits over all of `Sym2 (Fin n)` is also a bound for circuits that
read the proper edges only.

* `no_cover` (counting lemma B): if `clique k` implies `D ∨ (some variable of I is true)` for
  a DNF `D` with monomials of `r + 1` edges, then
  `n.choose k ≤ |D| * (n - (v + 1)).choose (k - (v + 1)) + |I| * (n - 2).choose (k - 2)`,
  for every `v` with `v.choose 2 ≤ r`.
* `no_cnf`, `pow_le_card_of_cnf`, `no_cnf'` (counting lemma A): if a CNF `C` with clauses of
  `s + 1` edges implies `clique k`, then `(k - 1) ^ (w + 1) ≤ |C|`, for every `w` with
  `(2 * w).choose 2 ≤ s`. Equivalently `(k - 1) ^ n ≤ |C| * (k - 1) ^ (n - (w + 1))`.
* `clique_criterion`: a monotone circuit with `t` gates for `clique k` on `n` vertices has,
  for all `r, s ≥ 1` and all such `v`, `w`, either `(k - 1) ^ (w + 1) ≤ t * r ^ (s + 1)` or
  `n.choose k ≤ t * s ^ (r + 1) * (n - (v + 1)).choose (k - (v + 1)) +
  s * (n - 2).choose (k - 2)`.
* `clique_lower_bound`: if `k > (8 * m ^ 2) ^ (8 * m)` and `n ≥ k ^ 2`, every monotone
  circuit for `clique k` on `n` vertices has at least `(k - 1) ^ m` gates.
* `clique_superpolynomial`: on `n = k ^ 2` vertices every monotone circuit for `clique k` has
  at least `n ^ d` gates as soon as `k > (128 * d ^ 2) ^ (32 * d)`. So no polynomial in `n`
  bounds the monotone circuit size of the clique function. The exponent `d` that the theorem
  allows grows like `log n / log log n`.
* `clique_upper`, `clique_bounds`: the clique function does have a monotone circuit, with at
  most `n.choose k * (k.choose 2 + 1)` gates, so the lower bounds are not vacuous.

The proof applies `criterion` from `MonotoneSwitch.lean` and refutes both alternatives by
counting. The positive test graphs are the complete graphs on `k` vertices. A monomial with
`r + 1` edges touches more than `v` vertices, so it lies in few of them, and so does a single
edge. The negative test graphs are the complete multipartite graphs `multi h` of the
colourings `h : Fin n → Fin (k - 1)`, with all loops added. They have no `k`-clique. A clause
is false on `multi h` only if all its edges are monochromatic under `h`. A greedy argument
(`exists_free_set`) finds, among the `u` vertices of the clause, at least `u / 2` vertices
whose colour is forced by the colours of the other vertices, so few colourings do this
(`card_mono_le`).

What is not proved. The bound has the form `n ^ (c * log n / log log n)`. This is a little
weaker than Razborov's original `n ^ (c * log n)` and much weaker than the bound
`n ^ (c * √k)` of Alon and Boppana, which is exponential in a power of `n` for large `k`.
The loss comes from `criterion`, which measures monomials and clauses by their number of
edges: `r + 1` edges need only span about `√(2 * r)` vertices. The constants are not
optimised either. A function that depends on `N` variables needs `N - 1` gates anyway, and
`n ^ d` is above the number `n.choose 2` of edge variables only for `d ≥ 2`, that is for
`k > 512 ^ 64`. The theorems are asymptotic statements.

This is a lower bound for monotone circuits only. For monotone functions, circuits with
negations can be much smaller than monotone circuits, even exponentially smaller, so it says
nothing about `P` versus `NP`.
-/

namespace PvsNP.Clique

open Finset PvsNP.Monotone

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The clique function and its test graphs -/

/-- `clique k x`: the graph on `Fin n` with edge set `x` has a clique on `k` vertices. The
loop variables `s(a, a)` are not looked at. -/
def clique (k : ℕ) (x : Finset (Sym2 (Fin n))) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a, b) ∈ x

/-- The complete graph on the vertex set `S`: all pairs of two different vertices of `S`. -/
def complete (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => ¬ e.IsDiag ∧ ∀ a ∈ e, a ∈ S

/-- The complete multipartite graph of the colouring `h` (the pairs that get two different
colours), together with all loops. -/
def multi {c : ℕ} (h : Fin n → Fin c) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => e.IsDiag ∨ ¬ (e.map h).IsDiag

/-- The vertices that lie on some edge of `q`. -/
def verts (q : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun a => ∃ e ∈ q, a ∈ e

theorem mem_complete (S : Finset (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ complete S ↔ ¬ e.IsDiag ∧ ∀ a ∈ e, a ∈ S := by
  simp [complete]

theorem mk_mem_complete (S : Finset (Fin n)) (a b : Fin n) :
    s(a, b) ∈ complete S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  simp [complete]

theorem mem_multi {c : ℕ} (h : Fin n → Fin c) (e : Sym2 (Fin n)) :
    e ∈ multi h ↔ e.IsDiag ∨ ¬ (e.map h).IsDiag := by
  simp [multi]

theorem mk_mem_multi {c : ℕ} (h : Fin n → Fin c) (a b : Fin n) :
    s(a, b) ∈ multi h ↔ a = b ∨ h a ≠ h b := by
  simp [multi]

theorem mem_verts (q : Finset (Sym2 (Fin n))) (a : Fin n) :
    a ∈ verts q ↔ ∃ e ∈ q, a ∈ e := by
  simp [verts]

/-- A complete graph on `k` vertices has a `k`-clique. -/
theorem clique_complete {k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    clique k (complete S) :=
  ⟨S, hS, fun a ha b hb hab => (mk_mem_complete S a b).mpr ⟨hab, ha, hb⟩⟩

/-- The clique function is monotone. -/
theorem clique_mono {k : ℕ} {x y : Finset (Sym2 (Fin n))} (hxy : x ⊆ y) (hx : clique k x) :
    clique k y := by
  obtain ⟨S, hS, h⟩ := hx
  exact ⟨S, hS, fun a ha b hb hab => hxy (h a ha b hb hab)⟩

/-- The clique function is the DNF with one monomial for every set of `k` vertices. -/
theorem clique_eq_dnf (k : ℕ) : (clique k : Finset (Sym2 (Fin n)) → Prop) =
    dnf ((powersetCard k (univ : Finset (Fin n))).image complete) := by
  funext x
  apply propext
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨complete S, mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩, rfl⟩,
      fun e he => ?_⟩
    induction e using Sym2.inductionOn with
    | mk a b =>
      obtain ⟨hab, ha, hb⟩ := (mk_mem_complete S a b).mp he
      exact h a ha b hb hab
  · rintro ⟨A, hA, hAx⟩
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    exact clique_mono hAx (clique_complete S (mem_powersetCard.mp hS).2)

/-- A graph that is properly coloured with fewer than `k` colours has no `k`-clique. The
loops in `multi h` do not matter. -/
theorem not_clique_multi {c k : ℕ} (hc : c < k) (h : Fin n → Fin c) :
    ¬ clique k (multi h) := by
  rintro ⟨S, hS, hall⟩
  have hinj : Set.InjOn h (S : Set (Fin n)) := by
    intro a ha b hb hab
    by_contra hne
    rcases (mk_mem_multi h a b).mp (hall a (mem_coe.mp ha) b (mem_coe.mp hb) hne) with h1 | h1
    · exact hne h1
    · exact h1 hab
  have hle := card_le_card_of_injOn h (fun _ _ => mem_univ _) hinj
  rw [hS, card_univ, Fintype.card_fin] at hle
  omega

/-- A set of edges without loops lies inside the complete graph on its vertices. -/
theorem subset_complete_verts (q : Finset (Sym2 (Fin n))) (hq : ∀ e ∈ q, ¬ e.IsDiag) :
    q ⊆ complete (verts q) := fun e he =>
  (mem_complete _ e).mpr ⟨hq e he, fun a ha => (mem_verts q a).mpr ⟨e, he, ha⟩⟩

/-- The complete graph on `u` vertices has at most `u.choose 2` edges. -/
theorem card_complete_le (U : Finset (Fin n)) : (complete U).card ≤ U.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  refine card_le_card fun e he => ?_
  induction e using Sym2.inductionOn with
  | mk a b =>
    obtain ⟨hab, ha, hb⟩ := (mk_mem_complete U a b).mp he
    exact mem_image.mpr ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩

/-- A set of edges without loops on `u` vertices has at most `u.choose 2` edges. -/
theorem card_le_choose_verts (q : Finset (Sym2 (Fin n))) (hq : ∀ e ∈ q, ¬ e.IsDiag) :
    q.card ≤ (verts q).card.choose 2 :=
  (card_le_card (subset_complete_verts q hq)).trans (card_complete_le _)

/-! ### Positive inputs: the complete graphs on `k` vertices -/

/-- At most `(n - u).choose (k - u)` sets of `k` vertices contain `u` given vertices. -/
theorem card_supersets_le (k : ℕ) (U : Finset (Fin n)) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun S => U ⊆ S).card ≤
      (n - U.card).choose (k - U.card) := by
  calc ((powersetCard k (univ : Finset (Fin n))).filter fun S => U ⊆ S).card
      ≤ (powersetCard (k - U.card) Uᶜ).card := by
        refine card_le_card_of_injOn (fun S => S \ U) ?_ ?_
        · intro S hS
          obtain ⟨hS1, hS2⟩ := mem_filter.mp (mem_coe.mp hS)
          refine mem_coe.mpr (mem_powersetCard.mpr ⟨fun a ha => ?_, ?_⟩)
          · exact mem_compl.mpr (mem_sdiff.mp ha).2
          · rw [card_sdiff_of_subset hS2, (mem_powersetCard.mp hS1).2]
        · intro S hS S' hS' heq
          have h1 := (mem_filter.mp (mem_coe.mp hS)).2
          have h2 := (mem_filter.mp (mem_coe.mp hS')).2
          have heq' : S \ U = S' \ U := heq
          rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq']
    _ = (n - U.card).choose (k - U.card) := by
        rw [card_powersetCard, card_compl, Fintype.card_fin]

/-- A monomial with `r + 1` edges touches more than `v` vertices if `v.choose 2 ≤ r`, so it
lies in at most `(n - (v + 1)).choose (k - (v + 1))` complete graphs on `k` vertices. -/
theorem card_monomial_le {r v : ℕ} (k : ℕ) (hv : v.choose 2 ≤ r) (M : Finset (Sym2 (Fin n)))
    (hM : M.card = r + 1) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun S => M ⊆ complete S).card ≤
      (n - (v + 1)).choose (k - (v + 1)) := by
  rcases ((powersetCard k (univ : Finset (Fin n))).filter
    fun S => M ⊆ complete S).eq_empty_or_nonempty with he | ⟨S₀, hS₀⟩
  · rw [he]
    simp
  · have hS₀' : M ⊆ complete S₀ := (mem_filter.mp hS₀).2
    have hloop : ∀ e ∈ M, ¬ e.IsDiag := fun e he => ((mem_complete S₀ e).mp (hS₀' he)).1
    have hcard : v + 1 ≤ (verts M).card := by
      by_contra hlt
      have h1 : (verts M).card ≤ v := by omega
      have h2 := card_le_choose_verts M hloop
      have h3 := Nat.choose_le_choose 2 h1
      omega
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq hcard
    calc ((powersetCard k (univ : Finset (Fin n))).filter fun S => M ⊆ complete S).card
        ≤ ((powersetCard k (univ : Finset (Fin n))).filter fun S => U ⊆ S).card := by
          refine card_le_card fun S hS => ?_
          obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
          refine mem_filter.mpr ⟨hS1, fun a ha => ?_⟩
          obtain ⟨e, he, hae⟩ := (mem_verts M a).mp (hU ha)
          exact ((mem_complete S e).mp (hS2 he)).2 a hae
      _ ≤ (n - U.card).choose (k - U.card) := card_supersets_le k U
      _ = (n - (v + 1)).choose (k - (v + 1)) := by rw [hUc]

/-- A single edge variable lies in at most `(n - 2).choose (k - 2)` complete graphs on `k`
vertices. -/
theorem card_edge_le (k : ℕ) (e : Sym2 (Fin n)) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun S => e ∈ complete S).card ≤
      (n - 2).choose (k - 2) := by
  induction e using Sym2.inductionOn with
  | mk a b =>
    by_cases hab : a = b
    · have he : ((powersetCard k (univ : Finset (Fin n))).filter
          fun S => s(a, b) ∈ complete S) = ∅ :=
        filter_eq_empty_iff.mpr fun S _ hS => ((mk_mem_complete S a b).mp hS).1 hab
      rw [he]
      simp
    · calc ((powersetCard k (univ : Finset (Fin n))).filter fun S => s(a, b) ∈ complete S).card
          ≤ ((powersetCard k (univ : Finset (Fin n))).filter fun S => {a, b} ⊆ S).card := by
            refine card_le_card fun S hS => ?_
            obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
            obtain ⟨-, ha, hb⟩ := (mk_mem_complete S a b).mp hS2
            refine mem_filter.mpr ⟨hS1, fun x hx => ?_⟩
            rcases mem_insert.mp hx with hx | hx
            · rw [hx]
              exact ha
            · rw [mem_singleton.mp hx]
              exact hb
        _ ≤ (n - ({a, b} : Finset (Fin n)).card).choose (k - ({a, b} : Finset (Fin n)).card) :=
            card_supersets_le k _
        _ = (n - 2).choose (k - 2) := by rw [card_pair hab]

/-- **Counting lemma (B).** If the clique function implies a DNF `D` with monomials of
`r + 1` edges or one of the variables in `I`, then `D` and `I` are large: the complete graphs
on `k` vertices must all be covered. Here `v` is any number with `v.choose 2 ≤ r`, so that
`r + 1` edges touch at least `v + 1` vertices. -/
theorem no_cover {r v k : ℕ} (hv : v.choose 2 ≤ r) (D : Finset (Finset (Sym2 (Fin n))))
    (hD : ∀ A ∈ D, A.card = r + 1) (I : Finset (Sym2 (Fin n)))
    (h : ∀ x : Finset (Sym2 (Fin n)), clique k x → dnf D x ∨ ¬ Disjoint I x) :
    n.choose k ≤ D.card * (n - (v + 1)).choose (k - (v + 1)) +
      I.card * (n - 2).choose (k - 2) := by
  have hsub : powersetCard k (univ : Finset (Fin n)) ⊆
      (D.biUnion fun M => (powersetCard k univ).filter fun S => M ⊆ complete S) ∪
        (I.biUnion fun e => (powersetCard k univ).filter fun S => e ∈ complete S) := by
    intro S hS
    rcases h (complete S) (clique_complete S (mem_powersetCard.mp hS).2) with
      ⟨M, hM, hMS⟩ | hI
    · exact mem_union_left _ (mem_biUnion.mpr ⟨M, hM, mem_filter.mpr ⟨hS, hMS⟩⟩)
    · obtain ⟨e, heI, heS⟩ := not_disjoint_iff.mp hI
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, heI, mem_filter.mpr ⟨hS, heS⟩⟩)
  have h1 : (D.biUnion fun M =>
      (powersetCard k (univ : Finset (Fin n))).filter fun S => M ⊆ complete S).card ≤
      D.card * (n - (v + 1)).choose (k - (v + 1)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ M ∈ D, ((powersetCard k (univ : Finset (Fin n))).filter
            fun S => M ⊆ complete S).card
        ≤ ∑ _M ∈ D, (n - (v + 1)).choose (k - (v + 1)) :=
          sum_le_sum fun M hM => card_monomial_le k hv M (hD M hM)
      _ = D.card * (n - (v + 1)).choose (k - (v + 1)) := by rw [sum_const, smul_eq_mul]
  have h2 : (I.biUnion fun e =>
      (powersetCard k (univ : Finset (Fin n))).filter fun S => e ∈ complete S).card ≤
      I.card * (n - 2).choose (k - 2) := by
    refine card_biUnion_le.trans ?_
    calc ∑ e ∈ I, ((powersetCard k (univ : Finset (Fin n))).filter
            fun S => e ∈ complete S).card
        ≤ ∑ _e ∈ I, (n - 2).choose (k - 2) := sum_le_sum fun e _ => card_edge_le k e
      _ = I.card * (n - 2).choose (k - 2) := by rw [sum_const, smul_eq_mul]
  calc n.choose k = (powersetCard k (univ : Finset (Fin n))).card := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ _ := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))

/-! ### Negative inputs: complete multipartite graphs -/

/-- All edges of `q` are monochromatic under the colouring `h`. -/
def Mono {β : Type} (h : Fin n → β) (q : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ q, (e.map h).IsDiag

theorem verts_insert (a b : Fin n) (q : Finset (Sym2 (Fin n))) :
    verts (insert s(a, b) q) = insert a (insert b (verts q)) := by
  ext x
  simp only [mem_verts, mem_insert, exists_eq_or_imp, Sym2.mem_iff]
  tauto

/-- One step of the greedy argument: a new edge `s(a, b)` whose endpoint `a` is not on the
earlier edges makes the colour of `a` depend on the colour of `b`. -/
theorem free_step {β : Type} (q : Finset (Sym2 (Fin n))) (T : Finset (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (ha : a ∉ verts q) (hT1 : T ⊆ verts q) (hT2 : (verts q).card ≤ 2 * T.card)
    (hT3 : ∀ h h' : Fin n → β, Mono h q → Mono h' q → (∀ x, x ∉ T → h x = h' x) →
      h = h') :
    insert a T ⊆ verts (insert s(a, b) q) ∧
      (verts (insert s(a, b) q)).card ≤ 2 * (insert a T).card ∧
      ∀ h h' : Fin n → β, Mono h (insert s(a, b) q) → Mono h' (insert s(a, b) q) →
        (∀ x, x ∉ insert a T → h x = h' x) → h = h' := by
  have haT : a ∉ T := fun h => ha (hT1 h)
  refine ⟨?_, ?_, ?_⟩
  · rw [verts_insert]
    exact insert_subset_insert a (hT1.trans (subset_insert b _))
  · rw [verts_insert, card_insert_of_notMem haT]
    have h1 := card_insert_le a (insert b (verts q))
    have h2 := card_insert_le b (verts q)
    omega
  · intro h h' hm hm' hag
    have e1 : h a = h b := by
      have h0 := hm _ (mem_insert_self _ _)
      rwa [Sym2.map_mk, Sym2.mk_isDiag_iff] at h0
    have e2 : h' a = h' b := by
      have h0 := hm' _ (mem_insert_self _ _)
      rwa [Sym2.map_mk, Sym2.mk_isDiag_iff] at h0
    have hq1 : Mono h q := fun e he => hm e (mem_insert_of_mem he)
    have hq2 : Mono h' q := fun e he => hm' e (mem_insert_of_mem he)
    have hg : Mono (Function.update h a (h' a)) q := by
      intro e he
      have e3 : e.map (Function.update h a (h' a)) = e.map h :=
        Sym2.map_congr rfl fun x hx => Function.update_of_ne
          (fun hxa : x = a => ha ((mem_verts q a).mpr ⟨e, he, hxa ▸ hx⟩)) _ _
      rw [e3]
      exact hq1 e he
    have hgh : Function.update h a (h' a) = h' := by
      refine hT3 _ h' hg hq2 fun x hx => ?_
      by_cases hxa : x = a
      · rw [hxa, Function.update_self]
      · rw [Function.update_of_ne hxa]
        exact hag x fun hx' => (mem_insert.mp hx').elim hxa hx
    have e4 : h b = h' b := by
      rw [← hgh, Function.update_of_ne (Ne.symm hab)]
    funext x
    by_cases hxa : x = a
    · rw [hxa, e1, e2, e4]
    · rw [← hgh, Function.update_of_ne hxa]

/-- **The greedy argument.** For a set `q` of edges without loops there is a set `T` of at
least half of the vertices of `q` such that a colouring that makes all edges of `q`
monochromatic is determined by its values outside `T`. -/
theorem exists_free_set {β : Type} (q : Finset (Sym2 (Fin n))) (hq : ∀ e ∈ q, ¬ e.IsDiag) :
    ∃ T : Finset (Fin n), T ⊆ verts q ∧ (verts q).card ≤ 2 * T.card ∧
      ∀ h h' : Fin n → β, Mono h q → Mono h' q → (∀ x, x ∉ T → h x = h' x) →
        h = h' := by
  induction q using Finset.induction_on with
  | empty =>
    refine ⟨∅, empty_subset _, ?_, fun h h' _ _ hag => funext fun x => hag x (notMem_empty x)⟩
    simp [verts]
  | insert e q he ih =>
    obtain ⟨T, hT1, hT2, hT3⟩ := ih fun e' he' => hq e' (mem_insert_of_mem he')
    obtain ⟨a, b, rfl⟩ : ∃ a b, s(a, b) = e := Sym2.inductionOn e fun a b => ⟨a, b, rfl⟩
    have hab : a ≠ b := fun h => hq _ (mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr h)
    by_cases ha : a ∈ verts q
    · by_cases hb : b ∈ verts q
      · refine ⟨T, ?_, ?_, fun h h' hm hm' hag => hT3 h h'
          (fun e he => hm e (mem_insert_of_mem he)) (fun e he => hm' e (mem_insert_of_mem he))
          hag⟩
        · rw [verts_insert]
          exact hT1.trans ((subset_insert b _).trans (subset_insert a _))
        · rw [verts_insert, insert_eq_of_mem hb, insert_eq_of_mem ha]
          exact hT2
      · rw [Sym2.eq_swap]
        exact ⟨insert b T, free_step q T b a (Ne.symm hab) hb hT1 hT2 hT3⟩
    · exact ⟨insert a T, free_step q T a b hab ha hT1 hT2 hT3⟩

/-- A clause is false on `multi h` exactly when it has no loops and all its edges are
monochromatic. -/
theorem disjoint_multi_iff {c : ℕ} (q : Finset (Sym2 (Fin n))) (h : Fin n → Fin c) :
    Disjoint q (multi h) ↔ (∀ e ∈ q, ¬ e.IsDiag) ∧ Mono h q := by
  rw [disjoint_left]
  constructor
  · intro hd
    refine ⟨fun e he hdiag => hd he ((mem_multi h e).mpr (Or.inl hdiag)), fun e he => ?_⟩
    by_contra hnd
    exact hd he ((mem_multi h e).mpr (Or.inr hnd))
  · rintro ⟨h1, h2⟩ e he hmem
    rcases (mem_multi h e).mp hmem with h3 | h3
    · exact h1 e he h3
    · exact h3 (h2 e he)

/-- A clause with `s + 1` edges is false on few of the graphs `multi h`: if
`(2 * w).choose 2 ≤ s`, on at most a `c ^ (-(w + 1))` fraction of them. -/
theorem card_mono_le {c w s : ℕ} (hw : (2 * w).choose 2 ≤ s) (q : Finset (Sym2 (Fin n)))
    (hq : q.card = s + 1) :
    (univ.filter fun h : Fin n → Fin c => Disjoint q (multi h)).card * c ^ (w + 1) ≤ c ^ n := by
  rcases (univ.filter fun h : Fin n → Fin c => Disjoint q (multi h)).eq_empty_or_nonempty
    with he | ⟨h₀, hh₀⟩
  · rw [he]
    simp
  · have hloop : ∀ e ∈ q, ¬ e.IsDiag :=
      ((disjoint_multi_iff q h₀).mp (mem_filter.mp hh₀).2).1
    obtain ⟨T, -, hT2, hT3⟩ := exists_free_set (β := Fin c) q hloop
    have hcard : 2 * w + 1 ≤ (verts q).card := by
      by_contra hlt
      have h1 : (verts q).card ≤ 2 * w := by omega
      have h2 := card_le_choose_verts q hloop
      have h3 := Nat.choose_le_choose 2 h1
      omega
    have hTw : w + 1 ≤ T.card := by omega
    have hTn : T.card ≤ n := by
      have h0 := card_le_univ T
      rwa [Fintype.card_fin] at h0
    have hcount : (univ.filter fun h : Fin n → Fin c => Disjoint q (multi h)).card ≤
        c ^ (n - T.card) := by
      calc (univ.filter fun h : Fin n → Fin c => Disjoint q (multi h)).card
          ≤ (univ : Finset (↥Tᶜ → Fin c)).card := by
            refine card_le_card_of_injOn (fun h a => h a.1) (fun _ _ => mem_coe.mpr (mem_univ _))
              ?_
            intro h hh h' hh' heq
            have hm := ((disjoint_multi_iff q h).mp (mem_filter.mp (mem_coe.mp hh)).2).2
            have hm' := ((disjoint_multi_iff q h').mp (mem_filter.mp (mem_coe.mp hh')).2).2
            exact hT3 h h' hm hm' fun a ha => congrFun heq ⟨a, mem_compl.mpr ha⟩
        _ = c ^ (n - T.card) := by
            rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin,
              Fintype.card_fin]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · calc (univ.filter fun h : Fin n → Fin c => Disjoint q (multi h)).card * c ^ (w + 1)
          ≤ c ^ (n - T.card) * c ^ T.card :=
            Nat.mul_le_mul hcount (Nat.pow_le_pow_right hc hTw)
        _ = c ^ n := by rw [← pow_add, Nat.sub_add_cancel hTn]

/-- **Counting lemma (A).** A CNF with clauses of `s + 1` edges that implies the clique
function must be false on every graph `multi h` with fewer than `k` colours, so it has many
clauses. Here `w` is any number with `(2 * w).choose 2 ≤ s`. -/
theorem no_cnf {c k w s : ℕ} (hc : c < k) (hw : (2 * w).choose 2 ≤ s)
    (C : Finset (Finset (Sym2 (Fin n)))) (hC : ∀ A ∈ C, A.card = s + 1)
    (h : ∀ x : Finset (Sym2 (Fin n)), cnf C x → clique k x) :
    c ^ n * c ^ (w + 1) ≤ C.card * c ^ n := by
  have hsub : (univ : Finset (Fin n → Fin c)) ⊆
      C.biUnion fun q => univ.filter fun g : Fin n → Fin c => Disjoint q (multi g) := by
    intro g _
    have hg : ¬ cnf C (multi g) := fun hcnf => not_clique_multi hc g (h _ hcnf)
    unfold cnf at hg
    push Not at hg
    obtain ⟨q, hq, hdisj⟩ := hg
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨mem_univ _, hdisj⟩⟩
  calc c ^ n * c ^ (w + 1) = (univ : Finset (Fin n → Fin c)).card * c ^ (w + 1) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ (∑ q ∈ C, (univ.filter fun g : Fin n → Fin c => Disjoint q (multi g)).card) *
          c ^ (w + 1) := Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ q ∈ C, (univ.filter fun g : Fin n → Fin c => Disjoint q (multi g)).card *
          c ^ (w + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _q ∈ C, c ^ n := sum_le_sum fun q hq => card_mono_le hw q (hC q hq)
    _ = C.card * c ^ n := by rw [sum_const, smul_eq_mul]

/-- Counting lemma (A) with `k - 1` colours, after cancelling `(k - 1) ^ n`. -/
theorem pow_le_card_of_cnf {k w s : ℕ} (hk : 2 ≤ k) (hw : (2 * w).choose 2 ≤ s)
    (C : Finset (Finset (Sym2 (Fin n)))) (hC : ∀ A ∈ C, A.card = s + 1)
    (h : ∀ x : Finset (Sym2 (Fin n)), cnf C x → clique k x) :
    (k - 1) ^ (w + 1) ≤ C.card := by
  have h0 := no_cnf (c := k - 1) (by omega) hw C hC h
  rw [Nat.mul_comm C.card] at h0
  exact Nat.le_of_mul_le_mul_left h0 (pow_pos (by omega) n)

/-- Counting lemma (A) in the form `(k - 1) ^ n ≤ |C| * (k - 1) ^ (n - ρ)` with
`ρ = w + 1`. -/
theorem no_cnf' {k w s : ℕ} (hk : 2 ≤ k) (hw : (2 * w).choose 2 ≤ s)
    (C : Finset (Finset (Sym2 (Fin n)))) (hC : ∀ A ∈ C, A.card = s + 1)
    (h : ∀ x : Finset (Sym2 (Fin n)), cnf C x → clique k x) :
    (k - 1) ^ n ≤ C.card * (k - 1) ^ (n - (w + 1)) := by
  have h0 := pow_le_card_of_cnf hk hw C hC h
  have hpos : 0 < k - 1 := by omega
  rcases Nat.lt_or_ge n (w + 1) with hlt | hge
  · have e : n - (w + 1) = 0 := by omega
    rw [e, pow_zero, Nat.mul_one]
    exact (Nat.pow_le_pow_right hpos hlt.le).trans h0
  · calc (k - 1) ^ n = (k - 1) ^ (w + 1) * (k - 1) ^ (n - (w + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hge]
      _ ≤ C.card * (k - 1) ^ (n - (w + 1)) := Nat.mul_le_mul_right _ h0

/-! ### The lower bound -/

/-- **The parametric lower bound.** A monotone circuit with `t` gates for the `k`-clique
function on `n` vertices satisfies one of two inequalities, for all `r, s ≥ 1` and all `v`,
`w` with `v.choose 2 ≤ r` and `(2 * w).choose 2 ≤ s`. -/
theorem clique_criterion {k r s v w t : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hv : v.choose 2 ≤ r) (hw : (2 * w).choose 2 ≤ s)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hf : clique k ∈ L) :
    (k - 1) ^ (w + 1) ≤ t * r ^ (s + 1) ∨
      n.choose k ≤ t * s ^ (r + 1) * (n - (v + 1)).choose (k - (v + 1)) +
        s * (n - 2).choose (k - 2) := by
  rcases criterion r s hr hs hL hf with ⟨C, hC, hCc, hCf⟩ | ⟨D, hD, hDc, I, hI, hDf⟩
  · exact Or.inl ((pow_le_card_of_cnf hk hw C hC hCf).trans hCc)
  · exact Or.inr ((no_cover hv D hD I hDf).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hDc) (Nat.mul_le_mul_right _ hI)))

/-! ### Arithmetic and explicit parameters -/

theorem choose_mul_pow_le (q : ℕ) : ∀ j n k : ℕ, (k + j) * q ≤ n + j →
    n.choose k * q ^ j ≤ (n + j).choose (k + j) := by
  intro j
  induction j with
  | zero =>
    intro n k _
    simp
  | succ j ih =>
    intro n k h
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have h1 : (k + j) * q ≤ n + j := by
        have e : (k + (j + 1)) * q = (k + j) * q + q := by ring
        omega
      have h2 := ih n k h1
      have h3 := Nat.add_one_mul_choose_eq (n + j) (k + j)
      have h4 : n.choose k * q ^ (j + 1) * (k + j + 1) ≤
          (n + j + 1).choose (k + j + 1) * (k + j + 1) := by
        calc n.choose k * q ^ (j + 1) * (k + j + 1)
            = n.choose k * q ^ j * ((k + (j + 1)) * q) := by ring
          _ ≤ (n + j).choose (k + j) * (n + (j + 1)) := Nat.mul_le_mul h2 h
          _ = (n + j + 1).choose (k + j + 1) * (k + j + 1) := by
              rw [← h3]
              ring
      exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos _)

/-- If `k * q ≤ n`, the sets of `k` vertices through `j` given vertices are at most a
`q ^ (-j)` fraction of all sets of `k` vertices. -/
theorem choose_sub_mul_pow_le {n k j q : ℕ} (hj : j ≤ k) (hk : k ≤ n) (hq : k * q ≤ n) :
    (n - j).choose (k - j) * q ^ j ≤ n.choose k := by
  have h := choose_mul_pow_le q j (n - j) (k - j) (by
    rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel (hj.trans hk)]
    exact hq)
  rwa [Nat.sub_add_cancel hj, Nat.sub_add_cancel (hj.trans hk)] at h

theorem choose_two_le (m : ℕ) : (4 * m).choose 2 ≤ 8 * m ^ 2 := by
  rw [Nat.choose_two_right]
  refine Nat.div_le_of_le_mul ?_
  calc 4 * m * (4 * m - 1) ≤ 4 * m * (4 * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 * (8 * m ^ 2) := by ring

/-- **Razborov's theorem, explicit form.** If `k > (8 * m ^ 2) ^ (8 * m)` and `n ≥ k ^ 2`,
every monotone circuit for the `k`-clique function on `n` vertices has at least
`(k - 1) ^ m` gates. -/
theorem clique_lower_bound {m k t : ℕ} (hm : 1 ≤ m) (hk : (8 * m ^ 2) ^ (8 * m) < k)
    (hn : k ^ 2 ≤ n) {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L)
    (hf : clique k ∈ L) : (k - 1) ^ m ≤ t := by
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  have hexp' : 8 * m ^ 2 + 2 ≤ 8 * m * (m + 1) := by nlinarith
  have hv : (4 * m).choose 2 ≤ 8 * m ^ 2 := choose_two_le m
  obtain ⟨a, ha⟩ : ∃ a, a = 8 * m ^ 2 := ⟨_, rfl⟩
  rw [← ha] at hk hexp' hv
  have ha8 : 8 ≤ a := by omega
  have ham : 4 * m + 1 ≤ a := by omega
  have haB : a ≤ a ^ (8 * m) := Nat.le_self_pow (by omega) a
  have hR : a ^ (a + 2) ≤ (a ^ (8 * m)) ^ (m + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hexp'
  have hw : (2 * (2 * m)).choose 2 ≤ a := by
    have e : 2 * (2 * m) = 4 * m := by ring
    rw [e]
    exact hv
  rcases clique_criterion (v := 4 * m) (w := 2 * m) (by omega) (by omega) (by omega) hv hw
    hL hf with hA | hB
  · -- a small CNF below the clique function
    obtain ⟨K, hK⟩ : ∃ K, K = k - 1 := ⟨_, rfl⟩
    rw [← hK] at hA ⊢
    have hBK : a ^ (8 * m) ≤ K := by omega
    have hKpos : 0 < K := by omega
    have h1 : a ^ (a + 1) ≤ K ^ (m + 1) :=
      calc a ^ (a + 1) ≤ a ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (a ^ (8 * m)) ^ (m + 1) := hR
        _ ≤ K ^ (m + 1) := Nat.pow_le_pow_left hBK _
    have h2 : K ^ m * K ^ (m + 1) ≤ t * K ^ (m + 1) :=
      calc K ^ m * K ^ (m + 1) = K ^ (2 * m + 1) := by
            rw [← pow_add]
            congr 1
            omega
        _ ≤ t * a ^ (a + 1) := hA
        _ ≤ t * K ^ (m + 1) := Nat.mul_le_mul_left _ h1
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos hKpos _)
  · -- a small DNF above the clique function
    have hkk : k * k ≤ n := by
      rw [← sq]
      exact hn
    have hkn : k ≤ n := le_trans (Nat.le_mul_self k) hkk
    have hP1 := choose_sub_mul_pow_le (j := 4 * m + 1) (by omega) hkn hkk
    have hP2 := choose_sub_mul_pow_le (j := 2) (by omega) hkn hkk
    have hNpos : 0 < n.choose k := Nat.choose_pos hkn
    obtain ⟨N, hN⟩ : ∃ N, N = n.choose k := ⟨_, rfl⟩
    obtain ⟨P₁, hP₁⟩ : ∃ P, P = (n - (4 * m + 1)).choose (k - (4 * m + 1)) := ⟨_, rfl⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P, P = (n - 2).choose (k - 2) := ⟨_, rfl⟩
    obtain ⟨R, hR'⟩ : ∃ R, R = a ^ (a + 1) := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = k ^ (4 * m - 1) := ⟨_, rfl⟩
    rw [← hN, ← hP₁, ← hP₂, ← hR'] at hB
    rw [← hN, ← hP₁] at hP1
    rw [← hN, ← hP₂] at hP2
    rw [← hN] at hNpos
    have e1 : k ^ (4 * m + 1) = k ^ 2 * X := by
      rw [hX, ← pow_add]
      congr 1
      omega
    rw [e1] at hP1
    have h1 : N * (k ^ 2 * X) ≤ N * (t * R + a * X) := by
      calc N * (k ^ 2 * X) ≤ (t * R * P₁ + a * P₂) * (k ^ 2 * X) := Nat.mul_le_mul_right _ hB
        _ = t * R * (P₁ * (k ^ 2 * X)) + a * X * (P₂ * k ^ 2) := by ring
        _ ≤ t * R * N + a * X * N :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hP1) (Nat.mul_le_mul_left _ hP2)
        _ = N * (t * R + a * X) := by ring
    have h2 : k ^ 2 * X ≤ t * R + a * X := Nat.le_of_mul_le_mul_left h1 hNpos
    have h3 : 2 * a ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : 2 * (a * X) ≤ k ^ 2 * X := by
      calc 2 * (a * X) = 2 * a * X := by ring
        _ ≤ k ^ 2 * X := Nat.mul_le_mul_right _ h3
    have h5 : k ^ 2 * X ≤ t * (2 * R) := by linarith
    have h6 : 2 * R ≤ k ^ (m + 1) := by
      calc 2 * R ≤ a * a ^ (a + 1) := by
            rw [hR']
            exact Nat.mul_le_mul_right _ (by omega)
        _ = a ^ (a + 2) := by ring
        _ ≤ (a ^ (8 * m)) ^ (m + 1) := hR
        _ ≤ k ^ (m + 1) := Nat.pow_le_pow_left hk.le _
    have h7 : k ^ (3 * m) * k ^ (m + 1) ≤ t * k ^ (m + 1) := by
      calc k ^ (3 * m) * k ^ (m + 1) = k ^ 2 * X := by
            rw [hX, ← pow_add, ← pow_add]
            congr 1
            omega
        _ ≤ t * (2 * R) := h5
        _ ≤ t * k ^ (m + 1) := Nat.mul_le_mul_left _ h6
    have h8 : k ^ (3 * m) ≤ t := Nat.le_of_mul_le_mul_right h7 (pow_pos (by omega) _)
    calc (k - 1) ^ m ≤ k ^ m := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ ≤ k ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ t := h8

/-- **The bound is superpolynomial.** On `n = k ^ 2` vertices, every monotone circuit for the
`k`-clique function has at least `n ^ d` gates as soon as `k > (128 * d ^ 2) ^ (32 * d)`. -/
theorem clique_superpolynomial {d k t : ℕ} (hd : 1 ≤ d) (hk : (128 * d ^ 2) ^ (32 * d) < k)
    {L : List (Finset (Sym2 (Fin (k ^ 2))) → Prop)} (hL : MProg t L) (hf : clique k ∈ L) :
    (k ^ 2) ^ d ≤ t := by
  have e1 : 8 * (4 * d) ^ 2 = 128 * d ^ 2 := by ring
  have e2 : 8 * (4 * d) = 32 * d := by ring
  have h := clique_lower_bound (m := 4 * d) (by omega)
    (by
      rw [e1, e2]
      exact hk) le_rfl hL hf
  have hpos : 1 ≤ (128 * d ^ 2) ^ (32 * d) := Nat.one_le_pow _ _ (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = k - 1 := ⟨_, rfl⟩
  rw [← hK] at h
  have hK1 : k = K + 1 := by omega
  have hK2 : 128 ≤ K := by
    have h0 : 128 * d ^ 2 ≤ (128 * d ^ 2) ^ (32 * d) := Nat.le_self_pow (by omega) _
    have h1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
    omega
  have h2 : K + 1 ≤ K ^ 2 := by nlinarith
  calc (k ^ 2) ^ d = ((K + 1) ^ 2) ^ d := by rw [hK1]
    _ ≤ ((K ^ 2) ^ 2) ^ d := Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 2) d
    _ = K ^ (4 * d) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ t := h

/-! ### The clique function has a monotone circuit

So the hypotheses `MProg t L` and `clique k ∈ L` of the lower bounds can be met. The three
private lemmas are the usual DNF circuit. -/

private theorem mprog_append {V : Type} {t₁ t₂ : ℕ} {L₁ L₂ : List (Finset V → Prop)}
    (h₁ : MProg t₁ L₁) (h₂ : MProg t₂ L₂) : MProg (t₁ + t₂) (L₁ ++ L₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | var i _ ih => exact MProg.var i ih
  | tt _ ih => exact MProg.tt ih
  | ff _ ih => exact MProg.ff ih
  | @and t L g h _ hg hh ih =>
    have h3 := MProg.and ih (List.mem_append_left L₂ hg) (List.mem_append_left L₂ hh)
    rw [Nat.add_right_comm] at h3
    exact h3
  | @or t L g h _ hg hh ih =>
    have h3 := MProg.or ih (List.mem_append_left L₂ hg) (List.mem_append_left L₂ hh)
    rw [Nat.add_right_comm] at h3
    exact h3

private theorem exists_mprog_monomial {V : Type} [DecidableEq V] (A : Finset V) :
    ∃ (t : ℕ) (L : List (Finset V → Prop)), MProg t L ∧ (fun x => A ⊆ x) ∈ L ∧ t ≤ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, [fun _ => True], MProg.tt MProg.nil, ?_, Nat.zero_le _⟩
    have he : (fun x : Finset V => (∅ : Finset V) ⊆ x) = fun _ => True :=
      funext fun x => propext ⟨fun _ => trivial, fun _ => empty_subset x⟩
    rw [he]
    exact List.mem_cons.mpr (Or.inl rfl)
  | insert a A ha ih =>
    obtain ⟨t, L, hL, hmem, ht⟩ := ih
    have h1 : MProg t ((fun x => a ∈ x) :: L) := MProg.var a hL
    have h2 := MProg.and (g := fun x => a ∈ x) (h := fun x => A ⊆ x) h1
      (List.mem_cons.mpr (Or.inl rfl)) (List.mem_cons_of_mem _ hmem)
    refine ⟨t + 1, _, h2, ?_, ?_⟩
    · have he : (fun x : Finset V => insert a A ⊆ x) = fun x => a ∈ x ∧ A ⊆ x :=
        funext fun x => propext insert_subset_iff
      rw [he]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [card_insert_of_notMem ha]
      omega

private theorem exists_mprog_dnf {V : Type} [DecidableEq V] (𝒜 : Finset (Finset V)) :
    ∃ (t : ℕ) (L : List (Finset V → Prop)), MProg t L ∧ dnf 𝒜 ∈ L ∧
      t ≤ ∑ A ∈ 𝒜, (A.card + 1) := by
  induction 𝒜 using Finset.induction_on with
  | empty =>
    refine ⟨0, [fun _ => False], MProg.ff MProg.nil, ?_, Nat.zero_le _⟩
    have he : dnf (∅ : Finset (Finset V)) = fun _ => False :=
      funext fun x => propext ⟨fun h => by
        obtain ⟨A, hA, -⟩ := h
        exact absurd hA (notMem_empty A), False.elim⟩
    rw [he]
    exact List.mem_cons.mpr (Or.inl rfl)
  | insert A 𝒜 hA ih =>
    obtain ⟨t, L, hL, hmem, ht⟩ := ih
    obtain ⟨t', L', hL', hmem', ht'⟩ := exists_mprog_monomial A
    have h1 := mprog_append hL' hL
    have h2 := MProg.or (g := fun x => A ⊆ x) (h := dnf 𝒜) h1
      (List.mem_append_left _ hmem') (List.mem_append_right _ hmem)
    refine ⟨t' + t + 1, _, h2, ?_, ?_⟩
    · have he : dnf (insert A 𝒜) = fun x => A ⊆ x ∨ dnf 𝒜 x := by
        funext x
        apply propext
        unfold dnf
        constructor
        · rintro ⟨B, hB, hBx⟩
          rcases mem_insert.mp hB with hBA | hB
          · rw [hBA] at hBx
            exact Or.inl hBx
          · exact Or.inr ⟨B, hB, hBx⟩
        · rintro (h | ⟨B, hB, hBx⟩)
          · exact ⟨A, mem_insert_self _ _, h⟩
          · exact ⟨B, mem_insert_of_mem hB, hBx⟩
      rw [he]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [sum_insert hA]
      omega

/-- The clique function has a monotone circuit with at most `n.choose k * (k.choose 2 + 1)`
gates: an OR over all sets of `k` vertices of the AND of their edges. -/
theorem clique_upper (k : ℕ) : ∃ (t : ℕ) (L : List (Finset (Sym2 (Fin n)) → Prop)),
    MProg t L ∧ clique k ∈ L ∧ t ≤ n.choose k * (k.choose 2 + 1) := by
  obtain ⟨t, L, hL, hmem, ht⟩ :=
    exists_mprog_dnf ((powersetCard k (univ : Finset (Fin n))).image complete)
  refine ⟨t, L, hL, ?_, ht.trans ?_⟩
  · rw [clique_eq_dnf]
    exact hmem
  · calc ∑ A ∈ (powersetCard k (univ : Finset (Fin n))).image complete, (A.card + 1)
        ≤ ∑ _A ∈ (powersetCard k (univ : Finset (Fin n))).image complete, (k.choose 2 + 1) :=
          sum_le_sum fun A hA => by
            obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
            have h0 := card_complete_le S
            rw [(mem_powersetCard.mp hS).2] at h0
            omega
      _ = ((powersetCard k (univ : Finset (Fin n))).image complete).card * (k.choose 2 + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ n.choose k * (k.choose 2 + 1) := by
          refine Nat.mul_le_mul_right _ (card_image_le.trans ?_)
          rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- The lower bound is not vacuous: under the hypotheses of `clique_lower_bound` there are
monotone circuits for the clique function, and the size of the smallest one lies between
`(k - 1) ^ m` and `n.choose k * (k.choose 2 + 1)`. -/
theorem clique_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : (8 * m ^ 2) ^ (8 * m) < k)
    (hn : k ^ 2 ≤ n) : ∃ (t : ℕ) (L : List (Finset (Sym2 (Fin n)) → Prop)),
    MProg t L ∧ clique k ∈ L ∧ (k - 1) ^ m ≤ t ∧ t ≤ n.choose k * (k.choose 2 + 1) := by
  obtain ⟨t, L, hL, hmem, ht⟩ := clique_upper (n := n) k
  exact ⟨t, L, hL, hmem, clique_lower_bound hm hk hn hL hmem, ht⟩

end PvsNP.Clique
