import Mathlib

/-!
# The black pebble game

The black pebble game on a finite DAG models the space (number of registers) needed by a
straight-line, i.e. oblivious, computation: a pebble on a vertex is a register holding the
value computed at that vertex.

## The game (`DAG`, `Move`, `IsPebbling`, `Pebbles`, `peb`)

A `DAG` is given by predecessor sets `pred` and a rank `rk` that strictly increases along
edges. A configuration is a `Finset` of pebbled vertices. A legal `Move` places a pebble on a
vertex all of whose predecessors are pebbled (sources can always be pebbled) or removes a
pebble. There are NO sliding moves: a pebble cannot be moved from a predecessor to its
successor in one step, so placing a pebble on a vertex with two pebbled predecessors needs a
third pebble. `IsPebbling G s t l` says that the list `l` of configurations, started from the
empty one, is a sequence of legal moves with at most `s` pebbles at all times that puts a
pebble on `t`; `peb G t` is the least such `s`.

* `pebbles_iff`: the list formulation agrees with reachability (`ReachFrom`).
* `peb_le_card`: `peb G t ≤ card V` (pebble in order of rank, never removing).
* `peb_le_iff`, `one_le_peb`, `peb_source`.

## General bounds

* `peb_le_of_indeg`: if every in-degree is at most `m + 1` then `peb G t ≤ m * rk t + 2`
  (depth-first pebbling, by induction on the rank with a frozen set of pebbles).
* `lt_peb_of_branching`, `succ_lt_peb_of_branching`: the path-blocking argument for an
  abstract family of paths with the `Branching` property: the first time a placement blocks
  all paths, the blocked path had `h` pairwise (off the path) disjoint branches, each of
  which carries its own pebble; hence `h < peb`, and `h + 1 < peb` when the target has a
  predecessor on every path (this second step uses that there are no sliding moves).

## Pyramids (Cook 1974) and complete binary trees

* `peb_pyramid_le`, `lt_peb_pyramid`: `h + 1 ≤ peb (pyramid h) (apex h) ≤ h + 2`.
* `peb_pyramid`: `peb (pyramid h) (apex h) = h + 2` for `1 ≤ h`; `peb_pyramid_zero`: it is
  `1` for `h = 0`.
* `card_pyrV`, `peb_pyramid_sq`: the pyramid has `n = (h + 1) (h + 2) / 2` vertices and
  `2 n ≤ peb ^ 2 ≤ 4 n`, so the pebbling price is `Θ(√n)`.
* `peb_tree`: the complete binary tree of height `h ≥ 1` (leaves are the sources) has
  pebbling price exactly `h + 2`; `peb_tree_zero`.

## Meaning: registers (`SLP`, `RMove`, `IsEvaluation`)

A straight-line program `SLP G α` attaches an operation to every vertex; `SLP.val` is the
value it computes. A register machine stores values of vertices (`RMove`): it may compute
the value at `v` from stored values of all predecessors of `v`, or erase a value.

* `IsPebbling.isEvaluation`, `IsEvaluation.isPebbling`, `pebbles_iff_exists_isEvaluation`:
  pebblings with `s` pebbles and evaluations with `s` registers are the same thing.
* `IsEvaluation.correct`: every value stored during an evaluation is the correct one.

## What is NOT proved here

* The Hopcroft–Paul–Valiant theorem (every DAG with `n` vertices and in-degree at most 2 can
  be pebbled with `O(n / log n)` pebbles) is not formalized in this file.
* The consequence `TIME(t) ⊆ SPACE(t / log t)` for Turing machines needs that theorem plus a
  simulation of machines and is not formalized.
* Pebbling bounds are about space in oblivious straight-line computation only. Nothing here
  says anything about P versus NP.
-/

namespace PvsNP.Pebbling

open Relation

/-! ## The game -/

/-- A directed acyclic graph, given by the set of predecessors of every vertex. It is acyclic
because a rank strictly increases along every edge. Vertices without predecessors are the
sources. -/
structure DAG (V : Type) where
  /-- the predecessors (in-neighbours) of a vertex -/
  pred : V → Finset V
  /-- a rank that strictly increases along every edge -/
  rk : V → ℕ
  /-- acyclicity -/
  rk_lt : ∀ v, ∀ u ∈ pred v, rk u < rk v

variable {V : Type} [DecidableEq V]

/-- A legal move of the black pebble game on configurations (sets of pebbled vertices): place
a pebble on `v` when all predecessors of `v` carry pebbles (so a source can always be
pebbled), or remove a pebble. There are no sliding moves. -/
inductive Move (G : DAG V) : Finset V → Finset V → Prop
  /-- place a pebble on `v` -/
  | place (C : Finset V) (v : V) (h : G.pred v ⊆ C) : Move G C (insert v C)
  /-- remove the pebble from `v` -/
  | remove (C : Finset V) (v : V) : Move G C (C.erase v)

/-- A legal move after which at most `s` pebbles are on the graph. -/
def Step (G : DAG V) (s : ℕ) (C C' : Finset V) : Prop := Move G C C' ∧ C'.card ≤ s

/-- `ReachFrom G s C D`: from configuration `C` one can reach `D` by legal moves, never
having more than `s` pebbles on the graph after a move. -/
def ReachFrom (G : DAG V) (s : ℕ) (C D : Finset V) : Prop := ReflTransGen (Step G s) C D

/-- A pebbling of the target `t` with space `s`, as the list `l` of configurations after the
initial empty one: consecutive configurations are related by legal moves, every
configuration has at most `s` pebbles, and some configuration has a pebble on `t`. -/
def IsPebbling (G : DAG V) (s : ℕ) (t : V) (l : List (Finset V)) : Prop :=
  List.IsChain (Move G) (∅ :: l) ∧ (∀ C ∈ l, C.card ≤ s) ∧ ∃ C ∈ l, t ∈ C

/-- The target `t` can be pebbled with `s` pebbles. -/
def Pebbles (G : DAG V) (s : ℕ) (t : V) : Prop := ∃ l, IsPebbling G s t l

/-- The pebbling price of `t`: the least number of pebbles with which `t` can be pebbled. -/
noncomputable def peb (G : DAG V) (t : V) : ℕ := sInf {s | Pebbles G s t}

variable {G : DAG V} {s s' : ℕ} {C D E : Finset V} {t v : V}

theorem ReachFrom.mono (h : s ≤ s') (hr : ReachFrom G s C D) : ReachFrom G s' C D := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, hstep.2.trans h⟩

theorem ReachFrom.trans (h1 : ReachFrom G s C D) (h2 : ReachFrom G s D E) :
    ReachFrom G s C E :=
  ReflTransGen.trans h1 h2

theorem ReachFrom.card_le (hr : ReachFrom G s C D) (hC : C.card ≤ s) : D.card ≤ s := by
  induction hr with
  | refl => exact hC
  | tail _ hstep _ => exact hstep.2

theorem reachFrom_place (hv : G.pred v ⊆ C) (hs : (insert v C).card ≤ s) :
    ReachFrom G s C (insert v C) :=
  ReflTransGen.single ⟨Move.place C v hv, hs⟩

/-- Pebbles can be removed at any time. -/
theorem reachFrom_sdiff (hC : C.card ≤ s) (K : Finset V) : ReachFrom G s C (C \ K) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.sdiff_empty]
    exact ReflTransGen.refl
  | insert v K hv ih =>
    have e : C \ insert v K = (C \ K).erase v := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [e]
    refine ih.tail ⟨Move.remove _ v, ?_⟩
    exact (Finset.card_le_card ((Finset.erase_subset _ _).trans Finset.sdiff_subset)).trans hC

theorem reachFrom_subset (hC : C.card ≤ s) (hD : D ⊆ C) : ReachFrom G s C D := by
  have h := reachFrom_sdiff (G := G) hC (C \ D)
  rwa [Finset.sdiff_sdiff_eq_self hD] at h

theorem reachFrom_of_isChain (G : DAG V) (s : ℕ) :
    ∀ (l : List (Finset V)) (A : Finset V), List.IsChain (Move G) (A :: l) →
      (∀ C ∈ l, C.card ≤ s) → ∀ C ∈ l, ReachFrom G s A C := by
  intro l
  induction l with
  | nil =>
    intro A _ _ C hC
    simp at hC
  | cons B l ih =>
    intro A hch hsp C hC
    rw [List.isChain_cons_cons] at hch
    have hstep : ReachFrom G s A B :=
      ReflTransGen.single ⟨hch.1, hsp B List.mem_cons_self⟩
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact hstep
    · exact hstep.trans (ih B hch.2 (fun D hD => hsp D (List.mem_cons_of_mem _ hD)) C hC')

theorem exists_isChain_of_reachFrom {A : Finset V} (h : ReachFrom G s A C) :
    ∃ l, List.IsChain (Move G) (A :: l) ∧ (∀ D ∈ l, D.card ≤ s) ∧ (A = C ∨ C ∈ l) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.isChain_singleton _, by simp, Or.inl rfl⟩
  | @head A B h' _ ih =>
    obtain ⟨l, hl, hsp, hC⟩ := ih
    refine ⟨B :: l, List.isChain_cons_cons.mpr ⟨h'.1, hl⟩, ?_, Or.inr ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact h'.2
      · exact hsp D hD
    · rcases hC with rfl | hC
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hC

/-- Pebbling `t` with `s` pebbles means reaching, from the empty configuration, a
configuration that contains `t`. -/
theorem pebbles_iff : Pebbles G s t ↔ ∃ C, ReachFrom G s ∅ C ∧ t ∈ C := by
  constructor
  · rintro ⟨l, hch, hsp, C, hC, ht⟩
    exact ⟨C, reachFrom_of_isChain G s l ∅ hch hsp C hC, ht⟩
  · rintro ⟨C, hr, ht⟩
    obtain ⟨l, hl, hsp, hC⟩ := exists_isChain_of_reachFrom hr
    rcases hC with rfl | hC
    · simp at ht
    · exact ⟨l, hl, hsp, C, hC, ht⟩

theorem Pebbles.mono (h : s ≤ s') (hp : Pebbles G s t) : Pebbles G s' t := by
  obtain ⟨l, hch, hsp, ht⟩ := hp
  exact ⟨l, hch, fun C hC => (hsp C hC).trans h, ht⟩

/-- Every set of vertices closed under predecessors can be pebbled without removing a pebble,
in order of rank. -/
theorem reachFrom_of_downClosed [Fintype V] (G : DAG V) :
    ∀ (m : ℕ) (D : Finset V), D.card = m → (∀ v ∈ D, G.pred v ⊆ D) →
      ReachFrom G (Fintype.card V) ∅ D := by
  intro m
  induction m with
  | zero =>
    intro D hD _
    rw [Finset.card_eq_zero.mp hD]
    exact ReflTransGen.refl
  | succ m ih =>
    intro D hD hcl
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvD, hmax⟩ := Finset.exists_max_image D G.rk hne
    have hv_notin : ∀ u ∈ D, v ∉ G.pred u := fun u hu hvu => by
      have h1 := G.rk_lt u v hvu
      have h2 := hmax u hu
      omega
    have hcl' : ∀ u ∈ D.erase v, G.pred u ⊆ D.erase v := fun u hu w hw => by
      have huD := Finset.mem_of_mem_erase hu
      exact Finset.mem_erase.mpr
        ⟨fun hwv : w = v => hv_notin u huD (hwv ▸ hw), hcl u huD hw⟩
    have hr := ih (D.erase v) (by rw [Finset.card_erase_of_mem hvD]; omega) hcl'
    have hpred : G.pred v ⊆ D.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun hwv : w = v => hv_notin v hvD (hwv ▸ hw), hcl v hvD hw⟩
    have h2 := hr.tail ⟨Move.place _ v hpred, by
      rw [Finset.insert_erase hvD]
      exact Finset.card_le_univ D⟩
    rwa [Finset.insert_erase hvD] at h2

/-- Every vertex can be pebbled with as many pebbles as there are vertices. -/
theorem pebbles_card [Fintype V] (G : DAG V) (t : V) : Pebbles G (Fintype.card V) t :=
  pebbles_iff.mpr ⟨Finset.univ,
    reachFrom_of_downClosed G _ Finset.univ rfl (fun _ _ => Finset.subset_univ _),
    Finset.mem_univ t⟩

/-- The minimum in the definition of `peb` is attained. -/
theorem pebbles_peb [Fintype V] (G : DAG V) (t : V) : Pebbles G (peb G t) t := by
  have h : sInf {s | Pebbles G s t} ∈ {s | Pebbles G s t} :=
    Nat.sInf_mem ⟨_, pebbles_card G t⟩
  exact h

theorem peb_le (h : Pebbles G s t) : peb G t ≤ s := Nat.sInf_le h

theorem peb_le_iff [Fintype V] : peb G t ≤ s ↔ Pebbles G s t :=
  ⟨fun h => (pebbles_peb G t).mono h, peb_le⟩

theorem lt_peb_iff [Fintype V] : s < peb G t ↔ ¬ Pebbles G s t := by
  rw [← not_le, peb_le_iff]

/-- The pebbling price is at most the number of vertices. -/
theorem peb_le_card [Fintype V] (G : DAG V) (t : V) : peb G t ≤ Fintype.card V :=
  peb_le (pebbles_card G t)

/-- At least one pebble is needed. -/
theorem one_le_peb [Fintype V] (G : DAG V) (t : V) : 1 ≤ peb G t := by
  rw [Nat.succ_le_iff, lt_peb_iff, pebbles_iff]
  rintro ⟨C, hr, ht⟩
  have h0 := hr.card_le (by simp)
  rw [Nat.le_zero, Finset.card_eq_zero] at h0
  rw [h0] at ht
  simp at ht

/-! ## Depth-first pebbling: an upper bound from depth and in-degree -/

/-- Depth-first pebbling. If every vertex has at most `m + 1` predecessors, a vertex of rank
at most `r` can be pebbled, while keeping an arbitrary set `K` of pebbles in place, with
`m * r + 2` additional pebbles. -/
theorem reachFrom_insert_of_indeg (G : DAG V) (m : ℕ)
    (hdeg : ∀ v, (G.pred v).card ≤ m + 1) :
    ∀ (r : ℕ) (v : V), G.rk v ≤ r → ∀ K : Finset V,
      ReachFrom G (K.card + (m * r + 2)) K (insert v K) := by
  intro r
  induction r with
  | zero =>
    intro v hv K
    have hpred : G.pred v = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
      have := G.rk_lt v u hu
      omega
    refine reachFrom_place (by rw [hpred]; exact Finset.empty_subset _) ?_
    have := Finset.card_insert_le v K
    omega
  | succ r ih =>
    intro v hv K
    have hmul : m * (r + 1) = m * r + m := Nat.mul_succ m r
    -- pebble the predecessors one after the other, keeping the earlier ones
    have hsub : ∀ S : Finset V, S ⊆ G.pred v →
        ReachFrom G (K.card + (S.card - 1) + (m * r + 2)) K (K ∪ S) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.union_empty]
        exact ReflTransGen.refl
      | insert a S ha ihS =>
        intro hS
        have h1 := ihS ((Finset.subset_insert a S).trans hS)
        have hra : G.rk a ≤ r := by
          have := G.rk_lt v a (hS (Finset.mem_insert_self a S))
          omega
        have h2 := ih a hra (K ∪ S)
        have hcard : (K ∪ S).card ≤ K.card + S.card := Finset.card_union_le K S
        have hins : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
        rw [Finset.union_insert]
        exact (h1.mono (by omega)).trans (h2.mono (by omega))
    have h1 := hsub (G.pred v) (Finset.Subset.refl _)
    have hd := hdeg v
    have hcard : (K ∪ G.pred v).card ≤ K.card + (G.pred v).card :=
      Finset.card_union_le K (G.pred v)
    have hins : (insert v (K ∪ G.pred v)).card ≤ (K ∪ G.pred v).card + 1 :=
      Finset.card_insert_le _ _
    have hmr : 0 ≤ m * r := Nat.zero_le _
    have hbig : (insert v (K ∪ G.pred v)).card ≤ K.card + (m * (r + 1) + 2) := by omega
    have h2 : ReachFrom G (K.card + (m * (r + 1) + 2)) (K ∪ G.pred v)
        (insert v (K ∪ G.pred v)) :=
      reachFrom_place Finset.subset_union_right hbig
    have h3 : ReachFrom G (K.card + (m * (r + 1) + 2)) (insert v (K ∪ G.pred v))
        (insert v K) :=
      reachFrom_subset hbig (Finset.insert_subset_insert v Finset.subset_union_left)
    exact ((h1.mono (by omega)).trans h2).trans h3

/-- **Depth-first upper bound.** If every vertex has at most `m + 1` predecessors, then
`peb G t ≤ m * rk t + 2`. For in-degree at most 2 this is `rk t + 2`. -/
theorem peb_le_of_indeg [Fintype V] (G : DAG V) (m : ℕ)
    (hdeg : ∀ v, (G.pred v).card ≤ m + 1) (t : V) : peb G t ≤ m * G.rk t + 2 := by
  apply peb_le
  rw [pebbles_iff]
  have h := reachFrom_insert_of_indeg G m hdeg (G.rk t) t le_rfl ∅
  rw [Finset.card_empty, Nat.zero_add] at h
  exact ⟨_, h, Finset.mem_insert_self t ∅⟩

/-! ## Path blocking: a lower bound -/

section Blocking

variable {ι : Type}

/-- The path `p` carries no pebble of the configuration `C`. Paths are given abstractly by a
relation `on p v` (the vertex `v` lies on the path `p`). -/
def OpenPath (on : ι → V → Prop) (C : Finset V) (p : ι) : Prop := ∀ u ∈ C, ¬ on p u

/-- Some path carries no pebble: the configuration does not block all paths. -/
def Unblocked (on : ι → V → Prop) (C : Finset V) : Prop := ∃ p, OpenPath on C p

/-- The hypothesis of the path-blocking argument for a family of paths: a vertex `v` on a
path `p` either has a predecessor on `p`, or (it is the first vertex of `p` and) there are `h`
further paths that avoid `v` and pairwise meet only inside `p`. -/
def Branching (G : DAG V) (h : ℕ) (on : ι → V → Prop) : Prop :=
  ∀ p v, on p v → (∃ u ∈ G.pred v, on p u) ∨
    ∃ q : Fin h → ι, (∀ r, ¬ on (q r) v) ∧
      ∀ r r', r ≠ r' → ∀ u, on (q r) u → on (q r') u → on p u

omit [DecidableEq V] in
theorem Unblocked.mono {on : ι → V → Prop} (hDC : D ⊆ C) (h : Unblocked on C) :
    Unblocked on D := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun u hu => hp u (hDC hu)⟩

/-- The key step: when placing a pebble on `v` blocks all paths for the first time, `v` is
not yet pebbled, at least `h` pebbles are already on the graph, and if there are exactly `h`
then removing any pebble afterwards opens a path again. -/
theorem key_step {G : DAG V} {h : ℕ} {on : ι → V → Prop} (hbr : Branching G h on)
    (hC : Unblocked on C) (hv : G.pred v ⊆ C) (hC' : ¬ Unblocked on (insert v C)) :
    v ∉ C ∧ h ≤ C.card ∧ (∃ p, OpenPath on C p ∧ on p v) ∧
      (C.card ≤ h → ∀ x ∈ insert v C, Unblocked on ((insert v C).erase x)) := by
  obtain ⟨p, hp⟩ := hC
  -- the open path passes through `v`
  have hpv : on p v := by
    by_contra hpv
    refine hC' ⟨p, fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hpv
    · exact hp u hu
  have hvC : v ∉ C := fun h' => hp v h' hpv
  rcases hbr p v hpv with ⟨u, hu, hpu⟩ | ⟨q, hqv, hq⟩
  · exact absurd hpu (hp u (hv hu))
  -- every branch carries a pebble of `C`
  have hex : ∀ r, ∃ u ∈ C, on (q r) u := by
    intro r
    by_contra hcon
    refine hC' ⟨q r, fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hqv r
    · exact fun h' => hcon ⟨u, hu, h'⟩
  choose f hfC hf using hex
  have hinj : Function.Injective f := by
    intro r r' hrr
    by_contra hne
    exact hp (f r) (hfC r) (hq r r' hne (f r) (hf r) (hrr ▸ hf r'))
  have hcard : h ≤ C.card := by
    have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin h))) (t := C) f
      (fun r _ => hfC r) (fun r _ r' _ hrr => hinj hrr)
    simpa using h1
  refine ⟨hvC, hcard, ⟨p, hp, hpv⟩, fun hle x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxC
  · rw [Finset.erase_insert hvC]
    exact ⟨p, hp⟩
  · -- the pebbles of `C` are exactly the `f r`
    have himg : Finset.univ.image f = C := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hu
        exact hfC r
      · rw [Finset.card_image_of_injective _ hinj]
        simpa using hle
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (himg ▸ hxC)
    refine ⟨q r, fun u hu hon => ?_⟩
    obtain ⟨hne, hu'⟩ := Finset.mem_erase.mp hu
    rcases Finset.mem_insert.mp hu' with rfl | huC
    · exact hqv r hon
    · obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp (himg ▸ huC)
      by_cases hrr : r = r'
      · exact hne (by rw [hrr])
      · exact hp (f r') (hfC r') (hq r r' hrr (f r') hon (hf r'))

/-- With `h` pebbles some path stays open. -/
theorem unblocked_of_reachFrom {G : DAG V} {h : ℕ} {on : ι → V → Prop} [Nonempty ι]
    (hbr : Branching G h on) (hr : ReachFrom G h ∅ C) : Unblocked on C := by
  induction hr with
  | refl => exact ⟨Classical.arbitrary ι, fun u hu => by simp at hu⟩
  | @tail C C' _ hstep ih =>
    obtain ⟨hmove, hcard⟩ := hstep
    cases hmove with
    | place v hv =>
      by_contra hcon
      obtain ⟨hvC, hh, -, -⟩ := key_step hbr ih hv hcon
      rw [Finset.card_insert_of_notMem hvC] at hcard
      omega
    | remove v => exact ih.mono (Finset.erase_subset v C)

/-- **Path-blocking lower bound.** If the target lies on every path of a family with the
branching property for `h`, then at least `h + 1` pebbles are needed. -/
theorem lt_peb_of_branching [Fintype V] {G : DAG V} {h : ℕ} {on : ι → V → Prop} [Nonempty ι]
    (hbr : Branching G h on) {t : V} (ht : ∀ p, on p t) : h < peb G t := by
  rw [lt_peb_iff, pebbles_iff]
  rintro ⟨C, hr, htC⟩
  obtain ⟨p, hp⟩ := unblocked_of_reachFrom hbr hr
  exact hp t htC (ht p)

/-- With `h + 1` pebbles, a reachable configuration either leaves a path open, or it has
exactly `h + 1` pebbles, none of them on the target, and removing any of them opens a path
again. -/
theorem unblocked_or_of_reachFrom {G : DAG V} {h : ℕ} {on : ι → V → Prop} [Nonempty ι]
    (hbr : Branching G h on) {t : V} (ht : ∀ p, on p t) (ht' : ∀ p, ∃ u ∈ G.pred t, on p u)
    (hr : ReachFrom G (h + 1) ∅ C) :
    Unblocked on C ∨
      (C.card = h + 1 ∧ t ∉ C ∧ ∀ x ∈ C, Unblocked on (C.erase x)) := by
  induction hr with
  | refl => exact Or.inl ⟨Classical.arbitrary ι, fun u hu => by simp at hu⟩
  | @tail C C' _ hstep ih =>
    obtain ⟨hmove, hcard⟩ := hstep
    cases hmove with
    | place v hv =>
      rcases ih with ih | ⟨hc, htC, hall⟩
      · by_cases hcon : Unblocked on (insert v C)
        · exact Or.inl hcon
        · right
          obtain ⟨hvC, hh, ⟨p, hp, hpv⟩, hrem⟩ := key_step hbr ih hv hcon
          rw [Finset.card_insert_of_notMem hvC] at hcard
          refine ⟨by rw [Finset.card_insert_of_notMem hvC]; omega, ?_, hrem (by omega)⟩
          intro htmem
          rcases Finset.mem_insert.mp htmem with htv | htC
          · obtain ⟨u, hu, hpu⟩ := ht' p
            rw [htv] at hu
            exact hp u (hv hu) hpu
          · exact hp t htC (ht p)
      · by_cases hvC : v ∈ C
        · rw [Finset.insert_eq_of_mem hvC]
          exact Or.inr ⟨hc, htC, hall⟩
        · rw [Finset.card_insert_of_notMem hvC] at hcard
          omega
    | remove v =>
      rcases ih with ih | ⟨hc, htC, hall⟩
      · exact Or.inl (ih.mono (Finset.erase_subset v C))
      · by_cases hvC : v ∈ C
        · exact Or.inl (hall v hvC)
        · rw [Finset.erase_eq_of_notMem hvC]
          exact Or.inr ⟨hc, htC, hall⟩

/-- **Sharp path-blocking lower bound.** If moreover the target has a predecessor on every
path, then at least `h + 2` pebbles are needed (there are no sliding moves). -/
theorem succ_lt_peb_of_branching [Fintype V] {G : DAG V} {h : ℕ} {on : ι → V → Prop}
    [Nonempty ι] (hbr : Branching G h on) {t : V} (ht : ∀ p, on p t)
    (ht' : ∀ p, ∃ u ∈ G.pred t, on p u) : h + 1 < peb G t := by
  rw [lt_peb_iff, pebbles_iff]
  rintro ⟨C, hr, htC⟩
  rcases unblocked_or_of_reachFrom hbr ht ht' hr with ⟨p, hp⟩ | ⟨-, htC', -⟩
  · exact hp t htC (ht p)
  · exact htC' htC

end Blocking

/-- A source can be pebbled with one pebble. -/
theorem peb_source [Fintype V] {G : DAG V} {t : V} (ht : G.pred t = ∅) : peb G t = 1 := by
  apply le_antisymm _ (one_le_peb G t)
  apply peb_le
  rw [pebbles_iff]
  exact ⟨insert t ∅, reachFrom_place (by rw [ht]) (by simp), Finset.mem_insert_self t ∅⟩

/-! ## Pyramids -/

/-- The vertices of the pyramid of height `h`: the pairs `(i, j)` with `j ≤ i ≤ h`. Row `i`
has `i + 1` vertices; row `0` is the apex and row `h` consists of the `h + 1` sources. -/
abbrev PyrV (h : ℕ) := {p : Fin (h + 1) × Fin (h + 1) // (p.2 : ℕ) ≤ (p.1 : ℕ)}

namespace Pyr

variable {h : ℕ}

/-- The row of a vertex of the pyramid. -/
def row (v : PyrV h) : ℕ := v.1.1

/-- The position of a vertex of the pyramid in its row. -/
def col (v : PyrV h) : ℕ := v.1.2

theorem col_le_row (v : PyrV h) : col v ≤ row v := v.2

theorem row_le (v : PyrV h) : row v ≤ h := Nat.lt_succ_iff.mp v.1.1.2

/-- The vertex `(i, j)` of the pyramid. -/
def mk (i j : ℕ) (hj : j ≤ i) (hi : i ≤ h) : PyrV h :=
  ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩), hj⟩

theorem row_mk (i j : ℕ) (hj : j ≤ i) (hi : i ≤ h) : row (mk i j hj hi) = i := rfl

theorem col_mk (i j : ℕ) (hj : j ≤ i) (hi : i ≤ h) : col (mk i j hj hi) = j := rfl

theorem ext {u v : PyrV h} (h1 : row u = row v) (h2 : col u = col v) : u = v :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

end Pyr

open Pyr in
/-- The pyramid of height `h`: the predecessors of `(i, j)` with `i < h` are `(i + 1, j)` and
`(i + 1, j + 1)`. -/
def pyramid (h : ℕ) : DAG (PyrV h) where
  pred v := Finset.univ.filter fun u =>
    row u = row v + 1 ∧ (col u = col v ∨ col u = col v + 1)
  rk v := h - row v
  rk_lt := by
    intro v u hu
    have hu' := (Finset.mem_filter.mp hu).2
    have := row_le u
    omega

/-- The apex `(0, 0)` of the pyramid. -/
def apex (h : ℕ) : PyrV h := Pyr.mk 0 0 le_rfl (Nat.zero_le h)

namespace Pyr

variable {h : ℕ}

theorem mem_pred {u v : PyrV h} : u ∈ (pyramid h).pred v ↔
    row u = row v + 1 ∧ (col u = col v ∨ col u = col v + 1) := by
  simp [pyramid]

theorem card_pred_le (v : PyrV h) : ((pyramid h).pred v).card ≤ 2 := by
  have h1 := Finset.card_le_card_of_injOn (s := (pyramid h).pred v)
    (t := {col v, col v + 1}) col
    (fun u hu => by
      have h2 := (mem_pred.mp hu).2
      simpa using h2)
    (fun u hu w hw huw => ext (by rw [(mem_pred.mp hu).1, (mem_pred.mp hw).1]) huw)
  exact h1.trans Finset.card_le_two

/-- A path from the apex down to a source, as the position it visits in each row. -/
def IsPath (c : ℕ → ℕ) : Prop := c 0 = 0 ∧ ∀ i, c (i + 1) = c i ∨ c (i + 1) = c i + 1

theorem IsPath.bounds {c : ℕ → ℕ} (hc : IsPath c) (a d : ℕ) :
    c a ≤ c (a + d) ∧ c (a + d) ≤ c a + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := hc.2 (a + d)
    rw [← Nat.add_assoc]
    omega

theorem IsPath.le {c : ℕ → ℕ} (hc : IsPath c) (i : ℕ) : c i ≤ i := by
  have h1 := hc.bounds 0 i
  rw [Nat.zero_add, hc.1] at h1
  omega

/-- The path that follows `c` down to row `r` and then leaves it, going straight down in
the direction that `c` does not take. -/
def branch (c : ℕ → ℕ) (r i : ℕ) : ℕ :=
  if i ≤ r then c i else if c (r + 1) = c r then c r + (i - r) else c r

theorem isPath_branch {c : ℕ → ℕ} (hc : IsPath c) (r : ℕ) : IsPath (branch c r) := by
  refine ⟨by simp [branch, hc.1], fun i => ?_⟩
  rcases Nat.lt_trichotomy i r with hi | hi | hi
  · have h1 : i + 1 ≤ r := hi
    have h2 : i ≤ r := hi.le
    simp only [branch, h1, h2, ↓reduceIte]
    exact hc.2 i
  · subst hi
    have h1 : ¬ (i + 1 ≤ i) := by omega
    simp only [branch, h1, le_refl, ↓reduceIte]
    split_ifs <;> omega
  · have h1 : ¬ (i ≤ r) := by omega
    have h2 : ¬ (i + 1 ≤ r) := by omega
    simp only [branch, h1, h2, ↓reduceIte]
    split_ifs <;> omega

theorem branch_ne {c : ℕ → ℕ} (hc : IsPath c) {r i : ℕ} (hri : r < i) :
    branch c r i ≠ c i := by
  obtain ⟨d, rfl⟩ : ∃ d, i = r + 1 + d := ⟨i - (r + 1), by omega⟩
  have h1 := hc.bounds (r + 1) d
  have h2 := hc.2 r
  have h3 : ¬ (r + 1 + d ≤ r) := by omega
  simp only [branch, h3, ↓reduceIte]
  split_ifs with h4 <;> omega

theorem branch_ne_branch {c : ℕ → ℕ} (hc : IsPath c) {r r' i : ℕ} (h1 : r < r')
    (h2 : r' < i) : branch c r i ≠ branch c r' i := by
  obtain ⟨d, rfl⟩ : ∃ d, r' = r + 1 + d := ⟨r' - (r + 1), by omega⟩
  have hb := hc.bounds (r + 1) d
  have hs := hc.2 r
  have hs' := hc.2 (r + 1 + d)
  have h3 : ¬ (i ≤ r) := by omega
  have h4 : ¬ (i ≤ r + 1 + d) := by omega
  simp only [branch, h3, h4, ↓reduceIte]
  split_ifs <;> omega

/-- Two different branches of a path meet only on the path. -/
theorem branch_inter {c : ℕ → ℕ} (hc : IsPath c) {r r' : ℕ} (hrr : r ≠ r') {i j : ℕ}
    (h1 : j = branch c r i) (h2 : j = branch c r' i) : j = c i := by
  rcases Nat.lt_or_gt_of_ne hrr with hlt | hlt
  · by_cases hi : i ≤ r'
    · rw [h2]
      simp [branch, hi]
    · exact absurd (h1.symm.trans h2) (branch_ne_branch hc hlt (by omega))
  · by_cases hi : i ≤ r
    · rw [h1]
      simp [branch, hi]
    · exact absurd (h2.symm.trans h1) (branch_ne_branch hc hlt (by omega))

/-- There is a path: the one that always goes straight down. -/
instance : Nonempty {c : ℕ → ℕ // IsPath c} := ⟨⟨fun _ => 0, rfl, fun _ => Or.inl rfl⟩⟩

/-- The vertex `u` lies on the path `c`. -/
def onPath (c : {c : ℕ → ℕ // IsPath c}) (u : PyrV h) : Prop := col u = c.1 (row u)

theorem branching (h : ℕ) : Branching (pyramid h) h (onPath (h := h)) := by
  rintro ⟨c, hc⟩ v hv
  have hv' : col v = c (row v) := hv
  by_cases hrow : row v < h
  · left
    refine ⟨mk (row v + 1) (c (row v + 1)) (hc.le _) hrow, ?_, rfl⟩
    rw [mem_pred, row_mk, col_mk, hv']
    exact ⟨rfl, hc.2 (row v)⟩
  · right
    have hrow' : row v = h := le_antisymm (row_le v) (not_lt.mp hrow)
    refine ⟨fun r => ⟨branch c r, isPath_branch hc r⟩, fun r hon => ?_,
      fun r r' hrr u hu hu' => ?_⟩
    · have hon' : col v = branch c r (row v) := hon
      have hne : branch c r (row v) ≠ c (row v) := branch_ne hc (by rw [hrow']; exact r.2)
      exact hne (hon'.symm.trans hv')
    · have hne : (r : ℕ) ≠ r' := fun h' => hrr (Fin.ext h')
      exact branch_inter hc hne hu hu'

theorem onPath_apex (c : {c : ℕ → ℕ // IsPath c}) : onPath c (apex h) := c.2.1.symm

theorem rk_apex : (pyramid h).rk (apex h) = h := rfl

end Pyr

/-- **Upper bound for the pyramid**: `h + 2` pebbles suffice (depth-first pebbling). -/
theorem peb_pyramid_le (h : ℕ) : peb (pyramid h) (apex h) ≤ h + 2 := by
  have h1 := peb_le_of_indeg (pyramid h) 1 (fun v => Pyr.card_pred_le v) (apex h)
  rw [Pyr.rk_apex, one_mul] at h1
  exact h1

/-- **Cook's lower bound for the pyramid**: at least `h + 1` pebbles are needed. -/
theorem lt_peb_pyramid (h : ℕ) : h < peb (pyramid h) (apex h) :=
  lt_peb_of_branching (Pyr.branching h) Pyr.onPath_apex

/-- **The pebbling price of the pyramid** of height `h ≥ 1` is exactly `h + 2`. -/
theorem peb_pyramid {h : ℕ} (hh : 1 ≤ h) : peb (pyramid h) (apex h) = h + 2 := by
  apply le_antisymm (peb_pyramid_le h)
  have h1 : h + 1 < peb (pyramid h) (apex h) := by
    refine succ_lt_peb_of_branching (Pyr.branching h) Pyr.onPath_apex ?_
    rintro ⟨c, hc⟩
    refine ⟨Pyr.mk 1 (c 1) (hc.le 1) hh, ?_, rfl⟩
    rw [Pyr.mem_pred]
    have h2 := hc.2 0
    rw [hc.1] at h2
    exact ⟨rfl, h2⟩
  omega

/-- The pyramid of height `0` is a single vertex and needs one pebble. -/
theorem peb_pyramid_zero : peb (pyramid 0) (apex 0) = 1 := by
  apply peb_source
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  have h1 := (Pyr.mem_pred.mp hu).1
  have h2 := Pyr.row_le u
  omega

theorem two_mul_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- The pyramid of height `h` has `(h + 1) (h + 2) / 2` vertices. -/
theorem two_mul_card_pyrV (h : ℕ) : 2 * Fintype.card (PyrV h) = (h + 1) * (h + 2) := by
  have h1 : (Finset.univ.filter fun p : Fin (h + 1) × Fin (h + 1) =>
      (p.2 : ℕ) ≤ (p.1 : ℕ)).card = ∑ i : Fin (h + 1), ((i : ℕ) + 1) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    have h2 : (Finset.univ.filter fun j : Fin (h + 1) => (j : ℕ) ≤ (i : ℕ)) = Finset.Iic i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    rw [h2, Fin.card_Iic]
  rw [Fintype.card_subtype, h1, Fin.sum_univ_eq_sum_range (fun i => i + 1) (h + 1),
    two_mul_sum_range]

theorem card_pyrV (h : ℕ) : Fintype.card (PyrV h) = (h + 1) * (h + 2) / 2 := by
  have := two_mul_card_pyrV h
  omega

/-- **Pebbling price `Θ(√n)`.** The pyramid of height `h ≥ 1` has `n = (h + 1) (h + 2) / 2`
vertices and its pebbling price `p = h + 2` satisfies `2 n ≤ p ^ 2 ≤ 4 n`. -/
theorem peb_pyramid_sq {h : ℕ} (hh : 1 ≤ h) :
    2 * Fintype.card (PyrV h) ≤ peb (pyramid h) (apex h) ^ 2 ∧
      peb (pyramid h) (apex h) ^ 2 ≤ 4 * Fintype.card (PyrV h) := by
  have h1 := two_mul_card_pyrV h
  rw [peb_pyramid hh]
  constructor
  · rw [h1]
    nlinarith
  · have h2 : 4 * Fintype.card (PyrV h) = 2 * ((h + 1) * (h + 2)) := by omega
    rw [h2]
    nlinarith

/-! ## Complete binary trees -/

/-- The vertices of the complete binary tree of height `h`. A vertex of depth `d ≤ h` is
given by the `d` left/right choices on the way from the root; the unused entries are
`false`. The vertices of depth `h` are the leaves. -/
abbrev TreeV (h : ℕ) :=
  {p : Fin (h + 1) × (Fin h → Bool) // ∀ i : Fin h, (p.1 : ℕ) ≤ (i : ℕ) → p.2 i = false}

namespace BinTree

variable {h : ℕ}

/-- The depth of a vertex of the tree (the root has depth `0`). -/
def depth (v : TreeV h) : ℕ := v.1.1

/-- The left/right choices leading from the root to a vertex. -/
def bits (v : TreeV h) : Fin h → Bool := v.1.2

theorem depth_le (v : TreeV h) : depth v ≤ h := Nat.lt_succ_iff.mp v.1.1.2

theorem bits_of_le (v : TreeV h) (i : Fin h) (hi : depth v ≤ (i : ℕ)) : bits v i = false :=
  v.2 i hi

theorem ext {u v : TreeV h} (h1 : depth u = depth v) (h2 : bits u = bits v) : u = v :=
  Subtype.ext (Prod.ext (Fin.ext h1) h2)

/-- The vertex of depth `d` on the way from the root to the leaf `l`. -/
def node (l : Fin h → Bool) (d : ℕ) (hd : d ≤ h) : TreeV h :=
  ⟨(⟨d, Nat.lt_succ_of_le hd⟩, fun i => if (i : ℕ) < d then l i else false), fun i hi => by
    have hi' : d ≤ (i : ℕ) := hi
    have hlt : ¬ ((i : ℕ) < d) := by omega
    simp only [hlt, ↓reduceIte]⟩

theorem depth_node (l : Fin h → Bool) (d : ℕ) (hd : d ≤ h) : depth (node l d hd) = d := rfl

theorem bits_node (l : Fin h → Bool) (d : ℕ) (hd : d ≤ h) (i : Fin h) :
    bits (node l d hd) i = if (i : ℕ) < d then l i else false := rfl

end BinTree

open BinTree in
/-- The complete binary tree of height `h`, with edges directed from the children to the
parent: the predecessors of a vertex of depth `d < h` are its two children. -/
def tree (h : ℕ) : DAG (TreeV h) where
  pred v := Finset.univ.filter fun u =>
    depth u = depth v + 1 ∧ ∀ i : Fin h, (i : ℕ) < depth v → bits u i = bits v i
  rk v := h - depth v
  rk_lt := by
    intro v u hu
    have hu' := (Finset.mem_filter.mp hu).2.1
    have := depth_le u
    omega

/-- The root of the tree. -/
def root (h : ℕ) : TreeV h := BinTree.node (fun _ => false) 0 (Nat.zero_le h)

namespace BinTree

variable {h : ℕ}

theorem mem_pred {u v : TreeV h} : u ∈ (tree h).pred v ↔
    depth u = depth v + 1 ∧ ∀ i : Fin h, (i : ℕ) < depth v → bits u i = bits v i := by
  simp [tree]

theorem card_pred_le (v : TreeV h) : ((tree h).pred v).card ≤ 2 := by
  by_cases hd : depth v < h
  · have h1 := Finset.card_le_card_of_injOn (s := (tree h).pred v)
      (t := (Finset.univ : Finset Bool)) (fun u => bits u ⟨depth v, hd⟩)
      (fun u _ => Finset.mem_univ _)
      (fun u hu w hw huw => by
        obtain ⟨hu1, hu2⟩ := mem_pred.mp hu
        obtain ⟨hw1, hw2⟩ := mem_pred.mp hw
        refine ext (by rw [hu1, hw1]) (funext fun i => ?_)
        rcases Nat.lt_trichotomy (i : ℕ) (depth v) with hi | hi | hi
        · rw [hu2 i hi, hw2 i hi]
        · have hi' : i = ⟨depth v, hd⟩ := Fin.ext hi
          rw [hi']
          exact huw
        · rw [bits_of_le u i (by omega), bits_of_le w i (by omega)])
    simpa using h1
  · have h0 : (tree h).pred v = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
      have h1 := (mem_pred.mp hu).1
      have h2 := depth_le u
      omega
    rw [h0]
    simp

/-- The vertex `u` lies on the path from the root to the leaf `l`. -/
def onLeaf (l : Fin h → Bool) (u : TreeV h) : Prop :=
  ∀ i : Fin h, (i : ℕ) < depth u → bits u i = l i

theorem onLeaf_node (l : Fin h → Bool) (d : ℕ) (hd : d ≤ h) : onLeaf l (node l d hd) := by
  intro i hi
  have hi' : (i : ℕ) < d := hi
  rw [bits_node]
  simp only [hi', ↓reduceIte]

theorem branching (h : ℕ) : Branching (tree h) h (onLeaf (h := h)) := by
  intro l v hv
  by_cases hd : depth v < h
  · left
    refine ⟨node l (depth v + 1) hd, ?_, onLeaf_node l _ _⟩
    rw [mem_pred]
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : (i : ℕ) < depth v + 1 := Nat.lt_succ_of_lt hi
    rw [bits_node, hv i hi]
    simp only [hi', ↓reduceIte]
  · right
    have hd' : depth v = h := le_antisymm (depth_le v) (not_lt.mp hd)
    refine ⟨fun r => Function.update l r (!l r), fun r hon => ?_,
      fun r r' hrr u hu hu' i hi => ?_⟩
    · have h1 : bits v r = Function.update l r (!l r) r := hon r (by rw [hd']; exact r.2)
      have h2 := hv r (by rw [hd']; exact r.2)
      rw [Function.update_self, h2] at h1
      cases hl : l r <;> simp [hl] at h1
    · by_cases hir : i = r
      · have h1 : bits u i = Function.update l r' (!l r') i := hu' i hi
        rw [Function.update_of_ne (by rw [hir]; exact hrr)] at h1
        exact h1
      · have h1 : bits u i = Function.update l r (!l r) i := hu i hi
        rw [Function.update_of_ne hir] at h1
        exact h1

theorem onLeaf_root (l : Fin h → Bool) : onLeaf l (root h) := fun i hi => by
  have hi' : (i : ℕ) < 0 := hi
  omega

theorem rk_root : (tree h).rk (root h) = h := rfl

end BinTree

/-- **Upper bound for the complete binary tree**: `h + 2` pebbles suffice. -/
theorem peb_tree_le (h : ℕ) : peb (tree h) (root h) ≤ h + 2 := by
  have h1 := peb_le_of_indeg (tree h) 1 (fun v => BinTree.card_pred_le v) (root h)
  rw [BinTree.rk_root, one_mul] at h1
  exact h1

/-- At least `h + 1` pebbles are needed for the complete binary tree of height `h`. -/
theorem lt_peb_tree (h : ℕ) : h < peb (tree h) (root h) :=
  lt_peb_of_branching (BinTree.branching h) BinTree.onLeaf_root

/-- **The pebbling price of the complete binary tree** of height `h ≥ 1` is exactly
`h + 2`. -/
theorem peb_tree {h : ℕ} (hh : 1 ≤ h) : peb (tree h) (root h) = h + 2 := by
  apply le_antisymm (peb_tree_le h)
  have h1 : h + 1 < peb (tree h) (root h) := by
    refine succ_lt_peb_of_branching (BinTree.branching h) BinTree.onLeaf_root ?_
    intro l
    refine ⟨BinTree.node l 1 hh, ?_, BinTree.onLeaf_node l 1 hh⟩
    rw [BinTree.mem_pred]
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : (i : ℕ) < 0 := hi
    omega
  omega

/-- The tree of height `0` is a single vertex and needs one pebble. -/
theorem peb_tree_zero : peb (tree 0) (root 0) = 1 := by
  apply peb_source
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  have h1 := (BinTree.mem_pred.mp hu).1
  have h2 := BinTree.depth_le u
  omega

/-! ## Meaning: pebbles are registers -/

section Registers

variable {α : Type}

/-- A straight-line program over the DAG `G`: every vertex carries an operation that computes
a value from the values at its predecessors (at a source: a constant or an input). -/
structure SLP (G : DAG V) (α : Type) where
  /-- the operation at a vertex -/
  op : (v : V) → ((u : V) → u ∈ G.pred v → α) → α

/-- The value that the program computes at a vertex. -/
def SLP.val {G : DAG V} (P : SLP G α) (v : V) : α :=
  P.op v (fun u _ => P.val u)
termination_by G.rk v
decreasing_by exact G.rk_lt v u (by assumption)

omit [DecidableEq V] in
theorem SLP.val_eq (P : SLP G α) (v : V) : P.val v = P.op v (fun u _ => P.val u) := by
  rw [SLP.val]

/-- A step of a register machine that evaluates the program `P`. The contents of the
registers are a partial map from vertices to values. One may compute the value at `v` and
store it, provided the values `a u` at all predecessors `u` of `v` are currently stored, or
erase a stored value. -/
inductive RMove (P : SLP G α) : (V → Option α) → (V → Option α) → Prop
  /-- compute and store the value at `v` -/
  | compute (R : V → Option α) (v : V) (a : (u : V) → u ∈ G.pred v → α)
      (h : ∀ u hu, R u = some (a u hu)) : RMove P R (Function.update R v (some (P.op v a)))
  /-- free the register that holds the value at `v` -/
  | erase (R : V → Option α) (v : V) : RMove P R (Function.update R v none)

/-- A step of the register machine never stores a wrong value. -/
theorem RMove.correct {P : SLP G α} {R R' : V → Option α} (hm : RMove P R R')
    (hR : ∀ w b, R w = some b → b = P.val w) : ∀ w b, R' w = some b → b = P.val w := by
  cases hm with
  | compute v a h =>
    intro w b hw
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self, Option.some.injEq] at hw
      have ha : a = fun u _ => P.val u := by
        funext u hu
        exact hR u (a u hu) (h u hu)
      rw [← hw, ha, ← SLP.val_eq]
    · rw [Function.update_of_ne hwv] at hw
      exact hR w b hw
  | erase v =>
    intro w b hw
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self] at hw
      exact absurd hw (by simp)
    · rw [Function.update_of_ne hwv] at hw
      exact hR w b hw

/-- The register contents in which exactly the vertices of `C` are stored, with their correct
values. -/
def regs (P : SLP G α) (C : Finset V) : V → Option α :=
  fun v => if v ∈ C then some (P.val v) else none

/-- A legal move of the pebble game is a step of the register machine. -/
theorem Move.rmove (P : SLP G α) (hm : Move G C D) : RMove P (regs P C) (regs P D) := by
  cases hm with
  | place v h =>
    have e : regs P (insert v C) =
        Function.update (regs P C) v (some (P.op v (fun u _ => P.val u))) := by
      funext w
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self, ← SLP.val_eq]
        simp [regs]
      · rw [Function.update_of_ne hwv]
        simp [regs, hwv]
    rw [e]
    exact RMove.compute _ v _ (fun u hu => by simp [regs, h hu])
  | remove v =>
    have e : regs P (C.erase v) = Function.update (regs P C) v none := by
      funext w
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self]
        simp [regs]
      · rw [Function.update_of_ne hwv]
        simp [regs, hwv]
    rw [e]
    exact RMove.erase _ v

theorem correct_of_isChain (P : SLP G α) :
    ∀ (l : List (V → Option α)) (R₀ : V → Option α), (∀ w b, R₀ w = some b → b = P.val w) →
      List.IsChain (RMove P) (R₀ :: l) → ∀ R ∈ l, ∀ w b, R w = some b → b = P.val w := by
  intro l
  induction l with
  | nil =>
    intro R₀ _ _ R hR
    simp at hR
  | cons R₁ l ih =>
    intro R₀ h0 hch R hR
    rw [List.isChain_cons_cons] at hch
    have h1 := hch.1.correct h0
    rcases List.mem_cons.mp hR with rfl | hR'
    · exact h1
    · exact ih R₁ h1 hch.2 R hR'

variable [Fintype V]

/-- The vertices whose values are currently stored: the registers in use. -/
def stored (R : V → Option α) : Finset V := Finset.univ.filter fun v => (R v).isSome

omit [DecidableEq V] in
theorem mem_stored {R : V → Option α} {v : V} : v ∈ stored R ↔ (R v).isSome := by
  simp [stored]

theorem stored_regs (P : SLP G α) (C : Finset V) : stored (regs P C) = C := by
  ext v
  by_cases hv : v ∈ C <;> simp [mem_stored, regs, hv]

omit [DecidableEq V] in
theorem stored_none : stored (fun _ : V => (none : Option α)) = ∅ := by
  ext v
  simp [mem_stored]

/-- A step of the register machine is a legal move of the pebble game on the set of stored
vertices. -/
theorem RMove.move {P : SLP G α} {R R' : V → Option α} (hm : RMove P R R') :
    Move G (stored R) (stored R') := by
  cases hm with
  | compute v a h =>
    have e : stored (Function.update R v (some (P.op v a))) = insert v (stored R) := by
      ext w
      by_cases hwv : w = v
      · subst hwv
        simp [mem_stored]
      · simp [mem_stored, hwv]
    rw [e]
    exact Move.place _ v (fun u hu => mem_stored.mpr (by rw [h u hu]; rfl))
  | erase v =>
    have e : stored (Function.update R v none) = (stored R).erase v := by
      ext w
      by_cases hwv : w = v
      · subst hwv
        simp [mem_stored]
      · simp [mem_stored, hwv]
    rw [e]
    exact Move.remove _ v

/-- An evaluation of the program `P` with `s` registers that computes the value at `t`, as
the list `l` of register contents after the initial empty one. -/
def IsEvaluation (P : SLP G α) (s : ℕ) (t : V) (l : List (V → Option α)) : Prop :=
  List.IsChain (RMove P) ((fun _ => none) :: l) ∧ (∀ R ∈ l, (stored R).card ≤ s) ∧
    ∃ R ∈ l, (R t).isSome

/-- **A pebbling is an evaluation.** Annotating the configurations of a pebbling with the
values of the program gives an evaluation with the same number of registers. -/
theorem IsPebbling.isEvaluation (P : SLP G α) {l : List (Finset V)}
    (h : IsPebbling G s t l) : IsEvaluation P s t (l.map (regs P)) := by
  obtain ⟨hch, hsp, C, hC, ht⟩ := h
  refine ⟨?_, ?_, regs P C, List.mem_map_of_mem hC, by simp [regs, ht]⟩
  · have h1 := List.isChain_map_of_isChain (regs P) (fun a b hab => Move.rmove P hab) hch
    have h2 : regs P ∅ = fun _ => none := by
      funext v
      simp [regs]
    rwa [List.map_cons, h2] at h1
  · intro R hR
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hR
    rw [stored_regs]
    exact hsp D hD

/-- **An evaluation is a pebbling.** The sets of stored vertices of an evaluation form a
pebbling with the same space. -/
theorem IsEvaluation.isPebbling {P : SLP G α} {l : List (V → Option α)}
    (h : IsEvaluation P s t l) : IsPebbling G s t (l.map stored) := by
  obtain ⟨hch, hsp, R, hR, ht⟩ := h
  refine ⟨?_, ?_, stored R, List.mem_map_of_mem hR, mem_stored.mpr ht⟩
  · have h1 := List.isChain_map_of_isChain stored (fun a b hab => RMove.move hab) hch
    rwa [List.map_cons, stored_none] at h1
  · intro C hC
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hC
    exact hsp R' hR'

/-- **Every stored value is correct**: in an evaluation, a register assigned to the vertex `w`
always holds the value of the program at `w`. -/
theorem IsEvaluation.correct {P : SLP G α} {l : List (V → Option α)}
    (h : IsEvaluation P s t l) : ∀ R ∈ l, ∀ w b, R w = some b → b = P.val w :=
  correct_of_isChain P l _ (fun w b hw => by simp at hw) h.1

/-- **Pebbles are registers**: the target can be pebbled with `s` pebbles if and only if
some (equivalently, every) straight-line program over the DAG can be evaluated at the target
with `s` registers. -/
theorem pebbles_iff_exists_isEvaluation (P : SLP G α) :
    Pebbles G s t ↔ ∃ l, IsEvaluation P s t l :=
  ⟨fun ⟨_, hl⟩ => ⟨_, hl.isEvaluation P⟩, fun ⟨_, hl⟩ => ⟨_, hl.isPebbling⟩⟩

end Registers

end PvsNP.Pebbling
