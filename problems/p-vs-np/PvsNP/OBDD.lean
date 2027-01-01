import Mathlib
import PvsNP.ReadOnce

/-!
# Ordered binary decision diagrams (OBDDs)

An OBDD is a branching program that queries the variables, on every path, in the order of one
fixed variable order. OBDDs are a very restricted model of computation; they are used as a data
structure for Boolean functions in hardware verification. This file uses the branching
programs `QBP ι A V` of `PvsNP/ReadOnce.lean` (variables `ι`, alphabet `A`, query nodes `V`).
The size of a program is its number of query nodes `Fintype.card V`; sinks are not counted.

## The model

* `IsOrderedBy pos P`: along every edge of `P` the position `pos` of the queried variable
  strictly increases. For an injective `pos` into a linear order this is an OBDD for the
  variable order in which the variable `i` is at position `pos i`.
* `IsOrdered P`: the same for the natural order of the variables (`pos = id`).
* `IsOrderedBy.isReadOnce`, `IsOrdered.isReadOnce`: an ordered program is read-once.
* `mapVar`, `eval_mapVar`, `isOrderedBy_iff_isOrdered_mapVar`: renaming every variable to its
  position turns a program for the order `pos` computing `f` into a program for the natural
  order computing `y ↦ f (y ∘ pos)`. Statements about other orders are obtained in this way
  from the statements about the natural order on `Fin n`.

## The exact size of OBDDs (Sieling–Wegener)

For `f : (Fin n → A) → Bool`, `subs f i` is the set of subfunctions obtained by fixing
`x_0, …, x_{i-1}` in all possible ways, and `ess f i` is the set of those that depend
essentially on `x_i`.

* `card_ess_le`: an OBDD computing `f` has at least `#(ess f i)` nodes labelled `x_i`.
* `sum_card_ess_le`: hence it has at least `∑ i, #(ess f i)` nodes.
* `card_subs_le`, `card_nonconst_le`: it has at least `#(subs f i) - 2` nodes with label at
  least `i`, and at least as many as there are non-constant functions in `subs f i`.
* `canon f`: the canonical OBDD with the nodes `(i, g)`, `g ∈ ess f i`; it is ordered
  (`isOrdered_canon`), computes `f` (`eval_canon`) and has exactly `#(ess f i)` nodes
  labelled `x_i` (`card_canon_level`), `∑ i, #(ess f i)` nodes in total (`card_node`).
* `isLeast_obdd_size`: the least size of an OBDD for `f` is exactly `∑ i, #(ess f i)`.
* `sum_card_ess_le_of_isOrderedBy`, `isLeast_obdd_size_of_equiv`: the same for an arbitrary
  variable order, with `f` replaced by `y ↦ f (y ∘ pos)`.

## The variable order matters exponentially (Bryant)

`bryant m` is the function `(x_0 ∧ x_1) ∨ (x_2 ∧ x_3) ∨ ⋯ ∨ (x_{2m-2} ∧ x_{2m-1})`.

* `exists_obdd_bryant`: for the natural order it has an OBDD with `2 * m` nodes.
* `bryant_evensFirst_lower`: for the order `x_0, x_2, …, x_{2m-2}, x_1, x_3, …, x_{2m-1}`
  (`evensFirst m`, a bijection by `evensFirst_bijective`) every OBDD for it has at least
  `2 ^ m - 1` nodes.
* `bryant_separation`: both statements as one theorem.

## Functions that are hard for every variable order

Since ordered programs are read-once, the lower bounds of `PvsNP/ReadOnce.lean` apply to
every variable order.

* `rs_obdd_lower_bound`, `lowDegree_obdd_lower_bound`: membership in a Reed–Solomon code,
  over the alphabet `F`.
* `bitCode_readOnce_lower_bound`: if a code over an alphabet of `r`-bit symbols has any `m`
  symbols free and minimum distance larger than `m`, then membership in its bit encoding, a
  Boolean function, needs read-once programs with at least `2 ^ m - 1` nodes.
* `bitRS_readOnce_lower_bound`, `bitLowDegree_readOnce_lower_bound`,
  `bitLowDegree_obdd_lower_bound`: for a field `F` with `2 ^ r` elements encoded by `r` bits,
  the low-degree test on the `N = r * 2 ^ r` bits of a table `F → F` needs
  `2 ^ 2 ^ (r - 1) - 1` nodes in every read-once program, hence in every OBDD for every
  variable order. `exists_boolean_hard_for_every_order` shows that such a field and encoding
  exist for every `r ≥ 1`.

## Proof ideas

Lower bound: fix `x_0, …, x_{i-1}` by `a` and follow the path of the program through the
nodes with labels below `i`. It ends at a position `q` (a sink or a node with label at least
`i`) that depends only on `a`, and because of the order the function computed from `q` does
not read the variables before `x_i`, so it is the subfunction given by `a`
(`exists_pos_of_glue`). Hence different subfunctions need different positions. If the
subfunction depends essentially on `x_i`, then `q` is a node, and its label is exactly `i`,
since from a node with a larger label `x_i` is never read.

Upper bound: the node `(i, g)` queries `x_i`; on the answer `b` the program continues at the
position `canonPos f (cof g i b)` of the subfunction `g` with `x_i` fixed to `b`, which is the node
`(j, h)` with `h ∈ ess f j` if there is one and a sink otherwise. A subfunction of level `i`
that belongs to no `ess f j` is constant (`const_of_forall_notMem_ess`).

Bryant's function: in the natural order one node per variable suffices. After fixing the
even-indexed variables to `a`, the subfunction is the disjunction of the `x_{2j+1}` with
`a j = 1`; these `2 ^ m` functions are pairwise different and all but one are not constant.

Bit encoding: an assignment of `m` bits touches at most `m` symbols, and two bit words that
decode to different code words differ in at least one bit of every symbol in which the code
words differ. So the two properties of the code pass to its bit encoding, and the mixed
function criterion of `PvsNP/ReadOnce.lean` applies.

## What is not proved

* The uniqueness of the reduced OBDD up to isomorphism (Bryant's canonicity theorem) is not
  proved, only that `canon f` has the least possible number of nodes on every level.
* The bound `2 ^ m - 1` for Bryant's function in the separated order is a lower bound; the
  exact minimum for that order is not determined.
* The hidden weighted bit function, indirect storage access and the middle bit of
  multiplication are not treated. The Boolean function that is shown to be hard for every
  order is the bit-encoded low-degree test; it depends on a field with `2 ^ r` elements and
  an arbitrary bijective encoding of it by `r` bits.
* Everything here is about OBDDs and read-once branching programs, which are very restricted
  models. Bryant's function is, by its definition, a disjunction of `m` conjunctions of two
  variables, and membership in a Reed–Solomon code over the alphabet `F` has small
  unrestricted branching programs (`ReadOnce.exists_rs_program`). Nothing in this file is a
  lower bound for unrestricted branching programs, formulas or Boolean circuits, and nothing
  here says anything about P versus NP.
-/

namespace PvsNP.OBDD

open PvsNP.ReadOnce

/-! ### Ordered branching programs -/

section Ordered

variable {ι κ A V : Type}

/-- `IsOrderedBy pos P`: the branching program `P` respects the variable order given by the
position function `pos` (variable `i` is at position `pos i`): along every edge between query
nodes the position of the queried variable strictly increases. For an injective `pos` into a
linear order this is an OBDD (ordered decision diagram) for that variable order. -/
def IsOrderedBy [Preorder κ] (pos : ι → κ) (P : QBP ι A V) : Prop :=
  ∀ v a w, P.succ v a = .inl w → pos (P.var v) < pos (P.var w)

/-- `IsOrdered P`: `P` is an OBDD for the natural order of its variables: along every edge the
queried variable strictly increases. -/
def IsOrdered [Preorder ι] (P : QBP ι A V) : Prop :=
  ∀ v a w, P.succ v a = .inl w → P.var v < P.var w

/-- Rename the variables of a branching program along `g`. -/
def mapVar (g : ι → κ) (P : QBP ι A V) : QBP κ A V where
  var v := g (P.var v)
  succ := P.succ
  start := P.start
  rank := P.rank
  rank_succ := P.rank_succ

lemma evalFrom_mapVar (g : ι → κ) (P : QBP ι A V) (y : κ → A) (p : V ⊕ Bool) :
    (mapVar g P).evalFrom y p = P.evalFrom (fun i => y (g i)) p := by
  induction p using P.pos_induction with
  | sink c => simp
  | node v ih =>
    rw [QBP.evalFrom_inl, QBP.evalFrom_inl]
    exact ih _

/-- The renamed program computes the function with renamed variables. -/
lemma eval_mapVar (g : ι → κ) (P : QBP ι A V) (y : κ → A) :
    (mapVar g P).eval y = P.eval (fun i => y (g i)) :=
  evalFrom_mapVar g P y P.start

/-- The natural order is the order given by the identity position function. -/
lemma isOrdered_iff_isOrderedBy_id [Preorder ι] (P : QBP ι A V) :
    IsOrdered P ↔ IsOrderedBy id P :=
  Iff.rfl

/-- A program respects the order `pos` exactly if, after renaming every variable to its
position, it respects the natural order. -/
lemma isOrderedBy_iff_isOrdered_mapVar [Preorder κ] (pos : ι → κ) (P : QBP ι A V) :
    IsOrderedBy pos P ↔ IsOrdered (mapVar pos P) :=
  Iff.rfl

variable [Preorder κ] {pos : ι → κ} {P : QBP ι A V}

/-- Along paths of an ordered program the positions of the queried variables increase. -/
lemma IsOrderedBy.le_of_reach (h : IsOrderedBy pos P) {v w : V}
    (hr : P.Reach (.inl v) (.inl w)) : pos (P.var v) ≤ pos (P.var w) := by
  have key : ∀ p q, P.Reach p q → ∀ v w, p = .inl v → q = .inl w →
      pos (P.var v) ≤ pos (P.var w) := by
    intro p q hr
    induction hr with
    | refl p =>
      intro v w hv hw
      have hvw : v = w := Sum.inl.inj (hv.symm.trans hw)
      rw [hvw]
    | step v' a q hr ih =>
      intro v w hv hw
      obtain rfl : v' = v := Sum.inl.inj hv
      cases hs : P.succ v' a with
      | inl u => exact (h v' a u hs).le.trans (ih u w hs hw)
      | inr c =>
        rw [hs] at hr
        have h' := hr.eq_of_inr
        rw [hw] at h'
        cases h'
  exact key _ _ hr v w rfl rfl

/-- A node reachable from a successor of `v` queries a variable at a strictly later position. -/
lemma IsOrderedBy.lt_of_reach_succ (h : IsOrderedBy pos P) {v w : V} {a : A}
    (hr : P.Reach (P.succ v a) (.inl w)) : pos (P.var v) < pos (P.var w) := by
  cases hs : P.succ v a with
  | inl u =>
    rw [hs] at hr
    exact (h v a u hs).trans_le (h.le_of_reach hr)
  | inr c =>
    rw [hs] at hr
    cases hr.eq_of_inr

/-- **Ordered programs are read-once**: on every path each variable is queried at most once. -/
theorem IsOrderedBy.isReadOnce (h : IsOrderedBy pos P) : P.IsReadOnce := by
  intro v a w hr heq
  have hlt := h.lt_of_reach_succ hr
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end Ordered

section NaturalOrder

variable {ι A V : Type} [Preorder ι] {P : QBP ι A V}

lemma IsOrdered.le_of_reach (h : IsOrdered P) {v w : V} (hr : P.Reach (.inl v) (.inl w)) :
    P.var v ≤ P.var w :=
  IsOrderedBy.le_of_reach (pos := id) h hr

/-- An OBDD for the natural order is read-once. -/
theorem IsOrdered.isReadOnce (h : IsOrdered P) : P.IsReadOnce :=
  IsOrderedBy.isReadOnce (pos := id) h

end NaturalOrder

/-! ### Subfunctions and the lower bound -/

section Subfunctions

variable {n : ℕ} {A V : Type}

/-- `glue i a z`: the assignment that agrees with `a` on the variables `x_j` with `j < i` and
with `z` on the variables `x_j` with `i ≤ j`. -/
def glue (i : ℕ) (a z : Fin n → A) : Fin n → A := fun j => if (j : ℕ) < i then a j else z j

/-- `g` depends essentially on the variable `x_j`: changing only `x_j` can change the value. -/
def DependsOn (g : (Fin n → A) → Bool) (j : Fin n) : Prop :=
  ∃ z b, g z ≠ g (Function.update z j b)

instance [Fintype A] (g : (Fin n → A) → Bool) (j : Fin n) : Decidable (DependsOn g j) := by
  unfold DependsOn
  infer_instance

/-- From any position, the path of an input `glue i a z` leads, independently of `z`, to a
position that is a sink or a node with label at least `i`, without changing the output. -/
lemma exists_pos_level (P : QBP (Fin n) A V) (i : ℕ) (a : Fin n → A) (p : V ⊕ Bool) :
    ∃ q : V ⊕ Bool, (∀ w, q = .inl w → i ≤ (P.var w : ℕ)) ∧
      ∀ z, P.evalFrom (glue i a z) p = P.evalFrom (glue i a z) q := by
  induction p using P.pos_induction with
  | sink c => exact ⟨.inr c, fun w hw => (Sum.inr_ne_inl hw).elim, fun z => rfl⟩
  | node v ih =>
    by_cases hv : (P.var v : ℕ) < i
    · obtain ⟨q, hq, hz⟩ := ih (a (P.var v))
      refine ⟨q, hq, fun z => ?_⟩
      have hglue : glue i a z (P.var v) = a (P.var v) := by simp only [glue, hv, ↓reduceIte]
      rw [QBP.evalFrom_inl, hglue]
      exact hz z
    · refine ⟨.inl v, fun w hw => ?_, fun z => rfl⟩
      obtain rfl := Sum.inl.inj hw
      omega

/-- In an ordered program, the output from a position at level at least `i` does not depend
on the variables before `x_i`. -/
lemma evalFrom_glue_of_level (P : QBP (Fin n) A V) (hP : IsOrdered P) (i : ℕ)
    (a z : Fin n → A) (q : V ⊕ Bool) (hq : ∀ w, q = .inl w → i ≤ (P.var w : ℕ)) :
    P.evalFrom (glue i a z) q = P.evalFrom z q := by
  refine P.evalFrom_congr _ _ q fun w hw => ?_
  have hi : i ≤ (P.var w : ℕ) := by
    cases q with
    | inl u => exact (hq u rfl).trans (Fin.le_def.mp (hP.le_of_reach hw))
    | inr c => cases hw.eq_of_inr
  simp only [glue, Nat.not_lt.mpr hi, ↓reduceIte]

/-- **Key lemma.** In an OBDD, after the variables before `x_i` have been fixed by `a`, the
computation is at a position `q` (a sink or a node with label at least `i`) that depends only
on `a`, and the subfunction of the remaining variables is the function computed from `q`. -/
theorem exists_pos_of_glue (P : QBP (Fin n) A V) (hP : IsOrdered P) (i : ℕ) (a : Fin n → A) :
    ∃ q : V ⊕ Bool, (∀ w, q = .inl w → i ≤ (P.var w : ℕ)) ∧
      ∀ z, P.eval (glue i a z) = P.evalFrom z q := by
  obtain ⟨q, hq, hz⟩ := exists_pos_level P i a P.start
  exact ⟨q, hq, fun z => (hz z).trans (evalFrom_glue_of_level P hP i a z q hq)⟩

variable [Fintype A]

/-- `subs f i`: the subfunctions of `f` obtained by fixing the variables `x_0, …, x_{i-1}` in
all possible ways, as functions of all variables that ignore the first `i` of them. -/
def subs (f : (Fin n → A) → Bool) (i : ℕ) : Finset ((Fin n → A) → Bool) :=
  Finset.univ.image fun a z => f (glue i a z)

lemma mem_subs {f g : (Fin n → A) → Bool} {i : ℕ} :
    g ∈ subs f i ↔ ∃ a, (fun z => f (glue i a z)) = g := by
  simp [subs]

/-- `ess f i`: the subfunctions in `subs f i` that depend essentially on `x_i`. -/
def ess (f : (Fin n → A) → Bool) (i : Fin n) : Finset ((Fin n → A) → Bool) :=
  (subs f i).filter fun g => DependsOn g i

lemma mem_ess {f g : (Fin n → A) → Bool} {i : Fin n} :
    g ∈ ess f i ↔ g ∈ subs f i ∧ DependsOn g i :=
  Finset.mem_filter

/-- `nonconst f i`: the subfunctions in `subs f i` that are not constant. -/
def nonconst (f : (Fin n → A) → Bool) (i : ℕ) : Finset ((Fin n → A) → Bool) :=
  (subs f i).filter fun g => ∃ z z', g z ≠ g z'

lemma mem_nonconst {f g : (Fin n → A) → Bool} {i : ℕ} :
    g ∈ nonconst f i ↔ g ∈ subs f i ∧ ∃ z z', g z ≠ g z' :=
  Finset.mem_filter

variable [Fintype V]

/-- **Sieling–Wegener lower bound, one level.** An OBDD computing `f` has at least as many
nodes labelled `x_i` as `f` has subfunctions (after fixing `x_0, …, x_{i-1}`) that depend
essentially on `x_i`. -/
theorem card_ess_le (P : QBP (Fin n) A V) (hP : IsOrdered P) {f : (Fin n → A) → Bool}
    (hf : P.eval = f) (i : Fin n) :
    (ess f i).card ≤ (Finset.univ.filter fun v => P.var v = i).card := by
  have hsub : ess f i ⊆ (Finset.univ.filter fun v => P.var v = i).image
      (fun w z => P.evalFrom z (.inl w)) := by
    intro g hg
    obtain ⟨hgs, hdep⟩ := mem_ess.mp hg
    obtain ⟨a, rfl⟩ := mem_subs.mp hgs
    obtain ⟨q, hq, hz⟩ := exists_pos_of_glue P hP i a
    have hg' : (fun z => f (glue i a z)) = fun z => P.evalFrom z q := by
      funext z
      rw [← hf]
      exact hz z
    rw [hg'] at hdep ⊢
    obtain ⟨z, b, hne⟩ := hdep
    cases q with
    | inr c => simp at hne
    | inl w =>
      have hiw := hq w rfl
      have hwi : P.var w = i := by
        by_contra hne'
        have hlt : (i : ℕ) < P.var w := lt_of_le_of_ne hiw fun h => hne' (Fin.ext h.symm)
        apply hne
        refine P.evalFrom_congr _ _ _ fun u hu => ?_
        have hwu := Fin.le_def.mp (hP.le_of_reach hu)
        refine (Function.update_of_ne ?_ _ _).symm
        intro h
        rw [h] at hwu
        omega
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Sieling–Wegener lower bound.** An OBDD computing `f` has at least `∑ i, #(ess f i)`
nodes. -/
theorem sum_card_ess_le (P : QBP (Fin n) A V) (hP : IsOrdered P) {f : (Fin n → A) → Bool}
    (hf : P.eval = f) : ∑ i, (ess f i).card ≤ Fintype.card V := by
  calc ∑ i, (ess f i).card
      ≤ ∑ i, (Finset.univ.filter fun v => P.var v = i).card :=
        Finset.sum_le_sum fun i _ => card_ess_le P hP hf i
    _ = Fintype.card V := by
        rw [← Finset.card_univ]
        exact (Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_univ (P.var v)).symm

/-- An OBDD computing `f` has, for every non-constant subfunction obtained by fixing
`x_0, …, x_{i-1}`, a node with label at least `i` of its own. -/
theorem card_nonconst_le (P : QBP (Fin n) A V) (hP : IsOrdered P) {f : (Fin n → A) → Bool}
    (hf : P.eval = f) (i : ℕ) :
    (nonconst f i).card ≤ (Finset.univ.filter fun v => i ≤ (P.var v : ℕ)).card := by
  have hsub : nonconst f i ⊆ (Finset.univ.filter fun v => i ≤ (P.var v : ℕ)).image
      (fun w z => P.evalFrom z (.inl w)) := by
    intro g hg
    obtain ⟨hgs, hnc⟩ := mem_nonconst.mp hg
    obtain ⟨a, rfl⟩ := mem_subs.mp hgs
    obtain ⟨q, hq, hz⟩ := exists_pos_of_glue P hP i a
    have hg' : (fun z => f (glue i a z)) = fun z => P.evalFrom z q := by
      funext z
      rw [← hf]
      exact hz z
    rw [hg'] at hnc ⊢
    obtain ⟨z, z', hne⟩ := hnc
    cases q with
    | inr c => simp at hne
    | inl w =>
      exact Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq w rfl⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- An OBDD computing `f` has at least `#(subs f i) - 2` nodes with label at least `i`: the
subfunctions obtained by fixing `x_0, …, x_{i-1}` are computed at distinct nodes or sinks. -/
theorem card_subs_le (P : QBP (Fin n) A V) (hP : IsOrdered P) {f : (Fin n → A) → Bool}
    (hf : P.eval = f) (i : ℕ) :
    (subs f i).card ≤ (Finset.univ.filter fun v => i ≤ (P.var v : ℕ)).card + 2 := by
  have hsub : subs f i ⊆ ((Finset.univ.filter fun v => i ≤ (P.var v : ℕ)).disjSum
      (Finset.univ : Finset Bool)).image (fun q z => P.evalFrom z q) := by
    intro g hg
    obtain ⟨a, rfl⟩ := mem_subs.mp hg
    obtain ⟨q, hq, hz⟩ := exists_pos_of_glue P hP i a
    have hg' : (fun z => f (glue i a z)) = fun z => P.evalFrom z q := by
      funext z
      rw [← hf]
      exact hz z
    rw [hg']
    refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
    cases q with
    | inr c => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ c)
    | inl w =>
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq w rfl⟩)
  calc (subs f i).card ≤ _ := (Finset.card_le_card hsub).trans Finset.card_image_le
    _ = (Finset.univ.filter fun v => i ≤ (P.var v : ℕ)).card + 2 := by
        rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_bool]

end Subfunctions

/-! ### The canonical OBDD: a matching upper bound -/

section Canonical

variable {n : ℕ} {A : Type}

/-- `cof g i b`: the function `g` with the variable `x_i` fixed to `b` (a cofactor). -/
def cof (g : (Fin n → A) → Bool) (i : Fin n) (b : A) : (Fin n → A) → Bool :=
  fun z => g (Function.update z i b)

lemma dependsOn_cof {g : (Fin n → A) → Bool} {i j : Fin n} {b : A}
    (h : DependsOn (cof g i b) j) : j ≠ i ∧ DependsOn g j := by
  obtain ⟨z, c, hne⟩ := h
  have hji : j ≠ i := by
    rintro rfl
    apply hne
    simp only [cof, Function.update_idem]
  refine ⟨hji, Function.update z i b, c, ?_⟩
  simp only [cof] at hne
  rwa [Function.update_comm hji] at hne

lemma cof_eq_self_of_not_dependsOn {g : (Fin n → A) → Bool} {i : Fin n}
    (h : ¬ DependsOn g i) (b : A) : cof g i b = g := by
  funext z
  by_contra hne
  exact h ⟨z, b, fun h' => hne h'.symm⟩

lemma glue_update (i : Fin n) (a z : Fin n → A) (b : A) :
    glue i a (Function.update z i b) = glue (i + 1) (Function.update a i b) z := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [glue]
  · have hne : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    by_cases hlt : (j : ℕ) < i
    · have hlt' : (j : ℕ) < i + 1 := by omega
      simp [glue, hlt, hlt', Function.update_of_ne hj]
    · have hlt' : ¬ (j : ℕ) < i + 1 := by omega
      simp [glue, hlt, hlt', Function.update_of_ne hj]

variable [Fintype A]

/-- Fixing `x_i` in a subfunction of level `i` gives a subfunction of level `i + 1`. -/
lemma cof_mem_subs {f g : (Fin n → A) → Bool} {i : Fin n} (hg : g ∈ subs f i) (b : A) :
    cof g i b ∈ subs f (i + 1) := by
  obtain ⟨a, rfl⟩ := mem_subs.mp hg
  refine mem_subs.mpr ⟨Function.update a i b, ?_⟩
  funext z
  show f (glue (i + 1) (Function.update a i b) z) = f (glue i a (Function.update z i b))
  rw [glue_update]

lemma mem_subs_succ_of_not_dependsOn {f g : (Fin n → A) → Bool} {i : Fin n}
    (hg : g ∈ subs f i) (h : ¬ DependsOn g i) : g ∈ subs f (i + 1) := by
  obtain ⟨a, -⟩ := mem_subs.mp hg
  have hc := cof_mem_subs hg (a i)
  rwa [cof_eq_self_of_not_dependsOn h] at hc

/-- A subfunction of level `i` does not depend on the variables before `x_i`. -/
lemma not_dependsOn_of_mem_subs {f g : (Fin n → A) → Bool} {i : ℕ} (hg : g ∈ subs f i)
    {j : Fin n} (hj : (j : ℕ) < i) : ¬ DependsOn g j := by
  obtain ⟨a, rfl⟩ := mem_subs.mp hg
  rintro ⟨z, b, hne⟩
  apply hne
  show f (glue i a z) = f (glue i a (Function.update z j b))
  congr 1
  funext k
  by_cases hk : (k : ℕ) < i
  · simp [glue, hk]
  · have hkj : k ≠ j := by
      rintro rfl
      exact hk hj
    simp [glue, hk, Function.update_of_ne hkj]

lemma const_of_mem_subs_of_le {f g : (Fin n → A) → Bool} {i : ℕ} (hi : n ≤ i)
    (hg : g ∈ subs f i) (z z' : Fin n → A) : g z = g z' := by
  obtain ⟨a, rfl⟩ := mem_subs.mp hg
  have h : ∀ z, glue i a z = a := fun z => funext fun j => by
    simp [glue, lt_of_lt_of_le j.isLt hi]
  show f (glue i a z) = f (glue i a z')
  rw [h z, h z']

/-- A subfunction that belongs to no `ess f j` is constant. -/
lemma const_of_forall_notMem_ess {f g : (Fin n → A) → Bool} (hno : ∀ j, g ∉ ess f j) :
    ∀ (d i : ℕ), n - i = d → g ∈ subs f i → ∀ z z', g z = g z' := by
  intro d
  induction d with
  | zero =>
    intro i hi hg
    exact const_of_mem_subs_of_le (by omega) hg
  | succ d ih =>
    intro i hi hg
    have hin : i < n := by omega
    have hdep : ¬ DependsOn g ⟨i, hin⟩ := fun h => hno ⟨i, hin⟩ (mem_ess.mpr ⟨hg, h⟩)
    exact ih (i + 1) (by omega) (mem_subs_succ_of_not_dependsOn (i := ⟨i, hin⟩) hg hdep)

lemma decide_exists_eq_of_const {h : (Fin n → A) → Bool} (hc : ∀ z z', h z = h z')
    (z : Fin n → A) : decide (∃ z', h z' = true) = h z := by
  cases hz : h z with
  | true => exact decide_eq_true ⟨z, hz⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨z', hz'⟩
    rw [hc z' z, hz] at hz'
    cases hz'

/-- Nodes of the canonical OBDD of `f`: the pairs `(i, g)` with `g ∈ ess f i`. -/
abbrev Node (f : (Fin n → A) → Bool) : Type := Σ i : Fin n, {g // g ∈ ess f i}

/-- The position of the canonical OBDD that computes the subfunction `h`: the node `(j, h)` if
`h` depends essentially on its first variable `x_j` (that is `h ∈ ess f j`), and the sink
with the value of `h` if `h` is constant. -/
noncomputable def canonPos (f h : (Fin n → A) → Bool) : Node f ⊕ Bool :=
  if hh : ∃ j, h ∈ ess f j then .inl ⟨hh.choose, h, hh.choose_spec⟩
  else .inr (decide (∃ z, h z = true))

lemma canonPos_inl {f h : (Fin n → A) → Bool} {v : Node f} (hv : canonPos f h = .inl v) :
    v.2.1 = h := by
  unfold canonPos at hv
  split at hv
  · obtain rfl := Sum.inl.inj hv
    rfl
  · cases hv

lemma canonPos_inr {f h : (Fin n → A) → Bool} {c : Bool} (hc : canonPos f h = .inr c) :
    (∀ j, h ∉ ess f j) ∧ c = decide (∃ z, h z = true) := by
  unfold canonPos at hc
  split at hc
  · cases hc
  · next hh => exact ⟨fun j hj => hh ⟨j, hj⟩, (Sum.inr.inj hc).symm⟩

/-- In the canonical OBDD every edge goes to a node with a larger label. -/
lemma var_lt_of_canonPos_cof {f : (Fin n → A) → Bool} (v w : Node f) (b : A)
    (h : canonPos f (cof v.2.1 v.1 b) = .inl w) : v.1 < w.1 := by
  have hw : w.2.1 = cof v.2.1 v.1 b := canonPos_inl h
  have hdep : DependsOn (cof v.2.1 v.1 b) w.1 := hw ▸ (mem_ess.mp w.2.2).2
  obtain ⟨hne, hdep'⟩ := dependsOn_cof hdep
  by_contra hlt
  have hlt' : (w.1 : ℕ) < v.1 := by
    have h1 : (w.1 : ℕ) ≠ v.1 := fun h => hne (Fin.ext h)
    have h2 : ¬ ((v.1 : ℕ) < w.1) := fun h => hlt (Fin.lt_def.mpr h)
    omega
  exact not_dependsOn_of_mem_subs (mem_ess.mp v.2.2).1 hlt' hdep'

/-- **The canonical (reduced) OBDD of `f`**: the node `(i, g)` queries `x_i`, and on the answer
`b` the computation continues at the position computing `g` with `x_i` fixed to `b`. Levels
on which that subfunction does not depend are skipped. -/
noncomputable def canon (f : (Fin n → A) → Bool) : QBP (Fin n) A (Node f) where
  var v := v.1
  succ v b := canonPos f (cof v.2.1 v.1 b)
  start := canonPos f f
  rank v := n - v.1
  rank_succ v a w h := by
    have h1 := Fin.lt_def.mp (var_lt_of_canonPos_cof v w a h)
    have h2 := w.1.isLt
    omega

lemma isOrdered_canon (f : (Fin n → A) → Bool) : IsOrdered (canon f) :=
  fun v a w h => var_lt_of_canonPos_cof v w a h

/-- From the node `(i, g)` the canonical OBDD computes `g`. -/
lemma evalFrom_canon_inl (f : (Fin n → A) → Bool) (z : Fin n → A) :
    ∀ p : Node f ⊕ Bool, ∀ v, p = .inl v → (canon f).evalFrom z p = v.2.1 z := by
  intro p
  induction p using (canon f).pos_induction with
  | sink c =>
    intro v hv
    cases hv
  | node u ih =>
    intro v hv
    obtain rfl := Sum.inl.inj hv
    rw [QBP.evalFrom_inl]
    have hcof : cof u.2.1 u.1 (z u.1) z = u.2.1 z := by simp [cof]
    have hih := ih (z ((canon f).var u))
    cases hs : (canon f).succ u (z ((canon f).var u)) with
    | inl w =>
      have h2 := hih w hs
      rw [hs] at h2
      rw [h2, canonPos_inl hs]
      exact hcof
    | inr c =>
      rw [QBP.evalFrom_inr]
      obtain ⟨hno, rfl⟩ := canonPos_inr hs
      rw [← hcof]
      exact decide_exists_eq_of_const
        (const_of_forall_notMem_ess hno _ _ rfl (cof_mem_subs (mem_ess.mp u.2.2).1 _)) z

/-- The canonical OBDD computes `f`. -/
theorem eval_canon (f : (Fin n → A) → Bool) : (canon f).eval = f := by
  funext z
  show (canon f).evalFrom z (canonPos f f) = f z
  have hglue : ∀ z' : Fin n → A, glue 0 z z' = z' := fun z' => funext fun j => by simp [glue]
  have hf0 : f ∈ subs f 0 := mem_subs.mpr ⟨z, funext fun z' => by rw [hglue]⟩
  cases hs : canonPos f f with
  | inl w => rw [evalFrom_canon_inl f z _ w rfl, canonPos_inl hs]
  | inr c =>
    obtain ⟨hno, rfl⟩ := canonPos_inr hs
    rw [QBP.evalFrom_inr]
    exact decide_exists_eq_of_const (const_of_forall_notMem_ess hno _ _ rfl hf0) z

/-- The canonical OBDD has exactly `∑ i, #(ess f i)` nodes. -/
theorem card_node (f : (Fin n → A) → Bool) :
    Fintype.card (Node f) = ∑ i, (ess f i).card := by
  simp [Node]

/-- Level by level, the canonical OBDD has exactly `#(ess f i)` nodes labelled `x_i`. -/
theorem card_canon_level (f : (Fin n → A) → Bool) (i : Fin n) :
    (Finset.univ.filter fun v : Node f => (canon f).var v = i).card = (ess f i).card := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (ess f j).card ≤
      (Finset.univ.filter fun v : Node f => (canon f).var v = j).card :=
    fun j _ => card_ess_le (canon f) (isOrdered_canon f) (eval_canon f) j
  have hsum : ∑ j, (ess f j).card =
      ∑ j, (Finset.univ.filter fun v : Node f => (canon f).var v = j).card := by
    rw [← card_node, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_univ _
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)).symm

/-- **Upper bound.** Every `f` has an OBDD with exactly `∑ i, #(ess f i)` nodes. -/
theorem exists_obdd_card_eq (f : (Fin n → A) → Bool) :
    ∃ (V : Type) (_ : Fintype V) (P : QBP (Fin n) A V),
      IsOrdered P ∧ P.eval = f ∧ Fintype.card V = ∑ i, (ess f i).card :=
  ⟨Node f, inferInstance, canon f, isOrdered_canon f, eval_canon f, card_node f⟩

/-- **Exact OBDD size (Sieling–Wegener).** The least number of nodes of an OBDD (for the
natural variable order) computing `f` is `∑ i, #(ess f i)`: the number of subfunctions that
are obtained by fixing an initial segment of the variables and depend essentially on the next
variable. -/
theorem isLeast_obdd_size (f : (Fin n → A) → Bool) :
    IsLeast {s : ℕ | ∃ (V : Type) (_ : Fintype V) (P : QBP (Fin n) A V),
      IsOrdered P ∧ P.eval = f ∧ Fintype.card V = s} (∑ i, (ess f i).card) := by
  refine ⟨exists_obdd_card_eq f, ?_⟩
  rintro s ⟨V, _, P, hP, hf, rfl⟩
  exact sum_card_ess_le P hP hf

end Canonical

/-! ### Arbitrary variable orders -/

section AnyOrder

variable {n : ℕ} {ι A V : Type} [Fintype A]

/-- **Lower bound for an arbitrary variable order.** If `P` respects the order in which the
variable `k` is at position `pos k` and computes `f`, then the natural-order bound holds for
the function `y ↦ f (y ∘ pos)` whose `i`-th variable is the variable of `f` at position `i`. -/
theorem sum_card_ess_le_of_isOrderedBy [Fintype V] (pos : ι → Fin n) (P : QBP ι A V)
    (hP : IsOrderedBy pos P) {f : (ι → A) → Bool} (hf : P.eval = f) :
    ∑ i, (ess (fun y : Fin n → A => f fun k => y (pos k)) i).card ≤ Fintype.card V :=
  sum_card_ess_le (mapVar pos P) hP (funext fun y => by rw [eval_mapVar, hf])

/-- **Exact OBDD size for every variable order.** For a variable order given by a bijection
`e` between the variables and the positions `0, …, n - 1`, the least number of nodes of an
OBDD for that order computing `f` is `∑ i, #(ess f' i)` where `f' y = f (y ∘ e)`. -/
theorem isLeast_obdd_size_of_equiv (e : ι ≃ Fin n) (f : (ι → A) → Bool) :
    IsLeast {s : ℕ | ∃ (V : Type) (_ : Fintype V) (P : QBP ι A V),
      IsOrderedBy e P ∧ P.eval = f ∧ Fintype.card V = s}
      (∑ i, (ess (fun y : Fin n → A => f fun k => y (e k)) i).card) := by
  refine ⟨⟨_, inferInstance, mapVar e.symm (canon _), ?_, ?_, card_node _⟩, ?_⟩
  · intro v a w h
    simpa [mapVar] using isOrdered_canon _ v a w h
  · funext x
    rw [eval_mapVar, eval_canon]
    simp
  · rintro s ⟨V, _, P, hP, hf, rfl⟩
    exact sum_card_ess_le_of_isOrderedBy e P hP hf

end AnyOrder

/-! ### Bryant's example: the variable order matters exponentially -/

section Bryant

/-- **Bryant's function** `(x_0 ∧ x_1) ∨ (x_2 ∧ x_3) ∨ ⋯ ∨ (x_{2m-2} ∧ x_{2m-1})`. -/
def bryant (m : ℕ) (x : Fin (2 * m) → Bool) : Bool :=
  decide (∃ j : Fin m, x ⟨2 * j, by omega⟩ = true ∧ x ⟨2 * j + 1, by omega⟩ = true)

/-- Labels of the small OBDD for `bryant m`: the node `(j, false)` queries `x_{2j}` and the
node `(j, true)` queries `x_{2j+1}`. -/
def pairVar (m : ℕ) : Fin m × Bool → Fin (2 * m)
  | (j, false) => ⟨2 * j, by omega⟩
  | (j, true) => ⟨2 * j + 1, by omega⟩

/-- Where the small OBDD continues once the pair `j` has failed: at the first node of the
next pair, or at the rejecting sink after the last pair. -/
def pairNext (m : ℕ) (j : Fin m) : (Fin m × Bool) ⊕ Bool :=
  if h : (j : ℕ) + 1 < m then .inl (⟨j + 1, h⟩, false) else .inr false

/-- Successors in the small OBDD: after `x_{2j} = 1` test `x_{2j+1}`, after
`x_{2j} = x_{2j+1} = 1` accept, and after an answer `0` go on with the next pair. -/
def pairSucc (m : ℕ) : Fin m × Bool → Bool → (Fin m × Bool) ⊕ Bool
  | (j, false), true => .inl (j, true)
  | (_, true), true => .inr true
  | (j, _), false => pairNext m j

lemma pairVar_lt_of_succ (m : ℕ) : ∀ (v : Fin m × Bool) (a : Bool) (w : Fin m × Bool),
    pairSucc m v a = .inl w → pairVar m v < pairVar m w := by
  rintro ⟨j, c⟩ a w h
  cases a with
  | true =>
    cases c with
    | false =>
      obtain rfl := Sum.inl.inj h
      exact Fin.lt_def.mpr (show 2 * (j : ℕ) < 2 * j + 1 by omega)
    | true => cases h
  | false =>
    have h' : pairNext m j = .inl w := by cases c <;> exact h
    unfold pairNext at h'
    split at h'
    · obtain rfl := Sum.inl.inj h'
      cases c
      · exact Fin.lt_def.mpr (show 2 * (j : ℕ) < 2 * ((j : ℕ) + 1) by omega)
      · exact Fin.lt_def.mpr (show 2 * (j : ℕ) + 1 < 2 * ((j : ℕ) + 1) by omega)
    · cases h'

/-- **The small OBDD for Bryant's function** in the natural (interleaved) variable order: one
node for every variable, `2 * m` nodes in total. -/
def pairBP (m : ℕ) : QBP (Fin (2 * m)) Bool (Fin m × Bool) where
  var := pairVar m
  succ := pairSucc m
  start := if h : 0 < m then .inl (⟨0, h⟩, false) else .inr false
  rank v := 2 * m - pairVar m v
  rank_succ v a w h := by
    have h1 := Fin.lt_def.mp (pairVar_lt_of_succ m v a w h)
    have h2 := (pairVar m w).isLt
    omega

lemma isOrdered_pairBP (m : ℕ) : IsOrdered (pairBP m) := pairVar_lt_of_succ m

/-- The `j`-th pair of variables is satisfied by `x`. -/
def PairSat (m : ℕ) (x : Fin (2 * m) → Bool) (j : Fin m) : Prop :=
  x (pairVar m (j, false)) = true ∧ x (pairVar m (j, true)) = true

lemma bryant_eq_true_iff (m : ℕ) (x : Fin (2 * m) → Bool) :
    bryant m x = true ↔ ∃ j, PairSat m x j := by
  unfold bryant
  exact decide_eq_true_iff

lemma evalFrom_pairNext (m : ℕ) (x : Fin (2 * m) → Bool) (j : Fin m)
    (ih : ∀ h : (j : ℕ) + 1 < m,
      ((pairBP m).evalFrom x (.inl (⟨j + 1, h⟩, false)) = true ↔
        ∃ j' : Fin m, (j : ℕ) + 1 ≤ j' ∧ PairSat m x j')) :
    (pairBP m).evalFrom x (pairNext m j) = true ↔
      ∃ j' : Fin m, (j : ℕ) < j' ∧ PairSat m x j' := by
  unfold pairNext
  split
  · next h => exact ih h
  · next h =>
    rw [QBP.evalFrom_inr]
    constructor
    · intro hc
      cases hc
    · rintro ⟨j', hj', -⟩
      have := j'.isLt
      omega

/-- What the small OBDD computes from each of its nodes. -/
lemma evalFrom_pairBP (m : ℕ) (x : Fin (2 * m) → Bool) :
    ∀ (d : ℕ) (j : Fin m), m - j = d →
      ((pairBP m).evalFrom x (.inl (j, false)) = true ↔
        ∃ j' : Fin m, (j : ℕ) ≤ j' ∧ PairSat m x j') ∧
      ((pairBP m).evalFrom x (.inl (j, true)) = true ↔
        x (pairVar m (j, true)) = true ∨ ∃ j' : Fin m, (j : ℕ) < j' ∧ PairSat m x j') := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have := j.isLt
    omega
  | succ d ih =>
    intro j hj
    have hnext := evalFrom_pairNext m x j fun h =>
      (ih ⟨j + 1, h⟩ (show m - ((j : ℕ) + 1) = d by omega)).1
    have hB : (pairBP m).evalFrom x (.inl (j, true)) = true ↔
        x (pairVar m (j, true)) = true ∨ ∃ j' : Fin m, (j : ℕ) < j' ∧ PairSat m x j' := by
      rw [QBP.evalFrom_inl]
      show (pairBP m).evalFrom x (pairSucc m (j, true) (x (pairVar m (j, true)))) = true ↔ _
      cases hx : x (pairVar m (j, true)) with
      | true => simp [pairSucc]
      | false =>
        show (pairBP m).evalFrom x (pairNext m j) = true ↔ _
        rw [hnext]
        simp
    refine ⟨?_, hB⟩
    rw [QBP.evalFrom_inl]
    show (pairBP m).evalFrom x (pairSucc m (j, false) (x (pairVar m (j, false)))) = true ↔ _
    cases hx : x (pairVar m (j, false)) with
    | true =>
      show (pairBP m).evalFrom x (.inl (j, true)) = true ↔ _
      rw [hB]
      constructor
      · rintro (h | ⟨j', hj', hs⟩)
        · exact ⟨j, le_rfl, hx, h⟩
        · exact ⟨j', hj'.le, hs⟩
      · rintro ⟨j', hj', hs⟩
        by_cases hjj : (j : ℕ) = j'
        · obtain rfl : j = j' := Fin.ext hjj
          exact Or.inl hs.2
        · exact Or.inr ⟨j', by omega, hs⟩
    | false =>
      show (pairBP m).evalFrom x (pairNext m j) = true ↔ _
      rw [hnext]
      constructor
      · rintro ⟨j', hj', hs⟩
        exact ⟨j', hj'.le, hs⟩
      · rintro ⟨j', hj', hs⟩
        refine ⟨j', ?_, hs⟩
        by_contra hnot
        have hjj : j = j' := Fin.ext (by omega)
        rw [← hjj] at hs
        rw [hs.1] at hx
        cases hx

/-- The small OBDD computes Bryant's function. -/
theorem eval_pairBP (m : ℕ) : (pairBP m).eval = bryant m := by
  funext x
  rw [Bool.eq_iff_iff, bryant_eq_true_iff]
  show (pairBP m).evalFrom x (if h : 0 < m then .inl (⟨0, h⟩, false) else .inr false) = true ↔ _
  split
  · next h =>
    rw [(evalFrom_pairBP m x _ ⟨0, h⟩ rfl).1]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, Nat.zero_le _, hj⟩⟩
  · next h =>
    rw [QBP.evalFrom_inr]
    constructor
    · intro hc
      cases hc
    · rintro ⟨j, -⟩
      exact absurd (lt_of_le_of_lt (Nat.zero_le _) j.isLt) h

/-- **Bryant's function is easy in the interleaved order**: it has an OBDD for the natural
order `x_0, x_1, …, x_{2m-1}` with `2 * m` nodes. -/
theorem exists_obdd_bryant (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : QBP (Fin (2 * m)) Bool V),
      IsOrdered P ∧ P.eval = bryant m ∧ Fintype.card V = 2 * m :=
  ⟨Fin m × Bool, inferInstance, pairBP m, isOrdered_pairBP m, eval_pairBP m, by
    simp [mul_comm]⟩

/-- The variable order `x_0, x_2, …, x_{2m-2}, x_1, x_3, …, x_{2m-1}` (all even-indexed
variables first), given by the position of each variable: `x_{2j}` is at position `j` and
`x_{2j+1}` is at position `m + j`. -/
def evensFirst (m : ℕ) (k : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if (k : ℕ) % 2 = 0 then k / 2 else m + k / 2, by
    have := k.isLt
    split <;> omega⟩

lemma evensFirst_even (m : ℕ) (j : Fin m) :
    evensFirst m ⟨2 * j, by omega⟩ = ⟨j, by omega⟩ := by
  apply Fin.ext
  simp only [evensFirst]
  split <;> omega

lemma evensFirst_odd (m : ℕ) (j : Fin m) :
    evensFirst m ⟨2 * j + 1, by omega⟩ = ⟨m + j, by omega⟩ := by
  apply Fin.ext
  simp only [evensFirst]
  split <;> omega

lemma evensFirst_injective (m : ℕ) : Function.Injective (evensFirst m) := by
  intro k k' h
  have h' := congrArg Fin.val h
  simp only [evensFirst] at h'
  have hk := k.isLt
  have hk' := k'.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

/-- `evensFirst m` is a genuine variable order: a bijection between variables and positions. -/
lemma evensFirst_bijective (m : ℕ) : Function.Bijective (evensFirst m) :=
  Finite.injective_iff_bijective.mp (evensFirst_injective m)

/-- Bryant's function with every variable renamed to its position in the order
`evensFirst`: the function `⋁ j, y_j ∧ y_{m+j}`. -/
def bryantSep (m : ℕ) (y : Fin (2 * m) → Bool) : Bool :=
  bryant m fun k => y (evensFirst m k)

lemma bryantSep_eq_true_iff (m : ℕ) (y : Fin (2 * m) → Bool) :
    bryantSep m y = true ↔
      ∃ j : Fin m, y ⟨j, by omega⟩ = true ∧ y ⟨m + j, by omega⟩ = true := by
  unfold bryantSep bryant
  rw [decide_eq_true_iff]
  simp only [evensFirst_even, evensFirst_odd]

/-- An assignment of the first `m` variables, extended by `false`. -/
def pad (m : ℕ) (a : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun k => if h : (k : ℕ) < m then a ⟨k, h⟩ else false

/-- After fixing the first `m` variables of `bryantSep m` to `a`, the subfunction is the
disjunction of the variables `y_{m+j}` with `a j = 1`. -/
lemma bryantSep_glue (m : ℕ) (a : Fin m → Bool) (z : Fin (2 * m) → Bool) :
    bryantSep m (glue m (pad m a) z) = true ↔
      ∃ j : Fin m, a j = true ∧ z ⟨m + j, by omega⟩ = true := by
  rw [bryantSep_eq_true_iff]
  have h0 : ∀ j : Fin m, glue m (pad m a) z ⟨j, by omega⟩ = a j := fun j => by
    simp [glue, pad]
  have h1 : ∀ j : Fin m, glue m (pad m a) z ⟨m + j, by omega⟩ = z ⟨m + j, by omega⟩ :=
    fun j => by simp [glue]
  simp only [h0, h1]

/-- The assignment whose only `true` variable is `y_{m+j}`. -/
def spike (m : ℕ) (j : Fin m) : Fin (2 * m) → Bool := fun k => decide ((k : ℕ) = m + j)

lemma bryantSep_glue_spike (m : ℕ) (a : Fin m → Bool) (j : Fin m) :
    bryantSep m (glue m (pad m a) (spike m j)) = a j := by
  rw [Bool.eq_iff_iff, bryantSep_glue]
  constructor
  · rintro ⟨j', ha, hs⟩
    have hjj : (j' : ℕ) = j := by simpa [spike] using hs
    rwa [← Fin.ext hjj]
  · intro ha
    exact ⟨j, ha, by simp [spike]⟩

/-- Fixing the `m` even-indexed variables of Bryant's function in all possible ways gives
`2 ^ m` different subfunctions, of which `2 ^ m - 1` are not constant. -/
theorem two_pow_sub_one_le_card_nonconst (m : ℕ) :
    2 ^ m - 1 ≤ (nonconst (bryantSep m) m).card := by
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).erase fun _ => false).card
      = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun a z => bryantSep m (glue m (pad m a) z)) ?_ ?_
  · intro a ha
    have hne : a ≠ fun _ => false := (Finset.mem_erase.mp ha).1
    obtain ⟨j, hj⟩ : ∃ j, a j = true := by
      by_contra hcon
      exact hne (funext fun j => by simpa using fun h => hcon ⟨j, h⟩)
    refine mem_nonconst.mpr ⟨mem_subs.mpr ⟨pad m a, rfl⟩, fun _ => false, fun _ => true, ?_⟩
    have h1 : bryantSep m (glue m (pad m a) fun _ => false) = false := by
      rw [← Bool.not_eq_true, bryantSep_glue]
      simp
    have h2 : bryantSep m (glue m (pad m a) fun _ => true) = true := by
      rw [bryantSep_glue]
      exact ⟨j, hj, rfl⟩
    show bryantSep m (glue m (pad m a) fun _ => false)
      ≠ bryantSep m (glue m (pad m a) fun _ => true)
    rw [h1, h2]
    exact Bool.false_ne_true
  · intro a _ a' _ h
    funext j
    have hj := congrFun h (spike m j)
    simpa only [bryantSep_glue_spike] using hj

/-- **Bryant's function is hard in the separated order**: every OBDD for the variable order
`x_0, x_2, …, x_{2m-2}, x_1, x_3, …, x_{2m-1}` computing it has at least `2 ^ m - 1` nodes. -/
theorem bryant_evensFirst_lower (m : ℕ) {V : Type} [Fintype V] (P : QBP (Fin (2 * m)) Bool V)
    (hP : IsOrderedBy (evensFirst m) P) (hf : P.eval = bryant m) :
    2 ^ m - 1 ≤ Fintype.card V := by
  have hP' : IsOrdered (mapVar (evensFirst m) P) := hP
  have hf' : (mapVar (evensFirst m) P).eval = bryantSep m := by
    funext y
    rw [eval_mapVar, hf]
    rfl
  calc 2 ^ m - 1 ≤ (nonconst (bryantSep m) m).card := two_pow_sub_one_le_card_nonconst m
    _ ≤ (Finset.univ.filter fun v => m ≤ ((mapVar (evensFirst m) P).var v : ℕ)).card :=
        card_nonconst_le _ hP' hf' m
    _ ≤ Fintype.card V := by
        rw [← Finset.card_univ]
        exact Finset.card_filter_le _ _

/-- OBDDs for the separated order computing Bryant's function exist, so the hypotheses of
`bryant_evensFirst_lower` can be met. -/
theorem exists_obdd_bryant_evensFirst (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (P : QBP (Fin (2 * m)) Bool V),
      IsOrderedBy (evensFirst m) P ∧ P.eval = bryant m := by
  obtain ⟨V, hV, P, hP, hf, -⟩ :=
    (isLeast_obdd_size_of_equiv (Equiv.ofBijective _ (evensFirst_bijective m)) (bryant m)).1
  exact ⟨V, hV, P, hP, hf⟩

/-- **The variable order matters exponentially (Bryant).** The function
`(x_0 ∧ x_1) ∨ ⋯ ∨ (x_{2m-2} ∧ x_{2m-1})` has an OBDD with `2 * m` nodes for the natural
variable order, while every OBDD computing it for the variable order `evensFirst m` (a
bijection: all even-indexed variables first) has at least `2 ^ m - 1` nodes. -/
theorem bryant_separation (m : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (P : QBP (Fin (2 * m)) Bool V),
      IsOrdered P ∧ P.eval = bryant m ∧ Fintype.card V = 2 * m) ∧
    Function.Bijective (evensFirst m) ∧
    ∀ (V : Type) [Fintype V] (P : QBP (Fin (2 * m)) Bool V),
      IsOrderedBy (evensFirst m) P → P.eval = bryant m → 2 ^ m - 1 ≤ Fintype.card V :=
  ⟨exists_obdd_bryant m, evensFirst_bijective m, fun _ _ P hP hf =>
    bryant_evensFirst_lower m P hP hf⟩

end Bryant

/-! ### A function that is hard for every variable order -/

section EveryOrder

variable {F ι κ V : Type} [Field F] [DecidableEq ι] [Fintype ι] [DecidableEq F] [Fintype F]
  [Fintype V] [Preorder κ]

/-- **Reed–Solomon codes are hard for every variable order.** Every OBDD over the alphabet
`F`, for any variable order `pos`, that decides membership in the Reed–Solomon code of
dimension `k` and length `n` has at least `1 + q + ⋯ + q ^ (m - 1)` nodes, where `q = |F|`,
for every `m` with `m ≤ k` and `m ≤ n - k`. -/
theorem rs_obdd_lower_bound (pos : ι → κ) (t : ι → F) (ht : Function.Injective t) {k m : ℕ}
    (hmk : m ≤ k) (hmn : m + k ≤ Fintype.card ι) (P : QBP ι F V) (hP : IsOrderedBy pos P)
    (hf : ∀ x, P.eval x = charFun (rsCode t k) x) :
    ∑ d ∈ Finset.range m, Fintype.card F ^ d ≤ Fintype.card V :=
  rs_readOnce_lower_bound t ht hmk hmn P hP.isReadOnce hf

omit [DecidableEq ι] [Fintype ι] in
/-- **The low-degree test is hard for every variable order.** With one variable `x u` for
every element `u` of a field `F` with `q` elements, every OBDD, for any variable order, that
decides whether `u ↦ x u` is a polynomial function of degree less than `q / 2` has at least
`q ^ (q / 2 - 1)` nodes. -/
theorem lowDegree_obdd_lower_bound (pos : F → κ) (P : QBP F F V) (hP : IsOrderedBy pos P)
    (hf : ∀ x, P.eval x = charFun (rsCode (id : F → F) (Fintype.card F / 2)) x) :
    Fintype.card F ^ (Fintype.card F / 2 - 1) ≤ Fintype.card V :=
  lowDegree_readOnce_lower_bound P hP.isReadOnce hf

end EveryOrder

/-! ### A Boolean function that is hard for every variable order -/

section BitEncoding

variable {ι A : Type} {r : ℕ}

/-- The word over the alphabet `A` encoded by a word of bits: the symbol at position `i` is
decoded from the `r` bits `y (i, 0), …, y (i, r - 1)`. -/
def decodeWord (enc : A ≃ (Fin r → Bool)) (y : ι × Fin r → Bool) : ι → A :=
  fun i => enc.symm fun b => y (i, b)

/-- The bit encoding of a word over the alphabet `A`. -/
def encodeWord (enc : A ≃ (Fin r → Bool)) (c : ι → A) : ι × Fin r → Bool :=
  fun p => enc (c p.1) p.2

lemma decodeWord_encodeWord (enc : A ≃ (Fin r → Bool)) (c : ι → A) :
    decodeWord enc (encodeWord enc c) = c := by
  funext i
  simp [decodeWord, encodeWord]

lemma encodeWord_decodeWord (enc : A ≃ (Fin r → Bool)) (y : ι × Fin r → Bool) :
    encodeWord enc (decodeWord enc y) = y := by
  funext ⟨i, b⟩
  simp [decodeWord, encodeWord]

/-- The bit encoding of a code `C` over the alphabet `A`: the set of bit words that decode to
a word of `C`. -/
def bitCode (enc : A ≃ (Fin r → Bool)) (C : Set (ι → A)) : Set (ι × Fin r → Bool) :=
  {y | decodeWord enc y ∈ C}

/-- If any `m` symbols of a code are free, then any `m` bits of its bit encoding are free. -/
lemma bitCode_free [DecidableEq ι] [Fintype ι] (enc : A ≃ (Fin r → Bool)) (C : Set (ι → A))
    (m : ℕ) (hm : m ≤ Fintype.card ι)
    (hfree : ∀ Y : Finset ι, Y.card = m → ∀ a : ι → A, ∃ c ∈ C, ∀ i ∈ Y, c i = a i)
    (Y : Finset (ι × Fin r)) (hY : Y.card = m) (a : ι × Fin r → Bool) :
    ∃ y ∈ bitCode enc C, ∀ p ∈ Y, y p = a p := by
  have hcard : (Y.image Prod.fst).card ≤ m := hY ▸ Finset.card_image_le
  obtain ⟨Y', hsub, -, hY'⟩ := Finset.exists_subsuperset_card_eq (n := m)
    (Finset.subset_univ (Y.image Prod.fst)) hcard (by rwa [Finset.card_univ])
  obtain ⟨c, hc, hca⟩ := hfree Y' hY' (decodeWord enc a)
  refine ⟨encodeWord enc c, ?_, ?_⟩
  · show decodeWord enc (encodeWord enc c) ∈ C
    rw [decodeWord_encodeWord]
    exact hc
  · rintro ⟨i, b⟩ hp
    have hi : i ∈ Y' := hsub (Finset.mem_image.mpr ⟨(i, b), hp, rfl⟩)
    show enc (c i) b = a (i, b)
    rw [hca i hi]
    simp [decodeWord]

/-- Different words of the bit encoding differ in at least as many bits as the decoded words
differ in symbols. -/
lemma bitCode_dist [DecidableEq ι] [Fintype ι] [DecidableEq A] (enc : A ≃ (Fin r → Bool))
    (C : Set (ι → A)) (m : ℕ)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → m < (Finset.univ.filter fun i => c i ≠ c' i).card)
    (y : ι × Fin r → Bool) (hy : y ∈ bitCode enc C) (y' : ι × Fin r → Bool)
    (hy' : y' ∈ bitCode enc C) (hne : y ≠ y') :
    m < (Finset.univ.filter fun p => y p ≠ y' p).card := by
  have hdec : decodeWord enc y ≠ decodeWord enc y' := fun h => hne (by
    rw [← encodeWord_decodeWord enc y, h, encodeWord_decodeWord])
  refine (hdist _ hy _ hy' hdec).trans_le ?_
  have hsub : (Finset.univ.filter fun i => decodeWord enc y i ≠ decodeWord enc y' i) ⊆
      (Finset.univ.filter fun p : ι × Fin r => y p ≠ y' p).image Prod.fst := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb⟩ : ∃ b, y (i, b) ≠ y' (i, b) := by
      by_contra hcon
      exact hi' (congrArg enc.symm (funext fun b => not_not.mp fun hb => hcon ⟨b, hb⟩))
    exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

variable [DecidableEq ι] [Fintype ι] {V : Type} [Fintype V]

/-- **Read-once lower bound for bit-encoded codes.** Let `C` be a code over an alphabet that
is encoded by `r ≥ 1` bits per symbol, such that any `m` symbols are free in `C` and different
words of `C` differ in more than `m` symbols. Then every read-once Boolean branching program
deciding membership in the bit encoding of `C` has at least `2 ^ m - 1` nodes. -/
theorem bitCode_readOnce_lower_bound [DecidableEq A] (enc : A ≃ (Fin r → Bool))
    (C : Set (ι → A)) (m : ℕ) (hm : m ≤ Fintype.card ι) (hr : 0 < r)
    (hfree : ∀ Y : Finset ι, Y.card = m → ∀ a : ι → A, ∃ c ∈ C, ∀ i ∈ Y, c i = a i)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → m < (Finset.univ.filter fun i => c i ≠ c' i).card)
    (P : QBP (ι × Fin r) Bool V) (hRO : P.IsReadOnce)
    (hP : ∀ y, P.eval y = charFun (bitCode enc C) y) : 2 ^ m - 1 ≤ Fintype.card V := by
  have hm' : m ≤ Fintype.card (ι × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hm.trans (Nat.le_mul_of_pos_right _ hr)
  have h := code_readOnce_lower_bound (bitCode enc C) m hm' (by simp)
    (bitCode_free enc C m hm hfree) (bitCode_dist enc C m hdist) P hRO hP
  rw [Fintype.card_bool, Nat.geomSum_eq le_rfl] at h
  simpa using h

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- **Bit-encoded Reed–Solomon codes need large read-once programs.** For a finite field `F`
whose elements are encoded by `r ≥ 1` bits, every read-once Boolean branching program deciding
whether its input is the bit encoding of a word of the Reed–Solomon code of dimension `k` and
length `n` has at least `2 ^ m - 1` nodes, for every `m` with `m ≤ k` and `m ≤ n - k`. -/
theorem bitRS_readOnce_lower_bound (hr : 0 < r) (enc : F ≃ (Fin r → Bool)) (t : ι → F)
    (ht : Function.Injective t) {k m : ℕ} (hmk : m ≤ k) (hmn : m + k ≤ Fintype.card ι)
    (P : QBP (ι × Fin r) Bool V) (hRO : P.IsReadOnce)
    (hP : ∀ y, P.eval y = charFun (bitCode enc (rsCode t k)) y) :
    2 ^ m - 1 ≤ Fintype.card V :=
  bitCode_readOnce_lower_bound enc _ m (by omega) hr
    (fun Y hY a => rsCode_free t ht hmk Y hY a)
    (fun c hc c' hc' hne => rsCode_dist t ht hmn c hc c' hc' hne) P hRO hP

omit [DecidableEq ι] [Fintype ι] in
/-- **A Boolean function that needs large read-once programs.** Let `F` be a field with
`2 ^ r` elements, encoded by `r` bits. The Boolean function of the `N = r * 2 ^ r` bits of a
table `F → F` that tests whether the table is a polynomial function of degree less than
`2 ^ (r - 1)` needs read-once branching programs with at least `2 ^ 2 ^ (r - 1) - 1` nodes,
that is `2 ^ (N / (2 * r)) - 1`. -/
theorem bitLowDegree_readOnce_lower_bound (hr : 0 < r) (enc : F ≃ (Fin r → Bool))
    (P : QBP (F × Fin r) Bool V) (hRO : P.IsReadOnce)
    (hP : ∀ y, P.eval y = charFun (bitCode enc (rsCode (id : F → F) (2 ^ (r - 1)))) y) :
    2 ^ 2 ^ (r - 1) - 1 ≤ Fintype.card V := by
  have hq : Fintype.card F = 2 ^ r := by
    rw [Fintype.card_congr enc]
    simp
  have hmn : 2 ^ (r - 1) + 2 ^ (r - 1) ≤ Fintype.card F := by
    have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  exact bitRS_readOnce_lower_bound hr enc (id : F → F) Function.injective_id le_rfl hmn P hRO hP

omit [DecidableEq ι] [Fintype ι] in
/-- **A Boolean function that is hard for every variable order.** The bit-encoded low-degree
test of `bitLowDegree_readOnce_lower_bound` needs at least `2 ^ 2 ^ (r - 1) - 1` nodes in
every OBDD, whatever the variable order `pos`. -/
theorem bitLowDegree_obdd_lower_bound {κ : Type} [Preorder κ] (hr : 0 < r)
    (enc : F ≃ (Fin r → Bool)) (pos : F × Fin r → κ) (P : QBP (F × Fin r) Bool V)
    (hP : IsOrderedBy pos P)
    (hf : ∀ y, P.eval y = charFun (bitCode enc (rsCode (id : F → F) (2 ^ (r - 1)))) y) :
    2 ^ 2 ^ (r - 1) - 1 ≤ Fintype.card V :=
  bitLowDegree_readOnce_lower_bound hr enc P hP.isReadOnce hf

/-- The hypotheses of `bitLowDegree_obdd_lower_bound` can be met for every `r ≥ 1`: there is a
field with `2 ^ r` elements and a bit encoding of it, and for these the lower bound holds. -/
theorem exists_boolean_hard_for_every_order (r : ℕ) (hr : 0 < r) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (enc : F ≃ (Fin r → Bool)),
      ∀ (κ : Type) [Preorder κ] (pos : F × Fin r → κ) (V : Type) [Fintype V]
        (P : QBP (F × Fin r) Bool V), IsOrderedBy pos P →
        (∀ y, P.eval y = charFun (bitCode enc (rsCode (id : F → F) (2 ^ (r - 1)))) y) →
        2 ^ 2 ^ (r - 1) - 1 ≤ Fintype.card V := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  classical
  obtain ⟨enc⟩ : Nonempty (GaloisField 2 r ≃ (Fin r → Bool)) := by
    rw [← Finite.card_eq, GaloisField.card 2 r (by omega)]
    simp
  exact ⟨GaloisField 2 r, inferInstance, hfin, inferInstance, enc, fun κ _ pos V _ P hP hf =>
    bitLowDegree_obdd_lower_bound hr enc pos P hP hf⟩

end BitEncoding

end PvsNP.OBDD
