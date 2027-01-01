import Mathlib
import PvsNP.BranchingNechiporuk

/-!
# Read-once branching programs: an exponential lower bound for an explicit function

This file proves the classical exponential lower bound for *read-once* branching programs
(programs in which no path queries a variable twice) by the "mixed function" criterion of
Simon–Szegedy and Jukna, applies it to the low-degree test (membership in a Reed–Solomon
code), and shows that the same function has small branching programs once the read-once
restriction is dropped.

## What is proved

* `QBP ι A V` is the type of deterministic branching programs over variables `ι` with values
  in a finite alphabet `A` and query nodes `V`: every node queries a variable and has one
  successor (a node or a `0`/`1` sink) for each answer, and a height function `rank` certifies
  that the graph is acyclic. `QBP.eval` is the computed function and the size is
  `Fintype.card V`. For `A = Bool` this is the model of `PvsNP/BranchingNechiporuk.lean`
  (`QBP.ofBP`, `QBP.eval_ofBP`).
* `QBP.IsReadOnce`: no node reachable from a successor of `v` queries the variable of `v`.
  By `QBP.isReadOnce_iff` this says: if `w` can be reached from `v` by at least one edge, then
  `w` and `v` query different variables.
* `Mixed f m`: for every set `Y` of exactly `m` variables, two assignments that differ on `Y`
  are separated by some assignment of the other variables.
* `QBP.sum_pow_le_card` (the lower bound): a read-once program over an alphabet of size
  `q ≥ 2` computing an `m`-mixed function of at least `m` variables has at least
  `1 + q + ⋯ + q ^ (m - 1)` query nodes. Variants: `QBP.sum_pow_le_card_of_eval_eq`,
  `QBP.pow_le_card_of_eval_eq` (`q ^ (m - 1) ≤ size`), `QBP.geom_le_card_of_eval_eq`
  (`(q ^ m - 1) / (q - 1) ≤ size`).
* `QBP.exists_isReadOnce`: every function is computed by some read-once program (a decision
  tree), so the hypotheses of the lower bound are satisfiable.
* `mixed_charFun`: if every assignment of any `m` coordinates extends to a word of a code `C`
  and different words of `C` differ in more than `m` coordinates, then membership in `C` is
  `m`-mixed. `rs_mixed`: this holds for the Reed–Solomon code `rsCode t k` of length `n`
  whenever `m ≤ k` and `m ≤ n - k`.
* `rs_readOnce_lower_bound`: read-once programs over the alphabet `F` for the Reed–Solomon
  code need `1 + q + ⋯ + q ^ (m - 1)` nodes. `lowDegree_readOnce_lower_bound`: with one
  variable for every element of a field with `q` elements, deciding "the input is a polynomial
  function of degree `< q / 2`" needs at least `q ^ (q / 2 - 1)` nodes, which is exponential
  in the number `q` of variables (`lowDegree_readOnce_lower_bound_zmod` for `F = ZMod p`).
* `exists_rs_program` (the contrast): without the read-once restriction the Reed–Solomon code
  has a branching program with exactly `(n - k) * (k + 1) * (2 * q)` nodes.
  `lowDegree_separation` puts both together: the low-degree test has a program with at most
  `2 * q ^ 3` nodes, and every read-once program for it has at least `q ^ (q / 2 - 1)` nodes.
* `code_readOnce_lower_bound_bool`: the Boolean form of the code criterion, `2 ^ m - 1` nodes.
  It is a conditional statement: no explicit family of Boolean codes is constructed here.

## Idea of the proofs

Lower bound. Follow a sequence of fewer than `m` answers from the start. Because the program
is read-once, the variables queried along the path are different, some input follows the
path, and none of these variables is queried again below the end of the path. So on all
inputs that agree with the path, the function equals the function computed from the end of
the path, which does not depend on the queried variables. If the path ended in a sink, the
function would be constant after fixing fewer than `m` variables, which a mixed function
does not allow (`QBP.follow_isNode`). If two different paths ended in the same node, then
either one of them queries a variable the other does not, and the function would not depend
on it after fixing fewer than `m` variables, or they query the same set of variables with
different answers and still leave the same subfunction; both contradict mixedness
(`QBP.follow_injective`). So the `1 + q + ⋯ + q ^ (m - 1)` answer sequences of length less
than `m` lead to different nodes.

Reed–Solomon. Any values on `m ≤ k` points extend to a polynomial of degree less than `k`
(Lagrange interpolation), and two polynomials of degree less than `k` that agree on `k`
points are equal, so different codewords differ in more than `n - k ≥ m` coordinates.

Upper bound. Fix a set `K` of `k` coordinates. A word is a codeword iff each of the other
`n - k` coordinates equals a fixed linear combination of the coordinates in `K` (the value of
the interpolant). The program checks these equations one after the other; its state is the
partial sum together with one bit recording whether all checks so far succeeded
(`QBP.seq` is the general construction of such an oblivious program).

## What is NOT proved

This is a lower bound for READ-ONCE branching programs only, a restricted model. The function
used is easy for unrestricted branching programs, as `exists_rs_program` shows, so the result
gives no lower bound for general branching programs, nothing about Boolean circuits and
nothing about P versus NP. The explicit function is over the alphabet `F`; no explicit
Boolean function with a large read-once complexity is constructed (only the conditional
`code_readOnce_lower_bound_bool`).
-/

namespace PvsNP.ReadOnce

/-- A deterministic branching program over variables `ι` with values in an alphabet `A` and
inner (query) nodes `V`. Each node queries a variable and has a successor for each possible
answer `a : A`; a successor is another node or a sink labelled by a Boolean. The field `rank`
is a height function along which every edge descends, so the graph is acyclic. The size of
the program is the number of query nodes, `Fintype.card V`. -/
structure QBP (ι A V : Type) where
  /-- the variable queried at a node -/
  var : V → ι
  /-- the successor of a node for each answer: a node (`Sum.inl`) or a sink (`Sum.inr`) -/
  succ : V → A → V ⊕ Bool
  /-- where the computation starts: a node, or a sink for a constant program -/
  start : V ⊕ Bool
  /-- a height function witnessing acyclicity -/
  rank : V → ℕ
  /-- every edge between nodes goes strictly down in height -/
  rank_succ : ∀ v a w, succ v a = Sum.inl w → rank w < rank v

namespace QBP

variable {ι A V : Type}

/-- Height of a position (a node or a sink): sinks have height `0`. -/
def prank (P : QBP ι A V) : V ⊕ Bool → ℕ
  | .inl v => P.rank v + 1
  | .inr _ => 0

lemma prank_succ_lt (P : QBP ι A V) (v : V) (a : A) :
    P.prank (P.succ v a) < P.prank (.inl v) := by
  cases h : P.succ v a with
  | inl w =>
    have := P.rank_succ v a w h
    simp only [prank]
    omega
  | inr c => simp [prank]

/-- The output of the program on input `x` when started from a given position. -/
def evalFrom (P : QBP ι A V) (x : ι → A) : V ⊕ Bool → Bool
  | .inr c => c
  | .inl v => evalFrom P x (P.succ v (x (P.var v)))
termination_by p => P.prank p
decreasing_by exact P.prank_succ_lt v _

/-- The function computed by a branching program. -/
def eval (P : QBP ι A V) (x : ι → A) : Bool := P.evalFrom x P.start

@[simp] lemma evalFrom_inr (P : QBP ι A V) (x : ι → A) (c : Bool) :
    P.evalFrom x (.inr c) = c := by
  rw [evalFrom]

lemma evalFrom_inl (P : QBP ι A V) (x : ι → A) (v : V) :
    P.evalFrom x (.inl v) = P.evalFrom x (P.succ v (x (P.var v))) := by
  rw [evalFrom]

/-- Induction over positions of a branching program, from the sinks upwards. -/
theorem pos_induction (P : QBP ι A V) {motive : V ⊕ Bool → Prop}
    (sink : ∀ c, motive (.inr c))
    (node : ∀ v, (∀ a, motive (P.succ v a)) → motive (.inl v)) : ∀ p, motive p := by
  have key : ∀ n p, P.prank p < n → motive p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      omega
    | succ n ih =>
      intro p hp
      cases p with
      | inr c => exact sink c
      | inl v =>
        refine node v fun a => ih _ ?_
        have := P.prank_succ_lt v a
        omega
  exact fun p => key _ p (Nat.lt_succ_self _)

/-! ### Reachability and the read-once condition -/

/-- `P.Reach p q`: the position `q` can be reached from the position `p` along edges of the
graph (in zero or more steps). -/
inductive Reach (P : QBP ι A V) : V ⊕ Bool → V ⊕ Bool → Prop
  | refl (p : V ⊕ Bool) : Reach P p p
  | step (v : V) (a : A) (q : V ⊕ Bool) : Reach P (P.succ v a) q → Reach P (.inl v) q

lemma Reach.trans {P : QBP ι A V} {p q r : V ⊕ Bool} (h1 : P.Reach p q)
    (h2 : P.Reach q r) : P.Reach p r := by
  induction h1 with
  | refl => exact h2
  | step v a q _ ih => exact .step v a _ (ih h2)

lemma Reach.prank_le {P : QBP ι A V} {p q : V ⊕ Bool} (h : P.Reach p q) :
    P.prank q ≤ P.prank p := by
  induction h with
  | refl => exact le_rfl
  | step v a q _ ih => exact ih.trans (P.prank_succ_lt v a).le

/-- A branching program is **read-once** if on every path of its graph no variable is queried
twice: a node reachable from a successor of `v` never queries the variable of `v`. -/
def IsReadOnce (P : QBP ι A V) : Prop :=
  ∀ v a w, P.Reach (P.succ v a) (.inl w) → P.var w ≠ P.var v

/-- The edge relation between query nodes: `w` is a successor of `v`. -/
def Edge (P : QBP ι A V) (v w : V) : Prop := ∃ a, P.succ v a = .inl w

lemma Reach.eq_of_inr {P : QBP ι A V} {c : Bool} {q : V ⊕ Bool} (h : P.Reach (.inr c) q) :
    q = .inr c := by
  cases h
  rfl

/-- Between nodes, `Reach` is the reflexive transitive closure of the edge relation. -/
lemma reach_inl_iff (P : QBP ι A V) (v w : V) :
    P.Reach (.inl v) (.inl w) ↔ Relation.ReflTransGen P.Edge v w := by
  constructor
  · intro h
    have key : ∀ p q, P.Reach p q → ∀ v w, p = .inl v → q = .inl w →
        Relation.ReflTransGen P.Edge v w := by
      intro p q h
      induction h with
      | refl p =>
        intro v w hv hw
        have hvw : v = w := Sum.inl.inj (hv.symm.trans hw)
        rw [hvw]
      | step v' a q h ih =>
        intro v w hv hw
        obtain rfl : v' = v := Sum.inl.inj hv
        cases hs : P.succ v' a with
        | inl u => exact Relation.ReflTransGen.head ⟨a, hs⟩ (ih u w hs hw)
        | inr c =>
          rw [hs] at h
          have h' := h.eq_of_inr
          rw [hw] at h'
          cases h'
    exact key _ _ h v w rfl rfl
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head hvu _ ih =>
      obtain ⟨a, ha⟩ := hvu
      exact .step _ a _ (ha ▸ ih)

/-- The read-once condition in terms of the edge relation: whenever `w` can be reached from
`v` by at least one edge, `w` and `v` query different variables. -/
theorem isReadOnce_iff (P : QBP ι A V) :
    P.IsReadOnce ↔ ∀ v w, Relation.TransGen P.Edge v w → P.var w ≠ P.var v := by
  constructor
  · intro hRO v w h
    obtain ⟨u, ⟨a, ha⟩, huw⟩ := Relation.TransGen.head'_iff.mp h
    exact hRO v a w (ha ▸ (P.reach_inl_iff u w).mpr huw)
  · intro h v a w hw
    cases hs : P.succ v a with
    | inl u =>
      rw [hs] at hw
      exact h v w (Relation.TransGen.head'_iff.mpr ⟨u, ⟨a, hs⟩, (P.reach_inl_iff u w).mp hw⟩)
    | inr c =>
      rw [hs] at hw
      cases hw.eq_of_inr

/-- The output from a position depends only on the variables queried at reachable nodes. -/
lemma evalFrom_congr (P : QBP ι A V) (x x' : ι → A) (p : V ⊕ Bool)
    (h : ∀ w, P.Reach p (.inl w) → x (P.var w) = x' (P.var w)) :
    P.evalFrom x p = P.evalFrom x' p := by
  induction p using P.pos_induction with
  | sink c => simp
  | node v ih =>
    rw [evalFrom_inl, evalFrom_inl, ← h v (.refl _)]
    exact ih _ fun w hw => h w (.step v _ _ hw)

/-! ### Following a sequence of answers -/

/-- The position reached from `p` after the answers `l` (staying at a sink once reached). -/
def follow (P : QBP ι A V) : V ⊕ Bool → List A → V ⊕ Bool
  | p, [] => p
  | .inr c, _ :: _ => .inr c
  | .inl v, a :: l => follow P (P.succ v a) l

/-- The list of (queried variable, answer) pairs along the path from `p` with answers `l`. -/
def trace (P : QBP ι A V) : V ⊕ Bool → List A → List (ι × A)
  | _, [] => []
  | .inr _, _ :: _ => []
  | .inl v, a :: l => (P.var v, a) :: trace P (P.succ v a) l

@[simp] lemma follow_nil (P : QBP ι A V) (p : V ⊕ Bool) : P.follow p [] = p := by
  cases p <;> rfl

@[simp] lemma follow_inr_cons (P : QBP ι A V) (c : Bool) (a : A) (l : List A) :
    P.follow (.inr c) (a :: l) = .inr c := rfl

@[simp] lemma follow_inl_cons (P : QBP ι A V) (v : V) (a : A) (l : List A) :
    P.follow (.inl v) (a :: l) = P.follow (P.succ v a) l := rfl

@[simp] lemma trace_nil (P : QBP ι A V) (p : V ⊕ Bool) : P.trace p [] = [] := by
  cases p <;> rfl

@[simp] lemma trace_inr_cons (P : QBP ι A V) (c : Bool) (a : A) (l : List A) :
    P.trace (.inr c) (a :: l) = [] := rfl

@[simp] lemma trace_inl_cons (P : QBP ι A V) (v : V) (a : A) (l : List A) :
    P.trace (.inl v) (a :: l) = (P.var v, a) :: P.trace (P.succ v a) l := rfl

/-- An input is consistent with a list of (variable, answer) pairs if it gives those
answers. -/
def Consistent (x : ι → A) (l : List (ι × A)) : Prop := ∀ e ∈ l, x e.1 = e.2

lemma reach_follow (P : QBP ι A V) : ∀ (l : List A) (p : V ⊕ Bool), P.Reach p (P.follow p l)
  | [], p => by
    rw [follow_nil]
    exact .refl p
  | _ :: _, .inr c => .refl _
  | a :: l, .inl v => .step v a _ (reach_follow P l _)

lemma prank_follow_le (P : QBP ι A V) (l : List A) (p : V ⊕ Bool) :
    P.prank (P.follow p l) ≤ P.prank p :=
  (P.reach_follow l p).prank_le

lemma length_trace_le (P : QBP ι A V) :
    ∀ (l : List A) (p : V ⊕ Bool), (P.trace p l).length ≤ l.length
  | [], p => by simp
  | _ :: _, .inr c => by simp
  | a :: l, .inl v => by simpa using length_trace_le P l _

/-- Every pair in the trace comes from a node `w` on the path: `w` is reachable from the
starting position and the end of the path is reachable from the successor of `w` taken. -/
lemma mem_trace (P : QBP ι A V) : ∀ (l : List A) (p : V ⊕ Bool) (e : ι × A),
    e ∈ P.trace p l →
      ∃ w, P.var w = e.1 ∧ P.Reach p (.inl w) ∧ P.Reach (P.succ w e.2) (P.follow p l)
  | [], p, e, h => by simp at h
  | _ :: _, .inr c, e, h => by simp at h
  | a :: l, .inl v, e, h => by
    rw [trace_inl_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨v, rfl, .refl _, reach_follow P l _⟩
    · obtain ⟨w, hw, h1, h2⟩ := mem_trace P l _ e h
      exact ⟨w, hw, .step v a _ h1, h2⟩

/-- An input consistent with the trace of a path follows that path. -/
lemma evalFrom_follow (P : QBP ι A V) (x : ι → A) : ∀ (l : List A) (p : V ⊕ Bool),
    Consistent x (P.trace p l) → P.evalFrom x (P.follow p l) = P.evalFrom x p
  | [], p, _ => by rw [follow_nil]
  | _ :: _, .inr c, _ => rfl
  | a :: l, .inl v, h => by
    have ha : x (P.var v) = a := h (P.var v, a) (by simp)
    rw [follow_inl_cons, evalFrom_inl, ha]
    exact evalFrom_follow P x l _ fun e he => h e (List.mem_cons_of_mem _ he)

/-- In a read-once program every path is followed by some input. -/
lemma exists_consistent [Nonempty A] (P : QBP ι A V) (hRO : P.IsReadOnce) :
    ∀ (l : List A) (p : V ⊕ Bool), ∃ x : ι → A, Consistent x (P.trace p l)
  | [], p => ⟨fun _ => Classical.arbitrary A, by simp [Consistent]⟩
  | _ :: _, .inr c => ⟨fun _ => Classical.arbitrary A, by simp [Consistent]⟩
  | a :: l, .inl v => by
    classical
    obtain ⟨x, hx⟩ := exists_consistent P hRO l (P.succ v a)
    refine ⟨Function.update x (P.var v) a, ?_⟩
    intro e he
    rw [trace_inl_cons, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · obtain ⟨w, hw, h1, -⟩ := P.mem_trace l _ e he
      have hne : e.1 ≠ P.var v := hw ▸ hRO v a w h1
      rw [Function.update_of_ne hne]
      exact hx e he

/-- Two answer sequences followed by the same input and leading to the same position are
equal, provided neither runs into a sink. -/
lemma eq_of_consistent (P : QBP ι A V) (x : ι → A) : ∀ (l l' : List A) (p : V ⊕ Bool),
    Consistent x (P.trace p l) → Consistent x (P.trace p l') →
    P.follow p l = P.follow p l' →
    (∀ c, c <+: l → ∃ v, P.follow p c = .inl v) →
    (∀ c, c <+: l' → ∃ v, P.follow p c = .inl v) → l = l'
  | [], [], _, _, _, _, _, _ => rfl
  | [], a' :: t', p, _, _, h, _, h2 => by
    exfalso
    obtain ⟨v, hv⟩ := h2 [] List.nil_prefix
    rw [follow_nil] at hv
    subst hv
    rw [follow_nil, follow_inl_cons] at h
    have h3 := P.prank_follow_le t' (P.succ v a')
    have h4 := P.prank_succ_lt v a'
    rw [← h] at h3
    omega
  | a :: t, [], p, _, _, h, h1, _ => by
    exfalso
    obtain ⟨v, hv⟩ := h1 [] List.nil_prefix
    rw [follow_nil] at hv
    subst hv
    rw [follow_nil, follow_inl_cons] at h
    have h3 := P.prank_follow_le t (P.succ v a)
    have h4 := P.prank_succ_lt v a
    rw [h] at h3
    omega
  | a :: t, a' :: t', p, hc, hc', h, h1, h2 => by
    obtain ⟨v, hv⟩ := h1 [] List.nil_prefix
    rw [follow_nil] at hv
    subst hv
    have ha : x (P.var v) = a := hc (P.var v, a) (by simp)
    have ha' : x (P.var v) = a' := hc' (P.var v, a') (by simp)
    have haa : a = a' := ha.symm.trans ha'
    subst haa
    congr 1
    refine eq_of_consistent P x t t' (P.succ v a)
      (fun e he => hc e (List.mem_cons_of_mem _ he))
      (fun e he => hc' e (List.mem_cons_of_mem _ he)) h ?_ ?_
    · intro c hcp
      exact h1 (a :: c) ((List.cons_prefix_cons).mpr ⟨rfl, hcp⟩)
    · intro c hcp
      exact h2 (a :: c) ((List.cons_prefix_cons).mpr ⟨rfl, hcp⟩)

end QBP

/-! ### Mixed functions -/

section Mixed

variable {ι A : Type} [DecidableEq ι]

/-- `mix Y a z` is the input that agrees with `a` on `Y` and with `z` elsewhere. -/
def mix (Y : Finset ι) (a z : ι → A) : ι → A := fun i => if i ∈ Y then a i else z i

/-- A function is `m`-**mixed** if for every set `Y` of exactly `m` variables, any two
assignments that differ somewhere on `Y` give different subfunctions on the other variables:
some assignment `z` of the other variables separates them. -/
def Mixed (f : (ι → A) → Bool) (m : ℕ) : Prop :=
  ∀ Y : Finset ι, Y.card = m → ∀ a b : ι → A, (∃ i ∈ Y, a i ≠ b i) →
    ∃ z : ι → A, f (mix Y a z) ≠ f (mix Y b z)

variable [Fintype ι]

/-- If an `m`-mixed function agrees with `g` on all inputs extending a partial assignment of
fewer than `m` variables, then `g` depends on every other variable. -/
lemma Mixed.no_free_variable [Nontrivial A] {f : (ι → A) → Bool} {m : ℕ} (hf : Mixed f m)
    (hm : m ≤ Fintype.card ι) (S : Finset ι) (hS : S.card < m) (x₀ : ι → A)
    (g : (ι → A) → Bool) (hfg : ∀ x, (∀ j ∈ S, x j = x₀ j) → f x = g x)
    (i : ι) (hi : i ∉ S) (hg : ∀ x v, g (Function.update x i v) = g x) : False := by
  obtain ⟨Y, hSY, -, hY⟩ := Finset.exists_subsuperset_card_eq (n := m)
    (Finset.subset_univ (insert i S))
    (by rw [Finset.card_insert_of_notMem hi]; omega) (by simpa using hm)
  obtain ⟨v', hv'⟩ := exists_ne (x₀ i)
  have hiY : i ∈ Y := hSY (Finset.mem_insert_self i S)
  obtain ⟨z, hz⟩ := hf Y hY x₀ (Function.update x₀ i v') ⟨i, hiY, by simpa using hv'.symm⟩
  apply hz
  have e : mix Y (Function.update x₀ i v') z = Function.update (mix Y x₀ z) i v' := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [mix, hiY]
    · simp [mix, Function.update_of_ne hj]
  have h1 : ∀ j ∈ S, mix Y x₀ z j = x₀ j := fun j hj => by
    simp [mix, hSY (Finset.mem_insert_of_mem hj)]
  have h2 : ∀ j ∈ S, Function.update (mix Y x₀ z) i v' j = x₀ j := fun j hj => by
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji]
    exact h1 j hj
  rw [e, hfg _ h1, hfg _ h2, hg]

/-- If an `m`-mixed function agrees with one and the same `g` on the inputs extending two
assignments of a set `S` of at most `m` variables, and `g` does not depend on `S`, then the
two assignments are equal on `S`. -/
lemma Mixed.assignments_agree {f : (ι → A) → Bool} {m : ℕ} (hf : Mixed f m)
    (hm : m ≤ Fintype.card ι) (S : Finset ι) (hS : S.card ≤ m) (x₀ x₀' : ι → A)
    (g : (ι → A) → Bool) (hfg : ∀ x, (∀ j ∈ S, x j = x₀ j) → f x = g x)
    (hfg' : ∀ x, (∀ j ∈ S, x j = x₀' j) → f x = g x)
    (hg : ∀ x x', (∀ j, j ∉ S → x j = x' j) → g x = g x') :
    ∀ i ∈ S, x₀ i = x₀' i := by
  intro i hiS
  by_contra hi
  obtain ⟨Y, hSY, -, hY⟩ := Finset.exists_subsuperset_card_eq (n := m)
    (Finset.subset_univ S) hS (by simpa using hm)
  obtain ⟨z, hz⟩ := hf Y hY x₀ (fun j => if j ∈ S then x₀' j else x₀ j)
    ⟨i, hSY hiS, by simpa [hiS] using hi⟩
  apply hz
  have h1 : ∀ j ∈ S, mix Y x₀ z j = x₀ j := fun j hj => by simp [mix, hSY hj]
  have h2 : ∀ j ∈ S, mix Y (fun j => if j ∈ S then x₀' j else x₀ j) z j = x₀' j :=
    fun j hj => by simp [mix, hSY hj, hj]
  rw [hfg _ h1, hfg' _ h2]
  apply hg
  intro j hj
  by_cases hjY : j ∈ Y <;> simp [mix, hjY, hj]

end Mixed

/-! ### The lower bound for read-once programs computing a mixed function -/

namespace QBP

section LowerBound

variable {ι A V : Type} [DecidableEq ι] (P : QBP ι A V) {m : ℕ}

/-- The set of variables queried along the path from the start with answers `l`. -/
def pathVars (P : QBP ι A V) (l : List A) : Finset ι :=
  ((P.trace P.start l).map Prod.fst).toFinset

lemma mem_pathVars {l : List A} {i : ι} :
    i ∈ P.pathVars l ↔ ∃ e ∈ P.trace P.start l, e.1 = i := by
  simp [pathVars]

lemma card_pathVars_le (l : List A) : (P.pathVars l).card ≤ l.length :=
  (List.toFinset_card_le _).trans (by simpa using P.length_trace_le l P.start)

lemma consistent_of_agree {x x₀ : ι → A} {l : List A}
    (h₀ : Consistent x₀ (P.trace P.start l)) (h : ∀ j ∈ P.pathVars l, x j = x₀ j) :
    Consistent x (P.trace P.start l) := by
  intro e he
  rw [h e.1 (P.mem_pathVars.mpr ⟨e, he, rfl⟩)]
  exact h₀ e he

/-- On inputs that agree with a path on the variables it queries, the program computes what
it computes from the end of the path. -/
lemma eval_eq_evalFrom_follow {x x₀ : ι → A} {l : List A}
    (h₀ : Consistent x₀ (P.trace P.start l)) (h : ∀ j ∈ P.pathVars l, x j = x₀ j) :
    P.eval x = P.evalFrom x (P.follow P.start l) :=
  (P.evalFrom_follow x l P.start (P.consistent_of_agree h₀ h)).symm

/-- In a read-once program, a variable queried along a path is not queried again at or below
the end of the path. -/
lemma var_ne_of_reach_follow (hRO : P.IsReadOnce) {l : List A} {i : ι}
    (hi : i ∈ P.pathVars l) {u : V} (hu : P.Reach (P.follow P.start l) (.inl u)) :
    P.var u ≠ i := by
  obtain ⟨e, he, rfl⟩ := P.mem_pathVars.mp hi
  obtain ⟨w, hw, -, h2⟩ := P.mem_trace l _ e he
  rw [← hw]
  exact hRO w e.2 u (h2.trans hu)

variable [Fintype ι] [Fintype A]

/-- **No short path ends in a sink.** In a read-once program computing an `m`-mixed function,
every sequence of fewer than `m` answers leads from the start to a query node. -/
theorem follow_isNode (hRO : P.IsReadOnce) (hmix : Mixed P.eval m)
    (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A) (l : List A) (hl : l.length < m) :
    ∃ v, P.follow P.start l = .inl v := by
  cases hp : P.follow P.start l with
  | inl v => exact ⟨v, rfl⟩
  | inr c =>
    exfalso
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
    obtain ⟨x₀, hx₀⟩ := P.exists_consistent hRO l P.start
    have hS : (P.pathVars l).card < m := (P.card_pathVars_le l).trans_lt hl
    obtain ⟨i, hi⟩ : ∃ i, i ∉ P.pathVars l := by
      by_contra hall
      have hall' : ∀ i, i ∈ P.pathVars l := fun i => by_contra fun hi => hall ⟨i, hi⟩
      rw [Finset.eq_univ_iff_forall.mpr hall', Finset.card_univ] at hS
      omega
    exact hmix.no_free_variable hm (P.pathVars l) hS x₀ (fun _ => c)
      (fun x hx => by rw [P.eval_eq_evalFrom_follow hx₀ hx, hp, evalFrom_inr]) i hi
      (fun _ _ => rfl)

/-- **Different short paths end in different nodes.** In a read-once program computing an
`m`-mixed function, two sequences of fewer than `m` answers that lead from the start to the
same position are equal. -/
theorem follow_injective (hRO : P.IsReadOnce) (hmix : Mixed P.eval m)
    (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A) {l l' : List A}
    (hl : l.length < m) (hl' : l'.length < m)
    (h : P.follow P.start l = P.follow P.start l') : l = l' := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
  obtain ⟨x₀, hx₀⟩ := P.exists_consistent hRO l P.start
  obtain ⟨x₀', hx₀'⟩ := P.exists_consistent hRO l' P.start
  have hfg : ∀ x, (∀ j ∈ P.pathVars l, x j = x₀ j) →
      P.eval x = P.evalFrom x (P.follow P.start l) :=
    fun x hx => P.eval_eq_evalFrom_follow hx₀ hx
  have hfg' : ∀ x, (∀ j ∈ P.pathVars l', x j = x₀' j) →
      P.eval x = P.evalFrom x (P.follow P.start l) := fun x hx => by
    rw [P.eval_eq_evalFrom_follow hx₀' hx, ← h]
  have hvar : ∀ i, i ∈ P.pathVars l ∨ i ∈ P.pathVars l' →
      ∀ u, P.Reach (P.follow P.start l) (.inl u) → P.var u ≠ i := by
    rintro i (hi | hi) u hu
    · exact P.var_ne_of_reach_follow hRO hi hu
    · exact P.var_ne_of_reach_follow hRO hi (h ▸ hu)
  have hgupd : ∀ i, i ∈ P.pathVars l ∨ i ∈ P.pathVars l' → ∀ (x : ι → A) (v : A),
      P.evalFrom (Function.update x i v) (P.follow P.start l) =
        P.evalFrom x (P.follow P.start l) := by
    intro i hi x v
    exact P.evalFrom_congr _ _ _ fun w hw => Function.update_of_ne (hvar i hi w hw) _ _
  have hS : (P.pathVars l).card < m := (P.card_pathVars_le l).trans_lt hl
  have hS' : (P.pathVars l').card < m := (P.card_pathVars_le l').trans_lt hl'
  have hsub : P.pathVars l ⊆ P.pathVars l' := by
    intro i hi
    by_contra hi'
    exact hmix.no_free_variable hm _ hS' x₀' _ hfg' i hi' (hgupd i (Or.inl hi))
  have hsub' : P.pathVars l' ⊆ P.pathVars l := by
    intro i hi
    by_contra hi'
    exact hmix.no_free_variable hm _ hS x₀ _ hfg i hi' (hgupd i (Or.inr hi))
  have hagree : ∀ i ∈ P.pathVars l, x₀ i = x₀' i :=
    hmix.assignments_agree hm _ hS.le x₀ x₀' _ hfg
      (fun x hx => hfg' x fun j hj => hx j (hsub' hj))
      (fun x x' hxx' => P.evalFrom_congr x x' _ fun w hw =>
        hxx' _ fun hmem => hvar _ (Or.inl hmem) w hw rfl)
  have hcons : Consistent x₀ (P.trace P.start l') :=
    P.consistent_of_agree hx₀' fun j hj => hagree j (hsub' hj)
  exact P.eq_of_consistent x₀ l l' P.start hx₀ hcons h
    (fun c hc => P.follow_isNode hRO hmix hm hA c (lt_of_le_of_lt hc.length_le hl))
    (fun c hc => P.follow_isNode hRO hmix hm hA c (lt_of_le_of_lt hc.length_le hl'))

variable [Fintype V]

/-- **The lower bound for read-once branching programs** (Simon–Szegedy, Jukna). A read-once
branching program over an alphabet of size `q ≥ 2` computing an `m`-mixed function of at
least `m` variables has at least `1 + q + ⋯ + q ^ (m - 1)` query nodes. -/
theorem sum_pow_le_card (hRO : P.IsReadOnce) (hmix : Mixed P.eval m)
    (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A) :
    ∑ d ∈ Finset.range m, Fintype.card A ^ d ≤ Fintype.card V := by
  classical
  have hcard : Fintype.card (Σ d : Fin m, List.Vector A d) =
      ∑ d ∈ Finset.range m, Fintype.card A ^ d := by
    rw [Fintype.card_sigma]
    simp only [card_vector]
    exact Fin.sum_univ_eq_sum_range (fun d => Fintype.card A ^ d) m
  have himg : (Finset.univ.image (Sum.inl : V → V ⊕ Bool)).card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  rw [← hcard, ← himg, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun s : Σ d : Fin m, List.Vector A d => P.follow P.start s.2.toList) ?_ ?_
  · intro s _
    obtain ⟨v, hv⟩ := P.follow_isNode hRO hmix hm hA s.2.toList
      (by rw [List.Vector.toList_length]; exact s.1.2)
    simp [hv]
  · rintro ⟨d, v⟩ _ ⟨d', v'⟩ _ h
    have hl : v.toList = v'.toList :=
      P.follow_injective hRO hmix hm hA (by rw [List.Vector.toList_length]; exact d.2)
        (by rw [List.Vector.toList_length]; exact d'.2) h
    have hd : d = d' := Fin.ext (by rw [← v.toList_length, ← v'.toList_length, hl])
    subst hd
    rw [List.Vector.toList_injective hl]

/-- The same bound for a program computing a given mixed function `f`. -/
theorem sum_pow_le_card_of_eval_eq (hRO : P.IsReadOnce) {f : (ι → A) → Bool}
    (hP : ∀ x, P.eval x = f x) (hmix : Mixed f m)
    (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A) :
    ∑ d ∈ Finset.range m, Fintype.card A ^ d ≤ Fintype.card V := by
  have hPe : P.eval = f := funext hP
  subst hPe
  exact P.sum_pow_le_card hRO hmix hm hA

/-- The single largest term of the bound: at least `q ^ (m - 1)` query nodes. -/
theorem pow_le_card_of_eval_eq (hRO : P.IsReadOnce) {f : (ι → A) → Bool}
    (hP : ∀ x, P.eval x = f x) (hmix : Mixed f m) (hm1 : 1 ≤ m)
    (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A) :
    Fintype.card A ^ (m - 1) ≤ Fintype.card V :=
  (Finset.single_le_sum (f := fun d => Fintype.card A ^ d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : m - 1 < m))).trans
    (P.sum_pow_le_card_of_eval_eq hRO hP hmix hm hA)

/-- The bound in closed form: at least `(q ^ m - 1) / (q - 1)` query nodes. -/
theorem geom_le_card_of_eval_eq (hRO : P.IsReadOnce) {f : (ι → A) → Bool}
    (hP : ∀ x, P.eval x = f x) (hmix : Mixed f m)
    (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A) :
    (Fintype.card A ^ m - 1) / (Fintype.card A - 1) ≤ Fintype.card V := by
  rw [← Nat.geomSum_eq hA m]
  exact P.sum_pow_le_card_of_eval_eq hRO hP hmix hm hA

end LowerBound

/-! ### Oblivious programs, and a read-once program for every function -/

section Oblivious

variable {ι A S : Type}

/-- The position at depth `d` with state `s` in an oblivious program: a node while `d` is
smaller than the number of steps, and the sink `acc s` afterwards. -/
def seqPos (steps : List (ι × (S → A → S))) (acc : S → Bool) (d : ℕ) (s : S) :
    (Fin steps.length × S) ⊕ Bool :=
  if h : d < steps.length then .inl (⟨d, h⟩, s) else .inr (acc s)

/-- An oblivious branching program. It keeps a state in `S`, starting from `s₀`; step number
`d` queries the variable `steps[d].1` and updates the state by `steps[d].2`; at the end the
state is accepted or rejected by `acc`. Its nodes are the pairs (step number, state). -/
def seq (steps : List (ι × (S → A → S))) (s₀ : S) (acc : S → Bool) :
    QBP ι A (Fin steps.length × S) where
  var v := (steps.get v.1).1
  succ v a := seqPos steps acc (v.1.val + 1) ((steps.get v.1).2 v.2 a)
  start := seqPos steps acc 0 s₀
  rank v := steps.length - v.1.val
  rank_succ := by
    intro v a w h
    unfold seqPos at h
    split_ifs at h with hd
    · rw [← Sum.inl.inj h]
      have := v.1.2
      show steps.length - (v.1.val + 1) < steps.length - v.1.val
      omega

lemma seqPos_of_lt (steps : List (ι × (S → A → S))) (acc : S → Bool) {d : ℕ}
    (h : d < steps.length) (s : S) : seqPos steps acc d s = .inl (⟨d, h⟩, s) := by
  simp [seqPos, h]

lemma seqPos_of_le (steps : List (ι × (S → A → S))) (acc : S → Bool) {d : ℕ}
    (h : steps.length ≤ d) (s : S) : seqPos steps acc d s = .inr (acc s) := by
  simp [seqPos, Nat.not_lt.mpr h]

lemma evalFrom_seqPos (steps : List (ι × (S → A → S))) (s₀ : S) (acc : S → Bool)
    (x : ι → A) : ∀ (k d : ℕ) (s : S), steps.length - d = k →
      (seq steps s₀ acc).evalFrom x (seqPos steps acc d s) =
        acc ((steps.drop d).foldl (fun s st => st.2 s (x st.1)) s) := by
  intro k
  induction k with
  | zero =>
    intro d s hd
    have hle : steps.length ≤ d := by omega
    rw [seqPos_of_le steps acc hle, evalFrom_inr, List.drop_eq_nil_of_le hle, List.foldl_nil]
  | succ k ih =>
    intro d s hd
    have hlt : d < steps.length := by omega
    rw [seqPos_of_lt steps acc hlt, evalFrom_inl, List.drop_eq_getElem_cons hlt,
      List.foldl_cons]
    exact ih (d + 1) _ (by omega)

/-- An oblivious program computes `acc` of the final state. -/
theorem eval_seq (steps : List (ι × (S → A → S))) (s₀ : S) (acc : S → Bool) (x : ι → A) :
    (seq steps s₀ acc).eval x = acc (steps.foldl (fun s st => st.2 s (x st.1)) s₀) := by
  have h := evalFrom_seqPos steps s₀ acc x _ 0 s₀ rfl
  rwa [List.drop_zero] at h

/-- An oblivious program that queries pairwise different variables is read-once. -/
theorem isReadOnce_seq (steps : List (ι × (S → A → S))) (s₀ : S) (acc : S → Bool)
    (hnd : (steps.map Prod.fst).Nodup) : (seq steps s₀ acc).IsReadOnce := by
  intro v a w hw
  have h1 := hw.prank_le
  have h2 := (seq steps s₀ acc).prank_succ_lt v a
  have hlt : v.1.val < w.1.val := by
    have hv := v.1.2
    have hw' := w.1.2
    have e1 : (seq steps s₀ acc).prank (.inl w) = steps.length - w.1.val + 1 := rfl
    have e2 : (seq steps s₀ acc).prank (.inl v) = steps.length - v.1.val + 1 := rfl
    omega
  intro heq
  have heq' : (steps.map Prod.fst)[w.1.val]'(by simp) =
      (steps.map Prod.fst)[v.1.val]'(by simp) := by
    simpa [seq] using heq
  have := hnd.getElem_inj_iff.mp heq'
  omega

/-- The size of an oblivious program: number of steps times number of states. -/
lemma card_seq_nodes [Fintype S] (steps : List (ι × (S → A → S))) :
    Fintype.card (Fin steps.length × S) = steps.length * Fintype.card S := by
  simp

lemma foldl_update [DecidableEq ι] (x : ι → A) : ∀ (l : List ι) (y : ι → A) (i : ι),
    (l.foldl (fun y i => Function.update y i (x i)) y) i = if i ∈ l then x i else y i
  | [], y, i => by simp
  | j :: l, y, i => by
    rw [List.foldl_cons, foldl_update x l]
    by_cases hi : i ∈ l
    · simp [hi]
    · by_cases hij : i = j
      · subst hij
        simp [hi]
      · simp [hi, hij]

/-- **Every function is computed by a read-once branching program** (a decision tree that
queries all variables in a fixed order). So the hypotheses of the lower bound are
satisfiable. -/
theorem exists_isReadOnce [DecidableEq ι] [Fintype ι] [Fintype A] [Nonempty A]
    (f : (ι → A) → Bool) :
    ∃ (V : Type) (_ : Fintype V) (P : QBP ι A V), P.IsReadOnce ∧ P.eval = f := by
  let steps : List (ι × ((ι → A) → A → (ι → A))) :=
    Finset.univ.toList.map fun i => (i, fun y a => Function.update y i a)
  have hmap : steps.map Prod.fst = Finset.univ.toList := by
    simp [steps, Function.comp_def]
  refine ⟨Fin steps.length × (ι → A), inferInstance,
    seq steps (fun _ => Classical.arbitrary A) f, ?_, ?_⟩
  · exact isReadOnce_seq _ _ _ (hmap ▸ Finset.nodup_toList _)
  · funext x
    rw [eval_seq]
    congr 1
    funext i
    simp only [steps, List.foldl_map]
    rw [foldl_update]
    simp

end Oblivious

end QBP

/-! ### Codes with large distance and many free coordinates give mixed functions -/

section Codes

variable {ι A : Type}

/-- The characteristic function of a set of words. -/
noncomputable def charFun (C : Set (ι → A)) : (ι → A) → Bool :=
  fun x => @decide (x ∈ C) (Classical.dec _)

lemma charFun_eq_true {C : Set (ι → A)} {x : ι → A} : charFun C x = true ↔ x ∈ C := by
  simp [charFun]

lemma charFun_eq_false {C : Set (ι → A)} {x : ι → A} : charFun C x = false ↔ x ∉ C := by
  simp [charFun]

/-- **Codes give mixed functions.** Let `C` be a set of words such that every assignment of
any `m` coordinates extends to a word of `C`, and any two different words of `C` differ in
more than `m` coordinates. Then the characteristic function of `C` is `m`-mixed. -/
theorem mixed_charFun [DecidableEq ι] [Fintype ι] [DecidableEq A] (C : Set (ι → A)) (m : ℕ)
    (hfree : ∀ Y : Finset ι, Y.card = m → ∀ a : ι → A, ∃ c ∈ C, ∀ i ∈ Y, c i = a i)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → m < (Finset.univ.filter fun i => c i ≠ c' i).card) :
    Mixed (charFun C) m := by
  rintro Y hY a b ⟨i₀, hi₀, hab⟩
  obtain ⟨c, hc, hca⟩ := hfree Y hY a
  refine ⟨c, ?_⟩
  have h1 : mix Y a c = c := by
    funext i
    by_cases hi : i ∈ Y
    · simp [mix, hi, hca i hi]
    · simp [mix, hi]
  have h2 : mix Y b c ∉ C := by
    intro hb
    have hne : c ≠ mix Y b c := by
      intro h
      apply hab
      have h3 := congrFun h i₀
      simp only [mix, hi₀, ↓reduceIte] at h3
      rw [← hca i₀ hi₀, h3]
    have h4 := hdist c hc _ hb hne
    have hsub : (Finset.univ.filter fun i => c i ≠ mix Y b c i) ⊆ Y := by
      intro i hi
      by_contra hiY
      rw [Finset.mem_filter] at hi
      exact hi.2 (by simp [mix, hiY])
    have h5 := Finset.card_le_card hsub
    omega
  rw [h1, charFun_eq_true.mpr hc, charFun_eq_false.mpr h2]
  simp

end Codes

/-! ### Reed–Solomon codes (the low-degree test) -/

section ReedSolomon

open Polynomial

variable {F ι : Type} [Field F]

/-- The Reed–Solomon code with evaluation points `t i` and dimension `k`: the words
`i ↦ p (t i)` for polynomials `p` of degree less than `k`. -/
def rsCode (t : ι → F) (k : ℕ) : Set (ι → F) :=
  {x | ∃ p : F[X], p.degree < k ∧ ∀ i, p.eval (t i) = x i}

variable [DecidableEq ι]

/-- Any values on at most `k` coordinates extend to a codeword (Lagrange interpolation). -/
lemma rsCode_free (t : ι → F) (ht : Function.Injective t) {k m : ℕ} (hmk : m ≤ k)
    (Y : Finset ι) (hY : Y.card = m) (a : ι → F) :
    ∃ c ∈ rsCode t k, ∀ i ∈ Y, c i = a i := by
  have hinj : Set.InjOn t Y := ht.injOn
  refine ⟨fun i => (Lagrange.interpolate Y t a).eval (t i),
    ⟨Lagrange.interpolate Y t a, ?_, fun _ => rfl⟩,
    fun i hi => Lagrange.eval_interpolate_at_node a hinj hi⟩
  calc (Lagrange.interpolate Y t a).degree < Y.card := Lagrange.degree_interpolate_lt a hinj
    _ ≤ k := by
      rw [hY]
      exact_mod_cast hmk

variable [Fintype ι] [DecidableEq F]

omit [DecidableEq ι] in
/-- Two different codewords differ in more than `n - k` coordinates. -/
lemma rsCode_dist (t : ι → F) (ht : Function.Injective t) {k m : ℕ}
    (hmn : m + k ≤ Fintype.card ι) (c : ι → F) (hc : c ∈ rsCode t k) (c' : ι → F)
    (hc' : c' ∈ rsCode t k) (hne : c ≠ c') :
    m < (Finset.univ.filter fun i => c i ≠ c' i).card := by
  by_contra hcon
  obtain ⟨p, hp, hpc⟩ := hc
  obtain ⟨p', hp', hpc'⟩ := hc'
  apply hne
  have hcard : k ≤ (Finset.univ.filter fun i => c i = c' i).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun i => c i = c' i)
    rw [Finset.card_univ] at h1
    have h2 : (Finset.univ.filter fun i => ¬ c i = c' i).card ≤ m := Nat.le_of_not_lt hcon
    omega
  have hk : (k : WithBot ℕ) ≤ ((Finset.univ.filter fun i => c i = c' i).card : WithBot ℕ) := by
    exact_mod_cast hcard
  have hpp : p = p' := Polynomial.eq_of_degrees_lt_of_eval_index_eq
    (Finset.univ.filter fun i => c i = c' i) ht.injOn (lt_of_lt_of_le hp hk)
    (lt_of_lt_of_le hp' hk)
    (fun i hi => by
      rw [hpc, hpc']
      exact (Finset.mem_filter.mp hi).2)
  funext i
  rw [← hpc, ← hpc', hpp]

/-- **The Reed–Solomon code is mixed.** Membership in the Reed–Solomon code of dimension `k`
and length `n` is `m`-mixed whenever `m ≤ k` and `m ≤ n - k`. -/
theorem rs_mixed (t : ι → F) (ht : Function.Injective t) {k m : ℕ} (hmk : m ≤ k)
    (hmn : m + k ≤ Fintype.card ι) : Mixed (charFun (rsCode t k)) m :=
  mixed_charFun _ m (fun Y hY a => rsCode_free t ht hmk Y hY a)
    (fun c hc c' hc' hne => rsCode_dist t ht hmn c hc c' hc' hne)

variable [Fintype F] {V : Type} [Fintype V]

/-- **Read-once programs for Reed–Solomon codes are large.** Every read-once branching
program over the alphabet `F` deciding membership in the Reed–Solomon code of dimension `k`
and length `n` has at least `1 + q + ⋯ + q ^ (m - 1)` query nodes, where `q = |F|`, for every
`m` with `m ≤ k` and `m ≤ n - k`. -/
theorem rs_readOnce_lower_bound (t : ι → F) (ht : Function.Injective t) {k m : ℕ}
    (hmk : m ≤ k) (hmn : m + k ≤ Fintype.card ι) (P : QBP ι F V) (hRO : P.IsReadOnce)
    (hP : ∀ x, P.eval x = charFun (rsCode t k) x) :
    ∑ d ∈ Finset.range m, Fintype.card F ^ d ≤ Fintype.card V :=
  P.sum_pow_le_card_of_eval_eq hRO hP (rs_mixed t ht hmk hmn) (by omega) Fintype.one_lt_card

omit [DecidableEq ι] [Fintype ι] in
/-- **The low-degree test needs exponentially large read-once programs.** Take one variable
`x u` for every element `u` of a finite field `F` with `q` elements. Every read-once branching
program deciding whether `u ↦ x u` is a polynomial function of degree less than `q / 2` has
at least `q ^ (q / 2 - 1)` query nodes. -/
theorem lowDegree_readOnce_lower_bound (P : QBP F F V) (hRO : P.IsReadOnce)
    (hP : ∀ x, P.eval x = charFun (rsCode (id : F → F) (Fintype.card F / 2)) x) :
    Fintype.card F ^ (Fintype.card F / 2 - 1) ≤ Fintype.card V := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact P.pow_le_card_of_eval_eq hRO hP
    (rs_mixed id Function.injective_id le_rfl (by omega)) (by omega) (by omega) hq

omit [DecidableEq ι] [Fintype ι] [DecidableEq F] [Fintype F] in
/-- The same statement for the prime field `ZMod p`: with `p` variables over `ZMod p`, every
read-once branching program for the low-degree test has at least `p ^ (p / 2 - 1)` query
nodes. -/
theorem lowDegree_readOnce_lower_bound_zmod (p : ℕ) [Fact p.Prime]
    (P : QBP (ZMod p) (ZMod p) V) (hRO : P.IsReadOnce)
    (hP : ∀ x, P.eval x = charFun (rsCode (id : ZMod p → ZMod p) (p / 2)) x) :
    p ^ (p / 2 - 1) ≤ Fintype.card V := by
  have h := lowDegree_readOnce_lower_bound P hRO (by simpa [ZMod.card] using hP)
  simpa [ZMod.card] using h

/-! ### The same function has small branching programs without the read-once restriction -/

/-- The coefficient of `x i` in the value at `t j` of the interpolant through the points of
`K`: the Lagrange basis polynomial of `i` evaluated at `t j`. -/
noncomputable def lam (t : ι → F) (K : Finset ι) (j i : ι) : F :=
  (Lagrange.basis K t i).eval (t j)

omit [Fintype ι] [DecidableEq F] [Fintype F] in
/-- A word is a Reed–Solomon codeword iff every coordinate outside a set `K` of `k`
coordinates is the corresponding fixed linear combination of the coordinates in `K`. -/
lemma mem_rsCode_iff (t : ι → F) (ht : Function.Injective t) (K : Finset ι) (x : ι → F) :
    x ∈ rsCode t K.card ↔ ∀ j, j ∉ K → ∑ i ∈ K, x i * lam t K j i = x j := by
  have hinj : Set.InjOn t K := ht.injOn
  have hev : ∀ j, (Lagrange.interpolate K t x).eval (t j) = ∑ i ∈ K, x i * lam t K j i := by
    intro j
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    simp [lam]
  constructor
  · rintro ⟨p, hp, hpx⟩ j -
    have hpe : p = Lagrange.interpolate K t x :=
      Lagrange.eq_interpolate_of_eval_eq x hinj hp fun i _ => hpx i
    rw [← hev, ← hpe, hpx]
  · intro h
    refine ⟨Lagrange.interpolate K t x, Lagrange.degree_interpolate_lt x hinj, fun i => ?_⟩
    by_cases hi : i ∈ K
    · exact Lagrange.eval_interpolate_at_node x hinj hi
    · rw [hev, h i hi]

/-- The steps that add up `∑ i ∈ l, x i * c i` in the first component of the state. -/
def addSteps (c : ι → F) (l : List ι) : List (ι × (F × Bool → F → F × Bool)) :=
  l.map fun i => (i, fun s a => (s.1 + a * c i, s.2))

/-- The step that compares the accumulated sum with `x j`, records the result in the flag
and resets the sum. -/
def cmpStep (j : ι) : ι × (F × Bool → F → F × Bool) :=
  (j, fun s a => (0, s.2 && decide (s.1 = a)))

/-- The steps of the program for the Reed–Solomon code: for every `j` outside `K`, add up the
linear combination of the coordinates in `K` and compare it with `x j`. -/
noncomputable def rsSteps (t : ι → F) (K : Finset ι) (js : List ι) :
    List (ι × (F × Bool → F → F × Bool)) :=
  js.flatMap fun j => addSteps (lam t K j) K.toList ++ [cmpStep j]

omit [DecidableEq ι] [Fintype ι] [DecidableEq F] [Fintype F] in
lemma foldl_addSteps (x c : ι → F) : ∀ (l : List ι) (s : F × Bool),
    (addSteps c l).foldl (fun s st => st.2 s (x st.1)) s =
      (s.1 + (l.map fun i => x i * c i).sum, s.2)
  | [], s => by simp [addSteps]
  | i :: l, s => by
    have ih := foldl_addSteps x c l (s.1 + x i * c i, s.2)
    simp only [addSteps, List.map_cons, List.foldl_cons, List.sum_cons] at ih ⊢
    rw [ih, add_assoc]

omit [Fintype ι] [Fintype F] in
lemma foldl_rsSteps (t : ι → F) (K : Finset ι) (x : ι → F) : ∀ (js : List ι) (ok : Bool),
    (rsSteps t K js).foldl (fun s st => st.2 s (x st.1)) ((0 : F), ok) =
      (0, ok && js.all fun j => decide (∑ i ∈ K, x i * lam t K j i = x j))
  | [], ok => by simp [rsSteps]
  | j :: js, ok => by
    have ih := foldl_rsSteps t K x js (ok && decide (∑ i ∈ K, x i * lam t K j i = x j))
    simp only [rsSteps, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_addSteps, cmpStep, zero_add, Finset.sum_map_toList, List.all_cons] at ih ⊢
    rw [ih, Bool.and_assoc]

omit [Fintype ι] [Fintype F] in
lemma length_rsSteps (t : ι → F) (K : Finset ι) (js : List ι) :
    (rsSteps t K js).length = js.length * (K.card + 1) := by
  induction js with
  | nil => simp [rsSteps]
  | cons j js ih =>
    simp only [rsSteps, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, addSteps, List.length_map, Finset.length_toList] at ih ⊢
    rw [ih]
    ring

/-- **Reed–Solomon codes have small branching programs.** Without the read-once restriction,
membership in the Reed–Solomon code of dimension `k` and length `n` over a field with `q`
elements is decided by a branching program with exactly `(n - k) * (k + 1) * (2 * q)` query
nodes (it checks `n - k` linear equations one after the other). -/
theorem exists_rs_program (t : ι → F) (ht : Function.Injective t) (k : ℕ)
    (hk : k ≤ Fintype.card ι) :
    ∃ (W : Type) (_ : Fintype W) (P : QBP ι F W),
      (∀ x, P.eval x = charFun (rsCode t k) x) ∧
        Fintype.card W = (Fintype.card ι - k) * (k + 1) * (2 * Fintype.card F) := by
  obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hk)
  refine ⟨Fin (rsSteps t K Kᶜ.toList).length × (F × Bool), inferInstance,
    QBP.seq (rsSteps t K Kᶜ.toList) (0, true) (fun s => s.2), fun x => ?_, ?_⟩
  · rw [QBP.eval_seq, foldl_rsSteps, Bool.eq_iff_iff, charFun_eq_true, ← hK,
      mem_rsCode_iff t ht K x]
    simp
  · rw [QBP.card_seq_nodes, length_rsSteps, Finset.length_toList, Finset.card_compl, hK]
    simp [mul_comm]

omit [DecidableEq ι] [Fintype ι] in
/-- **An explicit function that is hard for read-once programs only.** For a finite field `F`
with `q` elements, the low-degree test "`u ↦ x u` is a polynomial function of degree less
than `q / 2`" on the `q` variables `x u`, `u : F`, has a branching program with at most
`2 * q ^ 3` query nodes, while every read-once branching program for it has at least
`q ^ (q / 2 - 1)` query nodes. -/
theorem lowDegree_separation :
    (∃ (W : Type) (_ : Fintype W) (P : QBP F F W),
      (∀ x, P.eval x = charFun (rsCode (id : F → F) (Fintype.card F / 2)) x) ∧
        Fintype.card W ≤ 2 * Fintype.card F ^ 3) ∧
    ∀ (W : Type) (_ : Fintype W) (P : QBP F F W), P.IsReadOnce →
      (∀ x, P.eval x = charFun (rsCode (id : F → F) (Fintype.card F / 2)) x) →
        Fintype.card F ^ (Fintype.card F / 2 - 1) ≤ Fintype.card W := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨?_, fun W _ P hRO hP => lowDegree_readOnce_lower_bound P hRO hP⟩
  obtain ⟨W, hW, P, hP, hcard⟩ := exists_rs_program (id : F → F) Function.injective_id
    (Fintype.card F / 2) (Nat.div_le_self _ _)
  refine ⟨W, hW, P, hP, ?_⟩
  rw [hcard]
  have h1 : Fintype.card F - Fintype.card F / 2 ≤ Fintype.card F := Nat.sub_le _ _
  have h2 : Fintype.card F / 2 + 1 ≤ Fintype.card F := by omega
  calc (Fintype.card F - Fintype.card F / 2) * (Fintype.card F / 2 + 1) * (2 * Fintype.card F)
      ≤ Fintype.card F * Fintype.card F * (2 * Fintype.card F) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = 2 * Fintype.card F ^ 3 := by ring

end ReedSolomon

/-! ### The Boolean alphabet -/

section Boolean

variable {ι V : Type}

/-- A Boolean branching program in the sense of `PvsNP/BranchingNechiporuk.lean`, seen as a
branching program over the alphabet `Bool`. -/
def QBP.ofBP (P : PvsNP.Nechiporuk.BP ι V) : QBP ι Bool V where
  var := P.var
  succ := P.succ
  start := P.start
  rank := P.rank
  rank_succ := P.rank_succ

lemma QBP.evalFrom_ofBP (P : PvsNP.Nechiporuk.BP ι V) (x : ι → Bool) (p : V ⊕ Bool) :
    (QBP.ofBP P).evalFrom x p = P.evalFrom x p := by
  induction p using P.pos_induction with
  | sink c => simp
  | node v ih =>
    rw [QBP.evalFrom_inl, PvsNP.Nechiporuk.BP.evalFrom_inl]
    exact ih _

/-- The conversion does not change the computed function. -/
lemma QBP.eval_ofBP (P : PvsNP.Nechiporuk.BP ι V) : (QBP.ofBP P).eval = P.eval :=
  funext fun x => QBP.evalFrom_ofBP P x P.start

variable [DecidableEq ι] [Fintype ι] [Fintype V]

/-- **Read-once lower bound from a code, any alphabet.** If every assignment of any `m`
coordinates extends to a word of `C` and different words of `C` differ in more than `m`
coordinates, every read-once branching program deciding membership in `C` has at least
`1 + q + ⋯ + q ^ (m - 1)` query nodes. -/
theorem code_readOnce_lower_bound {A : Type} [Fintype A] [DecidableEq A] (C : Set (ι → A))
    (m : ℕ) (hm : m ≤ Fintype.card ι) (hA : 2 ≤ Fintype.card A)
    (hfree : ∀ Y : Finset ι, Y.card = m → ∀ a : ι → A, ∃ c ∈ C, ∀ i ∈ Y, c i = a i)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → m < (Finset.univ.filter fun i => c i ≠ c' i).card)
    (P : QBP ι A V) (hRO : P.IsReadOnce) (hP : ∀ x, P.eval x = charFun C x) :
    ∑ d ∈ Finset.range m, Fintype.card A ^ d ≤ Fintype.card V :=
  P.sum_pow_le_card_of_eval_eq hRO hP (mixed_charFun C m hfree hdist) hm hA

/-- **Boolean corollary.** For a set `C` of Boolean words in which every assignment of any `m`
coordinates extends to a word of `C` and different words differ in more than `m` coordinates,
every read-once Boolean branching program deciding membership in `C` has at least `2 ^ m - 1`
query nodes. This is a conditional statement: no explicit family of such Boolean codes is
constructed in this file. -/
theorem code_readOnce_lower_bound_bool (C : Set (ι → Bool)) (m : ℕ)
    (hm : m ≤ Fintype.card ι)
    (hfree : ∀ Y : Finset ι, Y.card = m → ∀ a : ι → Bool, ∃ c ∈ C, ∀ i ∈ Y, c i = a i)
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → m < (Finset.univ.filter fun i => c i ≠ c' i).card)
    (P : PvsNP.Nechiporuk.BP ι V) (hRO : (QBP.ofBP P).IsReadOnce)
    (hP : ∀ x, P.eval x = charFun C x) : 2 ^ m - 1 ≤ Fintype.card V := by
  have h := code_readOnce_lower_bound C m hm (by simp) hfree hdist (QBP.ofBP P) hRO
    (fun x => by rw [QBP.eval_ofBP, hP])
  rw [Fintype.card_bool, Nat.geomSum_eq le_rfl] at h
  simpa using h

end Boolean

end PvsNP.ReadOnce
