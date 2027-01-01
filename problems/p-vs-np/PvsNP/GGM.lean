import Mathlib
import PvsNP.NisanWigderson

/-!
# The Goldreich–Goldwasser–Micali function family: distinguisher ⇒ distinguisher, counting form

This file formalizes, as counting statements, the reduction behind the GGM construction of a
function family from a length-doubling generator: "an adaptive distinguisher with `q` oracle
queries between the GGM family and a uniformly random function yields a test that tells ONE
output of the generator from a uniform pair, with advantage smaller by the factor `d * q`".
It holds for an ARBITRARY function `G : S → S × S` on a finite nonempty type `S`; no hardness
assumption is made or proved.

## Setting

* `G : S → S × S`, with halves `G₀ s = (G s).1`, `G₁ s = (G s).2` (`sel`).
* `ggm G s x = G_{x_{d-1}} (… G_{x_1} (G_{x_0} s))` for `x : Fin d → Bool` is the GGM function
  with key `s` (`walk` down a binary tree of depth `d`).
* A distinguisher is an adaptive query algorithm `Q : DTree (Fin d → Bool) S`: a decision tree
  with leaves `leaf b` and nodes `query x next`; `Q.run f` is its output with oracle `f`, and
  `Q.DepthLE q` says that it makes at most `q` queries on every path.
* Gaps (integers over an explicit common denominator, written `N = |S|`):
  `gapF G Q = |#{s | Q.run (ggm G s)} * N ^ 2 ^ d - #{f | Q.run f} * N|` (GGM with a uniform key
  against a uniformly random function; the advantage is `gapF / N ^ (2 ^ d + 1)`),
  `gapG G T = |#{σ | T (G ∘ σ)} * N ^ (2 * q) - #{τ | T τ} * N ^ q|` for a test `T` on `q` samples
  (advantage `gapG / N ^ (3 * q)`), and
  `gapOne G T₁ = |#{s | T₁ (G s)} * N ^ 2 - #{y | T₁ y} * N|` for a test on one sample
  (advantage `gapOne / N ^ 3`).

## Results

* Part 1 (hybrids over the levels). `hyb G j u` is the function obtained from a table `u` of
  independent seeds for the `2 ^ j` nodes at depth `j`, walking down the remaining `d - j`
  levels; `hybCount G Q j` counts the accepted tables. `hybCount_zero`: `H_0` is GGM with a
  uniform key; `hybCount_last`: `H_d` is a uniformly random function. `exists_level_gap`: some
  `j < d` has `gapF * N ^ (2 ^ j + 2 ^ (j + 1)) ≤ d * levelGap j * N ^ (2 ^ d + 1)`, where
  `levelGap j = |hybCount j * N ^ 2 ^ (j + 1) - hybCount (j + 1) * N ^ 2 ^ j|`.
* Part 2 (one level). `levelTest G Q j τ` runs `Q` against the hybrid `j + 1` built from a
  table `τ` of pairs (`pairTable`, a bijection between tables of pairs at depth `j` and tables
  of seeds at depth `j + 1`). `hybCount_eq` and `hybCount_succ`: on the pairs `G (u p)` this is
  `H_j`, on uniform pairs it is `H_{j+1}`. `levelGap_eq_gapG`: `levelGap j` is exactly the gap
  of a test on `2 ^ j` samples.
* Part 3 (hybrid over the samples). `exists_single_test`: a test `T` on `q > 0` samples yields
  a position `i` and fixed values `σ`, `τ` with
  `gapG G T * N ^ 3 ≤ q * N ^ (3 * q) * gapOne G (singleTest G T i σ τ)`.
* `full_table_reduction` (loss `d * 2 ^ j < d * 2 ^ d`): Parts 1–3 alone give
  `gapF * N ^ 3 ≤ d * 2 ^ j * N ^ (2 ^ d + 1) * gapOne`. This is weaker than the GGM theorem.
* Part 4 (the GGM bound, loss `d * q`). `card_run_mul_pow` is an *adaptive sampling lemma*:
  an algorithm with at most `q` queries to a table of independent samples accepts with the same
  probability as its lazy-sampling run `DTree.runStream` against a stream of `q` samples (the
  `k`-th NEW position queried gets the `k`-th sample; repeated positions reuse theirs). It is
  proved by induction on the tree with a memo of the entries fixed so far (`sampling_aux`),
  using `card_swap` (one table entry is an independent uniform sample). Applied to `Q` at level
  `j` it gives the test `streamTest G Q j q` on only `q` samples, with
  `hybCount_mul_pow`, `hybCount_succ_mul_pow` (distribution identities) and `levelGap_mul_pow`
  (`levelGap j * N ^ (3 * q) = gapG (streamTest) * N ^ (2 ^ j + 2 ^ (j + 1))`).
  **Main theorem** `ggm_reduction`: if `Q.DepthLE q`, `0 < d`, `0 < q`, there are `j`, `i`, `σ`,
  `τ` with `gapF G Q * N ^ 3 ≤ d * q * N ^ (2 ^ d + 1) *
  gapOne G (singleTest G (streamTest G Q j q) i σ τ)`: advantage `ε` against the family gives
  advantage at least `ε / (d * q)` against one output of `G`. `gapF_le_of_single_tests_le` is
  the contrapositive form, per distinguisher `Q`.
* Part 5 (sanity). `gapF_diag_eqTree`: for `G s = (s, s)` a two-query distinguisher has gap
  `N ^ 2 ^ d * (N - 1)`, a `1 - 1 / N` fraction of the maximum; `diag_example` applies the main
  theorem to it (so its hypotheses are satisfiable, `exists_ne_inputs`), and `gapOne_diag`
  confirms the conclusion directly. `gapOne_imageTest`: for every `G` the unbounded test "is
  the pair an output of `G`?" has gap at least `N ^ 2 * (N - 1)`, so the statements say
  something about pseudorandomness only for tests of bounded complexity.

## What is not formalized

This is a counting-form reduction for an arbitrary `G`. Pseudorandom generators and
pseudorandom function families as complexity-theoretic notions (polynomial time, negligible
advantage), the running time of the reduction (the test runs `Q` once and answers each query
with at most `d` evaluations of `G`), and the Razborov–Rudich natural-proofs consequence,
which uses such function families, are NOT formalized. The statements are per distinguisher
`Q`, with explicit tests built from `Q`. The existence of pseudorandom generators (which would
imply P ≠ NP) is not addressed, and nothing in this file says anything about P versus NP.
The optional sanity check with an unbounded-query distinguisher against the family (`q = 2 ^ d`)
is not included; `gapOne_imageTest` is its single-sample analogue.
-/

set_option linter.unusedSectionVars false

namespace PvsNP.GGM

open Finset

/-! ## Adaptive query algorithms -/

/-- An adaptive query algorithm with oracle access to a function `X → A`: a decision tree whose
leaves carry the output bit and whose inner nodes carry a query `x` and, for every possible
answer, the subtree to continue with. -/
inductive DTree (X : Type*) (A : Type*) where
  /-- Stop and output `b`. -/
  | leaf (b : Bool) : DTree X A
  /-- Query `x` and continue with `next a` on the answer `a`. -/
  | query (x : X) (next : A → DTree X A) : DTree X A

namespace DTree

variable {X A P Y Y' : Type*}

/-- Run the algorithm with the oracle `f`. -/
def run : DTree X A → (X → A) → Bool
  | leaf b, _ => b
  | query x next, f => (next (f x)).run f

/-- The algorithm makes at most `q` queries on every path. -/
def DepthLE : DTree X A → ℕ → Prop
  | leaf _, _ => True
  | query _ _, 0 => False
  | query _ next, q + 1 => ∀ a, (next a).DepthLE q

/-- A bound on the number of queries can be increased by one. -/
theorem DepthLE.succ {D : DTree X A} {q : ℕ} (h : D.DepthLE q) : D.DepthLE (q + 1) := by
  induction D generalizing q with
  | leaf b => trivial
  | query x next ih =>
    cases q with
    | zero => exact absurd h id
    | succ q => exact fun a => ih a (h a)

/-- A bound on the number of queries can be increased. -/
theorem DepthLE.mono {D : DTree X A} {q q' : ℕ} (h : D.DepthLE q) (hq : q ≤ q') :
    D.DepthLE q' := by
  induction hq with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- After a query, every subtree obeys the same bound on the number of queries. -/
theorem DepthLE.next {x : X} {next : A → DTree X A} {q : ℕ} (h : (query x next).DepthLE q)
    (a : A) : (next a).DepthLE q := by
  cases q with
  | zero => exact absurd h id
  | succ q => exact (h a).succ

/-- Translate an algorithm that queries a function `X → A` into one that queries a table
`P → Y`, when the answer to the query `x` is `g x` applied to the table entry at `π x`. -/
def pull (π : X → P) (g : X → Y → A) : DTree X A → DTree P Y
  | leaf b => leaf b
  | query x next => query (π x) fun y => (next (g x y)).pull π g

/-- Running the translated algorithm on a table is running the original one on the function
that the table defines. -/
theorem run_pull (π : X → P) (g : X → Y → A) (D : DTree X A) (t : P → Y) :
    (D.pull π g).run t = D.run fun x => g x (t (π x)) := by
  induction D with
  | leaf b => rfl
  | query x next ih => exact ih _

/-- The translated algorithm makes no more queries than the original one. -/
theorem DepthLE.pull (π : X → P) (g : X → Y → A) {D : DTree X A} {q : ℕ} (h : D.DepthLE q) :
    (D.pull π g).DepthLE q := by
  induction D generalizing q with
  | leaf b => trivial
  | query x next ih =>
    cases q with
    | zero => exact absurd h id
    | succ q => exact fun y => ih _ (h _)

/-- Run the algorithm against a *stream* of samples instead of a table (lazy sampling): the
memo `m` records the table entries fixed so far; a query to a new position takes the next
sample of the stream and records it, a query to a recorded position reuses its entry. If the
stream is exhausted the run outputs `false`. -/
def runStream [DecidableEq P] : DTree P Y → (P → Option Y) → List Y → Bool
  | leaf b, _, _ => b
  | query p next, m, l =>
    match m p with
    | some y => (next y).runStream m l
    | none =>
      match l with
      | [] => false
      | y :: l' => (next y).runStream (Function.update m p (some y)) l'

/-- A query to a recorded position reuses its entry and consumes no sample. -/
theorem runStream_query_some [DecidableEq P] {p : P} {next : Y → DTree P Y}
    {m : P → Option Y} {y : Y} (h : m p = some y) (l : List Y) :
    (query p next).runStream m l = (next y).runStream m l := by
  rw [runStream.eq_def]
  simp only [h]

/-- A query to a new position takes the next sample of the stream and records it. -/
theorem runStream_query_none_cons [DecidableEq P] {p : P} {next : Y → DTree P Y}
    {m : P → Option Y} (h : m p = none) (y : Y) (l : List Y) :
    (query p next).runStream m (y :: l) =
      (next y).runStream (Function.update m p (some y)) l := by
  rw [runStream.eq_def]
  simp only [h]

end DTree

/-! ## Counting tools -/

section Counting

variable {P Y Y' : Type*}

/-- A table with the entries recorded in the memo `m` written over it. -/
def override (m : P → Option Y) (t : P → Y) : P → Y :=
  fun p => (m p).getD (t p)

/-- The empty memo overrides nothing. -/
theorem override_none (t : P → Y) : override (fun _ => none) t = t :=
  rfl

/-- Recording the entry of the table at a fresh position does not change the overridden
table. -/
theorem override_update_of_none [DecidableEq P] {m : P → Option Y} {p : P} (h : m p = none)
    (t : P → Y) :
    override m t = override (Function.update m p (some (t p))) t := by
  funext p'
  by_cases hp : p' = p
  · subst hp
    simp [override, h]
  · simp [override, Function.update_of_ne hp]

/-- Once position `p` is recorded in the memo, the table entry at `p` is irrelevant. -/
theorem override_update_update [DecidableEq P] (m : P → Option Y) (p : P) (v : Y) (g : Y' → Y)
    (u : P → Y') (y' : Y') :
    override (Function.update m p (some v)) (fun p' => g (Function.update u p y' p')) =
      override (Function.update m p (some v)) fun p' => g (u p') := by
  funext p'
  by_cases hp : p' = p
  · subst hp
    simp [override]
  · simp [override, Function.update_of_ne hp]

/-- **Swapping one coordinate.** If `Ψ y t` does not depend on the entry `t p`, then the
tables `t` with `Ψ (t p) t`, counted `|Y|` times, are as many as the pairs `(y, t)` with
`Ψ y t`. In words: the entry `t p` is an independent uniform sample. -/
theorem card_swap [Fintype P] [DecidableEq P] [Fintype Y] (p : P) (Ψ : Y → (P → Y) → Prop)
    [∀ y, DecidablePred (Ψ y)]
    (hΨ : ∀ (y : Y) (t : P → Y) (y' : Y), Ψ y (Function.update t p y') ↔ Ψ y t) :
    #{t : P → Y | Ψ (t p) t} * Fintype.card Y = #{z : Y × (P → Y) | Ψ z.1 z.2} := by
  have hinv : Function.Involutive
      fun z : Y × (P → Y) => (z.2 p, Function.update z.2 p z.1) := by
    rintro ⟨y, t⟩
    simp
  rw [← NW.card_filter_snd (α := Y) fun t : P → Y => Ψ (t p) t]
  refine Finset.card_bijective _ hinv.bijective fun z => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact (hΨ _ _ _).symm

end Counting

/-! ## The adaptive sampling lemma -/

section Sampling

variable {P Y Y' : Type*} [Fintype P] [DecidableEq P] [Fintype Y']

/-- The adaptive sampling lemma with a memo: among the tables `u` (with entries `g (u p)`,
overridden by the memo `m`) the fraction accepted by `D` equals the fraction of the sample
streams `σ` (with samples `g (σ k)`) accepted by the lazy-sampling run started from `m`. -/
theorem sampling_aux (g : Y' → Y) (D : DTree P Y) :
    ∀ (m : P → Option Y) (q : ℕ), D.DepthLE q →
      #{u : P → Y' | D.run (override m fun p => g (u p)) = true} * Fintype.card Y' ^ q =
        #{σ : Fin q → Y' | D.runStream m (List.ofFn fun k => g (σ k)) = true} *
          Fintype.card Y' ^ Fintype.card P := by
  induction D with
  | leaf b =>
    intro m q _
    cases b
    · simp [DTree.run, DTree.runStream]
    · simp [DTree.run, DTree.runStream, mul_comm]
  | query p next ih =>
    intro m q hq
    cases hmp : m p with
    | some y =>
      have hrun : ∀ u : P → Y', (DTree.query p next).run (override m fun p => g (u p)) =
          (next y).run (override m fun p => g (u p)) := by
        intro u
        have hp : override m (fun p => g (u p)) p = y := by simp [override, hmp]
        show (next (override m (fun p => g (u p)) p)).run (override m fun p => g (u p)) = _
        rw [hp]
      simp only [hrun, DTree.runStream_query_some hmp]
      exact ih y m q (hq.next y)
    | none =>
      cases q with
      | zero => exact absurd hq id
      | succ q =>
        have hrun : ∀ u : P → Y', (DTree.query p next).run (override m fun p => g (u p)) =
            (next (g (u p))).run
              (override (Function.update m p (some (g (u p)))) fun p => g (u p)) := by
          intro u
          have e := override_update_of_none hmp (fun p => g (u p))
          have hp : override m (fun p => g (u p)) p = g (u p) := by simp [override, hmp]
          show (next (override m (fun p => g (u p)) p)).run (override m fun p => g (u p)) = _
          rw [hp, ← e]
        have hstr : ∀ σ : Fin (q + 1) → Y',
            (DTree.query p next).runStream m (List.ofFn fun k => g (σ k)) =
              (next (g (σ 0))).runStream (Function.update m p (some (g (σ 0))))
                (List.ofFn fun k => g (Fin.tail σ k)) := by
          intro σ
          rw [List.ofFn_succ, DTree.runStream_query_none_cons hmp]
          rfl
        simp only [hrun, hstr]
        have hL := card_swap p (fun (y' : Y') (u : P → Y') =>
          (next (g y')).run (override (Function.update m p (some (g y'))) fun p => g (u p)) = true)
          (fun y' u y'' => by rw [override_update_update])
        have hR : #{σ : Fin (q + 1) → Y' |
              (next (g (σ 0))).runStream (Function.update m p (some (g (σ 0))))
                (List.ofFn fun k => g (Fin.tail σ k)) = true} =
            #{z : Y' × (Fin q → Y') |
              (next (g z.1)).runStream (Function.update m p (some (g z.1)))
                (List.ofFn fun k => g (z.2 k)) = true} :=
          Finset.card_bijective _ (Fin.consEquiv fun _ : Fin (q + 1) => Y').symm.bijective
            fun σ => by
              simp only [mem_filter, mem_univ, true_and]
              rfl
        rw [hR, pow_succ', ← mul_assoc, hL,
          NW.card_filter_prod fun (y' : Y') (u : P → Y') =>
            (next (g y')).run (override (Function.update m p (some (g y'))) fun p => g (u p)) =
              true,
          NW.card_filter_prod fun (y' : Y') (σ : Fin q → Y') =>
            (next (g y')).runStream (Function.update m p (some (g y')))
              (List.ofFn fun k => g (σ k)) = true,
          Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y' _ => ih (g y') _ q (hq (g y'))

/-- **Adaptive sampling lemma.** Let `D` be an adaptive algorithm that makes at most `q`
queries to a table `P → Y`. If the table entries are independent samples `g (u p)` with `u p`
uniform in `Y'`, then `D` accepts with the same probability as its lazy-sampling run against a
stream of `q` independent samples `g (σ k)`:
`#{u | D accepts g ∘ u} / |Y'| ^ |P| = #{σ | D.runStream accepts g ∘ σ} / |Y'| ^ q`. -/
theorem card_run_mul_pow (g : Y' → Y) (D : DTree P Y) {q : ℕ} (hD : D.DepthLE q) :
    #{u : P → Y' | D.run (fun p => g (u p)) = true} * Fintype.card Y' ^ q =
      #{σ : Fin q → Y' | D.runStream (fun _ => none) (List.ofFn fun k => g (σ k)) = true} *
        Fintype.card Y' ^ Fintype.card P :=
  sampling_aux g D (fun _ => none) q hD

end Sampling

/-! ## The GGM function family and the hybrids over the levels of the tree -/

section Tree

variable {S : Type*} {d j : ℕ}

/-- Select a component of a pair by a bit: `false` selects the first, `true` the second. -/
def sel : Bool → S × S → S
  | false, y => y.1
  | true, y => y.2

/-- Walk down the binary tree from the seed `s` along the bits of the list:
`walk G [b₀, …, bₖ] s = G_{bₖ} (… (G_{b₀} s))`. -/
def walk (G : S → S × S) : List Bool → S → S
  | [], s => s
  | b :: l, s => walk G l (sel b (G s))

/-- The GGM function with key `s`: `ggm G s x = G_{x_{d-1}} (… G_{x_1} (G_{x_0} s))`. -/
def ggm (G : S → S × S) (s : S) (x : Fin d → Bool) : S :=
  walk G (List.ofFn x) s

/-- Bit `j` of the input `x` (and `false` if `j ≥ d`). -/
def bitAt (x : Fin d → Bool) (j : ℕ) : Bool :=
  if h : j < d then x ⟨j, h⟩ else false

/-- The first `j` bits of `x`: the node at depth `j` on the path of `x`. -/
def pre (j : ℕ) (x : Fin d → Bool) : Fin j → Bool :=
  fun i => bitAt x i

/-- The bits of `x` from position `j` on. -/
def suf (j : ℕ) (x : Fin d → Bool) : List Bool :=
  (List.ofFn x).drop j

/-- The `j`-th hybrid function: the table `u` gives a seed to every node at depth `j`, and the
GGM walk is applied for the remaining `d - j` levels. -/
def hyb (G : S → S × S) (j : ℕ) (u : (Fin j → Bool) → S) (x : Fin d → Bool) : S :=
  walk G (suf j x) (u (pre j x))

/-- The bits from position `j < d` on are bit `j` followed by the bits from `j + 1` on. -/
theorem suf_cons (hj : j < d) (x : Fin d → Bool) : suf j x = bitAt x j :: suf (j + 1) x := by
  have h : j < (List.ofFn x).length := by rw [List.length_ofFn]; exact hj
  unfold suf bitAt
  rw [List.drop_eq_getElem_cons h, List.getElem_ofFn]
  simp only [hj, ↓reduceDIte]

/-- The hybrid number `0` is the GGM function whose key is the seed of the root. -/
theorem hyb_zero (G : S → S × S) (u : (Fin 0 → Bool) → S) :
    (hyb G 0 u : (Fin d → Bool) → S) = ggm G (u Fin.elim0) := by
  funext x
  show walk G ((List.ofFn x).drop 0) (u (pre 0 x)) = walk G (List.ofFn x) (u Fin.elim0)
  rw [List.drop_zero, Subsingleton.elim (pre 0 x) Fin.elim0]

/-- The hybrid number `d` is the table itself: a table of seeds for the leaves is a function. -/
theorem hyb_last (G : S → S × S) (u : (Fin d → Bool) → S) : hyb G d u = u := by
  funext x
  have h1 : suf d x = [] := List.drop_eq_nil_of_le (by rw [List.length_ofFn])
  have h2 : pre d x = x := by
    funext i
    simp [pre, bitAt]
  show walk G (suf d x) (u (pre d x)) = u x
  rw [h1, h2]
  rfl

/-- A table of pairs for the nodes at depth `j`, read as a table of seeds for the nodes at
depth `j + 1`: the node `p` gets the component number `p j` of the pair of its parent. -/
def pairTable (τ : (Fin j → Bool) → S × S) (p : Fin (j + 1) → Bool) : S :=
  sel (p (Fin.last j)) (τ (Fin.init p))

/-- The inverse of `pairTable`: the pair of a node consists of the seeds of its two children. -/
def unpairTable (u : (Fin (j + 1) → Bool) → S) (p : Fin j → Bool) : S × S :=
  (u (Fin.snoc (α := fun _ => Bool) p false), u (Fin.snoc (α := fun _ => Bool) p true))

/-- `unpairTable` is a left inverse of `pairTable`. -/
theorem unpairTable_pairTable (τ : (Fin j → Bool) → S × S) :
    unpairTable (pairTable τ) = τ := by
  funext p
  simp [unpairTable, pairTable, sel]

/-- `unpairTable` is a right inverse of `pairTable`. -/
theorem pairTable_unpairTable (u : (Fin (j + 1) → Bool) → S) :
    pairTable (unpairTable u) = u := by
  funext p
  have h := Fin.snoc_init_self p
  show sel (p (Fin.last j)) (u (Fin.snoc (α := fun _ => Bool) (Fin.init p) false),
    u (Fin.snoc (α := fun _ => Bool) (Fin.init p) true)) = u p
  cases hb : p (Fin.last j) <;> rw [hb] at h <;> simp [sel, h]

/-- Tables of pairs at depth `j` and tables of seeds at depth `j + 1` are the same thing. -/
theorem pairTable_bijective :
    Function.Bijective (pairTable : ((Fin j → Bool) → S × S) → (Fin (j + 1) → Bool) → S) :=
  Function.bijective_iff_has_inverse.mpr ⟨unpairTable, unpairTable_pairTable, pairTable_unpairTable⟩

/-- The answer of the hybrid `j + 1` to the query `x`, as a function of the pair `y` held by
the node of `x` at depth `j`: select the component given by bit `j` of `x` and walk down. -/
def levelAns (G : S → S × S) (j : ℕ) (x : Fin d → Bool) (y : S × S) : S :=
  walk G (suf (j + 1) x) (sel (bitAt x j) y)

/-- The hybrid `j + 1` on a table of pairs. -/
theorem hyb_succ_pairTable (G : S → S × S) (τ : (Fin j → Bool) → S × S) (x : Fin d → Bool) :
    hyb G (j + 1) (pairTable τ) x = levelAns G j x (τ (pre j x)) :=
  rfl

/-- The hybrid `j` is the hybrid `j + 1` on the table of the pairs `G (u p)`. -/
theorem hyb_eq_levelAns (G : S → S × S) (hj : j < d) (u : (Fin j → Bool) → S)
    (x : Fin d → Bool) : hyb G j u x = levelAns G j x (G (u (pre j x))) := by
  show walk G (suf j x) (u (pre j x)) = _
  rw [suf_cons hj]
  rfl

end Tree

/-! ## Gaps, and Part 1: the hybrids over the levels -/

section Levels

variable {S : Type*} [Fintype S] {d j q : ℕ}

/-- The number of tables of seeds for the nodes at depth `j` whose hybrid function is accepted
by `Q`. There are `|S| ^ 2 ^ j` such tables. -/
def hybCount (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ) : ℕ :=
  #{u : (Fin j → Bool) → S | Q.run (hyb G j u) = true}

/-- The gap of the distinguisher `Q` between the GGM family (uniform key) and a uniformly
random function, over the common denominator `|S| * |S| ^ 2 ^ d`. -/
def gapF (G : S → S × S) (Q : DTree (Fin d → Bool) S) : ℤ :=
  |(#{s : S | Q.run (ggm G s) = true} : ℤ) * (Fintype.card S : ℤ) ^ 2 ^ d -
    #{f : (Fin d → Bool) → S | Q.run f = true} * (Fintype.card S : ℤ)|

/-- The gap of `Q` between the hybrids `j` and `j + 1`, over the common denominator
`|S| ^ 2 ^ j * |S| ^ 2 ^ (j + 1)`. -/
def levelGap (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ) : ℤ :=
  |(hybCount G Q j : ℤ) * (Fintype.card S : ℤ) ^ 2 ^ (j + 1) -
    hybCount G Q (j + 1) * (Fintype.card S : ℤ) ^ 2 ^ j|

/-- The gap of a test `T` on `q` samples between `q` independent outputs of `G` and `q`
uniform pairs, over the common denominator `|S| ^ q * |S| ^ (2 * q)`. -/
def gapG (G : S → S × S) (T : (Fin q → S × S) → Bool) : ℤ :=
  |(#{σ : Fin q → S | T (fun k => G (σ k)) = true} : ℤ) * (Fintype.card S : ℤ) ^ (2 * q) -
    #{τ : Fin q → S × S | T τ = true} * (Fintype.card S : ℤ) ^ q|

/-- The gap of a test `T₁` on one sample between an output of `G` and a uniform pair, over the
common denominator `|S| * |S| ^ 2 = |S| ^ 3`. -/
def gapOne (G : S → S × S) (T₁ : S × S → Bool) : ℤ :=
  |(#{s : S | T₁ (G s) = true} : ℤ) * (Fintype.card S : ℤ) ^ 2 -
    #{y : S × S | T₁ y = true} * (Fintype.card S : ℤ)|

/-- **`H_0` is GGM with a uniform key.** -/
theorem hybCount_zero (G : S → S × S) (Q : DTree (Fin d → Bool) S) :
    hybCount G Q 0 = #{s : S | Q.run (ggm G s) = true} := by
  refine Finset.card_bijective (fun u : (Fin 0 → Bool) → S => u Fin.elim0)
    ⟨fun u u' h => ?_, fun s => ⟨fun _ => s, rfl⟩⟩ fun u => ?_
  · funext p
    rw [Subsingleton.elim p Fin.elim0]
    exact h
  · simp only [mem_filter, mem_univ, true_and, hyb_zero]

/-- **`H_d` is a uniformly random function.** -/
theorem hybCount_last (G : S → S × S) (Q : DTree (Fin d → Bool) S) :
    hybCount G Q d = #{f : (Fin d → Bool) → S | Q.run f = true} := by
  unfold hybCount
  simp only [hyb_last]

/-- Telescoping for fractions with the denominators `M ^ 2 ^ j`. -/
theorem exists_level_step (h : ℕ → ℤ) (M : ℤ) (hM : 0 < M) {d : ℕ} (hd : 0 < d) :
    ∃ j, j < d ∧ |h 0 * M ^ 2 ^ d - h d * M| * M ^ (2 ^ j + 2 ^ (j + 1)) ≤
      d * |h j * M ^ 2 ^ (j + 1) - h (j + 1) * M ^ 2 ^ j| * M ^ (2 ^ d + 1) := by
  have hpow : ∀ j, j ≤ d → M ^ (2 ^ d - 2 ^ j) * M ^ 2 ^ j = M ^ 2 ^ d := fun j hj => by
    rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (by norm_num) hj)]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ j, a j = h j * M ^ (2 ^ d - 2 ^ j) := ⟨_, fun _ => rfl⟩
  have haj : ∀ j, j ≤ d → a j * M ^ 2 ^ j = h j * M ^ 2 ^ d := fun j hj => by
    rw [ha, mul_assoc, hpow j hj]
  have ha0 : a 0 * M = h 0 * M ^ 2 ^ d := by
    have := haj 0 (Nat.zero_le d)
    rwa [pow_zero, pow_one] at this
  have had : a d = h d := by rw [ha, Nat.sub_self, pow_zero, mul_one]
  obtain ⟨j, hj, hstep⟩ := NW.exists_step_ge a hd
  refine ⟨j, hj, ?_⟩
  have hj0 := haj j hj.le
  have hj1 := haj (j + 1) hj
  rw [had] at hstep
  have e1 : h 0 * M ^ 2 ^ d - h d * M = (a 0 - h d) * M := by rw [← ha0]; ring
  have e2 : (h j * M ^ 2 ^ (j + 1) - h (j + 1) * M ^ 2 ^ j) * M ^ 2 ^ d =
      (a j - a (j + 1)) * (M ^ 2 ^ j * M ^ 2 ^ (j + 1)) := by
    calc (h j * M ^ 2 ^ (j + 1) - h (j + 1) * M ^ 2 ^ j) * M ^ 2 ^ d
        = h j * M ^ 2 ^ d * M ^ 2 ^ (j + 1) - h (j + 1) * M ^ 2 ^ d * M ^ 2 ^ j := by ring
      _ = a j * M ^ 2 ^ j * M ^ 2 ^ (j + 1) - a (j + 1) * M ^ 2 ^ (j + 1) * M ^ 2 ^ j := by
          rw [hj0, hj1]
      _ = (a j - a (j + 1)) * (M ^ 2 ^ j * M ^ 2 ^ (j + 1)) := by ring
  have hP : (0 : ℤ) ≤ M ^ 2 ^ j * M ^ 2 ^ (j + 1) :=
    mul_nonneg (pow_nonneg hM.le _) (pow_nonneg hM.le _)
  have hE : (0 : ℤ) ≤ M ^ 2 ^ d := pow_nonneg hM.le _
  calc |h 0 * M ^ 2 ^ d - h d * M| * M ^ (2 ^ j + 2 ^ (j + 1))
      = |h d - a 0| * (M * (M ^ 2 ^ j * M ^ 2 ^ (j + 1))) := by
        rw [e1, abs_mul, abs_of_pos hM, pow_add, abs_sub_comm]; ring
    _ ≤ |a (j + 1) - a j| * d * (M * (M ^ 2 ^ j * M ^ 2 ^ (j + 1))) :=
        mul_le_mul_of_nonneg_right hstep (mul_nonneg hM.le hP)
    _ = d * |(a j - a (j + 1)) * (M ^ 2 ^ j * M ^ 2 ^ (j + 1))| * M := by
        rw [abs_mul, abs_of_nonneg hP, abs_sub_comm]; ring
    _ = d * |(h j * M ^ 2 ^ (j + 1) - h (j + 1) * M ^ 2 ^ j) * M ^ 2 ^ d| * M := by rw [e2]
    _ = d * |h j * M ^ 2 ^ (j + 1) - h (j + 1) * M ^ 2 ^ j| * M ^ (2 ^ d + 1) := by
        rw [abs_mul, abs_of_nonneg hE, pow_succ]; ring

/-- **Part 1: hybrids over the levels.** If `0 < d`, some level `j < d` carries at least a
`1 / d` share of the gap between GGM and a random function. With all quantities normalized
(`gapF / |S| ^ (2 ^ d + 1)` and `levelGap j / |S| ^ (2 ^ j + 2 ^ (j + 1))` are differences of
probabilities) this reads
`gapF / |S| ^ (2 ^ d + 1) ≤ d * levelGap j / |S| ^ (2 ^ j + 2 ^ (j + 1))`. -/
theorem exists_level_gap [Nonempty S] (G : S → S × S) (Q : DTree (Fin d → Bool) S)
    (hd : 0 < d) :
    ∃ j, j < d ∧ gapF G Q * (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) ≤
      d * levelGap G Q j * (Fintype.card S : ℤ) ^ (2 ^ d + 1) := by
  have hN : (0 : ℤ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, hj, h⟩ := exists_level_step (fun j => (hybCount G Q j : ℤ)) _ hN hd
  refine ⟨j, hj, ?_⟩
  simp only [hybCount_zero, hybCount_last] at h
  exact h

end Levels

/-! ## Part 2: one level is a test on `2 ^ j` samples -/

section OneLevel

variable {S : Type*} [Fintype S] {d j q : ℕ}

/-- The test on a table of `2 ^ j` samples (one pair for every node at depth `j`) obtained
from `Q`: run `Q` against the hybrid `j + 1` built from the table. -/
def levelTest (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ)
    (τ : (Fin j → Bool) → S × S) : Bool :=
  Q.run (hyb G (j + 1) (pairTable τ))

/-- On uniform pairs, the level test is the run of `Q` against the hybrid `j + 1`. -/
theorem hybCount_succ (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ) :
    hybCount G Q (j + 1) = #{τ : (Fin j → Bool) → S × S | levelTest G Q j τ = true} :=
  (Finset.card_bijective pairTable pairTable_bijective fun τ => by
    simp only [mem_filter, mem_univ, true_and]
    rfl).symm

/-- On outputs of `G`, the level test is the run of `Q` against the hybrid `j`. -/
theorem hybCount_eq (G : S → S × S) (Q : DTree (Fin d → Bool) S) (hj : j < d) :
    hybCount G Q j =
      #{u : (Fin j → Bool) → S | levelTest G Q j (fun p => G (u p)) = true} := by
  have h : ∀ u : (Fin j → Bool) → S,
      hyb G j u = (hyb G (j + 1) (pairTable fun p => G (u p)) : (Fin d → Bool) → S) :=
    fun u => by
      funext x
      rw [hyb_eq_levelAns G hj, hyb_succ_pairTable]
  show #{u : (Fin j → Bool) → S | Q.run (hyb G j u) = true} =
    #{u : (Fin j → Bool) → S | Q.run (hyb G (j + 1) (pairTable fun p => G (u p))) = true}
  simp only [h]

/-- Reindexing a table along a bijection of the index types does not change counts. -/
theorem card_filter_comp_equiv {A B Y : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype Y] (e : A ≃ B) (Φ : (A → Y) → Prop) [DecidablePred Φ] :
    #{t : B → Y | Φ fun a => t (e a)} = #{t : A → Y | Φ t} :=
  Finset.card_bijective (fun t : B → Y => fun a => t (e a))
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun t b => t (e.symm b), fun t => by funext b; simp, fun t => by funext a; simp⟩)
    fun t => by simp only [mem_filter, mem_univ, true_and]

/-- A numbering of the `2 ^ j` nodes at depth `j`. -/
noncomputable def nodeEquiv (j : ℕ) : (Fin j → Bool) ≃ Fin (2 ^ j) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The level test as a test on `2 ^ j` numbered samples. -/
noncomputable def tableTest (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ)
    (τ : Fin (2 ^ j) → S × S) : Bool :=
  levelTest G Q j fun p => τ (nodeEquiv j p)

/-- **Part 2: one level.** The gap of `Q` between the hybrids `j` and `j + 1` is exactly the
gap of the test `tableTest G Q j` between `2 ^ j` outputs of `G` and `2 ^ j` uniform pairs. -/
theorem levelGap_eq_gapG (G : S → S × S) (Q : DTree (Fin d → Bool) S) (hj : j < d) :
    levelGap G Q j = gapG G (tableTest G Q j) := by
  have h1 : #{σ : Fin (2 ^ j) → S | tableTest G Q j (fun k => G (σ k)) = true} =
      hybCount G Q j := by
    rw [hybCount_eq G Q hj]
    exact card_filter_comp_equiv (nodeEquiv j)
      fun u : (Fin j → Bool) → S => levelTest G Q j (fun p => G (u p)) = true
  have h2 : #{τ : Fin (2 ^ j) → S × S | tableTest G Q j τ = true} = hybCount G Q (j + 1) := by
    rw [hybCount_succ]
    exact card_filter_comp_equiv (nodeEquiv j)
      fun τ : (Fin j → Bool) → S × S => levelTest G Q j τ = true
  unfold levelGap gapG
  rw [h1, h2, ← pow_succ']

end OneLevel

/-! ## Part 3: from many samples to one sample -/

section Samples

variable {S : Type*} [Fintype S] (G : S → S × S) {q : ℕ}

/-- The `i`-th hybrid of samples: the samples before position `i` are outputs `G (σ k)`, the
others are the pairs `τ k`. -/
def mix (i : ℕ) (σ : Fin q → S) (τ : Fin q → S × S) : Fin q → S × S :=
  fun k => if (k : ℕ) < i then G (σ k) else τ k

/-- The last hybrid of samples consists of outputs of `G` only. -/
theorem mix_last (σ : Fin q → S) (τ : Fin q → S × S) : mix G q σ τ = fun k => G (σ k) := by
  funext k
  simp [mix, k.isLt]

/-- The hybrid of samples number `0` consists of the pairs `τ` only. -/
theorem mix_zero (σ : Fin q → S) (τ : Fin q → S × S) : mix G 0 σ τ = τ := by
  funext k
  simp [mix]

/-- The single-sample test obtained from a test `T` on `q` samples: put the challenge `y` at
position `i`, the outputs `G (σ k)` before it and the fixed pairs `τ k` after it. -/
def singleTest (T : (Fin q → S × S) → Bool) (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S)
    (y : S × S) : Bool :=
  T (Function.update (mix G i σ τ) i y)

/-- The hybrid `i + 1` is the hybrid `i` with position `i` overwritten by `G (σ i)`. -/
theorem mix_succ (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S) :
    mix G ((i : ℕ) + 1) σ τ = Function.update (mix G i σ τ) i (G (σ i)) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [mix]
  · rw [Function.update_of_ne hk]
    have hne : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
    by_cases hlt : (k : ℕ) < i
    · have hlt' : (k : ℕ) < i + 1 := by omega
      simp only [mix, hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ (k : ℕ) < i + 1 := by omega
      simp only [mix, hlt, hlt', ↓reduceIte]

/-- Position `i` of the hybrid `i` is the pair `τ i`. -/
theorem mix_self (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S) :
    Function.update (mix G i σ τ) i (τ i) = mix G i σ τ := by
  have h : mix G i σ τ i = τ i := by simp [mix]
  rw [← h, Function.update_eq_self]

/-- Once position `i` is overwritten, the hybrid `i` does not depend on `σ i`. -/
theorem update_mix_left (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S) (s : S) (y : S × S) :
    Function.update (mix G i (Function.update σ i s) τ) i y =
      Function.update (mix G i σ τ) i y := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [Function.update_of_ne hk, mix]

/-- Once position `i` is overwritten, the hybrid `i` does not depend on `τ i`. -/
theorem update_mix_right (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S) (y' y : S × S) :
    Function.update (mix G i σ (Function.update τ i y')) i y =
      Function.update (mix G i σ τ) i y := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [Function.update_of_ne hk, mix]

/-- The number of pairs `(σ, τ)` whose `i`-th hybrid of samples is accepted by `T`. -/
def mixCount (T : (Fin q → S × S) → Bool) (i : ℕ) : ℕ :=
  #{z : (Fin q → S) × (Fin q → S × S) | T (mix G i z.1 z.2) = true}

/-- There are `|S| ^ (2 * q)` tuples of `q` pairs. -/
theorem card_pair_fun : Fintype.card (Fin q → S × S) = Fintype.card S ^ (2 * q) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul]

/-- The last hybrid count is the count for `q` outputs of `G`, times `|S| ^ (2 * q)`. -/
theorem mixCount_last (T : (Fin q → S × S) → Bool) :
    mixCount G T q =
      #{σ : Fin q → S | T (fun k => G (σ k)) = true} * Fintype.card S ^ (2 * q) := by
  unfold mixCount
  simp only [mix_last]
  rw [NW.card_filter_fst fun σ : Fin q → S => T (fun k => G (σ k)) = true, card_pair_fun]

/-- The hybrid count number `0` is the count for `q` uniform pairs, times `|S| ^ q`. -/
theorem mixCount_zero (T : (Fin q → S × S) → Bool) :
    mixCount G T 0 = #{τ : Fin q → S × S | T τ = true} * Fintype.card S ^ q := by
  unfold mixCount
  simp only [mix_zero]
  rw [NW.card_filter_snd fun τ : Fin q → S × S => T τ = true, Fintype.card_fun,
    Fintype.card_fin]

/-- The hybrid count `i + 1`, as a sum over the contexts `(σ, τ)` of the number of seeds `s`
whose output `G s`, placed at position `i`, is accepted. -/
theorem mixCount_succ_mul (T : (Fin q → S × S) → Bool) (i : Fin q) :
    mixCount G T ((i : ℕ) + 1) * Fintype.card S =
      ∑ z : (Fin q → S) × (Fin q → S × S),
        #{s : S | singleTest G T i z.1 z.2 (G s) = true} := by
  unfold mixCount
  simp only [mix_succ]
  rw [NW.card_filter_prod' fun (σ : Fin q → S) (τ : Fin q → S × S) =>
      T (Function.update (mix G i σ τ) i (G (σ i))) = true,
    Finset.sum_mul, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [card_swap i
      (fun (s : S) (σ : Fin q → S) => T (Function.update (mix G i σ τ) i (G s)) = true)
      (fun s σ s' => by rw [update_mix_left]),
    NW.card_filter_prod' fun (s : S) (σ : Fin q → S) =>
      T (Function.update (mix G i σ τ) i (G s)) = true]
  rfl

/-- The hybrid count `i`, as a sum over the contexts `(σ, τ)` of the number of pairs `y`
that, placed at position `i`, are accepted. -/
theorem mixCount_mul (T : (Fin q → S × S) → Bool) (i : Fin q) :
    mixCount G T i * Fintype.card (S × S) =
      ∑ z : (Fin q → S) × (Fin q → S × S), #{y : S × S | singleTest G T i z.1 z.2 y = true} := by
  have h : mixCount G T i = #{z : (Fin q → S) × (Fin q → S × S) |
      T (Function.update (mix G i z.1 z.2) i (z.2 i)) = true} := by
    unfold mixCount
    simp only [mix_self]
  rw [h, NW.card_filter_prod fun (σ : Fin q → S) (τ : Fin q → S × S) =>
      T (Function.update (mix G i σ τ) i (τ i)) = true,
    Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [card_swap i
      (fun (y : S × S) (τ : Fin q → S × S) => T (Function.update (mix G i σ τ) i y) = true)
      (fun y τ y' => by rw [update_mix_right]),
    NW.card_filter_prod' fun (y : S × S) (τ : Fin q → S × S) =>
      T (Function.update (mix G i σ τ) i y) = true]
  rfl

/-- **Part 3: hybrid over the samples.** A test `T` on `q > 0` samples with gap `gapG G T`
between `q` outputs of `G` and `q` uniform pairs yields, for some position `i` and some fixed
values `σ`, `τ` of the other samples, the single-sample test `singleTest G T i σ τ` with
`gapG G T * |S| ^ 3 ≤ q * |S| ^ (3 * q) * gapOne`: normalized,
`gapG / |S| ^ (3 * q) ≤ q * gapOne / |S| ^ 3`. -/
theorem exists_single_test [Nonempty S] (T : (Fin q → S × S) → Bool) (hq : 0 < q) :
    ∃ (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S),
      gapG G T * (Fintype.card S : ℤ) ^ 3 ≤
        q * (Fintype.card S : ℤ) ^ (3 * q) * gapOne G (singleTest G T i σ τ) := by
  obtain ⟨i, hi, hstep⟩ := NW.exists_step_ge (fun i => (mixCount G T i : ℤ)) hq
  have hgap : gapG G T = |(mixCount G T q : ℤ) - mixCount G T 0| := by
    unfold gapG
    rw [mixCount_last, mixCount_zero]
    push_cast
    rfl
  obtain ⟨sg, hsg⟩ : ∃ sg : (Fin q → S) × (Fin q → S × S) → ℤ, ∀ z, sg z =
      (#{s : S | singleTest G T ⟨i, hi⟩ z.1 z.2 (G s) = true} : ℤ) * (Fintype.card S : ℤ) ^ 2 -
        #{y : S × S | singleTest G T ⟨i, hi⟩ z.1 z.2 y = true} * (Fintype.card S : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ((mixCount G T (i + 1) : ℤ) - mixCount G T i) * (Fintype.card S : ℤ) ^ 3 =
      ∑ z, sg z := by
    have h1 := mixCount_succ_mul G T ⟨i, hi⟩
    have h2 := mixCount_mul G T ⟨i, hi⟩
    rw [Fintype.card_prod] at h2
    have h1' : (mixCount G T (i + 1) : ℤ) * (Fintype.card S : ℤ) =
        ∑ z : (Fin q → S) × (Fin q → S × S),
          (#{s : S | singleTest G T ⟨i, hi⟩ z.1 z.2 (G s) = true} : ℤ) := by
      exact_mod_cast h1
    have h2' : (mixCount G T i : ℤ) * ((Fintype.card S : ℤ) * Fintype.card S) =
        ∑ z : (Fin q → S) × (Fin q → S × S),
          (#{y : S × S | singleTest G T ⟨i, hi⟩ z.1 z.2 y = true} : ℤ) := by
      exact_mod_cast h2
    simp only [hsg, Finset.sum_sub_distrib, ← Finset.sum_mul, ← h1', ← h2']
    ring
  obtain ⟨z₀, -, hmax⟩ := Finset.exists_max_image
    (univ : Finset ((Fin q → S) × (Fin q → S × S))) (fun z => |sg z|) univ_nonempty
  refine ⟨⟨i, hi⟩, z₀.1, z₀.2, ?_⟩
  have hcard : Fintype.card ((Fin q → S) × (Fin q → S × S)) = Fintype.card S ^ (3 * q) := by
    rw [Fintype.card_prod, card_pair_fun, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  have hbound : |∑ z, sg z| ≤ (Fintype.card S : ℤ) ^ (3 * q) * |sg z₀| :=
    calc |∑ z, sg z| ≤ ∑ z, |sg z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (univ : Finset ((Fin q → S) × (Fin q → S × S))).card • |sg z₀| :=
          Finset.sum_le_card_nsmul _ _ _ fun z hz => hmax z hz
      _ = (Fintype.card S : ℤ) ^ (3 * q) * |sg z₀| := by
          rw [nsmul_eq_mul, card_univ, hcard]
          push_cast
          rfl
  have hN : (0 : ℤ) ≤ (Fintype.card S : ℤ) ^ 3 := by positivity
  calc gapG G T * (Fintype.card S : ℤ) ^ 3
      ≤ |(mixCount G T (i + 1) : ℤ) - mixCount G T i| * q * (Fintype.card S : ℤ) ^ 3 := by
        rw [hgap]
        exact mul_le_mul_of_nonneg_right hstep hN
    _ = q * |((mixCount G T (i + 1) : ℤ) - mixCount G T i) * (Fintype.card S : ℤ) ^ 3| := by
        rw [abs_mul, abs_of_nonneg hN]
        ring
    _ = q * |∑ z, sg z| := by rw [hsum]
    _ ≤ q * ((Fintype.card S : ℤ) ^ (3 * q) * |sg z₀|) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = q * (Fintype.card S : ℤ) ^ (3 * q) * gapOne G (singleTest G T ⟨i, hi⟩ z₀.1 z₀.2) := by
        rw [hsg, mul_assoc]
        rfl

end Samples

/-! ## The full-table bound, and Part 4: the GGM bound with loss `d * q` -/

section Reduction

variable {S : Type*} [Fintype S] {d j q : ℕ}

/-- **The full-table bound (loss `d * 2 ^ j < d * 2 ^ d`).** Combining Parts 1, 2 and 3: for
`0 < d` there are a level `j`, a position `i` among the `2 ^ j` samples and fixed values such
that `gapF * |S| ^ 3 ≤ d * 2 ^ j * |S| ^ (2 ^ d + 1) * gapOne`, i.e. the single-sample test has
advantage at least `ε / (d * 2 ^ j)` when `Q` has advantage `ε`. No bound on the number of
queries of `Q` is used. This is WEAKER than the theorem of Goldreich, Goldwasser and Micali,
whose loss is `d * q` for a distinguisher with `q` queries; see `ggm_reduction`. -/
theorem full_table_reduction [Nonempty S] (G : S → S × S) (Q : DTree (Fin d → Bool) S)
    (hd : 0 < d) :
    ∃ (j : Fin d) (i : Fin (2 ^ (j : ℕ))) (σ : Fin (2 ^ (j : ℕ)) → S)
      (τ : Fin (2 ^ (j : ℕ)) → S × S),
      gapF G Q * (Fintype.card S : ℤ) ^ 3 ≤
        d * 2 ^ (j : ℕ) * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          gapOne G (singleTest G (tableTest G Q j) i σ τ) := by
  obtain ⟨j, hj, h1⟩ := exists_level_gap G Q hd
  rw [levelGap_eq_gapG G Q hj] at h1
  obtain ⟨i, σ, τ, h3⟩ := exists_single_test G (tableTest G Q j) (Nat.pos_of_ne_zero (by simp))
  refine ⟨⟨j, hj⟩, i, σ, τ, ?_⟩
  have hNpos : (0 : ℤ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have he : 2 ^ j + 2 ^ (j + 1) = 3 * 2 ^ j := by rw [pow_succ]; omega
  rw [he] at h1
  push_cast at h3
  have hB : (0 : ℤ) < (Fintype.card S : ℤ) ^ (3 * 2 ^ j) := pow_pos hNpos _
  refine le_of_mul_le_mul_right ?_ hB
  calc gapF G Q * (Fintype.card S : ℤ) ^ 3 * (Fintype.card S : ℤ) ^ (3 * 2 ^ j)
      = gapF G Q * (Fintype.card S : ℤ) ^ (3 * 2 ^ j) * (Fintype.card S : ℤ) ^ 3 := by ring
    _ ≤ d * gapG G (tableTest G Q j) * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          (Fintype.card S : ℤ) ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = d * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          (gapG G (tableTest G Q j) * (Fintype.card S : ℤ) ^ 3) := by ring
    _ ≤ d * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          (2 ^ j * (Fintype.card S : ℤ) ^ (3 * 2 ^ j) *
            gapOne G (singleTest G (tableTest G Q j) i σ τ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = d * 2 ^ j * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          gapOne G (singleTest G (tableTest G Q j) i σ τ) *
            (Fintype.card S : ℤ) ^ (3 * 2 ^ j) := by ring

/-- The test on only `q` samples obtained from `Q` and a level `j` by lazy sampling: run `Q`,
give the `k`-th NEW node at depth `j` met by the queries the `k`-th sample of the stream (a
node met again reuses its sample), and answer each query `x` by `levelAns G j x` of the sample
of its node. -/
def streamTest (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j q : ℕ) (τ : Fin q → S × S) :
    Bool :=
  (Q.pull (pre j) (levelAns G j)).runStream (fun _ => none) (List.ofFn τ)

/-- The level test is the run of the translated algorithm on the table of pairs. -/
theorem levelTest_eq_run_pull (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ)
    (τ : (Fin j → Bool) → S × S) :
    levelTest G Q j τ = (Q.pull (pre j) (levelAns G j)).run τ := by
  rw [DTree.run_pull]
  rfl

/-- There are `2 ^ j` nodes at depth `j`. -/
theorem card_nodes (j : ℕ) : Fintype.card (Fin j → Bool) = 2 ^ j := by
  simp

/-- With samples `G (σ k)`, the stream test is distributed as the run against the hybrid `j`:
`hybCount j / |S| ^ 2 ^ j = #{σ | streamTest (G ∘ σ)} / |S| ^ q`. -/
theorem hybCount_mul_pow (G : S → S × S) (Q : DTree (Fin d → Bool) S) (hj : j < d)
    (hQ : Q.DepthLE q) :
    hybCount G Q j * Fintype.card S ^ q =
      #{σ : Fin q → S | streamTest G Q j q (fun k => G (σ k)) = true} *
        Fintype.card S ^ 2 ^ j := by
  rw [hybCount_eq G Q hj]
  simp only [levelTest_eq_run_pull]
  have h := card_run_mul_pow G (Q.pull (pre j) (levelAns G j)) (hQ.pull _ _)
  rw [card_nodes] at h
  exact h

/-- With uniform pairs as samples, the stream test is distributed as the run against the
hybrid `j + 1`: `hybCount (j + 1) / |S| ^ 2 ^ (j + 1) = #{τ | streamTest τ} / |S| ^ (2 * q)`. -/
theorem hybCount_succ_mul_pow (G : S → S × S) (Q : DTree (Fin d → Bool) S) (j : ℕ)
    (hQ : Q.DepthLE q) :
    hybCount G Q (j + 1) * Fintype.card S ^ (2 * q) =
      #{τ : Fin q → S × S | streamTest G Q j q τ = true} * Fintype.card S ^ 2 ^ (j + 1) := by
  rw [hybCount_succ]
  simp only [levelTest_eq_run_pull]
  have h := card_run_mul_pow (fun y : S × S => y) (Q.pull (pre j) (levelAns G j))
    (hQ.pull _ _)
  rw [card_nodes, Fintype.card_prod, ← pow_two, ← pow_mul, ← pow_mul, ← pow_succ'] at h
  exact h

/-- **Part 4: one level costs only `q` samples.** For a distinguisher `Q` with at most `q`
queries and a level `j < d`, the normalized gap between the hybrids `j` and `j + 1` equals the
normalized gap of the test `streamTest G Q j q` on `q` samples:
`levelGap / |S| ^ (2 ^ j + 2 ^ (j + 1)) = gapG / |S| ^ (3 * q)`. -/
theorem levelGap_mul_pow (G : S → S × S) (Q : DTree (Fin d → Bool) S) (hj : j < d)
    (hQ : Q.DepthLE q) :
    levelGap G Q j * (Fintype.card S : ℤ) ^ (3 * q) =
      gapG G (streamTest G Q j q) * (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) := by
  have h1 : (hybCount G Q j : ℤ) * (Fintype.card S : ℤ) ^ q =
      (#{σ : Fin q → S | streamTest G Q j q (fun k => G (σ k)) = true} : ℤ) *
        (Fintype.card S : ℤ) ^ 2 ^ j := by
    exact_mod_cast hybCount_mul_pow G Q hj hQ
  have h2 : (hybCount G Q (j + 1) : ℤ) * (Fintype.card S : ℤ) ^ (2 * q) =
      (#{τ : Fin q → S × S | streamTest G Q j q τ = true} : ℤ) *
        (Fintype.card S : ℤ) ^ 2 ^ (j + 1) := by
    exact_mod_cast hybCount_succ_mul_pow G Q j hQ
  have e3 : (Fintype.card S : ℤ) ^ (3 * q) =
      (Fintype.card S : ℤ) ^ q * (Fintype.card S : ℤ) ^ (2 * q) := by
    rw [← pow_add]
    congr 1
    omega
  have e : ((hybCount G Q j : ℤ) * (Fintype.card S : ℤ) ^ 2 ^ (j + 1) -
        hybCount G Q (j + 1) * (Fintype.card S : ℤ) ^ 2 ^ j) * (Fintype.card S : ℤ) ^ (3 * q) =
      ((#{σ : Fin q → S | streamTest G Q j q (fun k => G (σ k)) = true} : ℤ) *
          (Fintype.card S : ℤ) ^ (2 * q) -
        #{τ : Fin q → S × S | streamTest G Q j q τ = true} * (Fintype.card S : ℤ) ^ q) *
        (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) := by
    rw [e3, pow_add]
    calc ((hybCount G Q j : ℤ) * (Fintype.card S : ℤ) ^ 2 ^ (j + 1) -
          hybCount G Q (j + 1) * (Fintype.card S : ℤ) ^ 2 ^ j) *
          ((Fintype.card S : ℤ) ^ q * (Fintype.card S : ℤ) ^ (2 * q))
        = (hybCount G Q j : ℤ) * (Fintype.card S : ℤ) ^ q * (Fintype.card S : ℤ) ^ (2 * q) *
            (Fintype.card S : ℤ) ^ 2 ^ (j + 1) -
          (hybCount G Q (j + 1) : ℤ) * (Fintype.card S : ℤ) ^ (2 * q) *
            (Fintype.card S : ℤ) ^ q * (Fintype.card S : ℤ) ^ 2 ^ j := by ring
      _ = _ := by rw [h1, h2]; ring
  have hn1 : (0 : ℤ) ≤ (Fintype.card S : ℤ) ^ (3 * q) := by positivity
  have hn2 : (0 : ℤ) ≤ (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) := by positivity
  unfold levelGap gapG
  rw [← abs_of_nonneg hn1, ← abs_mul, e, abs_mul, abs_of_nonneg hn2]

/-- **The GGM reduction (distinguisher for the function family ⇒ distinguisher for the
generator), counting form, loss `d * q`.** Let `G : S → S × S` be ANY function, `0 < d`, and
let `Q` be an adaptive distinguisher with at most `q > 0` oracle queries. Then there are a level
`j`, a position `i` and fixed values `σ`, `τ` such that the explicit single-sample test
`singleTest G (streamTest G Q j q) i σ τ` satisfies
`gapF G Q * |S| ^ 3 ≤ d * q * |S| ^ (2 ^ d + 1) * gapOne G (that test)`.
Normalized: if `Q` tells the GGM family from a random function with advantage
`ε = gapF / |S| ^ (2 ^ d + 1)`, the test tells one output of `G` from a uniform pair with
advantage `gapOne / |S| ^ 3 ≥ ε / (d * q)`. The test, given a pair `y`, runs `Q` once and
answers its queries by lazy sampling at level `j`, with `y` as the sample number `i`. -/
theorem ggm_reduction [Nonempty S] (G : S → S × S) (Q : DTree (Fin d → Bool) S)
    (hQ : Q.DepthLE q) (hd : 0 < d) (hq : 0 < q) :
    ∃ (j : Fin d) (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S),
      gapF G Q * (Fintype.card S : ℤ) ^ 3 ≤
        d * q * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          gapOne G (singleTest G (streamTest G Q j q) i σ τ) := by
  obtain ⟨j, hj, h1⟩ := exists_level_gap G Q hd
  have h2 := levelGap_mul_pow G Q hj hQ
  obtain ⟨i, σ, τ, h3⟩ := exists_single_test G (streamTest G Q j q) hq
  refine ⟨⟨j, hj⟩, i, σ, τ, ?_⟩
  have hNpos : (0 : ℤ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℤ) < (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) := pow_pos hNpos _
  have hB : (0 : ℤ) < (Fintype.card S : ℤ) ^ (3 * q) := pow_pos hNpos _
  have s1 : gapF G Q * (Fintype.card S : ℤ) ^ (3 * q) ≤
      d * gapG G (streamTest G Q j q) * (Fintype.card S : ℤ) ^ (2 ^ d + 1) := by
    refine le_of_mul_le_mul_right ?_ hA
    calc gapF G Q * (Fintype.card S : ℤ) ^ (3 * q) * (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1))
        = gapF G Q * (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) *
            (Fintype.card S : ℤ) ^ (3 * q) := by ring
      _ ≤ d * levelGap G Q j * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
            (Fintype.card S : ℤ) ^ (3 * q) := mul_le_mul_of_nonneg_right h1 hB.le
      _ = d * (levelGap G Q j * (Fintype.card S : ℤ) ^ (3 * q)) *
            (Fintype.card S : ℤ) ^ (2 ^ d + 1) := by ring
      _ = d * gapG G (streamTest G Q j q) * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
            (Fintype.card S : ℤ) ^ (2 ^ j + 2 ^ (j + 1)) := by rw [h2]; ring
  refine le_of_mul_le_mul_right ?_ hB
  calc gapF G Q * (Fintype.card S : ℤ) ^ 3 * (Fintype.card S : ℤ) ^ (3 * q)
      = gapF G Q * (Fintype.card S : ℤ) ^ (3 * q) * (Fintype.card S : ℤ) ^ 3 := by ring
    _ ≤ d * gapG G (streamTest G Q j q) * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          (Fintype.card S : ℤ) ^ 3 := mul_le_mul_of_nonneg_right s1 (by positivity)
    _ = d * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          (gapG G (streamTest G Q j q) * (Fintype.card S : ℤ) ^ 3) := by ring
    _ ≤ d * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          (q * (Fintype.card S : ℤ) ^ (3 * q) *
            gapOne G (singleTest G (streamTest G Q j q) i σ τ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = d * q * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          gapOne G (singleTest G (streamTest G Q j q) i σ τ) *
            (Fintype.card S : ℤ) ^ (3 * q) := by ring

/-- **Contrapositive form.** If every single-sample test built from `Q` (over all levels `j`,
positions `i` and fixed values) has gap at most `B`, then
`gapF G Q * |S| ^ 3 ≤ d * q * |S| ^ (2 ^ d + 1) * B`: the advantage of `Q` against the GGM family
is at most `d * q` times `B / |S| ^ 3`. The hypothesis speaks only about the tests built from
`Q`; no notion of efficient computation is involved. -/
theorem gapF_le_of_single_tests_le [Nonempty S] (G : S → S × S) (Q : DTree (Fin d → Bool) S)
    (hQ : Q.DepthLE q) (hd : 0 < d) (hq : 0 < q) (B : ℤ)
    (hB : ∀ (j : Fin d) (i : Fin q) (σ : Fin q → S) (τ : Fin q → S × S),
      gapOne G (singleTest G (streamTest G Q j q) i σ τ) ≤ B) :
    gapF G Q * (Fintype.card S : ℤ) ^ 3 ≤ d * q * (Fintype.card S : ℤ) ^ (2 ^ d + 1) * B := by
  obtain ⟨j, i, σ, τ, h⟩ := ggm_reduction G Q hQ hd hq
  exact h.trans (mul_le_mul_of_nonneg_left (hB j i σ τ) (by positivity))

end Reduction

/-! ## Part 5: sanity checks -/

section Sanity

variable {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}

/-- A generator that is not pseudorandom at all: both halves of the output are the seed. -/
def diag (s : S) : S × S :=
  (s, s)

/-- With the generator `diag` the walk never leaves the seed. -/
theorem walk_diag (l : List Bool) (s : S) : walk diag l s = s := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : sel b (diag s) = s := by cases b <;> rfl
    show walk diag l (sel b (diag s)) = s
    rw [hb, ih]

/-- For the generator `diag` the GGM function with key `s` is constant with value `s`. -/
theorem ggm_diag (s : S) (x : Fin d → Bool) : ggm diag s x = s :=
  walk_diag _ _

/-- The distinguisher with two queries that asks for the values at `x₀` and `x₁` and accepts
iff they are equal. -/
def eqTree {X : Type*} (x₀ x₁ : X) : DTree X S :=
  .query x₀ fun a => .query x₁ fun b => .leaf (decide (a = b))

/-- `eqTree x₀ x₁` accepts `f` iff `f x₀ = f x₁`. -/
theorem run_eqTree {X : Type*} (x₀ x₁ : X) (f : X → S) :
    (eqTree x₀ x₁).run f = decide (f x₀ = f x₁) :=
  rfl

/-- `eqTree` makes two queries. -/
theorem depthLE_eqTree {X : Type*} (x₀ x₁ : X) : (eqTree x₀ x₁ : DTree X S).DepthLE 2 :=
  fun _ _ => trivial

/-- A uniformly random function takes equal values at two distinct points with probability
`1 / |S|`. -/
theorem card_eq_at {X : Type*} [Fintype X] [DecidableEq X] {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    #{f : X → S | f x₀ = f x₁} * Fintype.card S = Fintype.card S ^ Fintype.card X := by
  rw [card_swap x₀ (fun (y : S) (t : X → S) => y = t x₁)
      (fun y t y' => by rw [Function.update_of_ne hne.symm]),
    NW.card_filter_prod' fun (y : S) (t : X → S) => y = t x₁]
  simp [Finset.filter_eq']

/-- **Sanity check (a).** For the generator `diag` the two-query distinguisher `eqTree x₀ x₁`
(`x₀ ≠ x₁`) always accepts the GGM function and accepts a random function with probability
`1 / |S|`; its gap is `|S| ^ 2 ^ d * (|S| - 1)`, a `1 - 1 / |S|` fraction of the largest
possible value `|S| ^ (2 ^ d + 1)`. -/
theorem gapF_diag_eqTree [Nonempty S] {x₀ x₁ : Fin d → Bool} (hne : x₀ ≠ x₁) :
    gapF (diag : S → S × S) (eqTree x₀ x₁) =
      (Fintype.card S : ℤ) ^ 2 ^ d * ((Fintype.card S : ℤ) - 1) := by
  have hA : #{s : S | (eqTree x₀ x₁).run (ggm diag s) = true} = Fintype.card S := by
    have hall : ({s : S | (eqTree x₀ x₁).run (ggm diag s) = true} : Finset S) = univ :=
      filter_true_of_mem fun s _ => by simp [run_eqTree, ggm_diag]
    rw [hall, card_univ]
  have hU : #{f : (Fin d → Bool) → S | (eqTree x₀ x₁).run f = true} * Fintype.card S =
      Fintype.card S ^ 2 ^ d := by
    have h := card_eq_at (S := S) hne
    rw [card_nodes] at h
    simpa only [run_eqTree, decide_eq_true_eq] using h
  have hU' : (#{f : (Fin d → Bool) → S | (eqTree x₀ x₁).run f = true} : ℤ) *
      (Fintype.card S : ℤ) = (Fintype.card S : ℤ) ^ 2 ^ d := by
    exact_mod_cast hU
  have h1 : (1 : ℤ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  unfold gapF
  rw [hA, hU']
  have e : (Fintype.card S : ℤ) * (Fintype.card S : ℤ) ^ 2 ^ d - (Fintype.card S : ℤ) ^ 2 ^ d =
      (Fintype.card S : ℤ) ^ 2 ^ d * ((Fintype.card S : ℤ) - 1) := by ring
  rw [e]
  exact abs_of_nonneg (mul_nonneg (by positivity) (by linarith))

/-- **Sanity check (a), the reduction applied.** All hypotheses of `ggm_reduction` hold for the
generator `diag` and the two-query distinguisher `eqTree x₀ x₁`, and its conclusion gives a
single-sample test for `diag` with gap at least `|S| ^ 2 * (|S| - 1) / (2 * d)`, out of the
largest possible value `|S| ^ 3`. -/
theorem diag_example [Nonempty S] {x₀ x₁ : Fin d → Bool} (hne : x₀ ≠ x₁) (hd : 0 < d) :
    ∃ (j : Fin d) (i : Fin 2) (σ : Fin 2 → S) (τ : Fin 2 → S × S),
      (Fintype.card S : ℤ) ^ 2 * ((Fintype.card S : ℤ) - 1) ≤
        2 * d * gapOne diag (singleTest diag (streamTest diag (eqTree x₀ x₁) j 2) i σ τ) := by
  obtain ⟨j, i, σ, τ, h⟩ := ggm_reduction (diag : S → S × S) (eqTree x₀ x₁)
    (depthLE_eqTree x₀ x₁) hd (by norm_num)
  refine ⟨j, i, σ, τ, ?_⟩
  rw [gapF_diag_eqTree hne] at h
  have hNpos : (0 : ℤ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_right ?_ (pow_pos hNpos (2 ^ d + 1))
  calc (Fintype.card S : ℤ) ^ 2 * ((Fintype.card S : ℤ) - 1) * (Fintype.card S : ℤ) ^ (2 ^ d + 1)
      = (Fintype.card S : ℤ) ^ 2 ^ d * ((Fintype.card S : ℤ) - 1) * (Fintype.card S : ℤ) ^ 3 := by
        ring
    _ ≤ d * (2 : ℕ) * (Fintype.card S : ℤ) ^ (2 ^ d + 1) *
          gapOne diag (singleTest diag (streamTest diag (eqTree x₀ x₁) j 2) i σ τ) := h
    _ = 2 * d * gapOne diag (singleTest diag (streamTest diag (eqTree x₀ x₁) j 2) i σ τ) *
          (Fintype.card S : ℤ) ^ (2 ^ d + 1) := by
        push_cast
        ring

/-- Two distinct inputs exist as soon as `0 < d`, so the example above is not vacuous. -/
theorem exists_ne_inputs (hd : 0 < d) : ∃ x₀ x₁ : Fin d → Bool, x₀ ≠ x₁ :=
  ⟨fun _ => false, fun _ => true, fun h => by simpa using congrFun h ⟨0, hd⟩⟩

/-- Consistency with the example: for `diag`, the single-sample test "are the two halves
equal?" has gap exactly `|S| ^ 2 * (|S| - 1)`. -/
theorem gapOne_diag [Nonempty S] :
    gapOne (diag : S → S × S) (fun y => decide (y.1 = y.2)) =
      (Fintype.card S : ℤ) ^ 2 * ((Fintype.card S : ℤ) - 1) := by
  have hA : #{s : S | decide ((diag s).1 = (diag s).2) = true} = Fintype.card S := by
    have hall : ({s : S | decide ((diag s).1 = (diag s).2) = true} : Finset S) = univ :=
      filter_true_of_mem fun s _ => by simp [diag]
    rw [hall, card_univ]
  have hU : #{y : S × S | decide (y.1 = y.2) = true} = Fintype.card S := by
    simp only [decide_eq_true_eq]
    rw [NW.card_filter_prod fun (a b : S) => a = b]
    simp [Finset.filter_eq]
  have h1 : (1 : ℤ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  unfold gapOne
  rw [hA, hU]
  have e : (Fintype.card S : ℤ) * (Fintype.card S : ℤ) ^ 2 -
      (Fintype.card S : ℤ) * (Fintype.card S : ℤ) =
      (Fintype.card S : ℤ) ^ 2 * ((Fintype.card S : ℤ) - 1) := by ring
  rw [e]
  exact abs_of_nonneg (mul_nonneg (by positivity) (by linarith))

/-- **Stretch of the generator: an unbounded test always distinguishes one sample.** For ANY
`G : S → S × S` the test "is the pair an output of `G`?" has gap at least
`|S| ^ 2 * (|S| - 1)` out of `|S| ^ 3`, because `G` has at most `|S|` outputs among `|S| ^ 2`
pairs. So a hypothesis "every single-sample test has a small gap" is false for every `G` with
`|S| ≥ 2`; the reduction is meaningful only for tests of bounded complexity, a notion that is
not formalized here. -/
theorem gapOne_imageTest [Nonempty S] (G : S → S × S) :
    (Fintype.card S : ℤ) ^ 2 * ((Fintype.card S : ℤ) - 1) ≤
      gapOne G (fun y => decide (∃ s, G s = y)) := by
  have hA : #{s : S | decide (∃ s', G s' = G s) = true} = Fintype.card S := by
    have hall : ({s : S | decide (∃ s', G s' = G s) = true} : Finset S) = univ :=
      filter_true_of_mem fun s _ => decide_eq_true ⟨s, rfl⟩
    rw [hall, card_univ]
  have hU : #{y : S × S | decide (∃ s, G s = y) = true} ≤ Fintype.card S := by
    have hsub : ({y : S × S | decide (∃ s, G s = y) = true} : Finset (S × S)) ⊆
        univ.image G := by
      intro y hy
      obtain ⟨s, hs⟩ := of_decide_eq_true (mem_filter.mp hy).2
      exact mem_image.mpr ⟨s, mem_univ _, hs⟩
    exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq card_univ))
  have hU' : (#{y : S × S | decide (∃ s, G s = y) = true} : ℤ) ≤ Fintype.card S := by
    exact_mod_cast hU
  have h0 : (0 : ℤ) ≤ Fintype.card S := by positivity
  unfold gapOne
  rw [hA]
  refine le_trans ?_ (le_abs_self _)
  nlinarith [mul_le_mul_of_nonneg_right hU' h0]

end Sanity

end PvsNP.GGM
