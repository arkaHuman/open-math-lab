import Mathlib
import PvsNP.CuttingPlanes
import PvsNP.MonotoneReal
import PvsNP.CliqueSeparator

/-!
# Feasible interpolation for cutting planes (Pudlák)

A cutting planes refutation of a split formula `A(p, q) ∧ B(p, r)`, in which the common
variables `p` occur only positively in `A`, yields a monotone real circuit (in the sense of
`MonotoneReal.lean`) on the variables `p`, of size linear in the refutation, that separates
the two sides. For the clique-colouring formulas this turns every cutting planes refutation
into a monotone real circuit that separates cliques from colourable graphs, with at most as
many gates as the refutation has lines.

## Main results

* `cp_interpolation`: `A` is a CNF over `P` and `Q` whose `P`-literals are all positive, with
  at most `w` of them in each clause, and `B` is a CNF over `P` and `R`. Every `L` with
  `Refutes (A ++ B) L` gives a monotone real circuit `RProg t M` with
  `t ≤ L.length * max w 1` gates and a node `g` such that for every input `x : Finset P`:
  if `g x ≤ -1` then `A` has no satisfying assignment that extends `x`, and if `-1 < g x`
  then `B` has none. The shape of the statement is that of
  `Interpolation.monotone_interpolation` for resolution.
* `cp_clique_interpolation`: a cutting planes refutation `L` of
  `cliqueCNF n k ++ colourCNF n k` gives a monotone real circuit with at most `L.length`
  gates and a node `g` with `MonoReal.RSeparates k g`.
* `cp_lower_bound_of_real` (**conditional**): if `MonoReal.RealSeparatorBound n k B` holds,
  then every cutting planes refutation of the clique-colouring formulas has at least `B`
  lines. The hypothesis is an explicit argument; it is not proved in this file.
* `clique_colouring_cp_refutable`: such refutations exist for `k ≥ 1`, so the statements are
  not empty.

## Proof idea

Fix an input `x`. For every line `∑ a v * x v ≥ D` of the refutation two integers `D₀ x` and
`D₁ x` are kept (`Inv`) such that

* `D₀ x + D₁ x ≥ D - (P-part of the left side at x)`,
* the `Q`-part of the left side is at least `D₀ x` under every assignment that extends `x` and
  satisfies `A`,
* the `R`-part is at least `D₁ x` under every assignment that extends `x` and satisfies `B`.

An axiom of `A` puts everything into `D₀`, an axiom of `B` into `D₁`, and a bound goes to the
side of its variable. Sums and multiples act on both components, and the division rule
rounds both components up: this keeps the first property because `⌈u / c⌉ + ⌈v / c⌉` is at
least `⌈(u + v) / c⌉` and `c` divides the `P`-part, and the other two because the parts are
integers. At the line `0 ≥ 1` we get `D₀ x + D₁ x ≥ 1`: if `D₀ x ≥ 1` then `A` has no
extension of `x`, and otherwise `D₁ x ≥ 1` and `B` has none.

The function `x ↦ -D₀ x` is computed by a monotone real circuit (`Tracked`, `st_of_deriv`).
For an axiom of `A` it is a constant plus the number of its `P`-literals that are true, one
addition gate for each such literal (`clause_circuit`); this is where positivity is used.
For axioms of `B` and for bounds it is a constant, which is free. A sum is one gate `a + b`,
a multiple is one gate `k * a`, and a division is one gate `⌊a / c⌋`, which is nondecreasing.

## What is not proved

This is feasible interpolation for cutting planes only. No lower bound for monotone real
circuits is proved in this file, so `cp_lower_bound_of_real` gives a lower bound for cutting
planes only from such a bound as a hypothesis. Nothing is said about stronger proof systems,
and nothing about P versus NP.
-/

namespace PvsNP.CP

open PvsNP.SAT PvsNP.MonoReal

/-! ### Parts of the left side -/

section Parts

variable {V : Type} {α : Type} [Fintype α]

/-- The part of the left side of an inequality that belongs to the variables `e i`. -/
def part (e : α → V) (I : Ineq V) (a : V → Bool) : ℤ :=
  ∑ i, I.1 (e i) * (if a (e i) then 1 else 0)

theorem part_add (e : α → V) (I J : Ineq V) (a : V → Bool) :
    part e (I + J) a = part e I a + part e J a := by
  unfold part
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Prod.fst_add, Pi.add_apply, add_mul]

theorem part_nsmul (e : α → V) (k : ℕ) (I : Ineq V) (a : V → Bool) :
    part e (k • I) a = k * part e I a := by
  unfold part
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, mul_assoc]

theorem part_of_mul (e : α → V) {J : Ineq V} {c : ℤ} {f : V → ℤ} (hd : ∀ v, J.1 v = c * f v)
    (b : ℤ) (a : V → Bool) : part e J a = c * part e (f, b) a := by
  unfold part
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hd, mul_assoc]

theorem part_eq_zero (e : α → V) {I : Ineq V} (h : ∀ i, I.1 (e i) = 0) (a : V → Bool) :
    part e I a = 0 := by
  unfold part
  exact Finset.sum_eq_zero fun i _ => by rw [h, zero_mul]

theorem part_congr (e : α → V) (I : Ineq V) {a a' : V → Bool} (h : ∀ i, a (e i) = a' (e i)) :
    part e I a = part e I a' := by
  unfold part
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- The bound `x v ≥ 0` holds for every assignment. -/
theorem holds_lower [Fintype V] [DecidableEq V] (v : V) (a : V → Bool) :
    Holds ((Pi.single v 1, 0) : Ineq V) a :=
  (Deriv.lower (Ax := fun _ => False) v Deriv.nil).sound a (fun _ h => h.elim) _
    List.mem_cons_self

/-- The bound `-x v ≥ -1` holds for every assignment. -/
theorem holds_upper [Fintype V] [DecidableEq V] (v : V) (a : V → Bool) :
    Holds ((Pi.single v (-1), -1) : Ineq V) a :=
  (Deriv.upper (Ax := fun _ => False) v Deriv.nil).sound a (fun _ h => h.elim) _
    List.mem_cons_self

/-- A variable that does not occur in a clause has coefficient `0` in its inequality. -/
theorem ofClause_fst_eq_zero [DecidableEq V] (C : Clause V) (v : V) (h : ∀ l ∈ C, l.1 ≠ v) :
    (ofClause C).1 v = 0 := by
  induction C with
  | nil => simp [ofClause_nil, bot]
  | cons l C ih =>
    have h1 : (litIneq l).1 v = 0 := by
      have hne : v ≠ l.1 := fun h' => h l List.mem_cons_self h'.symm
      unfold litIneq
      split_ifs <;> exact Pi.single_eq_of_ne hne _
    rw [ofClause_cons, Prod.fst_add, Pi.add_apply, h1,
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'), add_zero]

/-- The floor of a quotient of integers is the integer quotient. -/
theorem floor_intCast_div (m c : ℤ) (hc : 0 < c) : ⌊(m : ℝ) / (c : ℝ)⌋ = m / c := by
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  refine eq_of_forall_le_iff fun z => ?_
  rw [Int.le_floor, le_div_iff₀ hc', Int.le_ediv_iff_mul_le hc]
  norm_cast

end Parts

/-! ### The invariant -/

section Split

set_option linter.unusedSectionVars false

variable {P Q R : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype R]
  [DecidableEq R]

/-- The assignment that gives the `P`-variables the values `x`, and `false` to the others. -/
def xasg (x : Finset P) : P ⊕ (Q ⊕ R) → Bool :=
  Sum.elim (fun p => decide (p ∈ x)) fun _ => false

/-- The assignment `a` gives the `P`-variables the values `x`. -/
def Ext (x : Finset P) (a : P ⊕ (Q ⊕ R) → Bool) : Prop := ∀ p, a (Sum.inl p) = decide (p ∈ x)

/-- The `P`-part of the left side at the input `x`. -/
def pPart (I : Ineq (P ⊕ (Q ⊕ R))) (x : Finset P) : ℤ := part Sum.inl I (xasg x)

/-- The `Q`-part of the left side. -/
def qPart (I : Ineq (P ⊕ (Q ⊕ R))) (a : P ⊕ (Q ⊕ R) → Bool) : ℤ :=
  part (fun q : Q => Sum.inr (Sum.inl q)) I a

/-- The `R`-part of the left side. -/
def rPart (I : Ineq (P ⊕ (Q ⊕ R))) (a : P ⊕ (Q ⊕ R) → Bool) : ℤ :=
  part (fun r : R => Sum.inr (Sum.inr r)) I a

theorem lhs_split (I : Ineq (P ⊕ (Q ⊕ R))) {x : Finset P} {a : P ⊕ (Q ⊕ R) → Bool}
    (hxa : Ext x a) : lhs I a = pPart I x + qPart I a + rPart I a := by
  have h1 : pPart I x = part Sum.inl I a := part_congr _ I fun p => (hxa p).symm
  rw [h1]
  unfold lhs qPart rPart part
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

theorem pPart_single (p : P) (c b : ℤ) (x : Finset P) :
    pPart ((Pi.single (Sum.inl p) c, b) : Ineq (P ⊕ (Q ⊕ R))) x =
      c * (if p ∈ x then 1 else 0) := by
  unfold pPart part
  rw [Finset.sum_eq_single p]
  · simp [xasg]
  · intro p' _ hp'
    have hne : (Sum.inl p' : P ⊕ (Q ⊕ R)) ≠ Sum.inl p := fun h => hp' (Sum.inl.inj h)
    show (Pi.single (Sum.inl p) c : P ⊕ (Q ⊕ R) → ℤ) (Sum.inl p') * _ = 0
    rw [Pi.single_eq_of_ne hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The invariant of a line `I` of the refutation: two integers `D₀ x` and `D₁ x` for every
input `x`, which split the right side between the two formulas. -/
structure Inv (A B : CNF (P ⊕ (Q ⊕ R))) (I : Ineq (P ⊕ (Q ⊕ R))) (D₀ D₁ : Finset P → ℤ) :
    Prop where
  /-- Together they are at least the right side minus the `P`-part. -/
  sum : ∀ x, I.2 - pPart I x ≤ D₀ x + D₁ x
  /-- `D₀` is a lower bound for the `Q`-part under `A`. -/
  left : ∀ x a, Ext x a → satCNF a A → D₀ x ≤ qPart I a
  /-- `D₁` is a lower bound for the `R`-part under `B`. -/
  right : ∀ x a, Ext x a → satCNF a B → D₁ x ≤ rPart I a

variable {A B : CNF (P ⊕ (Q ⊕ R))}

/-- A line without `R`-variables that follows from `A` goes to the left side. -/
theorem inv_left {I : Ineq (P ⊕ (Q ⊕ R))} (hR : ∀ r, I.1 (Sum.inr (Sum.inr r)) = 0)
    (hH : ∀ a, satCNF a A → Holds I a) :
    Inv A B I (fun x => I.2 - pPart I x) (fun _ => 0) := by
  have hr : ∀ a, rPart I a = 0 := fun a => part_eq_zero _ hR a
  refine ⟨fun x => by simp, fun x a hxa hsat => ?_, fun x a _ _ => by rw [hr]⟩
  have h := hH a hsat
  unfold Holds at h
  rw [lhs_split I hxa, hr] at h
  linarith

/-- A line without `Q`-variables that follows from `B` goes to the right side. -/
theorem inv_right {I : Ineq (P ⊕ (Q ⊕ R))} (hQ : ∀ q, I.1 (Sum.inr (Sum.inl q)) = 0)
    (hH : ∀ a, satCNF a B → Holds I a) :
    Inv A B I (fun _ => 0) (fun x => I.2 - pPart I x) := by
  have hq : ∀ a, qPart I a = 0 := fun a => part_eq_zero _ hQ a
  refine ⟨fun x => by simp, fun x a _ _ => by rw [hq], fun x a hxa hsat => ?_⟩
  have h := hH a hsat
  unfold Holds at h
  rw [lhs_split I hxa, hq] at h
  linarith

theorem Inv.add {I J : Ineq (P ⊕ (Q ⊕ R))} {D₀ D₁ E₀ E₁ : Finset P → ℤ}
    (hI : Inv A B I D₀ D₁) (hJ : Inv A B J E₀ E₁) :
    Inv A B (I + J) (fun x => D₀ x + E₀ x) (fun x => D₁ x + E₁ x) := by
  refine ⟨fun x => ?_, fun x a hxa hsat => ?_, fun x a hxa hsat => ?_⟩
  · have h1 := hI.sum x
    have h2 := hJ.sum x
    have h3 : pPart (I + J) x = pPart I x + pPart J x := part_add _ I J _
    rw [h3, Prod.snd_add]
    linarith
  · have h3 : qPart (I + J) a = qPart I a + qPart J a := part_add _ I J a
    rw [h3]
    exact add_le_add (hI.left x a hxa hsat) (hJ.left x a hxa hsat)
  · have h3 : rPart (I + J) a = rPart I a + rPart J a := part_add _ I J a
    rw [h3]
    exact add_le_add (hI.right x a hxa hsat) (hJ.right x a hxa hsat)

theorem Inv.nsmul {I : Ineq (P ⊕ (Q ⊕ R))} {D₀ D₁ : Finset P → ℤ} (hI : Inv A B I D₀ D₁)
    (k : ℕ) : Inv A B (k • I) (fun x => k * D₀ x) (fun x => k * D₁ x) := by
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  refine ⟨fun x => ?_, fun x a hxa hsat => ?_, fun x a hxa hsat => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hI.sum x) hk
    have h3 : pPart (k • I) x = k * pPart I x := part_nsmul _ k I _
    rw [h3, Prod.smul_snd, nsmul_eq_mul]
    linarith
  · have h3 : qPart (k • I) a = k * qPart I a := part_nsmul _ k I a
    rw [h3]
    exact mul_le_mul_of_nonneg_left (hI.left x a hxa hsat) hk
  · have h3 : rPart (k • I) a = k * rPart I a := part_nsmul _ k I a
    rw [h3]
    exact mul_le_mul_of_nonneg_left (hI.right x a hxa hsat) hk

/-- The division rule: both components are divided and rounded up. -/
theorem Inv.div {J : Ineq (P ⊕ (Q ⊕ R))} {D₀ D₁ : Finset P → ℤ} (hJ : Inv A B J D₀ D₁)
    {c : ℤ} (hc : 0 < c) {f : P ⊕ (Q ⊕ R) → ℤ} (hd : ∀ v, J.1 v = c * f v) :
    Inv A B (f, ceilDiv J.2 c) (fun x => ceilDiv (D₀ x) c) (fun x => ceilDiv (D₁ x) c) := by
  refine ⟨fun x => ?_, fun x a hxa hsat => ?_, fun x a hxa hsat => ?_⟩
  · have h1 := hJ.sum x
    have hp : pPart J x = c * pPart (f, ceilDiv J.2 c) x := part_of_mul _ hd _ _
    have h2 : D₀ x ≤ c * ceilDiv (D₀ x) c := (ceilDiv_le_iff hc).mp le_rfl
    have h3 : D₁ x ≤ c * ceilDiv (D₁ x) c := (ceilDiv_le_iff hc).mp le_rfl
    have h4 : J.2 ≤ c * (pPart (f, ceilDiv J.2 c) x + ceilDiv (D₀ x) c + ceilDiv (D₁ x) c) := by
      rw [mul_add, mul_add]
      linarith
    have h5 := (ceilDiv_le_iff hc).mpr h4
    show ceilDiv J.2 c - _ ≤ _
    linarith
  · have hq : qPart J a = c * qPart (f, ceilDiv J.2 c) a := part_of_mul _ hd _ _
    have h1 := hJ.left x a hxa hsat
    rw [hq] at h1
    exact (ceilDiv_le_iff hc).mpr h1
  · have hr : rPart J a = c * rPart (f, ceilDiv J.2 c) a := part_of_mul _ hd _ _
    have h1 := hJ.right x a hxa hsat
    rw [hr] at h1
    exact (ceilDiv_le_iff hc).mpr h1

/-! ### The circuit -/

/-- The line `I` has an invariant whose left component `D₀` is computed, with the opposite
sign, at a node of the circuit `M`. -/
def Tracked (A B : CNF (P ⊕ (Q ⊕ R))) (M : List (Finset P → ℝ)) (I : Ineq (P ⊕ (Q ⊕ R))) :
    Prop :=
  ∃ (D₀ D₁ : Finset P → ℤ) (g : Finset P → ℝ), Inv A B I D₀ D₁ ∧ g ∈ M ∧
    ∀ x, g x = -(D₀ x : ℝ)

theorem Tracked.mono {M M' : List (Finset P → ℝ)} {I : Ineq (P ⊕ (Q ⊕ R))}
    (h : Tracked A B M I) (hM : ∀ g ∈ M, g ∈ M') : Tracked A B M' I := by
  obtain ⟨D₀, D₁, g, hinv, hg, hgx⟩ := h
  exact ⟨D₀, D₁, g, hinv, hM g hg, hgx⟩

/-- A line that goes to the right side costs no gate: `D₀ = 0`. -/
theorem tracked_right {M : List (Finset P → ℝ)} {I : Ineq (P ⊕ (Q ⊕ R))}
    (hQ : ∀ q, I.1 (Sum.inr (Sum.inl q)) = 0) (hH : ∀ a, satCNF a B → Holds I a) :
    Tracked A B ((fun _ => 0) :: M) I :=
  ⟨_, _, _, inv_right hQ hH, List.mem_cons_self, fun _ => by simp⟩

/-- A line without `P`- and `R`-variables that holds for all assignments costs no gate:
`D₀` is its right side. -/
theorem tracked_const {M : List (Finset P → ℝ)} {I : Ineq (P ⊕ (Q ⊕ R))}
    (hP : ∀ p, I.1 (Sum.inl p) = 0) (hR : ∀ r, I.1 (Sum.inr (Sum.inr r)) = 0)
    (hH : ∀ a, Holds I a) : Tracked A B ((fun _ => -(I.2 : ℝ)) :: M) I := by
  refine ⟨_, _, _, inv_left hR fun a _ => hH a, List.mem_cons_self, fun x => ?_⟩
  have hp : pPart I x = 0 := part_eq_zero _ hP _
  rw [hp, sub_zero]

/-- A bound line costs no gate: its left component is a constant. -/
theorem tracked_bound {M : List (Finset P → ℝ)} (v : P ⊕ (Q ⊕ R)) (c b : ℤ)
    (hH : ∀ a, Holds ((Pi.single v c, b) : Ineq (P ⊕ (Q ⊕ R))) a) :
    ∃ r : ℝ, Tracked A B ((fun _ => r) :: M) (Pi.single v c, b) := by
  rcases v with p | q | r
  · refine ⟨0, tracked_right (fun q => ?_) fun a _ => hH a⟩
    show (Pi.single (Sum.inl p) c : P ⊕ (Q ⊕ R) → ℤ) (Sum.inr (Sum.inl q)) = 0
    exact Pi.single_eq_of_ne Sum.inr_ne_inl _
  · refine ⟨-(b : ℝ), tracked_const (fun p => ?_) (fun r => ?_) hH⟩
    · show (Pi.single (Sum.inr (Sum.inl q)) c : P ⊕ (Q ⊕ R) → ℤ) (Sum.inl p) = 0
      exact Pi.single_eq_of_ne Sum.inl_ne_inr _
    · show (Pi.single (Sum.inr (Sum.inl q)) c : P ⊕ (Q ⊕ R) → ℤ) (Sum.inr (Sum.inr r)) = 0
      exact Pi.single_eq_of_ne (fun h => Sum.inr_ne_inl (Sum.inr.inj h)) _
  · refine ⟨0, tracked_right (fun q => ?_) fun a _ => hH a⟩
    show (Pi.single (Sum.inr (Sum.inr r)) c : P ⊕ (Q ⊕ R) → ℤ) (Sum.inr (Sum.inl q)) = 0
    exact Pi.single_eq_of_ne (fun h => Sum.inl_ne_inr (Sum.inr.inj h)) _

/-- **The circuit of an axiom of `A`.** The function `x ↦ (P-part at x) - (right side)` of
the inequality of a clause with only positive `P`-literals and no `R`-literals is computed
with one addition gate for every `P`-literal. -/
theorem clause_circuit (C : Clause (P ⊕ (Q ⊕ R))) :
    (∀ l ∈ C, (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b)) →
    ∀ (c : ℝ) {t : ℕ} {M : List (Finset P → ℝ)}, RProg t M →
      ∃ (M' : List (Finset P → ℝ)) (g : Finset P → ℝ),
        RProg (t + C.countP fun l => l.1.isLeft) M' ∧ (∀ f ∈ M, f ∈ M') ∧ g ∈ M' ∧
        ∀ x, g x = (pPart (ofClause C) x : ℝ) - ((ofClause C).2 : ℝ) + c := by
  induction C with
  | nil =>
    intro _ c t M hM
    refine ⟨(fun _ => -1 + c) :: M, _, RProg.const _ hM, fun f hf => List.mem_cons_of_mem _ hf,
      List.mem_cons_self, fun x => ?_⟩
    have hp : pPart (ofClause ([] : Clause (P ⊕ (Q ⊕ R)))) x = 0 :=
      part_eq_zero _ (fun _ => by simp [ofClause_nil, bot]) _
    rw [hp]
    simp [ofClause_nil, bot]
  | cons l C ih =>
    intro hC c t M hM
    have hC' := fun l' hl' => hC l' (List.mem_cons_of_mem _ hl')
    have hsplit : ∀ x, pPart (ofClause (l :: C)) x =
        pPart (litIneq l) x + pPart (ofClause C) x := fun x => by
      rw [ofClause_cons]
      exact part_add _ _ _ _
    have hsnd : (ofClause (l :: C)).2 = (litIneq l).2 + (ofClause C).2 := by
      rw [ofClause_cons, Prod.snd_add]
    rcases hC l List.mem_cons_self with ⟨p, rfl⟩ | ⟨q, b, rfl⟩
    · obtain ⟨M₁, g₁, hM₁, hsub₁, hg₁, hgx₁⟩ := ih hC' c hM
      have hM₂ := RProg.var p hM₁
      have hM₃ := RProg.gate (· + ·) mono2_add hM₂ (List.mem_cons_of_mem _ hg₁)
        List.mem_cons_self
      have hcount : t + List.countP (fun l => l.1.isLeft)
          (((Sum.inl p : P ⊕ (Q ⊕ R)), true) :: C) =
          t + List.countP (fun l => l.1.isLeft) C + 1 := by
        rw [List.countP_cons_of_pos (by rfl), add_assoc]
      rw [← hcount] at hM₃
      refine ⟨_, _, hM₃,
        fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub₁ f hf)),
        List.mem_cons_self, fun x => ?_⟩
      · have hlit : pPart (litIneq ((Sum.inl p : P ⊕ (Q ⊕ R)), true)) x =
            1 * (if p ∈ x then 1 else 0) := pPart_single p 1 0 x
        have hlit2 : (litIneq ((Sum.inl p : P ⊕ (Q ⊕ R)), true)).2 = 0 := rfl
        rw [hsplit, hsnd, hlit, hlit2]
        show g₁ x + (if p ∈ x then (1 : ℝ) else 0) = _
        rw [hgx₁]
        split_ifs <;> push_cast <;> ring
    · obtain ⟨M₁, g₁, hM₁, hsub₁, hg₁, hgx₁⟩ :=
        ih hC' (c - ((litIneq ((Sum.inr (Sum.inl q) : P ⊕ (Q ⊕ R)), b)).2 : ℝ)) hM
      refine ⟨M₁, g₁, ?_, hsub₁, hg₁, fun x => ?_⟩
      · rw [List.countP_cons_of_neg (by simp)]
        exact hM₁
      · have hlit : pPart (litIneq ((Sum.inr (Sum.inl q) : P ⊕ (Q ⊕ R)), b)) x = 0 := by
          refine part_eq_zero _ (fun p => ?_) _
          have hne : (Sum.inl p : P ⊕ (Q ⊕ R)) ≠ Sum.inr (Sum.inl q) := Sum.inl_ne_inr
          cases b
          · exact Pi.single_eq_of_ne hne (-1 : ℤ)
          · exact Pi.single_eq_of_ne hne (1 : ℤ)
        rw [hsplit, hsnd, hlit, hgx₁]
        push_cast
        ring

/-- The state of the construction after the lines `L`: a circuit with at most `|L| * K`
gates in which every line is tracked. -/
def St (A B : CNF (P ⊕ (Q ⊕ R))) (K : ℕ) (L : List (Ineq (P ⊕ (Q ⊕ R)))) : Prop :=
  ∃ (t : ℕ) (M : List (Finset P → ℝ)), RProg t M ∧ t ≤ L.length * K ∧
    ∀ I ∈ L, Tracked A B M I

/-- One more line, with at most `K` more gates. -/
theorem st_cons {K : ℕ} {L : List (Ineq (P ⊕ (Q ⊕ R)))} {I : Ineq (P ⊕ (Q ⊕ R))}
    (hL : St A B K L)
    (h : ∀ (t : ℕ) (M : List (Finset P → ℝ)), RProg t M → (∀ J ∈ L, Tracked A B M J) →
      ∃ (s : ℕ) (M' : List (Finset P → ℝ)), s ≤ K ∧ RProg (t + s) M' ∧ (∀ g ∈ M, g ∈ M') ∧
        Tracked A B M' I) : St A B K (I :: L) := by
  obtain ⟨t, M, hM, ht, hT⟩ := hL
  obtain ⟨s, M', hs, hM', hsub, hI⟩ := h t M hM hT
  refine ⟨t + s, M', hM', ?_, fun J hJ => ?_⟩
  · rw [List.length_cons, Nat.succ_mul]
    omega
  · rcases List.mem_cons.mp hJ with rfl | hJ
    · exact hI
    · exact (hT J hJ).mono hsub

/-- **The construction.** Every line of a derivation from `A ++ B` is tracked in a monotone
real circuit with at most `max w 1` gates for each line. -/
theorem st_of_deriv
    (hA : ∀ c ∈ A, ∀ l ∈ c, (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b))
    (hB : ∀ c ∈ B, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b))
    (w : ℕ) (hw : ∀ c ∈ A, (c.countP fun l => l.1.isLeft) ≤ w)
    {L : List (Ineq (P ⊕ (Q ⊕ R)))} (hL : Deriv (cnfIneq (A ++ B)) L) :
    St A B (max w 1) L := by
  induction hL with
  | nil => exact ⟨0, [], RProg.nil, by simp, fun I hI => (by cases hI)⟩
  | @ax L I _ hI ih =>
    refine st_cons ih fun t M hM _ => ?_
    obtain ⟨C, hC, rfl⟩ := hI
    rcases List.mem_append.mp hC with hCA | hCB
    · obtain ⟨M', g, hM', hsub, hg, hgx⟩ := clause_circuit C (hA C hCA) 0 hM
      refine ⟨_, M', (hw C hCA).trans (le_max_left _ _), hM', hsub, _, _, g,
        inv_left (fun r => ?_) (fun a ha => (holds_ofClause C a).mpr (ha C hCA)), hg,
        fun x => ?_⟩
      · refine ofClause_fst_eq_zero C _ fun l hl => ?_
        rcases hA C hCA l hl with ⟨p, rfl⟩ | ⟨q, b, rfl⟩ <;> simp
      · rw [hgx x]
        push_cast
        ring
    · refine ⟨0, _, Nat.zero_le _, RProg.const 0 hM, fun g hg => List.mem_cons_of_mem _ hg,
        tracked_right (fun q => ?_) (fun a ha => (holds_ofClause C a).mpr (ha C hCB))⟩
      refine ofClause_fst_eq_zero C _ fun l hl => ?_
      rcases hB C hCB l hl with ⟨p, b, rfl⟩ | ⟨r, b, rfl⟩ <;> simp
  | @lower L v _ ih =>
    refine st_cons ih fun t M hM _ => ?_
    obtain ⟨r, hr⟩ := tracked_bound (A := A) (B := B) (M := M) v 1 0 fun a => holds_lower v a
    exact ⟨0, _, Nat.zero_le _, RProg.const r hM, fun g hg => List.mem_cons_of_mem _ hg, hr⟩
  | @upper L v _ ih =>
    refine st_cons ih fun t M hM _ => ?_
    obtain ⟨r, hr⟩ :=
      tracked_bound (A := A) (B := B) (M := M) v (-1) (-1) fun a => holds_upper v a
    exact ⟨0, _, Nat.zero_le _, RProg.const r hM, fun g hg => List.mem_cons_of_mem _ hg, hr⟩
  | @add L I J _ hI hJ ih =>
    refine st_cons ih fun t M hM hT => ?_
    obtain ⟨D₀, D₁, g, hinv, hg, hgx⟩ := hT I hI
    obtain ⟨E₀, E₁, h, hinv', hh, hhx⟩ := hT J hJ
    refine ⟨1, _, le_max_right _ _, RProg.gate (· + ·) mono2_add hM hg hh,
      fun f hf => List.mem_cons_of_mem _ hf, _, _, _, hinv.add hinv', List.mem_cons_self,
      fun x => ?_⟩
    show g x + h x = _
    rw [hgx, hhx]
    push_cast
    ring
  | @mul L I k _ hI ih =>
    refine st_cons ih fun t M hM hT => ?_
    obtain ⟨D₀, D₁, g, hinv, hg, hgx⟩ := hT I hI
    have hφ : Mono2 fun a _ : ℝ => (k : ℝ) * a := fun _ _ _ _ ha _ =>
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)
    refine ⟨1, _, le_max_right _ _, RProg.gate _ hφ hM hg hg,
      fun f hf => List.mem_cons_of_mem _ hf, _, _, _, hinv.nsmul k, List.mem_cons_self,
      fun x => ?_⟩
    show (k : ℝ) * g x = _
    rw [hgx]
    push_cast
    ring
  | @div L J c f _ hJ hc hd ih =>
    refine st_cons ih fun t M hM hT => ?_
    obtain ⟨D₀, D₁, g, hinv, hg, hgx⟩ := hT J hJ
    have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hφ : Mono2 fun a _ : ℝ => ((⌊a / (c : ℝ)⌋ : ℤ) : ℝ) := fun _ _ _ _ ha _ =>
      Int.cast_le.mpr (Int.floor_le_floor (div_le_div_of_nonneg_right ha hc'.le))
    refine ⟨1, _, le_max_right _ _, RProg.gate _ hφ hM hg hg,
      fun f hf => List.mem_cons_of_mem _ hf, _, _, _, hinv.div hc hd, List.mem_cons_self,
      fun x => ?_⟩
    show ((⌊g x / (c : ℝ)⌋ : ℤ) : ℝ) = _
    have h1 : g x = ((-(D₀ x) : ℤ) : ℝ) := by rw [hgx]; push_cast; ring
    rw [h1, floor_intCast_div _ _ hc]
    unfold ceilDiv
    push_cast
    ring

/-- **Feasible interpolation for cutting planes** (Pudlák). `A` is a CNF over `P` and `Q`
with the `P`-variables only positive, and every clause of `A` has at most `w` literals on
`P`-variables; `B` is a CNF over `P` and `R`. A cutting planes refutation of `A ++ B` with
`L.length` lines gives a monotone real circuit with at most `L.length * max w 1` gates and a
node `g` such that on every input `x`: if `g x ≤ -1` then `A` has no satisfying extension of
`x`, and if `-1 < g x` then `B` has none. -/
theorem cp_interpolation (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b))
    (hB : ∀ c ∈ B, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b))
    (w : ℕ) (hw : ∀ c ∈ A, (c.countP fun l => l.1.isLeft) ≤ w)
    {L : List (Ineq (P ⊕ (Q ⊕ R)))} (hL : Refutes (A ++ B) L) :
    ∃ (t : ℕ) (M : List (Finset P → ℝ)) (g : Finset P → ℝ),
      RProg t M ∧ g ∈ M ∧ t ≤ L.length * max w 1 ∧
      (∀ x : Finset P, g x ≤ -1 → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a A) ∧
      (∀ x : Finset P, -1 < g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a B) := by
  obtain ⟨t, M, hM, ht, hT⟩ := st_of_deriv hA hB w hw hL.1
  obtain ⟨D₀, D₁, g, hinv, hg, hgx⟩ := hT bot hL.2
  have hp : ∀ x, pPart (bot : Ineq (P ⊕ (Q ⊕ R))) x = 0 := fun x =>
    part_eq_zero _ (fun _ => rfl) _
  have hq : ∀ a, qPart (bot : Ineq (P ⊕ (Q ⊕ R))) a = 0 := fun a =>
    part_eq_zero _ (fun _ => rfl) _
  have hr : ∀ a, rPart (bot : Ineq (P ⊕ (Q ⊕ R))) a = 0 := fun a =>
    part_eq_zero _ (fun _ => rfl) _
  have hsum : ∀ x, 1 ≤ D₀ x + D₁ x := fun x => by
    have h := hinv.sum x
    rw [hp] at h
    exact h
  refine ⟨t, M, g, hM, hg, ht, fun x hx => ?_, fun x hx => ?_⟩
  · rintro ⟨a, hxa, hsat⟩
    have h1 := hinv.left x a hxa hsat
    rw [hq] at h1
    rw [hgx] at hx
    have h2 : (1 : ℝ) ≤ (D₀ x : ℝ) := by linarith
    have h3 : 1 ≤ D₀ x := by exact_mod_cast h2
    omega
  · rintro ⟨a, hxa, hsat⟩
    have h1 := hinv.right x a hxa hsat
    rw [hr] at h1
    rw [hgx] at hx
    have h2 : (D₀ x : ℝ) < 1 := by linarith
    have h3 : D₀ x < 1 := by exact_mod_cast h2
    have h4 := hsum x
    omega

end Split

/-! ### The clique-colouring formulas -/

section Clique

open PvsNP.Clique

variable {n k : ℕ}

/-- Every clause of the clique formula has at most one edge variable. -/
theorem cliqueCNF_countP (n k : ℕ) :
    ∀ c ∈ cliqueCNF n k, (c.countP fun l => l.1.isLeft) ≤ 1 := by
  intro c hc
  rcases mem_cliqueCNF.mp hc with ⟨i, rfl⟩ | ⟨i, j, u, -, rfl⟩ | ⟨i, j, u, v, -, -, rfl⟩
  · have h : (someVertex n i).countP (fun l => l.1.isLeft) = 0 := by
      rw [List.countP_eq_zero]
      intro l hl
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl
      simp
    omega
  · simp [distinctVertex]
  · simp [cliqueEdge]

/-- **Interpolation for the clique-colouring formulas.** A cutting planes refutation of
`cliqueCNF n k ++ colourCNF n k` with `L.length` lines gives a monotone real circuit with at
most `L.length` gates that separates the `k`-cliques from the complete `(k - 1)`-partite
graphs. -/
theorem cp_clique_interpolation {L : List (Ineq (CCVar n k))}
    (hL : Refutes (cliqueCNF n k ++ colourCNF n k) L) :
    ∃ (t : ℕ) (M : List (Finset (Sym2 (Fin n)) → ℝ)) (g : Finset (Sym2 (Fin n)) → ℝ),
      RProg t M ∧ g ∈ M ∧ t ≤ L.length ∧ RSeparates k g := by
  obtain ⟨t, M, g, hM, hg, ht, h1, h2⟩ := cp_interpolation (cliqueCNF n k) (colourCNF n k)
    (cliqueCNF_lits n k) (colourCNF_lits n k) 1 (cliqueCNF_countP n k) hL
  refine ⟨t, M, g, hM, hg, by simpa using ht, fun S h hS => ?_⟩
  have h3 : -1 < g (complete S) := by
    by_contra hlt
    exact h1 (complete S) (not_lt.mp hlt) (cliqueCNF_sat hS)
  have h4 : g (multi h) ≤ -1 := by
    by_contra hlt
    exact h2 (multi h) (not_le.mp hlt) (colourCNF_sat h)
  exact lt_of_le_of_lt h4 h3

/-- **Cutting planes lower bounds from monotone real circuit lower bounds (conditional).**
If every monotone real circuit that separates `k`-cliques from complete `(k - 1)`-partite
graphs on `n` vertices has at least `B` gates, then every cutting planes refutation of the
clique-colouring formulas has at least `B` lines. The hypothesis is not proved in this
file. -/
theorem cp_lower_bound_of_real {B : ℕ} (hB : RealSeparatorBound n k B)
    {L : List (Ineq (CCVar n k))} (hL : Refutes (cliqueCNF n k ++ colourCNF n k) L) :
    B ≤ L.length := by
  obtain ⟨t, M, g, hM, hg, ht, hsep⟩ := cp_clique_interpolation hL
  exact (hB t M g hM hg hsep).trans ht

/-- The hypothesis of the last two theorems can be met: for `k ≥ 1` the clique-colouring
formulas have cutting planes refutations. -/
theorem clique_colouring_cp_refutable (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ L : List (Ineq (CCVar n k)), Refutes (cliqueCNF n k ++ colourCNF n k) L := by
  obtain ⟨L, hL, h0⟩ := clique_colouring_refutable n hk
  obtain ⟨L', hL', -⟩ := Refutes.of_resolution_size hL h0
  exact ⟨L', hL'⟩

end Clique

end PvsNP.CP
