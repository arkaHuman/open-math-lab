import Mathlib
import PvsNP.Haken
import PvsNP.MonotoneSwitch

/-!
# Monotone feasible interpolation for resolution

The variables are split into three groups `P`, `Q`, `R`; the variable type is `P ⊕ (Q ⊕ R)`.
`A` is a CNF in the variables `P` and `Q`, `B` is a CNF in the variables `P` and `R`. An
input `x : Finset P` is the set of `P`-variables that are true, and an assignment `a`
*extends* `x` when `a (Sum.inl p) = decide (p ∈ x)` for all `p`.

Main results.

* `monotone_interpolation` (Krajíček, Pudlák): if the `P`-variables occur only positively in
  `A`, then from a resolution refutation of `A ++ B` with `s` lines (a list `L` with
  `Haken.ResLines (A ++ B) L` and `[] ∈ L`) one gets a monotone circuit with at most `2 * s`
  AND/OR gates in the `P`-variables (`Monotone.MProg`) with a node `g` such that for every
  input `x`: if `¬ g x` then no extension of `x` satisfies `A`, and if `g x` then no
  extension of `x` satisfies `B`. `monotone_interpolant` is the same statement written with
  the definitions `PosPQ`, `IsPR`, `IsInterpolant`, and without the instance `Fintype P`.
* `monotone_interpolant_dual`: the same when instead the `P`-variables occur only negatively
  in `B`.
* `interpolation`: without any condition on the signs the same holds with at most `3 * s`
  gates for circuits that may also read negated inputs (`NProg`).
* `mprog_monotone`: every node of an `MProg` is a monotone function of the input.
* `resolution_lines_of_monotone_bound`, `resolution_lines_of_monotone_bound_lt`: if every
  monotone circuit that is true on `Yes` and false on `No` has at least (more than) `T`
  gates, `A` is satisfiable above every input in `Yes` and `B` above every input in `No`,
  then every resolution refutation `L` of `A ++ B` has `T ≤ 2 * L.length` (respectively
  `T / 2 < L.length`).
* `example_interpolant`: a concrete `A`, `B` with a refutation of seven lines; the theorem
  applies, and the node it returns is forced to compute the input variable.

Idea of the proof. Every line `C` of the refutation gets a node `g` of the circuit with the
invariant `Good`: on every input `x`, if `¬ g x` then every extension of `x` satisfying `A`
satisfies a literal of `C` of a kind that may occur in `A` (a positive `P`-literal or a
`Q`-literal), and if `g x` then every extension of `x` satisfying `B` satisfies a `P`- or
`R`-literal of `C`. Clauses of `A` get the constant `False`, clauses of `B` the constant
`True`, weakening reuses the node, resolution on a `Q`-variable is an OR, on an `R`-variable
an AND, and resolution on a `P`-variable `p` is `(p ∨ g₁) ∧ g₂` (two gates); in the dual
case it is `g₁ ∨ (p ∧ g₂)`, and in general the selector `(p ∧ g₂) ∨ (¬ p ∧ g₁)` (three
gates). For the empty clause the invariant says that `A`, respectively `B`, has no
satisfying extension.

What this is and is not. This is feasible interpolation for the resolution proof system
only. Its use is to transfer lower bounds for monotone circuits to lower bounds for the
length of resolution refutations. No circuit lower bound is proved in this file, the
transfer theorems take the circuit bound as a hypothesis, and the result says nothing about
P versus NP by itself.
-/

namespace PvsNP.Interpolation

open PvsNP.SAT PvsNP.Haken PvsNP.Monotone

variable {P Q R : Type}

/-! ### Kinds of literals -/

/-- A positive `P`-literal or a `Q`-literal: what a clause of `A` may contain in the
monotone case. -/
def PosPQ (l : Lit (P ⊕ (Q ⊕ R))) : Prop :=
  (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b)

/-- A `P`-literal or a `Q`-literal: what a clause of `A` may contain in general. -/
def IsPQ (l : Lit (P ⊕ (Q ⊕ R))) : Prop :=
  (∃ p b, l = (Sum.inl p, b)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b)

/-- A `P`-literal or an `R`-literal: what a clause of `B` may contain. -/
def IsPR (l : Lit (P ⊕ (Q ⊕ R))) : Prop :=
  (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b)

/-- A negative `P`-literal or an `R`-literal: what a clause of `B` may contain in the dual
monotone case. -/
def NegPR (l : Lit (P ⊕ (Q ⊕ R))) : Prop :=
  (∃ p, l = (Sum.inl p, false)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b)

theorem not_posPQ_neg (p : P) : ¬ PosPQ (Q := Q) (R := R) (Sum.inl p, false) := by
  simp [PosPQ]

theorem not_negPR_pos (p : P) : ¬ NegPR (Q := Q) (R := R) (Sum.inl p, true) := by
  simp [NegPR]

theorem not_negPR_Q (q : Q) (b : Bool) :
    ¬ NegPR (P := P) (R := R) (Sum.inr (Sum.inl q), b) := by
  simp [NegPR]

theorem not_posPQ_R (r : R) (b : Bool) :
    ¬ PosPQ (P := P) (Q := Q) (Sum.inr (Sum.inr r), b) := by
  simp [PosPQ]

theorem not_isPQ_R (r : R) (b : Bool) :
    ¬ IsPQ (P := P) (Q := Q) (Sum.inr (Sum.inr r), b) := by
  simp [IsPQ]

theorem not_isPR_Q (q : Q) (b : Bool) :
    ¬ IsPR (P := P) (R := R) (Sum.inr (Sum.inl q), b) := by
  simp [IsPR]

/-! ### The invariant of a line -/

section Invariant

variable [DecidableEq P]

/-- Every assignment that extends the input `x` and satisfies `φ` satisfies a literal of the
clause `C` of the kind `keep`. -/
def Inv (keep : Lit (P ⊕ (Q ⊕ R)) → Prop) (φ : CNF (P ⊕ (Q ⊕ R)))
    (C : Clause (P ⊕ (Q ⊕ R))) (x : Finset P) : Prop :=
  ∀ a : P ⊕ (Q ⊕ R) → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) → satCNF a φ →
    ∃ l ∈ C, keep l ∧ a l.1 = l.2

variable {keep kA kB : Lit (P ⊕ (Q ⊕ R)) → Prop} {φ A B : CNF (P ⊕ (Q ⊕ R))}
  {C D : Clause (P ⊕ (Q ⊕ R))} {x : Finset P}

/-- The invariant survives weakening. -/
theorem Inv.mono (h : Inv keep φ C x) (hsub : ∀ l ∈ C, l ∈ D) : Inv keep φ D x := by
  intro a ha hφ
  obtain ⟨l, hl, hk, hal⟩ := h a ha hφ
  exact ⟨l, hsub l hl, hk, hal⟩

/-- A clause of `φ` all of whose literals are kept has the invariant on every input. -/
theorem Inv.ax (x : Finset P) (hC : C ∈ φ) (hk : ∀ l ∈ C, keep l) : Inv keep φ C x := by
  intro a _ hφ
  obtain ⟨l, hl, hal⟩ := hφ C hC
  exact ⟨l, hl, hk l hl, hal⟩

/-- A literal that is not kept, or that is false under every extension of `x`, can be
removed from the clause. -/
theorem Inv.drop {l : Lit (P ⊕ (Q ⊕ R))} (h : Inv keep φ (l :: C) x)
    (hl : keep l → ∀ a : P ⊕ (Q ⊕ R) → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) →
      a l.1 ≠ l.2) : Inv keep φ C x := by
  intro a ha hφ
  obtain ⟨l', hl', hk, hal⟩ := h a ha hφ
  rcases List.mem_cons.mp hl' with heq | hl'
  · rw [heq] at hk hal
    exact absurd hal (hl hk a ha)
  · exact ⟨l', hl', hk, hal⟩

/-- A literal that is not kept can be removed. -/
theorem Inv.drop_of_not {l : Lit (P ⊕ (Q ⊕ R))} (h : Inv keep φ (l :: C) x) (hl : ¬ keep l) :
    Inv keep φ C x :=
  h.drop fun hk => absurd hk hl

/-- The positive literal of a variable outside `x` can be removed. -/
theorem Inv.drop_pos {p : P} (h : Inv keep φ ((Sum.inl p, true) :: C) x) (hp : p ∉ x) :
    Inv keep φ C x := by
  refine h.drop fun _ a ha hal => ?_
  have h1 : a (Sum.inl p) = true := hal
  rw [ha p, decide_eq_true_eq] at h1
  exact hp h1

/-- The negative literal of a variable in `x` can be removed. -/
theorem Inv.drop_neg {p : P} (h : Inv keep φ ((Sum.inl p, false) :: C) x) (hp : p ∈ x) :
    Inv keep φ C x := by
  refine h.drop fun _ a ha hal => ?_
  have h1 : a (Sum.inl p) = false := hal
  rw [ha p, decide_eq_false_iff_not] at h1
  exact h1 hp

/-- The invariant is preserved by resolution, whatever the resolved variable is. -/
theorem Inv.res {v : P ⊕ (Q ⊕ R)} (h₁ : Inv keep φ ((v, true) :: C) x)
    (h₂ : Inv keep φ ((v, false) :: D) x) : Inv keep φ (C ++ D) x := by
  intro a ha hφ
  obtain ⟨l, hl, hk, hal⟩ := h₁ a ha hφ
  obtain ⟨l', hl', hk', hal'⟩ := h₂ a ha hφ
  rcases List.mem_cons.mp hl with heq | hl
  · rcases List.mem_cons.mp hl' with heq' | hl'
    · rw [heq] at hal
      rw [heq'] at hal'
      have h1 : a v = true := hal
      have h2 : a v = false := hal'
      rw [h1] at h2
      exact Bool.noConfusion h2
    · exact ⟨l', List.mem_append_right _ hl', hk', hal'⟩
  · exact ⟨l, List.mem_append_left _ hl, hk, hal⟩

/-- For the empty clause the invariant says that `φ` has no satisfying extension of `x`. -/
theorem Inv.nil (h : Inv keep φ [] x) :
    ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a φ := by
  rintro ⟨a, ha, hφ⟩
  obtain ⟨l, hl, -⟩ := h a ha hφ
  cases hl

/-! ### The invariant of a node -/

/-- The node `g` is good for the line `C`: where `g` is false the `A`-invariant holds, where
`g` is true the `B`-invariant holds. -/
def Good (kA kB : Lit (P ⊕ (Q ⊕ R)) → Prop) (A B : CNF (P ⊕ (Q ⊕ R)))
    (C : Clause (P ⊕ (Q ⊕ R))) (g : Finset P → Prop) : Prop :=
  ∀ x, (¬ g x → Inv kA A C x) ∧ (g x → Inv kB B C x)

variable {g g₁ g₂ : Finset P → Prop}

/-- Weakening keeps the node. -/
theorem Good.mono (h : Good kA kB A B C g) (hsub : ∀ l ∈ C, l ∈ D) : Good kA kB A B D g :=
  fun x => ⟨fun hx => ((h x).1 hx).mono hsub, fun hx => ((h x).2 hx).mono hsub⟩

/-- A clause of `A` gets the constant `False`. -/
theorem good_axA (hC : C ∈ A) (hk : ∀ l ∈ C, kA l) : Good kA kB A B C fun _ => False :=
  fun x => ⟨fun _ => Inv.ax x hC hk, fun h => h.elim⟩

/-- A clause of `B` gets the constant `True`. -/
theorem good_axB (hC : C ∈ B) (hk : ∀ l ∈ C, kB l) : Good kA kB A B C fun _ => True :=
  fun x => ⟨fun h => (h trivial).elim, fun _ => Inv.ax x hC hk⟩

/-- Resolution on a `Q`-variable is an OR gate. -/
theorem good_resQ {q : Q} (hq : ∀ b, ¬ kB (Sum.inr (Sum.inl q), b))
    (h₁ : Good kA kB A B ((Sum.inr (Sum.inl q), true) :: C) g₁)
    (h₂ : Good kA kB A B ((Sum.inr (Sum.inl q), false) :: D) g₂) :
    Good kA kB A B (C ++ D) fun x => g₁ x ∨ g₂ x := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact ((h₁ x).1 fun h => hx (Or.inl h)).res ((h₂ x).1 fun h => hx (Or.inr h))
  · rcases hx with h | h
    · exact (((h₁ x).2 h).drop_of_not (hq true)).mono fun l hl => List.mem_append_left _ hl
    · exact (((h₂ x).2 h).drop_of_not (hq false)).mono fun l hl => List.mem_append_right _ hl

/-- Resolution on an `R`-variable is an AND gate. -/
theorem good_resR {r : R} (hr : ∀ b, ¬ kA (Sum.inr (Sum.inr r), b))
    (h₁ : Good kA kB A B ((Sum.inr (Sum.inr r), true) :: C) g₁)
    (h₂ : Good kA kB A B ((Sum.inr (Sum.inr r), false) :: D) g₂) :
    Good kA kB A B (C ++ D) fun x => g₁ x ∧ g₂ x := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_cases h : g₁ x
    · have h2 : ¬ g₂ x := fun h' => hx ⟨h, h'⟩
      exact (((h₂ x).1 h2).drop_of_not (hr false)).mono fun l hl => List.mem_append_right _ hl
    · exact (((h₁ x).1 h).drop_of_not (hr true)).mono fun l hl => List.mem_append_left _ hl
  · exact ((h₁ x).2 hx.1).res ((h₂ x).2 hx.2)

/-- Resolution on a `P`-variable `p` whose negative literal cannot occur in `A`: the
monotone gadget `(p ∨ g₁) ∧ g₂`. -/
theorem good_resP_mono {p : P} (hp : ¬ kA (Sum.inl p, false))
    (h₁ : Good kA kB A B ((Sum.inl p, true) :: C) g₁)
    (h₂ : Good kA kB A B ((Sum.inl p, false) :: D) g₂) :
    Good kA kB A B (C ++ D) fun x => (p ∈ x ∨ g₁ x) ∧ g₂ x := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_cases h : g₂ x
    · have hpx : p ∉ x := fun h' => hx ⟨Or.inl h', h⟩
      have h1 : ¬ g₁ x := fun h' => hx ⟨Or.inr h', h⟩
      exact (((h₁ x).1 h1).drop_pos hpx).mono fun l hl => List.mem_append_left _ hl
    · exact (((h₂ x).1 h).drop_of_not hp).mono fun l hl => List.mem_append_right _ hl
  · by_cases hpx : p ∈ x
    · exact (((h₂ x).2 hx.2).drop_neg hpx).mono fun l hl => List.mem_append_right _ hl
    · have h1 : g₁ x := hx.1.resolve_left hpx
      exact (((h₁ x).2 h1).drop_pos hpx).mono fun l hl => List.mem_append_left _ hl

/-- Resolution on a `P`-variable `p` whose positive literal cannot occur in `B`: the dual
monotone gadget `g₁ ∨ (p ∧ g₂)`. -/
theorem good_resP_dual {p : P} (hp : ¬ kB (Sum.inl p, true))
    (h₁ : Good kA kB A B ((Sum.inl p, true) :: C) g₁)
    (h₂ : Good kA kB A B ((Sum.inl p, false) :: D) g₂) :
    Good kA kB A B (C ++ D) fun x => g₁ x ∨ (p ∈ x ∧ g₂ x) := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 : ¬ g₁ x := fun h' => hx (Or.inl h')
    by_cases hpx : p ∈ x
    · have h2 : ¬ g₂ x := fun h' => hx (Or.inr ⟨hpx, h'⟩)
      exact (((h₂ x).1 h2).drop_neg hpx).mono fun l hl => List.mem_append_right _ hl
    · exact (((h₁ x).1 h1).drop_pos hpx).mono fun l hl => List.mem_append_left _ hl
  · rcases hx with h | ⟨hpx, h⟩
    · exact (((h₁ x).2 h).drop_of_not hp).mono fun l hl => List.mem_append_left _ hl
    · exact (((h₂ x).2 h).drop_neg hpx).mono fun l hl => List.mem_append_right _ hl

/-- Resolution on a `P`-variable `p` in general: the selector "if `p` then `g₂` else `g₁`". -/
theorem good_resP_sel {p : P}
    (h₁ : Good kA kB A B ((Sum.inl p, true) :: C) g₁)
    (h₂ : Good kA kB A B ((Sum.inl p, false) :: D) g₂) :
    Good kA kB A B (C ++ D) fun x => (p ∈ x ∧ g₂ x) ∨ (p ∉ x ∧ g₁ x) := by
  intro x
  by_cases hpx : p ∈ x
  · refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h2 : ¬ g₂ x := fun h' => hx (Or.inl ⟨hpx, h'⟩)
      exact (((h₂ x).1 h2).drop_neg hpx).mono fun l hl => List.mem_append_right _ hl
    · have h2 : g₂ x := hx.elim (fun h => h.2) fun h => absurd hpx h.1
      exact (((h₂ x).2 h2).drop_neg hpx).mono fun l hl => List.mem_append_right _ hl
  · refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 : ¬ g₁ x := fun h' => hx (Or.inr ⟨hpx, h'⟩)
      exact (((h₁ x).1 h1).drop_pos hpx).mono fun l hl => List.mem_append_left _ hl
    · have h1 : g₁ x := hx.elim (fun h => absurd h.1 hpx) fun h => h.2
      exact (((h₁ x).2 h1).drop_pos hpx).mono fun l hl => List.mem_append_left _ hl

/-- `g` is an interpolant of `A` and `B`: on every input `x`, if `g x` is false then no
extension of `x` satisfies `A`, and if `g x` is true then no extension of `x` satisfies `B`. -/
def IsInterpolant (A B : CNF (P ⊕ (Q ⊕ R))) (g : Finset P → Prop) : Prop :=
  (∀ x : Finset P, ¬ g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
    (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a A) ∧
  (∀ x : Finset P, g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
    (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a B)

/-- An interpolant is true on every input above which `A` is satisfiable. -/
theorem IsInterpolant.of_satA (h : IsInterpolant A B g)
    (hx : ∃ a : P ⊕ (Q ⊕ R) → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a A) :
    g x :=
  by_contra fun hg => h.1 x hg hx

/-- An interpolant is false on every input above which `B` is satisfiable. -/
theorem IsInterpolant.of_satB (h : IsInterpolant A B g)
    (hx : ∃ a : P ⊕ (Q ⊕ R) → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a B) :
    ¬ g x :=
  fun hg => h.2 x hg hx

/-- At the empty clause a good node is an interpolant. -/
theorem Good.nil (h : Good kA kB A B [] g) : IsInterpolant A B g :=
  ⟨fun x hx => ((h x).1 hx).nil, fun x hx => ((h x).2 hx).nil⟩

/-- Bookkeeping for one proof step: the old lines keep their nodes in the longer program,
and the new line gets the node `g`. -/
theorem extend {M M' : List (Finset P → Prop)} {L : List (Clause (P ⊕ (Q ⊕ R)))}
    (hN : ∀ C ∈ L, ∃ g ∈ M, Good kA kB A B C g) (hsub : ∀ f ∈ M, f ∈ M') (hg : g ∈ M')
    (hgood : Good kA kB A B C g) : ∀ C' ∈ C :: L, ∃ g ∈ M', Good kA kB A B C' g := by
  intro C' hC'
  rcases List.mem_cons.mp hC' with heq | hC'
  · rw [heq]
    exact ⟨g, hg, hgood⟩
  · obtain ⟨g', hg', h⟩ := hN C' hC'
    exact ⟨g', hsub g' hg', h⟩

end Invariant

/-! ### The monotone interpolant -/

/-- Every line of a resolution proof from `A ++ B` gets a good node in a monotone circuit
with at most two gates per line. Here `kA` and `kB` are the kinds of literals allowed in `A`
and in `B`: no `R`-literals in `A`, no `Q`-literals in `B`, and no negative `P`-literals in
`A` or no positive `P`-literals in `B`. -/
theorem monotone_nodes [DecidableEq P] {kA kB : Lit (P ⊕ (Q ⊕ R)) → Prop}
    (hQ : ∀ (q : Q) (b : Bool), ¬ kB (Sum.inr (Sum.inl q), b))
    (hR : ∀ (r : R) (b : Bool), ¬ kA (Sum.inr (Sum.inr r), b))
    (hP : (∀ p : P, ¬ kA (Sum.inl p, false)) ∨ ∀ p : P, ¬ kB (Sum.inl p, true))
    (A B : CNF (P ⊕ (Q ⊕ R))) (hA : ∀ c ∈ A, ∀ l ∈ c, kA l) (hB : ∀ c ∈ B, ∀ l ∈ c, kB l)
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) :
    ∃ (t : ℕ) (M : List (Finset P → Prop)), MProg t M ∧ t ≤ 2 * L.length ∧
      ∀ C ∈ L, ∃ g ∈ M, Good kA kB A B C g := by
  induction hL with
  | nil => exact ⟨0, [], MProg.nil, le_rfl, fun C hC => absurd hC List.not_mem_nil⟩
  | @ax L C _ hC ih =>
    obtain ⟨t, M, hM, ht, hN⟩ := ih
    have ht' : t ≤ 2 * (C :: L).length := by rw [List.length_cons]; omega
    rcases List.mem_append.mp hC with hCA | hCB
    · exact ⟨t, _, MProg.ff hM, ht', extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_axA hCA (hA C hCA))⟩
    · exact ⟨t, _, MProg.tt hM, ht', extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_axB hCB (hB C hCB))⟩
  | @weaken L C D _ hC hsub ih =>
    obtain ⟨t, M, hM, ht, hN⟩ := ih
    obtain ⟨g, hg, hgood⟩ := hN C hC
    exact ⟨t, M, hM, by rw [List.length_cons]; omega,
      extend hN (fun f hf => hf) hg (hgood.mono hsub)⟩
  | @res L C D v _ hC hD ih =>
    obtain ⟨t, M, hM, ht, hN⟩ := ih
    obtain ⟨g₁, hg₁, h₁⟩ := hN _ hC
    obtain ⟨g₂, hg₂, h₂⟩ := hN _ hD
    have ht1 : t + 1 ≤ 2 * ((C ++ D) :: L).length := by rw [List.length_cons]; omega
    have ht2 : t + 1 + 1 ≤ 2 * ((C ++ D) :: L).length := by rw [List.length_cons]; omega
    rcases v with p | q | r
    · have hM1 : MProg t ((fun x => p ∈ x) :: M) := MProg.var p hM
      have hsub : ∀ (f₁ f₂ : Finset P → Prop), ∀ f ∈ M, f ∈ f₁ :: f₂ :: (fun x => p ∈ x) :: M :=
        fun f₁ f₂ f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hf))
      rcases hP with hP | hP
      · have hM2 : MProg (t + 1) ((fun x => p ∈ x ∨ g₁ x) :: (fun x => p ∈ x) :: M) :=
          MProg.or hM1 List.mem_cons_self (List.mem_cons_of_mem _ hg₁)
        have hM3 : MProg (t + 1 + 1) ((fun x => (p ∈ x ∨ g₁ x) ∧ g₂ x) ::
            (fun x => p ∈ x ∨ g₁ x) :: (fun x => p ∈ x) :: M) :=
          MProg.and hM2 List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg₂))
        exact ⟨_, _, hM3, ht2, extend hN (hsub _ _) List.mem_cons_self
          (good_resP_mono (hP p) h₁ h₂)⟩
      · have hM2 : MProg (t + 1) ((fun x => p ∈ x ∧ g₂ x) :: (fun x => p ∈ x) :: M) :=
          MProg.and hM1 List.mem_cons_self (List.mem_cons_of_mem _ hg₂)
        have hM3 : MProg (t + 1 + 1) ((fun x => g₁ x ∨ (p ∈ x ∧ g₂ x)) ::
            (fun x => p ∈ x ∧ g₂ x) :: (fun x => p ∈ x) :: M) :=
          MProg.or hM2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg₁))
            List.mem_cons_self
        exact ⟨_, _, hM3, ht2, extend hN (hsub _ _) List.mem_cons_self
          (good_resP_dual (hP p) h₁ h₂)⟩
    · exact ⟨_, _, MProg.or hM hg₁ hg₂, ht1, extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_resQ (hQ q) h₁ h₂)⟩
    · exact ⟨_, _, MProg.and hM hg₁ hg₂, ht1, extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_resR (hR r) h₁ h₂)⟩

/-- The short form of `monotone_interpolation`, with the conditions on `A` and `B` and the
conclusion written with `PosPQ`, `IsPR` and `IsInterpolant`, and without finiteness of `P`. -/
theorem monotone_interpolant [DecidableEq P] (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, PosPQ l) (hB : ∀ c ∈ B, ∀ l ∈ c, IsPR l)
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) (h0 : [] ∈ L) :
    ∃ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop),
      MProg t M ∧ g ∈ M ∧ t ≤ 2 * L.length ∧ IsInterpolant A B g := by
  obtain ⟨t, M, hM, ht, hN⟩ :=
    monotone_nodes not_isPR_Q not_posPQ_R (Or.inl not_posPQ_neg) A B hA hB hL
  obtain ⟨g, hg, hgood⟩ := hN [] h0
  exact ⟨t, M, g, hM, hg, ht, hgood.nil⟩

/-- **The dual monotone case.** If instead the `P`-variables occur only negatively in `B`
(and with both signs in `A`), a refutation of `A ++ B` again gives a monotone interpolant
with at most `2 * L.length` gates. -/
theorem monotone_interpolant_dual [DecidableEq P] (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b))
    (hB : ∀ c ∈ B, ∀ l ∈ c, (∃ p, l = (Sum.inl p, false)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b))
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) (h0 : [] ∈ L) :
    ∃ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop),
      MProg t M ∧ g ∈ M ∧ t ≤ 2 * L.length ∧ IsInterpolant A B g := by
  obtain ⟨t, M, hM, ht, hN⟩ :=
    monotone_nodes (kA := IsPQ) (kB := NegPR) not_negPR_Q not_isPQ_R (Or.inr not_negPR_pos)
      A B hA hB hL
  obtain ⟨g, hg, hgood⟩ := hN [] h0
  exact ⟨t, M, g, hM, hg, ht, hgood.nil⟩

/-- **Monotone feasible interpolation for resolution.** `A` is a CNF over `P` and `Q` with
the `P`-variables only positive, `B` is a CNF over `P` and `R`. A resolution refutation of
`A ++ B` with `L.length` lines gives a monotone circuit with at most `2 * L.length` gates and
a node `g` such that on every input `x`: if `g x` is false then `A` has no satisfying
extension of `x`, and if `g x` is true then `B` has none. (The proof does not use that `P`
is finite; `monotone_interpolant` is the same statement without that instance.) -/
theorem monotone_interpolation {P Q R : Type} [Fintype P] [DecidableEq P]
    (A B : SAT.CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b))
    (hB : ∀ c ∈ B, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b))
    {L : List (SAT.Clause (P ⊕ (Q ⊕ R)))} (hL : Haken.ResLines (A ++ B) L) (h0 : [] ∈ L) :
    ∃ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop),
      Monotone.MProg t M ∧ g ∈ M ∧ t ≤ 2 * L.length ∧
      (∀ x : Finset P, ¬ g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a A) ∧
      (∀ x : Finset P, g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a B) :=
  monotone_interpolant A B hA hB hL h0

/-- Every node of a monotone circuit computes a monotone function; in particular the
interpolant of `monotone_interpolation` is monotone. -/
theorem mprog_monotone {V : Type} {t : ℕ} {M : List (Finset V → Prop)} (hM : MProg t M) :
    ∀ g ∈ M, ∀ x y : Finset V, x ⊆ y → g x → g y := by
  induction hM with
  | nil => exact fun g hg => absurd hg List.not_mem_nil
  | var i _ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with heq | hg
    · rw [heq] at hgx ⊢
      exact hxy hgx
    · exact ih g hg x y hxy hgx
  | tt _ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with heq | hg
    · rw [heq]
      trivial
    · exact ih g hg x y hxy hgx
  | ff _ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with heq | hg
    · rw [heq] at hgx
      exact hgx.elim
    · exact ih g hg x y hxy hgx
  | @and t M g₁ g₂ _ hg₁ hg₂ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with heq | hg
    · rw [heq] at hgx ⊢
      exact ⟨ih g₁ hg₁ x y hxy hgx.1, ih g₂ hg₂ x y hxy hgx.2⟩
    · exact ih g hg x y hxy hgx
  | @or t M g₁ g₂ _ hg₁ hg₂ ih =>
    intro g hg x y hxy hgx
    rcases List.mem_cons.mp hg with heq | hg
    · rw [heq] at hgx ⊢
      exact hgx.imp (ih g₁ hg₁ x y hxy) (ih g₂ hg₂ x y hxy)
    · exact ih g hg x y hxy hgx

/-! ### From circuit lower bounds to resolution lower bounds -/

/-- **Transfer of lower bounds.** Suppose every monotone circuit that is true on `Yes` and
false on `No` has at least `T` gates, `A` (with the `P`-variables only positive) is
satisfiable above every input in `Yes`, and `B` is satisfiable above every input in `No`.
Then every resolution refutation `L` of `A ++ B` satisfies `T ≤ 2 * L.length`. -/
theorem resolution_lines_of_monotone_bound [DecidableEq P] (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, PosPQ l) (hB : ∀ c ∈ B, ∀ l ∈ c, IsPR l)
    (Yes No : Set (Finset P)) (T : ℕ)
    (hYes : ∀ x ∈ Yes, ∃ a : P ⊕ (Q ⊕ R) → Bool,
      (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a A)
    (hNo : ∀ x ∈ No, ∃ a : P ⊕ (Q ⊕ R) → Bool,
      (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a B)
    (hT : ∀ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop), MProg t M → g ∈ M →
      (∀ x ∈ Yes, g x) → (∀ x ∈ No, ¬ g x) → T ≤ t)
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) (h0 : [] ∈ L) :
    T ≤ 2 * L.length := by
  obtain ⟨t, M, g, hM, hg, ht, hint⟩ := monotone_interpolant A B hA hB hL h0
  exact (hT t M g hM hg (fun x hx => hint.of_satA (hYes x hx))
    fun x hx => hint.of_satB (hNo x hx)).trans ht

/-- The strict form of `resolution_lines_of_monotone_bound`: if every separating monotone
circuit has more than `T` gates, every refutation of `A ++ B` has more than `T / 2` lines. -/
theorem resolution_lines_of_monotone_bound_lt [DecidableEq P] (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, PosPQ l) (hB : ∀ c ∈ B, ∀ l ∈ c, IsPR l)
    (Yes No : Set (Finset P)) (T : ℕ)
    (hYes : ∀ x ∈ Yes, ∃ a : P ⊕ (Q ⊕ R) → Bool,
      (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a A)
    (hNo : ∀ x ∈ No, ∃ a : P ⊕ (Q ⊕ R) → Bool,
      (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a B)
    (hT : ∀ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop), MProg t M → g ∈ M →
      (∀ x ∈ Yes, g x) → (∀ x ∈ No, ¬ g x) → T < t)
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) (h0 : [] ∈ L) :
    T / 2 < L.length := by
  have h := resolution_lines_of_monotone_bound A B hA hB Yes No (T + 1) hYes hNo hT hL h0
  omega

/-! ### The general case: circuits with negated inputs -/

/-- Circuits with AND and OR gates over the inputs and the negated inputs, as straight-line
programs: the list holds the functions computed at the nodes, and the index counts the AND
and OR gates. Inputs, negated inputs and constants are free. -/
inductive NProg {V : Type} : ℕ → List (Finset V → Prop) → Prop
  | nil : NProg 0 []
  | var {t : ℕ} {L : List (Finset V → Prop)} (i : V) :
      NProg t L → NProg t ((fun x => i ∈ x) :: L)
  | nvar {t : ℕ} {L : List (Finset V → Prop)} (i : V) :
      NProg t L → NProg t ((fun x => i ∉ x) :: L)
  | tt {t : ℕ} {L : List (Finset V → Prop)} : NProg t L → NProg t ((fun _ => True) :: L)
  | ff {t : ℕ} {L : List (Finset V → Prop)} : NProg t L → NProg t ((fun _ => False) :: L)
  | and {t : ℕ} {L : List (Finset V → Prop)} {g h : Finset V → Prop} :
      NProg t L → g ∈ L → h ∈ L → NProg (t + 1) ((fun x => g x ∧ h x) :: L)
  | or {t : ℕ} {L : List (Finset V → Prop)} {g h : Finset V → Prop} :
      NProg t L → g ∈ L → h ∈ L → NProg (t + 1) ((fun x => g x ∨ h x) :: L)

/-- A monotone circuit is in particular a circuit with negated inputs. -/
theorem NProg.of_mprog {V : Type} {t : ℕ} {M : List (Finset V → Prop)} (h : MProg t M) :
    NProg t M := by
  induction h with
  | nil => exact NProg.nil
  | var i _ ih => exact NProg.var i ih
  | tt _ ih => exact NProg.tt ih
  | ff _ ih => exact NProg.ff ih
  | and _ hg hh ih => exact NProg.and ih hg hh
  | or _ hg hh ih => exact NProg.or ih hg hh

/-- Every line of a resolution proof from `A ++ B` gets a good node in a circuit with negated
inputs and at most three gates per line; no positivity is assumed. -/
theorem general_nodes [DecidableEq P] (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, IsPQ l) (hB : ∀ c ∈ B, ∀ l ∈ c, IsPR l)
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) :
    ∃ (t : ℕ) (M : List (Finset P → Prop)), NProg t M ∧ t ≤ 3 * L.length ∧
      ∀ C ∈ L, ∃ g ∈ M, Good IsPQ IsPR A B C g := by
  induction hL with
  | nil => exact ⟨0, [], NProg.nil, le_rfl, fun C hC => absurd hC List.not_mem_nil⟩
  | @ax L C _ hC ih =>
    obtain ⟨t, M, hM, ht, hN⟩ := ih
    have ht' : t ≤ 3 * (C :: L).length := by rw [List.length_cons]; omega
    rcases List.mem_append.mp hC with hCA | hCB
    · exact ⟨t, _, NProg.ff hM, ht', extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_axA hCA (hA C hCA))⟩
    · exact ⟨t, _, NProg.tt hM, ht', extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_axB hCB (hB C hCB))⟩
  | @weaken L C D _ hC hsub ih =>
    obtain ⟨t, M, hM, ht, hN⟩ := ih
    obtain ⟨g, hg, hgood⟩ := hN C hC
    exact ⟨t, M, hM, by rw [List.length_cons]; omega,
      extend hN (fun f hf => hf) hg (hgood.mono hsub)⟩
  | @res L C D v _ hC hD ih =>
    obtain ⟨t, M, hM, ht, hN⟩ := ih
    obtain ⟨g₁, hg₁, h₁⟩ := hN _ hC
    obtain ⟨g₂, hg₂, h₂⟩ := hN _ hD
    have ht1 : t + 1 ≤ 3 * ((C ++ D) :: L).length := by rw [List.length_cons]; omega
    have ht3 : t + 1 + 1 + 1 ≤ 3 * ((C ++ D) :: L).length := by rw [List.length_cons]; omega
    rcases v with p | q | r
    · have hM1 : NProg t ((fun x => p ∉ x) :: (fun x => p ∈ x) :: M) :=
        NProg.nvar p (NProg.var p hM)
      have hM2 : NProg (t + 1) ((fun x => p ∈ x ∧ g₂ x) :: (fun x => p ∉ x) ::
          (fun x => p ∈ x) :: M) :=
        NProg.and hM1 (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg₂))
      have hM3 : NProg (t + 1 + 1) ((fun x => p ∉ x ∧ g₁ x) :: (fun x => p ∈ x ∧ g₂ x) ::
          (fun x => p ∉ x) :: (fun x => p ∈ x) :: M) :=
        NProg.and hM2 (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg₁)))
      have hM4 : NProg (t + 1 + 1 + 1) ((fun x => (p ∈ x ∧ g₂ x) ∨ (p ∉ x ∧ g₁ x)) ::
          (fun x => p ∉ x ∧ g₁ x) :: (fun x => p ∈ x ∧ g₂ x) ::
          (fun x => p ∉ x) :: (fun x => p ∈ x) :: M) :=
        NProg.or hM3 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      exact ⟨_, _, hM4, ht3, extend hN (fun f hf => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hf))))) List.mem_cons_self (good_resP_sel h₁ h₂)⟩
    · exact ⟨_, _, NProg.or hM hg₁ hg₂, ht1, extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_resQ (fun b => not_isPR_Q q b) h₁ h₂)⟩
    · exact ⟨_, _, NProg.and hM hg₁ hg₂, ht1, extend hN (fun f hf => List.mem_cons_of_mem _ hf)
        List.mem_cons_self (good_resR (fun b => not_isPQ_R r b) h₁ h₂)⟩

/-- **Feasible interpolation for resolution, general form.** `A` is a CNF over `P` and `Q`,
`B` is a CNF over `P` and `R`; the `P`-variables may occur with both signs. A resolution
refutation of `A ++ B` with `L.length` lines gives a circuit with negated inputs, at most
`3 * L.length` gates and a node `g` that is an interpolant of `A` and `B`. -/
theorem interpolation [DecidableEq P] (A B : CNF (P ⊕ (Q ⊕ R)))
    (hA : ∀ c ∈ A, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b))
    (hB : ∀ c ∈ B, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b))
    {L : List (Clause (P ⊕ (Q ⊕ R)))} (hL : ResLines (A ++ B) L) (h0 : [] ∈ L) :
    ∃ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop),
      NProg t M ∧ g ∈ M ∧ t ≤ 3 * L.length ∧
      (∀ x : Finset P, ¬ g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a A) ∧
      (∀ x : Finset P, g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a B) := by
  obtain ⟨t, M, hM, ht, hN⟩ := general_nodes A B hA hB hL
  obtain ⟨g, hg, hgood⟩ := hN [] h0
  exact ⟨t, M, g, hM, hg, ht, hgood.nil⟩

/-! ### A small example

One variable in each group: `p`, `q`, `r`. `A` is `(q ∨ p) ∧ ¬ q`, which is satisfiable
exactly when `p` is true, and `B` is `(r ∨ ¬ p) ∧ ¬ r`, satisfiable exactly when `p` is
false. The refutation has seven lines, and the interpolant must compute `p`. -/

/-- The variables of the example: one `P`-variable, one `Q`-variable, one `R`-variable. -/
abbrev ExVar : Type := Unit ⊕ (Unit ⊕ Unit)

/-- The formula `(q ∨ p) ∧ ¬ q`. -/
def exA : CNF ExVar :=
  [[(Sum.inr (Sum.inl ()), true), (Sum.inl (), true)], [(Sum.inr (Sum.inl ()), false)]]

/-- The formula `(r ∨ ¬ p) ∧ ¬ r`. -/
def exB : CNF ExVar :=
  [[(Sum.inr (Sum.inr ()), true), (Sum.inl (), false)], [(Sum.inr (Sum.inr ()), false)]]

/-- A refutation of `exA ++ exB` with seven lines; the last line derived is the head. -/
def exL : List (Clause ExVar) :=
  [[], [(Sum.inl (), false)], [(Sum.inr (Sum.inr ()), false)],
    [(Sum.inr (Sum.inr ()), true), (Sum.inl (), false)], [(Sum.inl (), true)],
    [(Sum.inr (Sum.inl ()), false)], [(Sum.inr (Sum.inl ()), true), (Sum.inl (), true)]]

theorem exA_pos : ∀ c ∈ exA, ∀ l ∈ c,
    (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b) := by
  simp [exA]

theorem exB_ok : ∀ c ∈ exB, ∀ l ∈ c,
    (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b) := by
  simp [exB]

theorem exL_resLines : ResLines (exA ++ exB) exL := by
  have h1 : ResLines (exA ++ exB) [[(Sum.inr (Sum.inl ()), true), (Sum.inl (), true)]] :=
    ResLines.ax ResLines.nil (by simp [exA])
  have h2 := ResLines.ax (C := [(Sum.inr (Sum.inl ()), false)]) h1 (by simp [exA])
  have h3 := ResLines.res (C := [(Sum.inl (), true)]) (D := []) (Sum.inr (Sum.inl ())) h2
    (by simp) (by simp)
  have h4 := ResLines.ax (C := [(Sum.inr (Sum.inr ()), true), (Sum.inl (), false)]) h3
    (by simp [exB])
  have h5 := ResLines.ax (C := [(Sum.inr (Sum.inr ()), false)]) h4 (by simp [exB])
  have h6 := ResLines.res (C := [(Sum.inl (), false)]) (D := []) (Sum.inr (Sum.inr ())) h5
    (by simp) (by simp)
  exact ResLines.res (C := []) (D := []) (Sum.inl ()) h6 (by simp) (by simp)

/-- `exA` is satisfiable above every input that contains `p`. -/
theorem exA_sat {x : Finset Unit} (hx : () ∈ x) :
    ∃ a : ExVar → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a exA := by
  refine ⟨fun v => v.isLeft, fun p => ?_, ?_⟩
  · cases p
    simp [hx]
  · simp [satCNF, satClause, exA]

/-- `exB` is satisfiable above every input that does not contain `p`. -/
theorem exB_sat {x : Finset Unit} (hx : () ∉ x) :
    ∃ a : ExVar → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ satCNF a exB := by
  refine ⟨fun _ => false, fun p => ?_, ?_⟩
  · cases p
    simp [hx]
  · simp [satCNF, satClause, exB]

/-- Every interpolant of `exA` and `exB` is true exactly on the inputs containing `p`. -/
theorem ex_forced {g : Finset Unit → Prop} (h : IsInterpolant exA exB g) (x : Finset Unit) :
    g x ↔ () ∈ x :=
  ⟨fun hgx => by_contra fun hx => h.of_satB (exB_sat hx) hgx, fun hx => h.of_satA (exA_sat hx)⟩

/-- `monotone_interpolation` applies to the example: there is a monotone circuit with at most
fourteen gates and a node that is true exactly on the inputs containing `p`. -/
theorem example_interpolant :
    ∃ (t : ℕ) (M : List (Finset Unit → Prop)) (g : Finset Unit → Prop),
      MProg t M ∧ g ∈ M ∧ t ≤ 14 ∧ ∀ x, g x ↔ () ∈ x := by
  obtain ⟨t, M, g, hM, hg, ht, hint⟩ :=
    monotone_interpolation exA exB exA_pos exB_ok exL_resLines (by simp [exL])
  exact ⟨t, M, g, hM, hg, ht, ex_forced hint⟩

/-- The dual theorem applies to the same example: `p` occurs only negatively in `exB`. -/
example : ∃ (t : ℕ) (M : List (Finset Unit → Prop)) (g : Finset Unit → Prop),
    MProg t M ∧ g ∈ M ∧ t ≤ 14 ∧ ∀ x, g x ↔ () ∈ x := by
  obtain ⟨t, M, g, hM, hg, ht, hint⟩ :=
    monotone_interpolant_dual exA exB (by simp [exA]) (by simp [exB]) exL_resLines
      (by simp [exL])
  exact ⟨t, M, g, hM, hg, ht, ex_forced hint⟩

/-- The general theorem applies to the same example, with the bound `3 * 7`. -/
example : ∃ (t : ℕ) (M : List (Finset Unit → Prop)) (g : Finset Unit → Prop),
    NProg t M ∧ g ∈ M ∧ t ≤ 21 ∧ ∀ x, g x ↔ () ∈ x := by
  obtain ⟨t, M, g, hM, hg, ht, hint⟩ :=
    interpolation exA exB (by simp [exA]) exB_ok exL_resLines (by simp [exL])
  exact ⟨t, M, g, hM, hg, ht, ex_forced hint⟩

/-- The hypotheses of `resolution_lines_of_monotone_bound` can all hold: here with the
trivial bound `T = 0`, because the separating function of the example is an input. -/
example : 0 ≤ 2 * exL.length :=
  resolution_lines_of_monotone_bound exA exB exA_pos exB_ok {x | () ∈ x} {x | () ∉ x} 0
    (fun _ hx => exA_sat hx) (fun _ hx => exB_sat hx) (fun _ _ _ _ _ _ _ => Nat.zero_le _)
    exL_resLines (by simp [exL])

end PvsNP.Interpolation
