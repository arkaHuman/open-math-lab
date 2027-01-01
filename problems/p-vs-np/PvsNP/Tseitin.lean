import Mathlib
import PvsNP.Gates
import PvsNP.CSP
import PvsNP.CircuitRoute

/-!
# The Tseitin transformation: circuit satisfiability reduces to 3-CNF satisfiability

A NAND circuit is a program `L` in the sense of `Gates.lean`: the list of the functions its
gates compute, each the NAND of two available wires. For such a program and an available
output wire `f` we build a CNF over the variables `ι ⊕ ℕ` (the inputs, and numbered gate
variables) that has

* for the gate at position `j`, with gate variable `g = Sum.inr (j + 1)` and input wires `p`
  and `q`, the three clauses `(g ∨ p)`, `(g ∨ q)`, `(¬ g ∨ ¬ p ∨ ¬ q)`, which say
  `g ↔ ¬ (p ∧ q)` (`gateClauses`, `satCNF_gateClauses`);
* one unit clause making the helper variable `Sum.inr 0` true; a constant wire is the
  helper variable or its negation, an input wire is an input variable;
* one unit clause asserting the output wire.

## Main results

* `IsTseitin L f φ`, `exists_isTseitin`: every program `L` with available output `f` has a
  formula `φ` of the shape just described (`gatesCNF`, for some wiring), with exactly
  `3 * L.length + 2` clauses, at most three literals per clause, only the gate variables
  `Sum.inr 0, …, Sum.inr L.length`, whose satisfying assignments are exactly the runs of the
  program on inputs where `f` is true (`Consistent`).
* `tseitin`: the same as a plain statement: `f x = true` iff some assignment extending `x`
  satisfies `φ`. `tseitin_vars` adds the bound on the gate variables, so `φ` uses at most
  `L.length + 1` variables besides the inputs.
* `IsTseitin.unique`: the gate values are determined by the inputs: two satisfying
  assignments with the same input part agree on every variable occurring in `φ`.
* `tseitin_satisfiable`: for the same `φ`, `(∃ x, f x = true) ↔ SAT.Satisfiable φ`.
* `tseitin_size`: a function with `Size f s` has such a formula with at most `3 * s + 2`
  clauses and gate variables `Sum.inr 0, …, Sum.inr s`.
* `tseitin_of_fintype`: so every Boolean function of finitely many inputs has one.
* `verifier_to_cnf`, `inNP_to_cnf`, `inNP_to_sat`: a second route from verifiers to CNF,
  through `OneTape.verifier_to_circuit`. For a family `g` with `OneTape.InNP g` there are
  `e` and `C` such that for every `n` there is one formula `φ`, with at most `C * n ^ e + C`
  clauses of at most three literals, such that `g n x = true` iff `φ` has a satisfying
  assignment whose first `n` input variables spell `x`; equivalently iff `φ` together with
  the `n` unit clauses `fixClauses … x` is satisfiable.

## Why the statements are existential

`Prog L` records only the functions that the gates compute, not which wires feed which gate,
and two positions of `L` may hold the same function. A wiring is recovered in the induction
over the derivation of `Prog L` (`exists_encodes`), with one variable per list position, so
the formula is obtained by a proof of existence and not as a computable function of `L`.
The statements are still informative: one formula has to work for all inputs `x` at once,
and its shape, clause count, clause width and variables are part of what is proved to exist.

## What is not proved here

This is the standard reduction from circuit satisfiability to 3-CNF satisfiability as a
construction with a size bound. That the construction can be carried out by a Turing machine
in polynomial time is not formalized, so this file does not state that 3-SAT is NP-complete.
Nothing here says anything about P versus NP by itself.
-/

namespace PvsNP.Tseitin

open PvsNP.Gates PvsNP.SAT

variable {ι : Type}

/-! ## The clauses of one gate -/

/-- The negation of a literal. -/
def nlit {V : Type} (l : Lit V) : Lit V := (l.1, !l.2)

/-- The three clauses saying that the variable `g` is the NAND of the literals `p` and `q`:
`(g ∨ p)`, `(g ∨ q)`, `(¬ g ∨ ¬ p ∨ ¬ q)`. -/
def gateClauses {V : Type} (g : V) (p q : Lit V) : CNF V :=
  [[(g, true), p], [(g, true), q], [(g, false), nlit p, nlit q]]

/-- The three clauses of a gate hold exactly when `g` is true iff `p` and `q` are not both
true. -/
theorem satCNF_gateClauses {V : Type} (a : V → Bool) (g : V) (p q : Lit V) :
    satCNF a (gateClauses g p q) ↔ (a g = true ↔ ¬ (a p.1 = p.2 ∧ a q.1 = q.2)) := by
  obtain ⟨vp, bp⟩ := p
  obtain ⟨vq, bq⟩ := q
  simp only [satCNF, gateClauses, satClause, nlit, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  generalize a g = u
  generalize a vp = s
  generalize a vq = t
  revert u s t bp bq
  decide

/-- A unit clause holds exactly when its literal does. -/
theorem satCNF_unit {V : Type} (a : V → Bool) (l : Lit V) : satCNF a [[l]] ↔ a l.1 = l.2 := by
  constructor
  · intro h
    obtain ⟨l', hl', h'⟩ := h [l] (List.mem_singleton.mpr rfl)
    rw [List.mem_singleton] at hl'
    subst hl'
    exact h'
  · intro h cl hcl
    rw [List.mem_singleton] at hcl
    subst hcl
    exact ⟨l, List.mem_singleton.mpr rfl, h⟩

/-! ## Assignments that run the program -/

/-- The input part of an assignment to the variables `ι ⊕ ℕ`. -/
def inputs (a : ι ⊕ ℕ → Bool) : ι → Bool := fun i => a (Sum.inl i)

/-- The assignment `a` is a correct run of the program `L` on its own input part: the helper
variable `Sum.inr 0` is true, and for every position `j` of `L` the gate variable
`Sum.inr (j + 1)` has the value that the gate at position `j` computes. -/
def Consistent (L : List (BFun ι)) (a : ι ⊕ ℕ → Bool) : Prop :=
  a (Sum.inr 0) = true ∧
    ∀ (j : ℕ) (hj : j < L.length), a (Sum.inr (j + 1)) = L[j] (inputs a)

/-- Consistency with a program extended by one gate. -/
theorem consistent_snoc (L : List (BFun ι)) (h : BFun ι) (a : ι ⊕ ℕ → Bool) :
    Consistent (L ++ [h]) a ↔
      Consistent L a ∧ a (Sum.inr (L.length + 1)) = h (inputs a) := by
  constructor
  · intro ha
    refine ⟨⟨ha.1, fun j hj => ?_⟩, ?_⟩
    · have h1 := ha.2 j (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hj] at h1
    · have h1 := ha.2 L.length (by simp)
      simpa using h1
  · rintro ⟨ha, hg⟩
    refine ⟨ha.1, fun j hj => ?_⟩
    by_cases hjL : j < L.length
    · rw [List.getElem_append_left hjL]
      exact ha.2 j hjL
    · have hjeq : j = L.length := by
        rw [List.length_append, List.length_singleton] at hj
        omega
      subst hjeq
      simpa using hg

/-- The run of the program `L` on the input `x`, as an assignment. -/
def run (L : List (BFun ι)) (x : ι → Bool) : ι ⊕ ℕ → Bool
  | Sum.inl i => x i
  | Sum.inr 0 => true
  | Sum.inr (j + 1) => L.getD j (fun _ => false) x

/-- The run on `x` has input part `x`. -/
theorem inputs_run (L : List (BFun ι)) (x : ι → Bool) : inputs (run L x) = x := rfl

/-- The run is consistent. -/
theorem consistent_run (L : List (BFun ι)) (x : ι → Bool) : Consistent L (run L x) := by
  refine ⟨rfl, fun j hj => ?_⟩
  change L.getD j (fun _ => false) x = L[j] x
  rw [List.getD_eq_getElem _ _ hj]

/-- A consistent assignment is the run on its input part, on the helper variable and on all
gate variables. -/
theorem Consistent.eq_run {L : List (BFun ι)} {a : ι ⊕ ℕ → Bool} (ha : Consistent L a)
    (j : ℕ) (hj : j ≤ L.length) : a (Sum.inr j) = run L (inputs a) (Sum.inr j) := by
  cases j with
  | zero => exact ha.1
  | succ j =>
    rw [ha.2 j hj]
    change L[j] (inputs a) = L.getD j (fun _ => false) (inputs a)
    rw [List.getD_eq_getElem _ _ hj]

/-! ## A literal for every available wire -/

/-- Every available wire has a literal that, under every consistent assignment, is true
exactly when the wire is: a gate variable for a gate, an input variable for an input, and
the helper variable or its negation for a constant. -/
theorem exists_lit {L : List (BFun ι)} {f : BFun ι} (hf : Avail L f) :
    ∃ l : Lit (ι ⊕ ℕ), (∀ j, l.1 = Sum.inr j → j ≤ L.length) ∧
      ∀ a, Consistent L a → (a l.1 = l.2 ↔ f (inputs a) = true) := by
  rcases hf with hf | ⟨i, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    refine ⟨(Sum.inr (j + 1), true), fun j' h => ?_, fun a ha => ?_⟩
    · have h1 : j + 1 = j' := Sum.inr.inj h
      omega
    · change a (Sum.inr (j + 1)) = true ↔ L[j] (inputs a) = true
      rw [ha.2 j hj]
  · refine ⟨(Sum.inl i, true), fun j h => ?_, fun a _ => Iff.rfl⟩
    cases h
  · refine ⟨(Sum.inr 0, c), fun j h => ?_, fun a ha => ?_⟩
    · have h1 : 0 = j := Sum.inr.inj h
      omega
    · change a (Sum.inr 0) = c ↔ c = true
      rw [ha.1]
      exact eq_comm

/-! ## The clauses of all gates -/

/-- The unit clause of the helper variable, followed by the three clauses of the gate at
each position `j < n`, where `w j` gives the literals of the two input wires of that gate. -/
def gatesCNF (n : ℕ) (w : ℕ → Lit (ι ⊕ ℕ) × Lit (ι ⊕ ℕ)) : CNF (ι ⊕ ℕ) :=
  [[(Sum.inr 0, true)]] ++
    (List.range n).flatMap fun j => gateClauses (Sum.inr (j + 1)) (w j).1 (w j).2

/-- One more gate adds its three clauses at the end. -/
theorem gatesCNF_succ (n : ℕ) (w : ℕ → Lit (ι ⊕ ℕ) × Lit (ι ⊕ ℕ)) :
    gatesCNF (n + 1) w = gatesCNF n w ++ gateClauses (Sum.inr (n + 1)) (w n).1 (w n).2 := by
  simp [gatesCNF, List.range_succ, List.flatMap_append]

/-- Only the wiring of the first `n` positions matters. -/
theorem gatesCNF_congr (n : ℕ) (w w' : ℕ → Lit (ι ⊕ ℕ) × Lit (ι ⊕ ℕ))
    (h : ∀ j, j < n → w j = w' j) : gatesCNF n w = gatesCNF n w' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gatesCNF_succ, gatesCNF_succ, ih fun j hj => h j (by omega), h n (by omega)]

/-- `ψ` encodes the gates of the program `L`: it consists of the unit clause of the helper
variable and three clauses per gate, has at most three literals per clause, only the gate
variables `0, …, L.length`, and it is satisfied exactly by the consistent assignments. -/
structure Encodes (L : List (BFun ι)) (ψ : CNF (ι ⊕ ℕ)) : Prop where
  /-- the helper clause and the three clauses of each gate, for some wiring -/
  shape : ∃ w, ψ = gatesCNF L.length w
  /-- three clauses per gate, and the unit clause for the helper variable -/
  length_eq : ψ.length = 3 * L.length + 1
  /-- at most three literals per clause -/
  width : ∀ cl ∈ ψ, cl.length ≤ 3
  /-- only the gate variables `0, …, L.length` occur -/
  var_le : ∀ cl ∈ ψ, ∀ l ∈ cl, ∀ j, l.1 = Sum.inr j → j ≤ L.length
  /-- satisfied exactly by the consistent assignments -/
  sat_iff : ∀ a, satCNF a ψ ↔ Consistent L a

/-- Every program has an encoding of its gates. The proof follows the derivation of `Prog L`:
each step adds the three clauses of the new gate, with literals for its two inputs. -/
theorem exists_encodes {L : List (BFun ι)} (hL : Prog L) : ∃ ψ, Encodes L ψ := by
  induction hL with
  | nil =>
    refine ⟨[[(Sum.inr 0, true)]], ⟨fun _ => ((Sum.inr 0, true), (Sum.inr 0, true)), rfl⟩,
      rfl, ?_, ?_, ?_⟩
    · intro cl hcl
      rw [List.mem_singleton] at hcl
      subst hcl
      simp
    · intro cl hcl l hl j hj
      rw [List.mem_singleton] at hcl
      subst hcl
      rw [List.mem_singleton] at hl
      subst hl
      have h1 : 0 = j := Sum.inr.inj hj
      omega
    · intro a
      simp [satCNF, satClause, Consistent]
  | @snoc L p q _ hp hq ih =>
    obtain ⟨ψ, hψ⟩ := ih
    obtain ⟨lp, hlp, hp'⟩ := exists_lit hp
    obtain ⟨lq, hlq, hq'⟩ := exists_lit hq
    refine ⟨ψ ++ gateClauses (Sum.inr (L.length + 1)) lp lq, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hψ.shape
      refine ⟨fun j => if j = L.length then (lp, lq) else w j, ?_⟩
      rw [List.length_append, List.length_singleton, gatesCNF_succ, hw]
      simp only [↓reduceIte]
      congr 1
      exact gatesCNF_congr _ _ _ fun j hj => by simp [Nat.ne_of_lt hj]
    · rw [List.length_append, hψ.length_eq, List.length_append]
      simp only [gateClauses, List.length_cons, List.length_nil]
      omega
    · intro cl hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact hψ.width cl hcl
      · simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl <;> simp
    · intro cl hcl l hl j hj
      rw [List.length_append, List.length_singleton]
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact (hψ.var_le cl hcl l hl j hj).trans (Nat.le_succ _)
      · have hcases : l.1 = Sum.inr (L.length + 1) ∨ l.1 = lp.1 ∨ l.1 = lq.1 := by
          simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl <;> simp [nlit]
        rcases hcases with h | h | h
        · have h1 : L.length + 1 = j := Sum.inr.inj (h.symm.trans hj)
          omega
        · exact (hlp j (h.symm.trans hj)).trans (Nat.le_succ _)
        · exact (hlq j (h.symm.trans hj)).trans (Nat.le_succ _)
    · intro a
      rw [satCNF_append, hψ.sat_iff, satCNF_gateClauses, consistent_snoc]
      refine and_congr_right fun ha => ?_
      rw [hp' a ha, hq' a ha]
      simp only [nand]
      cases a (Sum.inr (L.length + 1)) <;> cases p (inputs a) <;> cases q (inputs a) <;> simp

/-! ## The Tseitin formula -/

/-- `φ` is a Tseitin formula for the program `L` with output wire `f`: it consists of the
helper clause, three clauses per gate and a unit clause for the output; so it has
`3 * L.length + 2` clauses of at most three literals; it uses only the gate variables
`0, …, L.length`; and its satisfying assignments are exactly the runs of `L` on inputs where
`f` is true. -/
structure IsTseitin (L : List (BFun ι)) (f : BFun ι) (φ : CNF (ι ⊕ ℕ)) : Prop where
  /-- the helper clause, the three clauses of each gate, and the unit clause of the output -/
  shape : ∃ w out, φ = gatesCNF L.length w ++ [[out]]
  /-- three clauses per gate, one for the helper variable, one for the output -/
  length_eq : φ.length = 3 * L.length + 2
  /-- at most three literals per clause -/
  width : ∀ cl ∈ φ, cl.length ≤ 3
  /-- only the gate variables `0, …, L.length` occur -/
  var_le : ∀ cl ∈ φ, ∀ l ∈ cl, ∀ j, l.1 = Sum.inr j → j ≤ L.length
  /-- satisfied exactly by the runs of `L` on inputs where `f` is true -/
  sat_iff : ∀ a, satCNF a φ ↔ Consistent L a ∧ f (inputs a) = true

/-- **The Tseitin transformation.** Every program with an available output wire has a
Tseitin formula: the clauses of all gates and the unit clause of the output. -/
theorem exists_isTseitin {L : List (BFun ι)} (hL : Prog L) {f : BFun ι} (hf : Avail L f) :
    ∃ φ, IsTseitin L f φ := by
  obtain ⟨ψ, hψ⟩ := exists_encodes hL
  obtain ⟨l, hl, hl'⟩ := exists_lit hf
  refine ⟨ψ ++ [[l]], ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hψ.shape
    exact ⟨w, l, by rw [hw]⟩
  · rw [List.length_append, hψ.length_eq, List.length_singleton]
  · intro cl hcl
    rcases List.mem_append.mp hcl with hcl | hcl
    · exact hψ.width cl hcl
    · rw [List.mem_singleton] at hcl
      subst hcl
      simp
  · intro cl hcl l' hl'' j hj
    rcases List.mem_append.mp hcl with hcl | hcl
    · exact hψ.var_le cl hcl l' hl'' j hj
    · rw [List.mem_singleton] at hcl
      subst hcl
      rw [List.mem_singleton] at hl''
      subst hl''
      exact hl j hj
  · intro a
    rw [satCNF_append, hψ.sat_iff]
    refine and_congr_right fun ha => ?_
    rw [← hl' a ha, satCNF_unit]

namespace IsTseitin

variable {L : List (BFun ι)} {f : BFun ι} {φ : CNF (ι ⊕ ℕ)}

/-- `f x` is true exactly when some assignment extending `x` satisfies the formula. -/
theorem iff_exists (h : IsTseitin L f φ) (x : ι → Bool) :
    f x = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ := by
  constructor
  · intro hx
    exact ⟨run L x, fun _ => rfl, (h.sat_iff _).mpr ⟨consistent_run L x, hx⟩⟩
  · rintro ⟨a, hax, ha⟩
    have hin : inputs a = x := funext hax
    rw [← hin]
    exact ((h.sat_iff a).mp ha).2

/-- The circuit is satisfiable exactly when the formula is. -/
theorem satisfiable_iff (h : IsTseitin L f φ) : (∃ x, f x = true) ↔ Satisfiable φ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, -, ha⟩ := (h.iff_exists x).mp hx
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨inputs a, ((h.sat_iff a).mp ha).2⟩

/-- The gate values are determined by the inputs: two satisfying assignments with the same
input part agree on every variable that occurs in the formula. -/
theorem unique (h : IsTseitin L f φ) {a a' : ι ⊕ ℕ → Bool} (ha : satCNF a φ)
    (ha' : satCNF a' φ) (hin : ∀ i, a (Sum.inl i) = a' (Sum.inl i)) :
    ∀ cl ∈ φ, ∀ l ∈ cl, a l.1 = a' l.1 := by
  intro cl hcl l hl
  have hc := ((h.sat_iff a).mp ha).1
  have hc' := ((h.sat_iff a').mp ha').1
  have hinp : inputs a = inputs a' := funext hin
  rcases hv : l.1 with i | j
  · exact hin i
  · have hj := h.var_le cl hcl l hl j hv
    rw [hc.eq_run j hj, hc'.eq_run j hj, hinp]

end IsTseitin

/-! ## Plain statements -/

/-- **Tseitin transformation.** For a program `L` with an available output wire `f` there is
a CNF with at most `3 * L.length + 2` clauses of at most three literals such that `f x` is
true exactly when some assignment extending `x` satisfies it. -/
theorem tseitin {L : List (BFun ι)} (hL : Prog L) {f : BFun ι} (hf : Avail L f) :
    ∃ φ : CNF (ι ⊕ ℕ), φ.length ≤ 3 * L.length + 2 ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      ∀ x : ι → Bool, (f x = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ) := by
  obtain ⟨φ, h⟩ := exists_isTseitin hL hf
  exact ⟨φ, h.length_eq.le, h.width, h.iff_exists⟩

/-- **Tseitin transformation, with the bound on the variables.** The formula uses, besides
the input variables, only the variables `Sum.inr j` with `j ≤ L.length`: one per gate and
one helper. -/
theorem tseitin_vars {L : List (BFun ι)} (hL : Prog L) {f : BFun ι} (hf : Avail L f) :
    ∃ φ : CNF (ι ⊕ ℕ), φ.length ≤ 3 * L.length + 2 ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      (∀ cl ∈ φ, ∀ l ∈ cl, ∀ j, l.1 = Sum.inr j → j ≤ L.length) ∧
      ∀ x : ι → Bool, (f x = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ) := by
  obtain ⟨φ, h⟩ := exists_isTseitin hL hf
  exact ⟨φ, h.length_eq.le, h.width, h.var_le, h.iff_exists⟩

/-- **Circuit satisfiability reduces to CNF satisfiability.** For the same formula as in
`tseitin`, the circuit has an input making `f` true exactly when the formula is satisfiable.
(The last conjunct alone could be met by a trivial formula; the point is that it holds for a
formula that also has the property of `tseitin`.) -/
theorem tseitin_satisfiable {L : List (BFun ι)} (hL : Prog L) {f : BFun ι} (hf : Avail L f) :
    ∃ φ : CNF (ι ⊕ ℕ), φ.length ≤ 3 * L.length + 2 ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      (∀ x : ι → Bool, (f x = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ)) ∧
      ((∃ x, f x = true) ↔ Satisfiable φ) := by
  obtain ⟨φ, h⟩ := exists_isTseitin hL hf
  exact ⟨φ, h.length_eq.le, h.width, h.iff_exists, h.satisfiable_iff⟩

/-- **Tseitin transformation for circuit size.** A function computed by a circuit with at
most `s` NAND gates has a CNF with at most `3 * s + 2` clauses of at most three literals and
gate variables `Sum.inr j` with `j ≤ s`, such that `f x` is true exactly when some assignment
extending `x` satisfies it; in particular `f` is satisfiable exactly when the CNF is. -/
theorem tseitin_size {f : BFun ι} {s : ℕ} (h : Size f s) :
    ∃ φ : CNF (ι ⊕ ℕ), φ.length ≤ 3 * s + 2 ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      (∀ cl ∈ φ, ∀ l ∈ cl, ∀ j, l.1 = Sum.inr j → j ≤ s) ∧
      (∀ x : ι → Bool, (f x = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ)) ∧
      ((∃ x, f x = true) ↔ Satisfiable φ) := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  obtain ⟨φ, hφ⟩ := exists_isTseitin hL hav
  refine ⟨φ, ?_, hφ.width, fun cl hcl l hl j hj => (hφ.var_le cl hcl l hl j hj).trans hlen,
    hφ.iff_exists, hφ.satisfiable_iff⟩
  rw [hφ.length_eq]
  omega

/-- The hypotheses can be met: every Boolean function of finitely many inputs has a circuit
(`Gates.reach_bound`), hence a formula of this kind, here of exponential size. -/
theorem tseitin_of_fintype [Fintype ι] (f : BFun ι) :
    ∃ φ : CNF (ι ⊕ ℕ), φ.length ≤ 3 * (8 * 2 ^ Fintype.card ι) + 2 ∧
      (∀ cl ∈ φ, cl.length ≤ 3) ∧
      ∀ x : ι → Bool, (f x = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ) := by
  obtain ⟨φ, h1, h2, -, h3, -⟩ := tseitin_size ((reach_bound f).size (Set.mem_singleton f))
  exact ⟨φ, h1, h2, h3⟩

/-- A one-gate example: the NAND of two inputs has a formula with at most five clauses. -/
example : ∃ φ : CNF (Fin 2 ⊕ ℕ), φ.length ≤ 5 ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
    ∀ x : Fin 2 → Bool,
      ((!(x 0 && x 1)) = true ↔ ∃ a, (∀ i, a (Sum.inl i) = x i) ∧ satCNF a φ) :=
  tseitin (L := [nand (fun x => x 0) (fun x => x 1)])
    (Prog.snoc Prog.nil (Or.inr (Or.inl ⟨0, rfl⟩)) (Or.inr (Or.inl ⟨1, rfl⟩)))
    (f := nand (fun x => x 0) (fun x => x 1)) (Or.inl (List.mem_singleton.mpr rfl))

/-! ## Fixing some variables by unit clauses -/

/-- The unit clauses saying that the variables `v i` take the values `x i`. -/
def fixClauses {V : Type} {n : ℕ} (v : Fin n → V) (x : Fin n → Bool) : CNF V :=
  List.ofFn fun i => [(v i, x i)]

/-- The unit clauses hold exactly when the variables take the given values. -/
theorem satCNF_fixClauses {V : Type} {n : ℕ} (a : V → Bool) (v : Fin n → V)
    (x : Fin n → Bool) : satCNF a (fixClauses v x) ↔ ∀ i, a (v i) = x i := by
  constructor
  · intro h i
    obtain ⟨l, hl, h'⟩ := h [(v i, x i)] (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [List.mem_singleton] at hl
    subst hl
    exact h'
  · intro h cl hcl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcl
    exact ⟨_, List.mem_singleton.mpr rfl, h i⟩

/-- There are `n` of them, each with one literal. -/
theorem length_fixClauses {V : Type} {n : ℕ} (v : Fin n → V) (x : Fin n → Bool) :
    (fixClauses v x).length = n ∧ ∀ cl ∈ fixClauses v x, cl.length ≤ 3 := by
  refine ⟨by simp [fixClauses], fun cl hcl => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcl
  simp

/-- A formula has a satisfying assignment with given values on some variables exactly when
the formula with the corresponding unit clauses is satisfiable. -/
theorem exists_fixed_iff_satisfiable {V : Type} {n : ℕ} (φ : CNF V) (v : Fin n → V)
    (x : Fin n → Bool) :
    (∃ a, (∀ i, a (v i) = x i) ∧ satCNF a φ) ↔ Satisfiable (φ ++ fixClauses v x) := by
  constructor
  · rintro ⟨a, hax, ha⟩
    exact ⟨a, (satCNF_append a _ _).mpr ⟨ha, (satCNF_fixClauses a v x).mpr hax⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := (satCNF_append a _ _).mp ha
    exact ⟨a, (satCNF_fixClauses a v x).mp h2, h1⟩

/-! ## A second route from verifiers to CNF -/

section Verifier

open PvsNP.OneTape

/-- **Verifiers to 3-CNF, through circuits.** For a one-tape verifier `M` there is a
constant `K` such that for all input lengths `n`, witness lengths `m` and time bounds `T`
there is one CNF `φ`, over `n + m` input variables and numbered gate variables, with at most
`3 * (n + m + K (T + 1) (2 T + 3)) + 2` clauses of at most three literals, such that: `φ` has
a satisfying assignment whose first `n` input variables spell `x` exactly when `M` accepts
`x` with some witness of length `m` within `T` steps. -/
theorem verifier_to_cnf {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : Machine Q Γ) :
    ∃ K : ℕ, ∀ n m T : ℕ, ∃ φ : CNF (Fin (n + m) ⊕ ℕ),
      φ.length ≤ 3 * (n + m + K * ((T + 1) * (2 * T + 3))) + 2 ∧
      (∀ cl ∈ φ, cl.length ≤ 3) ∧
      (∀ cl ∈ φ, ∀ l ∈ cl, ∀ j, l.1 = Sum.inr j → j ≤ n + m + K * ((T + 1) * (2 * T + 3))) ∧
      ∀ x : Fin n → Bool,
        (∃ a, (∀ i : Fin n, a (Sum.inl (Fin.castAdd m i)) = x i) ∧ satCNF a φ) ↔
          ∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (List.ofFn x ++ w)) T := by
  obtain ⟨K, hK⟩ := verifier_to_circuit M
  refine ⟨K, fun n m T => ?_⟩
  obtain ⟨f, ⟨L, hL, hlen, hav⟩, hf⟩ := hK n m T
  obtain ⟨φ, hφ⟩ := exists_isTseitin hL hav
  refine ⟨φ, ?_, hφ.width, fun cl hcl l hl j hj => (hφ.var_le cl hcl l hl j hj).trans hlen,
    fun x => ?_⟩
  · rw [hφ.length_eq]
    omega
  · rw [← hf x]
    constructor
    · rintro ⟨a, hax, ha⟩
      refine ⟨fun j => a (Sum.inl (Fin.natAdd n j)), ?_⟩
      have hin : inputs a = Fin.append x fun j => a (Sum.inl (Fin.natAdd n j)) := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          exact hax i
        · rw [Fin.append_right]
          rfl
      rw [← hin]
      exact ((hφ.sat_iff a).mp ha).2
    · rintro ⟨w, hw⟩
      obtain ⟨a, hax, ha⟩ := (hφ.iff_exists _).mp hw
      refine ⟨a, fun i => ?_, ha⟩
      rw [hax, Fin.append_left]

/-- The clause count of `verifier_to_cnf` with polynomial witness length and time is bounded
by a polynomial in `n`. -/
theorem poly_bound (n k c j d K : ℕ) :
    3 * (n + (d * n ^ j + d) +
        K * ((c * n ^ k + c + 1) * (2 * (c * n ^ k + c) + 3))) + 2 ≤
      (5 + 6 * d + 12 * (K * (2 * c + 3) ^ 2)) * n ^ (j + 2 * k + 1) +
        (5 + 6 * d + 12 * (K * (2 * c + 3) ^ 2)) := by
  have hP : n ≤ n ^ (j + 2 * k + 1) := Nat.le_self_pow (by omega) n
  have hJ : n ^ j ≤ n ^ (j + 2 * k + 1) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases j <;> simp
    · exact (Nat.pow_le_pow_right hn (by omega)).trans (Nat.le_succ _)
  have hN : n ^ k ≤ n ^ (j + 2 * k + 1) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases k <;> simp
    · exact (Nat.pow_le_pow_right hn (by omega)).trans (Nat.le_succ _)
  have hNN : n ^ k * n ^ k ≤ n ^ (j + 2 * k + 1) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases k <;> simp
    · calc n ^ k * n ^ k = n ^ (k + k) := (pow_add n k k).symm
        _ ≤ n ^ (j + 2 * k + 1) := Nat.pow_le_pow_right hn (by omega)
        _ ≤ n ^ (j + 2 * k + 1) + 1 := Nat.le_succ _
  obtain ⟨N, hNdef⟩ : ∃ N, N = n ^ k := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J, J = n ^ j := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = n ^ (j + 2 * k + 1) := ⟨_, rfl⟩
  rw [← hNdef] at hN hNN ⊢
  rw [← hJdef] at hJ ⊢
  rw [← hPdef] at hP hJ hN hNN ⊢
  obtain ⟨D, hDdef⟩ : ∃ D, D = K * (2 * c + 3) ^ 2 := ⟨_, rfl⟩
  rw [← hDdef]
  have h1 : (c * N + c + 1) * (2 * (c * N + c) + 3) ≤
      ((2 * c + 3) * (N + 1)) * ((2 * c + 3) * (N + 1)) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have h2 : (N + 1) * (N + 1) ≤ 4 * P + 4 := by nlinarith
  have h3 : K * ((c * N + c + 1) * (2 * (c * N + c) + 3)) ≤ D * (4 * P + 4) := by
    calc K * ((c * N + c + 1) * (2 * (c * N + c) + 3))
        ≤ K * (((2 * c + 3) * (N + 1)) * ((2 * c + 3) * (N + 1))) :=
          Nat.mul_le_mul_left _ h1
      _ = D * ((N + 1) * (N + 1)) := by rw [hDdef]; ring
      _ ≤ D * (4 * P + 4) := Nat.mul_le_mul_left _ h2
  have h4 : d * J ≤ d * P + d := by
    calc d * J ≤ d * (P + 1) := Nat.mul_le_mul_left _ hJ
      _ = d * P + d := by ring
  nlinarith [h3, h4, hP]

/-- **NP to 3-CNF, through circuits.** For a family `g` verified in polynomial time by a
one-tape machine there are `e` and `C` such that for every input length `n` there are a
number `m` of witness variables and one CNF `φ` over `n + m` input variables and numbered
gate variables, with `m`, the number of clauses and the gate variable numbers all at most
`C * n ^ e + C` and at most three literals per clause, such that `g n x = true` exactly when
`φ` has a satisfying assignment whose first `n` input variables spell `x`. -/
theorem inNP_to_cnf {g : Family} (h : InNP g) :
    ∃ e C : ℕ, ∀ n : ℕ, ∃ (m : ℕ) (φ : CNF (Fin (n + m) ⊕ ℕ)),
      m ≤ C * n ^ e + C ∧ φ.length ≤ C * n ^ e + C ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      (∀ cl ∈ φ, ∀ l ∈ cl, ∀ i, l.1 = Sum.inr i → i ≤ C * n ^ e + C) ∧
      ∀ x : Fin n → Bool, g n x = true ↔
        ∃ a, (∀ i : Fin n, a (Sum.inl (Fin.castAdd m i)) = x i) ∧ satCNF a φ := by
  obtain ⟨Q, Γ, hQ, hΓ, M, k, c, j, d, hM⟩ := h
  obtain ⟨K, hK⟩ := verifier_to_cnf M
  refine ⟨j + 2 * k + 1, 5 + 6 * d + 12 * (K * (2 * c + 3) ^ 2), fun n => ?_⟩
  obtain ⟨φ, hlen, hwidth, hvar, hφ⟩ := hK n (d * n ^ j + d) (c * n ^ k + c)
  have hb := poly_bound n k c j d K
  refine ⟨d * n ^ j + d, φ, by omega, by omega, hwidth,
    fun cl hcl l hl i hi => (hvar cl hcl l hl i hi).trans (by omega), fun x => ?_⟩
  rw [hM n x, hφ x]

/-- **NP to 3-CNF satisfiability, through circuits.** As `inNP_to_cnf`, with the input
written into the formula: `g n x = true` exactly when `φ` together with the `n` unit clauses
fixing the first `n` input variables to `x` is satisfiable. Only these unit clauses depend
on `x`. -/
theorem inNP_to_sat {g : Family} (h : InNP g) :
    ∃ e C : ℕ, ∀ n : ℕ, ∃ (m : ℕ) (φ : CNF (Fin (n + m) ⊕ ℕ)),
      φ.length ≤ C * n ^ e + C ∧ (∀ cl ∈ φ, cl.length ≤ 3) ∧
      ∀ x : Fin n → Bool, g n x = true ↔
        Satisfiable (φ ++ fixClauses (fun i : Fin n => Sum.inl (Fin.castAdd m i)) x) := by
  obtain ⟨e, C, hC⟩ := inNP_to_cnf h
  refine ⟨e, C, fun n => ?_⟩
  obtain ⟨m, φ, -, hlen, hwidth, -, hφ⟩ := hC n
  refine ⟨m, φ, hlen, hwidth, fun x => ?_⟩
  rw [hφ x]
  exact exists_fixed_iff_satisfiable φ _ x

end Verifier

end PvsNP.Tseitin
