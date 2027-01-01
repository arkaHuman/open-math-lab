import Mathlib
import PvsNP.CSP
import PvsNP.Haken

/-!
# Cutting planes: soundness, and short refutations of the pigeonhole principle

Cutting planes is a proof system for unsatisfiable CNF formulas that works with linear
inequalities over 0/1 variables instead of clauses. This file defines the system, proves
that it is sound, that it simulates resolution, and that the pigeonhole principle has
refutations with polynomially many lines. `Haken.lean` proves that resolution needs
exponentially many lines for the same formulas, so the two systems are separated.

## The system

* `Ineq V`: the inequality `∑ v, a v * x v ≥ b` with integer coefficients, as a pair `(a, b)`.
  `Holds I x` reads it at a 0/1 assignment `x : V → Bool` (`true` is `1`).
* `Deriv Ax L`: `L` is a derivation from the axioms `Ax`, as a list of lines, so that the
  length of the list is the number of lines. A line is an axiom, a bound `x v ≥ 0` or
  `-x v ≥ -1`, the sum of two earlier lines, a multiple of an earlier line by a natural
  number, or a division: from `∑ v, (c * a v) * x v ≥ b` with `c > 0` infer
  `∑ v, a v * x v ≥ ⌈b / c⌉` (`ceilDiv`, which is the ceiling by `ceilDiv_eq_ceil`).
* `ofClause C`: the inequality of a clause, `∑ x v` over the positive literals plus
  `∑ (1 - x v)` over the negative ones is at least `1`. It holds exactly when the clause is
  satisfied (`holds_ofClause`). Clauses are lists, and a literal that is repeated in the list
  is counted as often as it occurs.
* `Refutes φ L`: `L` is a derivation of `0 ≥ 1` from the inequalities of the clauses of `φ`.

## Main results

* `Deriv.sound`: an assignment that satisfies the axioms satisfies every line. The division
  rule is sound because the left side is `c` times an integer.
* `Refutes.unsat`: a CNF that has a refutation is unsatisfiable.
* `Deriv.resolve`: a resolution step is one addition. `Deriv.weaken`: the weakening rule of
  `Haken.ResLines` takes at most `2 (|C| + 1) |D| + 1` lines. `simulates_resolution`,
  `Refutes.of_resolution`: a resolution proof with `m` lines, all of length at most `w`,
  becomes a cutting planes proof with at most `m * (2 (w + 1) w + 1)` lines.
* `derives_atMost`: from the pigeonhole inequalities, the line `-∑ i ≤ r, x (i, j) ≥ -1`
  ("at most one of the pigeons `0, …, r` sits in hole `j`") has a derivation with
  `r ^ 2 + 3 r + 1` lines.
* `php_refutation`: for `n + 1` pigeons and `n` holes there is a refutation of `Haken.php n`
  with at most `n ^ 3 + 3 n ^ 2 + 4 n + 1` lines, in which all coefficients have absolute
  value at most `n + 1` and all right sides at most `2 n + 1`. `php_refutation_cubic` bounds
  the number of lines by `2 (n + 1) ^ 3`.
* `php_separation`: for `Haken.php n`, every resolution refutation has at least `2 ^ (n / 90)`
  lines (`Haken.resolution_php_lower_bound`), and a cutting planes refutation with at most
  `2 (n + 1) ^ 3` lines exists.

## Proof idea for the pigeonhole principle

Fix a hole `j`. The line for `r = 0` is the bound `-x (0, j) ≥ -1`. Given the line for `r`,
multiply it by `r` and add the `r + 1` hole axioms `-x (i, j) - x (r + 1, j) ≥ -1`, `i ≤ r`.
Every variable `x (i, j)` with `i ≤ r + 1` now has the coefficient `-(r + 1)`, and the right
side is `-(2 r + 1)`. Division by `r + 1` rounds the right side up to `-1`, which is the line
for `r + 1`. This is the only place where rounding is used. For `r = n` the line says that
hole `j` holds at most one pigeon. Adding these lines for all holes to the sum of all pigeon
axioms `∑ j, x (i, j) ≥ 1` gives `0 ≥ 1`. The lines are counted with `Derives`, which also
carries the bounds on the coefficients; every single addition is one line.

## What is not proved

This separates two proof systems on one family of formulas. Lower bounds for cutting planes
itself (Pudlák's theorem, by interpolation and monotone circuit lower bounds) are not proved
here. The number of lines is counted, and for the pigeonhole refutation also the size of
the coefficients; in the simulation of resolution the coefficients are not bounded in the
file. Nothing here says anything about P versus NP: `NP ≠ coNP` would need superpolynomial
lower bounds for all proof systems, not for one.
-/

namespace PvsNP.CP

open PvsNP.SAT Finset

variable {V : Type}

/-! ### Inequalities -/

/-- The inequality `∑ v, a v * x v ≥ b` with integer coefficients, as the pair `(a, b)`.
Sums and multiples of inequalities are those of pairs. -/
abbrev Ineq (V : Type) := (V → ℤ) × ℤ

/-- The inequality `0 ≥ 1`. -/
def bot : Ineq V := (0, 1)

section Semantics

variable [Fintype V]

/-- The left side of an inequality at the 0/1 point given by the assignment `x`. -/
def lhs (I : Ineq V) (x : V → Bool) : ℤ := ∑ v, I.1 v * (if x v then 1 else 0)

/-- The assignment `x` satisfies the inequality. -/
def Holds (I : Ineq V) (x : V → Bool) : Prop := I.2 ≤ lhs I x

theorem lhs_add (I J : Ineq V) (x : V → Bool) : lhs (I + J) x = lhs I x + lhs J x := by
  unfold lhs
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [Prod.fst_add, Pi.add_apply, add_mul]

theorem lhs_nsmul (k : ℕ) (I : Ineq V) (x : V → Bool) : lhs (k • I) x = k * lhs I x := by
  unfold lhs
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by
    rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, mul_assoc]

theorem lhs_single [DecidableEq V] (v : V) (c b : ℤ) (x : V → Bool) :
    lhs ((Pi.single v c, b) : Ineq V) x = c * (if x v then 1 else 0) := by
  unfold lhs
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · intro h
    exact absurd (Finset.mem_univ v) h

theorem not_holds_bot (x : V → Bool) : ¬ Holds (bot : Ineq V) x := by
  simp [Holds, bot, lhs]

end Semantics

/-! ### Rounding -/

/-- The ceiling of `b / c` for `c > 0`, with the floor division of integers. -/
def ceilDiv (b c : ℤ) : ℤ := -((-b) / c)

/-- `ceilDiv b c` is the least integer `m` with `b ≤ c * m`. -/
theorem ceilDiv_le_iff {b c m : ℤ} (hc : 0 < c) : ceilDiv b c ≤ m ↔ b ≤ c * m := by
  unfold ceilDiv
  rw [neg_le, Int.le_ediv_iff_mul_le hc]
  constructor <;> intro h <;> nlinarith

theorem ceilDiv_eq {b c m : ℤ} (hc : 0 < c) (h1 : c * (m - 1) < b) (h2 : b ≤ c * m) :
    ceilDiv b c = m := by
  refine le_antisymm ((ceilDiv_le_iff hc).mpr h2) ?_
  by_contra hlt
  have h3 : ceilDiv b c ≤ m - 1 := by omega
  exact absurd ((ceilDiv_le_iff hc).mp h3) (not_le.mpr h1)

/-- `ceilDiv` is the ceiling of the quotient of rational numbers. -/
theorem ceilDiv_eq_ceil {b c : ℤ} (hc : 0 < c) : ceilDiv b c = ⌈(b : ℚ) / (c : ℚ)⌉ := by
  have hc' : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  refine eq_of_forall_ge_iff fun m => ?_
  rw [ceilDiv_le_iff hc, Int.ceil_le, div_le_iff₀ hc']
  constructor
  · intro h
    have h' : (b : ℚ) ≤ ((c * m : ℤ) : ℚ) := by exact_mod_cast h
    rw [Int.cast_mul] at h'
    linarith
  · intro h
    have h' : (b : ℚ) ≤ ((c * m : ℤ) : ℚ) := by
      rw [Int.cast_mul]
      linarith
    exact_mod_cast h'

/-! ### The proof system -/

section System

variable [DecidableEq V]

/-- A cutting planes derivation from the axioms `Ax`, as a list of lines (new lines are
added at the front). A line is an axiom, a bound `x v ≥ 0` or `-x v ≥ -1`, the sum of two
earlier lines, a non-negative multiple of an earlier line, or obtained from an earlier line
`∑ (c * a v) x v ≥ b` with `c > 0` by division with rounding: `∑ a v x v ≥ ⌈b / c⌉`. -/
inductive Deriv (Ax : Ineq V → Prop) : List (Ineq V) → Prop
  | nil : Deriv Ax []
  | ax {L : List (Ineq V)} {I : Ineq V} : Deriv Ax L → Ax I → Deriv Ax (I :: L)
  | lower {L : List (Ineq V)} (v : V) : Deriv Ax L → Deriv Ax ((Pi.single v 1, 0) :: L)
  | upper {L : List (Ineq V)} (v : V) : Deriv Ax L → Deriv Ax ((Pi.single v (-1), -1) :: L)
  | add {L : List (Ineq V)} {I J : Ineq V} : Deriv Ax L → I ∈ L → J ∈ L →
      Deriv Ax ((I + J) :: L)
  | mul {L : List (Ineq V)} {I : Ineq V} (k : ℕ) : Deriv Ax L → I ∈ L →
      Deriv Ax ((k • I) :: L)
  | div {L : List (Ineq V)} {J : Ineq V} (c : ℤ) (a : V → ℤ) : Deriv Ax L → J ∈ L → 0 < c →
      (∀ v, J.1 v = c * a v) → Deriv Ax ((a, ceilDiv J.2 c) :: L)

theorem Deriv.mono {Ax Ax' : Ineq V → Prop} (h : ∀ I, Ax I → Ax' I) {L : List (Ineq V)}
    (hL : Deriv Ax L) : Deriv Ax' L := by
  induction hL with
  | nil => exact Deriv.nil
  | ax _ hI ih => exact Deriv.ax ih (h _ hI)
  | lower v _ ih => exact Deriv.lower v ih
  | upper v _ ih => exact Deriv.upper v ih
  | add _ hI hJ ih => exact Deriv.add ih hI hJ
  | mul k _ hI ih => exact Deriv.mul k ih hI
  | div c a _ hJ hc hd ih => exact Deriv.div c a ih hJ hc hd

theorem Deriv.append {Ax : Ineq V → Prop} {L₁ L₂ : List (Ineq V)} (h₁ : Deriv Ax L₁)
    (h₂ : Deriv Ax L₂) : Deriv Ax (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | ax _ hI ih => exact Deriv.ax ih hI
  | lower v _ ih => exact Deriv.lower v ih
  | upper v _ ih => exact Deriv.upper v ih
  | add _ hI hJ ih =>
    exact Deriv.add ih (List.mem_append_left _ hI) (List.mem_append_left _ hJ)
  | mul k _ hI ih => exact Deriv.mul k ih (List.mem_append_left _ hI)
  | div c a _ hJ hc hd ih => exact Deriv.div c a ih (List.mem_append_left _ hJ) hc hd

/-- **Soundness.** An assignment that satisfies the axioms satisfies every line of a
derivation. -/
theorem Deriv.sound [Fintype V] {Ax : Ineq V → Prop} {L : List (Ineq V)} (h : Deriv Ax L)
    (x : V → Bool) (hx : ∀ I, Ax I → Holds I x) : ∀ I ∈ L, Holds I x := by
  induction h with
  | nil =>
    intro I hI
    cases hI
  | ax _ hA ih =>
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact hx _ hA
    · exact ih I hI
  | lower v _ ih =>
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · unfold Holds
      rw [lhs_single]
      split_ifs <;> simp
    · exact ih I hI
  | upper v _ ih =>
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · unfold Holds
      rw [lhs_single]
      split_ifs <;> simp
    · exact ih I hI
  | @add L I J _ hI hJ ih =>
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · have h1 : I.2 ≤ lhs I x := ih I hI
      have h2 : J.2 ≤ lhs J x := ih J hJ
      unfold Holds
      rw [lhs_add]
      exact add_le_add h1 h2
    · exact ih K hK
  | @mul L I k _ hI ih =>
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · have h1 : I.2 ≤ lhs I x := ih I hI
      unfold Holds
      rw [lhs_nsmul]
      show k • I.2 ≤ _
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
    · exact ih K hK
  | @div L J c a _ hJ hc hd ih =>
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · have h1 : J.2 ≤ lhs J x := ih J hJ
      have h2 : lhs J x = c * lhs ((a, ceilDiv J.2 c) : Ineq V) x := by
        unfold lhs
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [hd v, mul_assoc]
      rw [h2] at h1
      exact (ceilDiv_le_iff hc).mpr h1
    · exact ih K hK

end System

/-! ### Clauses as inequalities -/

section Clauses

variable [DecidableEq V]

/-- The contribution of a literal: `x v` for a positive literal, and `1 - x v` for a
negative one, with the constant moved to the right side. -/
def litIneq (l : Lit V) : Ineq V :=
  if l.2 then (Pi.single l.1 1, 0) else (Pi.single l.1 (-1), -1)

/-- The inequality of a clause: `∑ x v` over its positive literals plus `∑ (1 - x v)` over
its negative literals is at least `1`. The empty clause gives `0 ≥ 1`. -/
def ofClause (C : Clause V) : Ineq V := bot + (C.map litIneq).sum

theorem ofClause_nil : ofClause ([] : Clause V) = bot := by
  simp [ofClause]

theorem ofClause_cons (l : Lit V) (C : Clause V) :
    ofClause (l :: C) = litIneq l + ofClause C := by
  simp [ofClause, add_left_comm]

/-- How much the left side of an inequality exceeds the right side. -/
def slack [Fintype V] (I : Ineq V) (x : V → Bool) : ℤ := lhs I x - I.2

omit [DecidableEq V] in
theorem slack_add [Fintype V] (I J : Ineq V) (x : V → Bool) :
    slack (I + J) x = slack I x + slack J x := by
  unfold slack
  rw [lhs_add, Prod.snd_add]
  ring

theorem slack_litIneq [Fintype V] (l : Lit V) (x : V → Bool) :
    slack (litIneq l) x = if x l.1 = l.2 then 1 else 0 := by
  obtain ⟨v, b⟩ := l
  unfold slack litIneq
  cases b <;> cases hx : x v <;> simp [lhs_single, hx]

/-- The slack of the inequality of a clause is the number of satisfied literals, minus
one. -/
theorem slack_ofClause [Fintype V] (C : Clause V) (x : V → Bool) :
    slack (ofClause C) x = (C.filter fun l => x l.1 = l.2).length - 1 := by
  induction C with
  | nil => simp [ofClause_nil, slack, bot, lhs]
  | cons l C ih =>
    rw [ofClause_cons, slack_add, ih, slack_litIneq]
    by_cases h : x l.1 = l.2
    · simp [h]
    · simp [h]

/-- **The translation is faithful.** An assignment satisfies the inequality of a clause
exactly when it satisfies the clause. -/
theorem holds_ofClause [Fintype V] (C : Clause V) (x : V → Bool) :
    Holds (ofClause C) x ↔ satClause x C := by
  have h1 : Holds (ofClause C) x ↔ 0 ≤ slack (ofClause C) x := by
    unfold Holds slack
    exact sub_nonneg.symm
  rw [h1, slack_ofClause]
  have h2 : (0 : ℤ) ≤ ((C.filter fun l => x l.1 = l.2).length : ℤ) - 1 ↔
      0 < (C.filter fun l => x l.1 = l.2).length := by omega
  rw [h2, List.length_pos_iff_exists_mem]
  unfold satClause
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hlC, hlx⟩ := List.mem_filter.mp hl
    exact ⟨l, hlC, by simpa using hlx⟩
  · rintro ⟨l, hlC, hlx⟩
    exact ⟨l, List.mem_filter.mpr ⟨hlC, by simpa using hlx⟩⟩

/-- The axioms that belong to a CNF: the inequalities of its clauses. -/
def cnfIneq (φ : CNF V) (I : Ineq V) : Prop := ∃ C ∈ φ, I = ofClause C

/-- A cutting planes refutation of the CNF `φ`: a derivation of `0 ≥ 1` from the
inequalities of the clauses of `φ`. -/
def Refutes (φ : CNF V) (L : List (Ineq V)) : Prop := Deriv (cnfIneq φ) L ∧ bot ∈ L

/-- **Cutting planes is sound**: a CNF with a refutation is unsatisfiable. -/
theorem Refutes.unsat [Fintype V] {φ : CNF V} {L : List (Ineq V)} (h : Refutes φ L) :
    ¬ Satisfiable φ := by
  rintro ⟨x, hx⟩
  refine not_holds_bot x (h.1.sound x ?_ bot h.2)
  rintro I ⟨C, hC, rfl⟩
  exact (holds_ofClause C x).mpr (hx C hC)

/-- The resolvent of two clauses corresponds to the sum of their inequalities. -/
theorem ofClause_resolve (v : V) (C D : Clause V) :
    ofClause ((v, true) :: C) + ofClause ((v, false) :: D) = ofClause (C ++ D) := by
  have h : litIneq (v, true) + litIneq (v, false) + (bot : Ineq V) = 0 := by
    refine Prod.ext ?_ ?_
    · show (Pi.single v 1 + Pi.single v (-1) + 0 : V → ℤ) = 0
      rw [← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]
    · show (0 : ℤ) + -1 + 1 = 0
      norm_num
  rw [ofClause_cons, ofClause_cons]
  unfold ofClause
  rw [List.map_append, List.sum_append]
  calc litIneq (v, true) + (bot + (C.map litIneq).sum) +
        (litIneq (v, false) + (bot + (D.map litIneq).sum))
      = (litIneq (v, true) + litIneq (v, false) + bot) +
        (bot + ((C.map litIneq).sum + (D.map litIneq).sum)) := by abel
    _ = bot + ((C.map litIneq).sum + (D.map litIneq).sum) := by rw [h, zero_add]

/-- **A resolution step is one line of cutting planes.** If the inequalities of the two
premises are lines of a derivation, the inequality of the resolvent can be added. -/
theorem Deriv.resolve {Ax : Ineq V → Prop} {L : List (Ineq V)} (h : Deriv Ax L) {v : V}
    {C D : Clause V} (hC : ofClause ((v, true) :: C) ∈ L)
    (hD : ofClause ((v, false) :: D) ∈ L) : Deriv Ax (ofClause (C ++ D) :: L) := by
  rw [← ofClause_resolve v C D]
  exact Deriv.add h hC hD

/-! ### Simulation of resolution

The weakening rule of `ResLines` (every literal of `C` occurs in `D`, which includes dropping
repeated literals) needs a division. Let `S` be the sum of the inequalities of the literals
of `D`. For each literal `l` of `C`, add the bounds of the literals of `D` other than `l`:
this replaces the contribution of `l` by `S`. The result is `|C| * S ≥ 1 + …`, and division
by `|C|` gives the inequality of `D`. -/

theorem length_flatMap_le {α β : Type} (g : α → List β) (m : ℕ) (hg : ∀ a, (g a).length ≤ m)
    (l : List α) : (l.flatMap g).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hg a
    omega

/-- The bounds of a list of literals can be added to a line, with two lines for each. -/
theorem Deriv.addLits {Ax : Ineq V → Prop} (ls : List (Lit V)) :
    ∀ {L : List (Ineq V)} {I : Ineq V}, Deriv Ax L → I ∈ L →
      ∃ L', Deriv Ax L' ∧ (∀ J ∈ L, J ∈ L') ∧ I + (ls.map litIneq).sum ∈ L' ∧
        L'.length = L.length + 2 * ls.length := by
  induction ls with
  | nil =>
    intro L I hL hI
    exact ⟨L, hL, fun J hJ => hJ, by simpa using hI, by simp⟩
  | cons l ls ih =>
    intro L I hL hI
    have h1 : Deriv Ax (litIneq l :: L) := by
      obtain ⟨v, b⟩ := l
      cases b
      · exact Deriv.upper v hL
      · exact Deriv.lower v hL
    have h2 : Deriv Ax ((I + litIneq l) :: litIneq l :: L) :=
      Deriv.add h1 (List.mem_cons_of_mem _ hI) List.mem_cons_self
    obtain ⟨L', hL', hsub, hmem, hlen⟩ := ih h2 List.mem_cons_self
    refine ⟨L', hL', fun J hJ => hsub J (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hJ)),
      ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ← add_assoc]
      exact hmem
    · rw [hlen]
      simp only [List.length_cons]
      omega

theorem sum_flatMap_erase {C D : Clause V} (hCD : ∀ l ∈ C, l ∈ D) :
    (C.map litIneq).sum + ((C.flatMap fun l => D.erase l).map litIneq).sum =
      C.length • (D.map litIneq).sum := by
  induction C with
  | nil => simp
  | cons l C ih =>
    have h1 := ih fun l' hl' => hCD l' (List.mem_cons_of_mem _ hl')
    have h2 : litIneq l + ((D.erase l).map litIneq).sum = (D.map litIneq).sum :=
      List.sum_map_erase litIneq (hCD l List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.length_cons, succ_nsmul, ← h1, ← h2]
    abel

/-- **Weakening in cutting planes.** If every literal of `C` occurs in `D`, the inequality
of `D` follows from that of `C` with at most `2 (|C| + 1) |D| + 1` more lines. -/
theorem Deriv.weaken {Ax : Ineq V → Prop} {L : List (Ineq V)} (hL : Deriv Ax L)
    {C D : Clause V} (hC : ofClause C ∈ L) (hCD : ∀ l ∈ C, l ∈ D) :
    ∃ L', Deriv Ax L' ∧ (∀ J ∈ L, J ∈ L') ∧ ofClause D ∈ L' ∧
      L'.length ≤ L.length + 2 * (C.length + 1) * D.length + 1 := by
  by_cases hne : C = []
  · subst hne
    obtain ⟨L', hL', hsub, hmem, hlen⟩ := Deriv.addLits D hL hC
    refine ⟨L', hL', hsub, ?_, ?_⟩
    · rw [ofClause_nil] at hmem
      exact hmem
    · rw [hlen]
      simp only [List.length_nil]
      omega
  · obtain ⟨L', hL', hsub, hmem, hlen⟩ := Deriv.addLits (C.flatMap fun l => D.erase l) hL hC
    have hM : 0 < (C.length : ℤ) := by exact_mod_cast List.length_pos_of_ne_nil hne
    obtain ⟨S, hS⟩ : ∃ S : Ineq V, S = (D.map litIneq).sum := ⟨_, rfl⟩
    have hX : ofClause C + ((C.flatMap fun l => D.erase l).map litIneq).sum =
        bot + C.length • S := by
      unfold ofClause
      rw [add_assoc, sum_flatMap_erase hCD, hS]
    rw [hX] at hmem
    have hD : ofClause D = bot + S := by rw [hS, ofClause]
    have hd : ∀ v, (bot + C.length • S : Ineq V).1 v = (C.length : ℤ) * (ofClause D).1 v := by
      intro v
      rw [hD]
      simp [bot]
    have hc : ceilDiv (bot + C.length • S : Ineq V).2 (C.length : ℤ) = (ofClause D).2 := by
      have h1 : (bot + C.length • S : Ineq V).2 = 1 + (C.length : ℤ) * S.2 := by simp [bot]
      have h2 : (ofClause D).2 = 1 + S.2 := by rw [hD]; simp [bot]
      rw [h1, h2]
      refine ceilDiv_eq hM ?_ ?_
      · have : (C.length : ℤ) * (1 + S.2 - 1) = (C.length : ℤ) * S.2 := by ring
        omega
      · have : (C.length : ℤ) * (1 + S.2) = (C.length : ℤ) + (C.length : ℤ) * S.2 := by ring
        omega
    have hdiv := Deriv.div (C.length : ℤ) (ofClause D).1 hL' hmem hM hd
    rw [hc] at hdiv
    refine ⟨_ :: L', hdiv, fun J hJ => List.mem_cons_of_mem _ (hsub J hJ), List.mem_cons_self,
      ?_⟩
    have h3 : (C.flatMap fun l => D.erase l).length ≤ C.length * D.length :=
      length_flatMap_le _ _ (fun l => List.length_erase_le) C
    have h4 : 2 * (C.length + 1) * D.length = 2 * (C.length * D.length) + 2 * D.length := by ring
    rw [List.length_cons, hlen, h4]
    omega

/-- **Cutting planes simulates resolution.** For a resolution proof `L` from `φ` whose
clauses have length at most `w`, there is a cutting planes derivation from the inequalities
of `φ` that contains the inequality of every line of `L` and has at most
`|L| * (2 (w + 1) w + 1)` lines. -/
theorem simulates_resolution {φ : CNF V} {L : List (Clause V)} (h : Haken.ResLines φ L)
    (w : ℕ) (hw : ∀ C ∈ L, C.length ≤ w) :
    ∃ L' : List (Ineq V), Deriv (cnfIneq φ) L' ∧ (∀ C ∈ L, ofClause C ∈ L') ∧
      L'.length ≤ L.length * (2 * (w + 1) * w + 1) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (w + 1) * w + 1 := ⟨_, rfl⟩
  rw [← hK]
  induction h with
  | nil => exact ⟨[], Deriv.nil, fun C hC => (by cases hC), by simp⟩
  | @ax L C _ hC ih =>
    obtain ⟨L', hL', hmem, hlen⟩ := ih fun C' hC' => hw C' (List.mem_cons_of_mem _ hC')
    refine ⟨ofClause C :: L', Deriv.ax hL' ⟨C, hC, rfl⟩, ?_, ?_⟩
    · intro C' hC'
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem C' hC')
    · rw [List.length_cons, List.length_cons, Nat.succ_mul]
      omega
  | @weaken L C D _ hC hsub ih =>
    obtain ⟨L', hL', hmem, hlen⟩ := ih fun C' hC' => hw C' (List.mem_cons_of_mem _ hC')
    obtain ⟨L'', hL'', hsub', hD, hlen'⟩ := Deriv.weaken hL' (hmem C hC) hsub
    refine ⟨L'', hL'', ?_, ?_⟩
    · intro C' hC'
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact hD
      · exact hsub' _ (hmem C' hC')
    · have h1 : C.length ≤ w := hw C (List.mem_cons_of_mem _ hC)
      have h2 : D.length ≤ w := hw D List.mem_cons_self
      have h3 : 2 * (C.length + 1) * D.length ≤ 2 * (w + 1) * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) h2
      rw [List.length_cons, Nat.succ_mul]
      omega
  | @res L C D v _ hC hD ih =>
    obtain ⟨L', hL', hmem, hlen⟩ := ih fun C' hC' => hw C' (List.mem_cons_of_mem _ hC')
    refine ⟨ofClause (C ++ D) :: L', Deriv.resolve hL' (hmem _ hC) (hmem _ hD), ?_, ?_⟩
    · intro C' hC'
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem C' hC')
    · rw [List.length_cons, List.length_cons, Nat.succ_mul]
      omega

/-- A resolution refutation gives a cutting planes refutation, with the same bound. -/
theorem Refutes.of_resolution {φ : CNF V} {L : List (Clause V)} (h : Haken.ResLines φ L)
    (h0 : [] ∈ L) (w : ℕ) (hw : ∀ C ∈ L, C.length ≤ w) :
    ∃ L' : List (Ineq V), Refutes φ L' ∧ L'.length ≤ L.length * (2 * (w + 1) * w + 1) := by
  obtain ⟨L', hL', hmem, hlen⟩ := simulates_resolution h w hw
  refine ⟨L', ⟨hL', ?_⟩, hlen⟩
  rw [← ofClause_nil]
  exact hmem [] h0

/-- The same without a bound on the width: `s = (L.map List.length).sum` is the total
number of literals in the resolution refutation. -/
theorem Refutes.of_resolution_size {φ : CNF V} {L : List (Clause V)}
    (h : Haken.ResLines φ L) (h0 : [] ∈ L) :
    ∃ L' : List (Ineq V), Refutes φ L' ∧ L'.length ≤
      L.length * (2 * ((L.map List.length).sum + 1) * (L.map List.length).sum + 1) :=
  Refutes.of_resolution h h0 _ fun _ hC =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hC)

end Clauses

/-! ### Counting lines

To count the lines of a derivation that is built step by step, `Derives Ax P I k` says that
every derivation can be extended by at most `k` lines so that it contains `I`. The predicate
`P` is an invariant of all lines; it is used below to bound the coefficients. -/

section Count

variable [DecidableEq V] {Ax P : Ineq V → Prop}

/-- Every derivation whose lines satisfy `P` can be extended by at most `k` lines, which
satisfy `P` again, to a derivation that contains `I`. -/
def Derives (Ax P : Ineq V → Prop) (I : Ineq V) (k : ℕ) : Prop :=
  ∀ L, Deriv Ax L → (∀ J ∈ L, P J) → ∃ L', Deriv Ax L' ∧ (∀ J ∈ L', P J) ∧
    (∀ J ∈ L, J ∈ L') ∧ I ∈ L' ∧ L'.length ≤ L.length + k

theorem Derives.exists {I : Ineq V} {k : ℕ} (h : Derives Ax P I k) :
    ∃ L, Deriv Ax L ∧ (∀ J ∈ L, P J) ∧ I ∈ L ∧ L.length ≤ k := by
  obtain ⟨L, hL, hP, -, hI, hlen⟩ := h [] Deriv.nil (fun J hJ => by cases hJ)
  exact ⟨L, hL, hP, hI, by simpa using hlen⟩

theorem Derives.prop {I : Ineq V} {k : ℕ} (h : Derives Ax P I k) : P I := by
  obtain ⟨L, -, hP, hI, -⟩ := h.exists
  exact hP I hI

theorem Derives.mono {I : Ineq V} {k k' : ℕ} (h : Derives Ax P I k) (hk : k ≤ k') :
    Derives Ax P I k' := by
  intro L hL hLP
  obtain ⟨L', hL', hP', hsub, hI, hlen⟩ := h L hL hLP
  exact ⟨L', hL', hP', hsub, hI, by omega⟩

/-- Extend a derivation by one line. -/
theorem derives_cons {I J : Ineq V} {k : ℕ} (hJ : Derives Ax P J k) (hP : P I)
    (hstep : ∀ L, Deriv Ax L → J ∈ L → Deriv Ax (I :: L)) : Derives Ax P I (k + 1) := by
  intro L hL hLP
  obtain ⟨L', hL', hP', hsub, hJ', hlen⟩ := hJ L hL hLP
  refine ⟨I :: L', hstep L' hL' hJ', ?_, fun K hK => List.mem_cons_of_mem _ (hsub K hK),
    List.mem_cons_self, ?_⟩
  · intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact hP
    · exact hP' K hK
  · rw [List.length_cons]
    omega

theorem Derives.ax {I : Ineq V} (hI : Ax I) (hP : P I) : Derives Ax P I 1 := by
  intro L hL hLP
  refine ⟨I :: L, Deriv.ax hL hI, ?_, fun K hK => List.mem_cons_of_mem _ hK,
    List.mem_cons_self, by simp⟩
  intro K hK
  rcases List.mem_cons.mp hK with rfl | hK
  · exact hP
  · exact hLP K hK

theorem Derives.upper (v : V) (hP : P (Pi.single v (-1), -1)) :
    Derives Ax P (Pi.single v (-1), -1) 1 := by
  intro L hL hLP
  refine ⟨_ :: L, Deriv.upper v hL, ?_, fun K hK => List.mem_cons_of_mem _ hK,
    List.mem_cons_self, by simp⟩
  intro K hK
  rcases List.mem_cons.mp hK with rfl | hK
  · exact hP
  · exact hLP K hK

theorem Derives.add {I J : Ineq V} {k₁ k₂ : ℕ} (hI : Derives Ax P I k₁)
    (hJ : Derives Ax P J k₂) (hP : P (I + J)) : Derives Ax P (I + J) (k₁ + k₂ + 1) := by
  intro L hL hLP
  obtain ⟨L₁, hL₁, hP₁, hsub₁, hI₁, hlen₁⟩ := hI L hL hLP
  obtain ⟨L₂, hL₂, hP₂, hsub₂, hJ₂, hlen₂⟩ := hJ L₁ hL₁ hP₁
  refine ⟨(I + J) :: L₂, Deriv.add hL₂ (hsub₂ I hI₁) hJ₂, ?_,
    fun K hK => List.mem_cons_of_mem _ (hsub₂ K (hsub₁ K hK)), List.mem_cons_self, ?_⟩
  · intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact hP
    · exact hP₂ K hK
  · rw [List.length_cons]
    omega

theorem Derives.mul {I : Ineq V} {k : ℕ} (m : ℕ) (hI : Derives Ax P I k) (hP : P (m • I)) :
    Derives Ax P (m • I) (k + 1) :=
  derives_cons hI hP fun _ hL hIL => Deriv.mul m hL hIL

theorem Derives.div {J : Ineq V} {k : ℕ} (c : ℤ) (a : V → ℤ) (hJ : Derives Ax P J k)
    (hc : 0 < c) (hd : ∀ v, J.1 v = c * a v) (hP : P (a, ceilDiv J.2 c)) :
    Derives Ax P (a, ceilDiv J.2 c) (k + 1) :=
  derives_cons hJ hP fun _ hL hJL => Deriv.div c a hL hJL hc hd

/-- Adding the lines `f i`, `i ∈ s`, to a line `I₀` one at a time: one line for each
addition, besides the lines needed for `I₀` and for the `f i`. -/
theorem Derives.sum {ι : Type} {I₀ : Ineq V} {k₀ k : ℕ} (f : ι → Ineq V)
    (h0 : Derives Ax P I₀ k₀) (s : Finset ι) (hf : ∀ i ∈ s, Derives Ax P (f i) k)
    (hP : ∀ t ⊆ s, P (I₀ + ∑ i ∈ t, f i)) :
    Derives Ax P (I₀ + ∑ i ∈ s, f i) (k₀ + s.card * (k + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    have h1 : Derives Ax P (I₀ + ∑ i ∈ s, f i) (k₀ + s.card * (k + 1)) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun t ht => hP t (ht.trans (Finset.subset_insert a s)))
    have h2 : I₀ + ∑ i ∈ insert a s, f i = (I₀ + ∑ i ∈ s, f i) + f a := by
      rw [Finset.sum_insert ha]
      abel
    have h3 : P ((I₀ + ∑ i ∈ s, f i) + f a) := by
      rw [← h2]
      exact hP _ (Finset.Subset.refl _)
    rw [h2]
    refine (h1.add (hf a (Finset.mem_insert_self a s)) h3).mono ?_
    rw [Finset.card_insert_of_notMem ha]
    ring_nf
    omega

end Count

/-! ### Boxes

The invariant used for the pigeonhole refutation is an interval `lo ≤ I ≤ hi` in the
componentwise order. Partial sums of lines of one sign stay between the first and the last
sum. -/

theorem sum_nonpos_mem_Icc {ι : Type} {lo hi I₀ : Ineq V} (f : ι → Ineq V) (s : Finset ι)
    (h0 : I₀ ≤ hi) (hf : ∀ i ∈ s, f i ≤ 0) (hfull : lo ≤ I₀ + ∑ i ∈ s, f i) :
    ∀ t ⊆ s, lo ≤ I₀ + ∑ i ∈ t, f i ∧ I₀ + ∑ i ∈ t, f i ≤ hi := by
  intro t ht
  have h1 : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i :=
    Finset.sum_le_sum_of_subset_of_nonpos ht fun i hi _ => hf i hi
  have h2 : ∑ i ∈ t, f i ≤ 0 := Finset.sum_nonpos fun i hi => hf i (ht hi)
  exact ⟨hfull.trans (add_le_add_right h1 _), (add_le_add_right h2 _).trans (by simpa using h0)⟩

theorem sum_nonneg_mem_Icc {ι : Type} {lo hi I₀ : Ineq V} (f : ι → Ineq V) (s : Finset ι)
    (h0 : lo ≤ I₀) (hf : ∀ i ∈ s, 0 ≤ f i) (hfull : I₀ + ∑ i ∈ s, f i ≤ hi) :
    ∀ t ⊆ s, lo ≤ I₀ + ∑ i ∈ t, f i ∧ I₀ + ∑ i ∈ t, f i ≤ hi := by
  intro t ht
  have h1 : ∑ i ∈ t, f i ≤ ∑ i ∈ s, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg ht fun i hi _ => hf i hi
  have h2 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => hf i (ht hi)
  exact ⟨(by simpa using h0 : lo ≤ I₀ + 0).trans (add_le_add_right h2 _),
    (add_le_add_right h1 _).trans hfull⟩

/-! ### The pigeonhole principle -/

section Pigeonhole

open PvsNP.Haken

variable {n : ℕ}

/-- The inequality of a pigeon clause: `∑ j, x (i, j) ≥ 1`. -/
def pigeonIneq (i : Fin (n + 1)) : Ineq (Var n) := (fun v => if v.1 = i then 1 else 0, 1)

/-- The inequality of a hole clause: `-x (i, j) - x (i', j) ≥ -1`. -/
def holeIneq (i i' : Fin (n + 1)) (j : Fin n) : Ineq (Var n) :=
  (fun v => (if v = (i, j) then -1 else 0) + (if v = (i', j) then -1 else 0), -1)

/-- At most one of the pigeons `0, …, r` sits in hole `j`: `-∑ i ≤ r, x (i, j) ≥ -1`. -/
def atMost (j : Fin n) (r : ℕ) : Ineq (Var n) :=
  (fun v => if v.2 = j ∧ v.1.val ≤ r then -1 else 0, -1)

theorem ofClause_pigeonClause (i : Fin (n + 1)) :
    ofClause (pigeonClause i) = pigeonIneq i := by
  unfold ofClause pigeonClause pigeonIneq
  rw [List.map_map, ← Fin.sum_univ_def]
  refine Prod.ext ?_ ?_
  · funext v
    obtain ⟨i', j'⟩ := v
    by_cases h : i' = i
    · simp [bot, litIneq, Prod.fst_sum, Pi.single_apply, h]
    · simp [bot, litIneq, Prod.fst_sum, h]
  · simp [bot, litIneq, Prod.snd_sum]

theorem ofClause_holeClause (i i' : Fin (n + 1)) (j : Fin n) :
    ofClause (holeClause i i' j) = holeIneq i i' j := by
  unfold ofClause holeClause holeIneq
  refine Prod.ext ?_ ?_
  · funext v
    simp [bot, litIneq, Pi.single_apply]
  · simp [bot, litIneq]

theorem cnfIneq_pigeon (i : Fin (n + 1)) : cnfIneq (php n) (pigeonIneq i) :=
  ⟨pigeonClause i, mem_php.mpr (Or.inl ⟨i, rfl⟩), (ofClause_pigeonClause i).symm⟩

theorem cnfIneq_hole {i i' : Fin (n + 1)} (h : i ≠ i') (j : Fin n) :
    cnfIneq (php n) (holeIneq i i' j) :=
  ⟨holeClause i i' j, mem_php.mpr (Or.inr ⟨i, i', j, h, rfl⟩), (ofClause_holeClause i i' j).symm⟩

/-- The lower corner of the box that contains all lines of the refutation. -/
def boxLo (n : ℕ) : Ineq (Var n) := (fun _ => -((n : ℤ) + 1), -(2 * (n : ℤ) + 1))

/-- The upper corner of the box that contains all lines of the refutation. -/
def boxHi (n : ℕ) : Ineq (Var n) := (fun _ => 1, (n : ℤ) + 1)

/-- The invariant of the refutation: coefficients between `-(n + 1)` and `1`, right side
between `-(2 n + 1)` and `n + 1`. -/
def Box (n : ℕ) (I : Ineq (Var n)) : Prop := boxLo n ≤ I ∧ I ≤ boxHi n

theorem boxLo_le_iff {I : Ineq (Var n)} :
    boxLo n ≤ I ↔ (∀ v, -((n : ℤ) + 1) ≤ I.1 v) ∧ -(2 * (n : ℤ) + 1) ≤ I.2 := by
  rw [Prod.le_def, Pi.le_def]
  rfl

theorem le_boxHi_iff {I : Ineq (Var n)} :
    I ≤ boxHi n ↔ (∀ v, I.1 v ≤ 1) ∧ I.2 ≤ (n : ℤ) + 1 := by
  rw [Prod.le_def, Pi.le_def]
  rfl

theorem box_iff {I : Ineq (Var n)} : Box n I ↔
    (∀ v, -((n : ℤ) + 1) ≤ I.1 v ∧ I.1 v ≤ 1) ∧ -(2 * (n : ℤ) + 1) ≤ I.2 ∧ I.2 ≤ n + 1 := by
  unfold Box
  rw [boxLo_le_iff, le_boxHi_iff]
  exact ⟨fun h => ⟨fun v => ⟨h.1.1 v, h.2.1 v⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨fun v => (h.1 v).1, h.2.1⟩, fun v => (h.1 v).2, h.2.2⟩⟩

theorem ineq_nonpos_iff {I : Ineq (Var n)} : I ≤ 0 ↔ (∀ v, I.1 v ≤ 0) ∧ I.2 ≤ 0 := by
  rw [Prod.le_def, Pi.le_def]
  rfl

theorem ineq_nonneg_iff {I : Ineq (Var n)} : 0 ≤ I ↔ (∀ v, 0 ≤ I.1 v) ∧ 0 ≤ I.2 := by
  rw [Prod.le_def, Pi.le_def]
  rfl

theorem atMost_fst (j : Fin n) (r : ℕ) (v : Var n) :
    (atMost j r).1 v = if v.2 = j ∧ v.1.val ≤ r then -1 else 0 := rfl

theorem atMost_snd (j : Fin n) (r : ℕ) : (atMost j r).2 = -1 := rfl

theorem holeIneq_fst (i i' : Fin (n + 1)) (j : Fin n) (v : Var n) :
    (holeIneq i i' j).1 v = (if v = (i, j) then -1 else 0) + (if v = (i', j) then -1 else 0) :=
  rfl

theorem holeIneq_snd (i i' : Fin (n + 1)) (j : Fin n) : (holeIneq i i' j).2 = -1 := rfl

theorem pigeonIneq_fst (i : Fin (n + 1)) (v : Var n) :
    (pigeonIneq i).1 v = if v.1 = i then 1 else 0 := rfl

theorem pigeonIneq_snd (i : Fin (n + 1)) : (pigeonIneq (n := n) i).2 = 1 := rfl

theorem box_atMost (j : Fin n) (r : ℕ) : Box n (atMost j r) := by
  rw [box_iff]
  simp only [atMost_fst, atMost_snd]
  refine ⟨fun v => ?_, by omega, by omega⟩
  split_ifs <;> constructor <;> omega

theorem atMost_nonpos (j : Fin n) (r : ℕ) : atMost j r ≤ 0 := by
  rw [ineq_nonpos_iff]
  simp only [atMost_fst, atMost_snd]
  refine ⟨fun v => ?_, by omega⟩
  split_ifs <;> omega

theorem holeIneq_nonpos (i i' : Fin (n + 1)) (j : Fin n) : holeIneq i i' j ≤ 0 := by
  rw [ineq_nonpos_iff]
  simp only [holeIneq_fst, holeIneq_snd]
  refine ⟨fun v => ?_, by omega⟩
  split_ifs <;> omega

theorem box_holeIneq (i i' : Fin (n + 1)) (j : Fin n) : Box n (holeIneq i i' j) := by
  have hn : 1 ≤ n := j.pos
  rw [box_iff]
  simp only [holeIneq_fst, holeIneq_snd]
  refine ⟨fun v => ?_, by omega, by omega⟩
  split_ifs <;> constructor <;> omega

theorem pigeonIneq_nonneg (i : Fin (n + 1)) : 0 ≤ pigeonIneq (n := n) i := by
  rw [ineq_nonneg_iff]
  simp only [pigeonIneq_fst, pigeonIneq_snd]
  refine ⟨fun v => ?_, by omega⟩
  split_ifs <;> omega

theorem box_pigeonIneq (i : Fin (n + 1)) : Box n (pigeonIneq i) := by
  rw [box_iff]
  simp only [pigeonIneq_fst, pigeonIneq_snd]
  refine ⟨fun v => ?_, by omega, by omega⟩
  split_ifs <;> constructor <;> omega

/-- The upper bound for one variable is the line `atMost j 0`. -/
theorem atMost_zero (j : Fin n) :
    atMost j 0 = ((Pi.single ((0 : Fin (n + 1)), j) (-1), -1) : Ineq (Var n)) := by
  unfold atMost
  refine Prod.ext ?_ rfl
  funext v
  obtain ⟨i', j'⟩ := v
  by_cases h : j' = j ∧ i' = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h1 : ¬ (j' = j ∧ i'.val ≤ 0) := fun h' =>
      h ⟨h'.1, Fin.ext (by simpa using h'.2)⟩
    have h2 : (i', j') ≠ ((0 : Fin (n + 1)), j) := fun h' =>
      h ⟨(Prod.ext_iff.mp h').2, (Prod.ext_iff.mp h').1⟩
    simp only [h1, ↓reduceIte, Pi.single_eq_of_ne h2]

/-- The sum that is divided in the induction step: `r` times the line for the pigeons
`0, …, r`, plus the hole axioms for the pairs `(i, r + 1)` with `i ≤ r`. Every coefficient is
`-(r + 1)` or `0`, and the right side is `-(2 r + 1)`. -/
theorem stepSum_eq (j : Fin n) (r : ℕ) (q p : Fin (n + 1)) (hq : q.val = r)
    (hp : p.val = r + 1) :
    r • atMost j r + ∑ i ∈ Finset.Iic q, holeIneq i p j =
      ((fun v => ((r : ℤ) + 1) * (atMost j (r + 1)).1 v, -(2 * (r : ℤ) + 1)) : Ineq (Var n)) := by
  refine Prod.ext ?_ ?_
  · funext v
    obtain ⟨i', j'⟩ := v
    rw [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, Prod.fst_sum,
      Finset.sum_apply]
    simp only [atMost, holeIneq, Finset.sum_add_distrib, Finset.sum_const, Fin.card_Iic,
      nsmul_eq_mul, Prod.mk.injEq]
    by_cases hj : j' = j
    · subst hj
      simp only [and_true, true_and, Finset.sum_ite_eq, Finset.mem_Iic]
      simp only [Fin.le_def, Fin.ext_iff]
      split_ifs <;> push_cast <;> omega
    · simp [hj]
  · rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    simp only [atMost, holeIneq, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, hq]
    push_cast
    ring

theorem box_nsmul_atMost (j : Fin n) (r : ℕ) (hr : r ≤ n) : Box n (r • atMost j r) := by
  rw [box_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, atMost_fst, atMost_snd]
  simp only [nsmul_eq_mul]
  refine ⟨fun v => ?_, by omega, by omega⟩
  split_ifs <;> constructor <;> omega

/-- **Step (a).** The line `atMost j r` has a derivation with `r ^ 2 + 3 r + 1` lines. -/
theorem derives_atMost (j : Fin n) : ∀ r, r ≤ n →
    Derives (cnfIneq (php n)) (Box n) (atMost j r) (r ^ 2 + 3 * r + 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    have h := box_atMost j 0
    rw [atMost_zero] at h ⊢
    exact (Derives.upper _ h).mono (by norm_num)
  | succ r ih =>
    intro hr
    have hmul : Derives (cnfIneq (php n)) (Box n) (r • atMost j r) (r ^ 2 + 3 * r + 1 + 1) :=
      Derives.mul r (ih (by omega)) (box_nsmul_atMost j r (by omega))
    obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q.val = r := ⟨⟨r, by omega⟩, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = r + 1 := ⟨⟨r + 1, by omega⟩, rfl⟩
    have hne : ∀ i ∈ Finset.Iic q, i ≠ p := by
      intro i hi h
      have h1 : i.val ≤ q.val := Fin.le_def.mp (Finset.mem_Iic.mp hi)
      rw [h, hp, hq] at h1
      omega
    have heq := stepSum_eq j r q p hq hp
    have hfull : boxLo n ≤ r • atMost j r + ∑ i ∈ Finset.Iic q, holeIneq i p j := by
      rw [heq, boxLo_le_iff]
      simp only [atMost_fst]
      refine ⟨fun v => ?_, by omega⟩
      split_ifs <;> omega
    have hsum := Derives.sum (fun i => holeIneq i p j) hmul (Finset.Iic q)
      (fun i hi => Derives.ax (cnfIneq_hole (hne i hi) j) (box_holeIneq i p j))
      (sum_nonpos_mem_Icc _ _ hmul.prop.2 (fun i _ => holeIneq_nonpos i p j) hfull)
    have hc : ceilDiv (r • atMost j r + ∑ i ∈ Finset.Iic q, holeIneq i p j).2 ((r : ℤ) + 1) =
        -1 := by
      rw [heq]
      have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
      exact ceilDiv_eq (by omega) (by show _ < -(2 * (r : ℤ) + 1); linarith)
        (by show -(2 * (r : ℤ) + 1) ≤ _; linarith)
    have hdiv := Derives.div ((r : ℤ) + 1) (atMost j (r + 1)).1 hsum (by omega)
      (fun v => by rw [heq]) (by rw [hc]; exact box_atMost j (r + 1))
    rw [hc] at hdiv
    refine Derives.mono (I := atMost j (r + 1)) hdiv (le_of_eq ?_)
    rw [Fin.card_Iic, hq]
    ring

theorem sum_pigeonIneq :
    pigeonIneq (0 : Fin (n + 1)) + ∑ i ∈ Finset.univ.erase 0, pigeonIneq i = boxHi n := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  refine Prod.ext ?_ ?_
  · funext v
    rw [Prod.fst_sum, Finset.sum_apply]
    simp [pigeonIneq_fst, boxHi]
  · rw [Prod.snd_sum]
    simp [pigeonIneq_snd, boxHi]

/-- The sum of all pigeon axioms, `∑ i j, x (i, j) ≥ n + 1`, with `2 n + 1` lines. -/
theorem derives_sum_pigeon : Derives (cnfIneq (php n)) (Box n) (boxHi n) (1 + n * (1 + 1)) := by
  have h := Derives.sum (fun i => pigeonIneq i)
    (Derives.ax (cnfIneq_pigeon (n := n) 0) (box_pigeonIneq 0)) (Finset.univ.erase 0)
    (fun i _ => Derives.ax (cnfIneq_pigeon i) (box_pigeonIneq i))
    (sum_nonneg_mem_Icc _ _ (box_pigeonIneq 0).1 (fun i _ => pigeonIneq_nonneg i)
      (le_of_eq sum_pigeonIneq))
  rw [sum_pigeonIneq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel] at h
  exact h

theorem sum_all : boxHi n + ∑ j : Fin n, atMost j n = bot := by
  refine Prod.ext ?_ ?_
  · funext v
    have hv : v.1.val ≤ n := Nat.lt_succ_iff.mp v.1.isLt
    rw [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply]
    simp [atMost_fst, boxHi, bot, hv]
  · rw [Prod.snd_add, Prod.snd_sum]
    simp [atMost_snd, boxHi, bot]

/-- **Step (b).** The line `0 ≥ 1` has a derivation from the pigeonhole inequalities with
`n ^ 3 + 3 n ^ 2 + 4 n + 1` lines, all of them in the box. -/
theorem derives_bot : Derives (cnfIneq (php n)) (Box n) bot
    (1 + n * (1 + 1) + n * (n ^ 2 + 3 * n + 1 + 1)) := by
  have hfull : boxLo n ≤ boxHi n + ∑ j : Fin n, atMost j n := by
    rw [sum_all, boxLo_le_iff]
    refine ⟨fun v => ?_, ?_⟩
    · show -((n : ℤ) + 1) ≤ 0
      omega
    · show -(2 * (n : ℤ) + 1) ≤ 1
      omega
  have h := Derives.sum (fun j => atMost j n) derives_sum_pigeon Finset.univ
    (fun j _ => derives_atMost j n le_rfl)
    (sum_nonpos_mem_Icc _ _ derives_sum_pigeon.prop.2 (fun j _ => atMost_nonpos j n) hfull)
  rw [sum_all, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **The pigeonhole principle has short cutting planes refutations.** For `n + 1` pigeons
and `n` holes there is a refutation with at most `n ^ 3 + 3 n ^ 2 + 4 n + 1` lines, in which
every coefficient has absolute value at most `n + 1` and every right side at most
`2 n + 1`. -/
theorem php_refutation (n : ℕ) : ∃ L : List (Ineq (Var n)), Refutes (php n) L ∧
    L.length ≤ n ^ 3 + 3 * n ^ 2 + 4 * n + 1 ∧
    ∀ I ∈ L, (∀ v, |I.1 v| ≤ (n : ℤ) + 1) ∧ |I.2| ≤ 2 * (n : ℤ) + 1 := by
  obtain ⟨L, hL, hP, hbot, hlen⟩ := (derives_bot (n := n)).exists
  refine ⟨L, ⟨hL, hbot⟩, hlen.trans (le_of_eq (by ring)), fun I hI => ?_⟩
  have h := box_iff.mp (hP I hI)
  refine ⟨fun v => abs_le.mpr ⟨(h.1 v).1, ?_⟩, abs_le.mpr ⟨h.2.1, ?_⟩⟩
  · have := (h.1 v).2
    omega
  · have := h.2.2
    omega

/-- The same with the bound `2 (n + 1) ^ 3` on the number of lines. -/
theorem php_refutation_cubic (n : ℕ) :
    ∃ L : List (Ineq (Var n)), Refutes (php n) L ∧ L.length ≤ 2 * (n + 1) ^ 3 := by
  obtain ⟨L, hL, hlen, -⟩ := php_refutation n
  refine ⟨L, hL, hlen.trans ?_⟩
  have h : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
  rw [h]
  omega

/-- Soundness applied to the refutation: the pigeonhole formula is unsatisfiable. This is
`Haken.php_unsat`, proved again through cutting planes. -/
theorem php_unsat_of_refutation (n : ℕ) : ¬ Satisfiable (php n) := by
  obtain ⟨L, hL, -⟩ := php_refutation n
  exact hL.unsat

/-- **Resolution versus cutting planes.** For the pigeonhole formula `php n` (`n + 1`
pigeons, `n` holes): resolution refutations exist and each of them has at least
`2 ^ (n / 90)` lines, while there is a cutting planes refutation with at most `2 (n + 1) ^ 3`
lines. -/
theorem php_separation (n : ℕ) :
    (∃ L : List (Clause (Var n)), ResLines (php n) L ∧ [] ∈ L) ∧
    (∀ L : List (Clause (Var n)), ResLines (php n) L → [] ∈ L → 2 ^ (n / 90) ≤ L.length) ∧
    ∃ L : List (Ineq (Var n)), Refutes (php n) L ∧ L.length ≤ 2 * (n + 1) ^ 3 :=
  ⟨php_refutable n, fun _ hL h0 => resolution_php_lower_bound n hL h0, php_refutation_cubic n⟩

end Pigeonhole

end PvsNP.CP
