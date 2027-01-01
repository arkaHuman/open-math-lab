import Mathlib
import PvsNP.ResWidth
import PvsNP.TseitinWidth
import PvsNP.ResWidthDag

/-!
# Sparse linear systems over `ZMod 2` that are hard for resolution

This file proves a lower bound for general (DAG-like) resolution that is exponential in the
size of the formula, for formulas whose clauses have at most `5` literals. The formulas are
systems of linear equations over `ZMod 2` with at most `5` variables in each equation (sparse
XOR systems, also called generalized Tseitin formulas). The systems are **not explicit**: their
existence is proved by counting.

## Setting

For an incidence structure `inc : W → Finset E` and `χ : W → ZMod 2`,
`PvsNP/TseitinWidth.lean` defines the formula `tseitin inc χ`. By `satCNF_tseitin` an assignment
`x` satisfies it exactly when `∑ e ∈ inc v, x e = χ v` for every `v`. Nothing in this requires
`inc` to come from a graph, so here `W` is read as the set of equations and `E` as the set of
variables. The width lower bound `not_resW_tseitin` of that file and the size lower bound
`tseitin_dag_lower_bound` of `PvsNP/ResWidthDag.lean` have hypotheses only on
`boundary inc S`, the set of variables that occur in exactly one equation of `S`. The
hypothesis that every variable occurs in exactly two equations is used there only for
unsatisfiability, and `exists_unsat_charge` replaces it here.

## Main results

* `exists_unsat_charge`: a system with more equations than variables is unsatisfiable for some
  right-hand side `χ`. So lower bounds that hold for every `χ` are not vacuous.
* `BoundaryExpander inc r c`: every set `S` of at most `r` equations has at least `c * |S|`
  boundary variables. `dag_lower_bound_of_expander`: if every equation has at most `Δ`
  variables, every DAG-like refutation of `tseitin inc χ` has at least
  `2 ^ ((c * (r / 2 + 1) - (Δ + 1)) ^ 2 / (16 * |E|))` lines.
* `two_mul_card_biUnion_le`, `boundaryExpander_of_nbhd`: if every nonempty set `S` of at most
  `r` equations involves at least `γ * |S|` variables, then `inc` is an
  `(r, 2 * γ - Δ)`-boundary expander.
* `card_bad_lt`, `exists_nbhd_expander`, `exists_boundaryExpander`: for `n ≥ 1` and
  `3000 * r ≤ n` there is a system of `n + 1` equations in `n` variables, at most `5` variables
  in each equation, that is an `(r, 1)`-boundary expander.
* `exists_hard_cnf`: for every `n ≥ 72000` there is an unsatisfiable CNF in `n` variables with
  at most `17 * n` clauses of at most `5` literals each, all of whose DAG-like resolution
  refutations have at least `2 ^ (n / 2304000000)` lines.
  `exists_cnf_exponential_in_size` states the bound in terms of the number of literal
  occurrences of the formula.

## The counting argument

A system of `m = n + 1` equations is a function `f : Fin m → Fin 5 → Fin n`: equation `v`
involves the variables `f v 0, …, f v 4`, with repetitions allowed. There are `n ^ (5 * m)`
systems. Call a system bad if some set `S` of `s` equations, `1 ≤ s ≤ r`, involves at most
`3 * s` variables, so that all its `5 * s` entries lie in a set `T` of `3 * s` variables. For
fixed `S` and `T` there are `(3 * s) ^ (5 * s) * n ^ (5 * (m - s))` such systems
(`card_confined`), so the number of bad systems is at most the sum over `s` of
`C(m, s) * C(n, 3 * s) * (3 * s) ^ (5 * s) * n ^ (5 * (m - s))` (`card_bad_le`). With
`C(a, b) * b ^ b ≤ (3 * a) ^ b` (`choose_mul_pow_self_le`, from `b ^ b ≤ 3 ^ b * b !`) and
`3000 * s ≤ n`, the term for `s` is at most `2 ^ (-s) * n ^ (5 * m)` (`term_bound`), so the
sum is less than `n ^ (5 * m)` and some system is not bad. In a system that is not bad, a set
`S` of at most `r` equations involves more than `3 * |S|` variables. A variable outside the
boundary occurs in at least two equations of `S`, and there are at most `5 * |S|` occurrences,
so the boundary has at least `2 * 3 * |S| - 5 * |S| = |S|` variables.

## What is not proved

* Only resolution is treated. Nothing is proved about stronger proof systems, and a lower
  bound for one proof system says nothing about NP versus coNP or about P versus NP.
* The family is not explicit. The incidence structure comes from a counting argument and the
  right-hand side from a cardinality argument; no algorithm producing the formulas is given,
  and no explicit expander graphs are constructed.
* The equations have at most `5` variables, not `3`: with `3` variables this simple union
  bound does not give boundary expansion with an integer factor.
* The constants (`3000`, `2304000000`) are far from optimal. For `n < 2304000000` the bound
  `2 ^ (n / 2304000000)` is the trivial bound `1`; the statement is about large `n`.
* No probability is used and nothing is claimed about how many systems are expanding, beyond
  the existence of one.
-/

namespace PvsNP.RandomXor

open PvsNP.SAT PvsNP.ResWidth PvsNP.TseitinFormula

section General

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-! ## Unsatisfiable right-hand sides exist -/

/-- **More equations than variables.** If a linear system over `ZMod 2` has more equations
than variables, then some right-hand side `χ` makes it unsatisfiable: the map sending an
assignment to its vector of parities is not onto. -/
theorem exists_unsat_charge (inc : W → Finset E) (h : Fintype.card E < Fintype.card W) :
    ∃ χ : W → ZMod 2, ¬ Satisfiable (tseitin inc χ) := by
  by_contra hcon
  have hsat : ∀ χ : W → ZMod 2, Satisfiable (tseitin inc χ) := fun χ =>
    by_contra fun h => hcon ⟨χ, h⟩
  have hsurj : Function.Surjective (fun (a : E → Bool) (v : W) => par a (inc v)) := by
    intro χ
    obtain ⟨a, ha⟩ := hsat χ
    exact ⟨a, funext ((satCNF_tseitin a).mp ha)⟩
  have hcard := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_bool] at hcard
  exact absurd (Nat.pow_lt_pow_right (by norm_num) h) (not_lt.mpr hcard)

/-! ## Expansion gives exponential size -/

/-- `inc` is an `(r, c)`-boundary expander: every set `S` of at most `r` equations has at least
`c * |S|` boundary variables, that is, variables that occur in exactly one equation of `S`. -/
def BoundaryExpander (inc : W → Finset E) (r c : ℕ) : Prop :=
  ∀ S : Finset W, S.card ≤ r → c * S.card ≤ (boundary inc S).card

/-- The clauses of a system whose equations have at most `Δ` variables have at most `Δ`
literals, as lists. -/
theorem length_le_of_mem_tseitin {inc : W → Finset E} {χ : W → ZMod 2} {Δ : ℕ}
    (hΔ : ∀ v, (inc v).card ≤ Δ) : ∀ c ∈ tseitin inc χ, c.length ≤ Δ := by
  intro c hc
  obtain ⟨v, T, -, -, rfl⟩ := mem_tseitin.mp hc
  simp only [forbid, List.length_map, Finset.length_toList]
  exact hΔ v

/-- The CNF of a system of `|W|` equations with at most `Δ` variables each has at most
`|W| * 2 ^ (Δ - 1)` clauses, each with at most `Δ` literals. -/
theorem tseitin_small {inc : W → Finset E} {χ : W → ZMod 2} {Δ : ℕ}
    (hΔ : ∀ v, (inc v).card ≤ Δ) :
    (tseitin inc χ).length ≤ Fintype.card W * 2 ^ (Δ - 1) ∧
      ∀ c ∈ tseitin inc χ, c.length ≤ Δ :=
  ⟨length_tseitin_le hΔ, length_le_of_mem_tseitin hΔ⟩

/-- **Expanding systems are hard for resolution.** Let every equation have at most `Δ`
variables and let `inc` be an `(r, c)`-boundary expander with `r ≥ 2` and `c ≥ 1`. Then, for
every right-hand side `χ`, every DAG-like resolution refutation of the system has at least
`2 ^ (D ^ 2 / (16 * N))` lines, where `D = c * (r / 2 + 1) - (Δ + 1)` and `N` is the number of
variables. -/
theorem dag_lower_bound_of_expander {inc : W → Finset E} {χ : W → ZMod 2} {Δ r c : ℕ}
    (hr : 2 ≤ r) (hc : 1 ≤ c) (hΔ : ∀ v, (inc v).card ≤ Δ) (hexp : BoundaryExpander inc r c)
    {L : List (Finset (Lit E))} (hL : Dag (tseitin inc χ) L) (h0 : ∅ ∈ L) :
    2 ^ ((c * (r / 2 + 1) - (Δ + 1)) ^ 2 / (16 * Fintype.card E)) ≤ L.length := by
  rcases Nat.eq_zero_or_pos (c * (r / 2 + 1) - (Δ + 1)) with hz | hpos
  · rw [hz, zero_pow two_ne_zero, Nat.zero_div, pow_zero]
    exact List.length_pos_of_mem h0
  · rw [sq]
    refine tseitin_dag_lower_bound (m := r / 2 + 1) (Δ := Δ) (by omega) hΔ
      (fun S hne hlt => ?_) (fun S hlo hhi => ?_) hL h0
    · have h1 := hexp S (by omega)
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le (Nat.mul_pos (by omega) hne.card_pos) h1
    · have h1 := hexp S (by omega)
      have h2 : c * (r / 2 + 1) ≤ c * S.card := Nat.mul_le_mul_left c hlo
      omega

omit [Fintype W] [DecidableEq W] in
/-- **Double counting.** Let `N(S)` be the set of variables of the equations in `S`. A variable
of `N(S)` outside the boundary occurs in at least two equations of `S`, so
`2 * |N(S)| ≤ (the total number of variables of the equations in S) + |boundary|`. -/
theorem two_mul_card_biUnion_le (inc : W → Finset E) (S : Finset W) :
    2 * (S.biUnion inc).card ≤ ∑ v ∈ S, (inc v).card + (boundary inc S).card := by
  have hdc : ∑ v ∈ S, (inc v).card =
      ∑ e ∈ S.biUnion inc, (S.filter fun v => e ∈ inc v).card := by
    have h1 : ∀ v ∈ S, (inc v).card = ∑ e ∈ S.biUnion inc, if e ∈ inc v then 1 else 0 := by
      intro v hv
      rw [← Finset.card_filter]
      congr 1
      ext e
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_biUnion.mpr ⟨v, hv, h⟩, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
  have hpt : ∀ e ∈ S.biUnion inc,
      2 ≤ (S.filter fun v => e ∈ inc v).card + if e ∈ boundary inc S then 1 else 0 := by
    intro e he
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp he
    have hpos : 0 < (S.filter fun v => e ∈ inc v).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hev⟩⟩
    by_cases hb : e ∈ boundary inc S
    · simp only [hb, ↓reduceIte]
      omega
    · simp only [hb, ↓reduceIte]
      have hne : (S.filter fun v => e ∈ inc v).card ≠ 1 := fun h =>
        hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← hdc, ← Finset.card_filter]
    at hsum
  have hle : ((S.biUnion inc).filter fun e => e ∈ boundary inc S).card ≤
      (boundary inc S).card :=
    Finset.card_le_card fun e he => (Finset.mem_filter.mp he).2
  omega

omit [Fintype W] [DecidableEq W] in
/-- **From neighbourhoods to boundaries.** If every equation has at most `Δ` variables and
every nonempty set `S` of at most `r` equations involves at least `γ * |S|` variables, then
`inc` is an `(r, 2 * γ - Δ)`-boundary expander. -/
theorem boundaryExpander_of_nbhd {inc : W → Finset E} {Δ γ r : ℕ} (hΔ : ∀ v, (inc v).card ≤ Δ)
    (h : ∀ S : Finset W, S.Nonempty → S.card ≤ r → γ * S.card ≤ (S.biUnion inc).card) :
    BoundaryExpander inc r (2 * γ - Δ) := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h1 := two_mul_card_biUnion_le inc S
    have h2 : ∑ v ∈ S, (inc v).card ≤ Δ * S.card := by
      rw [mul_comm, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ => hΔ v
    have h3 := h S hne hS
    have h4 : 2 * γ * S.card = 2 * (γ * S.card) := by ring
    rw [Nat.sub_mul]
    omega

end General

/-! ## Counting: expanding systems exist -/

section Counting

/-- The system of `m` equations in `n` variables whose equation `v` involves the variables
`f v 0, …, f v 4` (repetitions are allowed, so an equation has at most `5` variables). -/
def tupleInc {m n : ℕ} (f : Fin m → Fin 5 → Fin n) (v : Fin m) : Finset (Fin n) :=
  Finset.univ.image (f v)

/-- Every equation of `tupleInc f` has at most `5` variables. -/
theorem card_tupleInc_le {m n : ℕ} (f : Fin m → Fin 5 → Fin n) (v : Fin m) :
    (tupleInc f v).card ≤ 5 :=
  Finset.card_image_le.trans (by simp)

/-- The systems all of whose equations in `S` only involve variables of `T`. -/
def confined {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    Finset (Fin m → Fin 5 → Fin n) :=
  Fintype.piFinset fun v => if v ∈ S then Fintype.piFinset (fun _ : Fin 5 => T) else Finset.univ

/-- Membership in `confined S T`. -/
theorem mem_confined {m n : ℕ} {S : Finset (Fin m)} {T : Finset (Fin n)}
    {f : Fin m → Fin 5 → Fin n} : f ∈ confined S T ↔ ∀ v ∈ S, ∀ i, f v i ∈ T := by
  simp only [confined, Fintype.mem_piFinset]
  constructor
  · intro h v hv i
    have hv' := h v
    simp only [hv, ↓reduceIte, Fintype.mem_piFinset] at hv'
    exact hv' i
  · intro h v
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, Fintype.mem_piFinset]
      exact h v hv
    · simp only [hv, ↓reduceIte]
      exact Finset.mem_univ _

/-- There are `|T| ^ (5 * |S|) * n ^ (5 * (m - |S|))` systems confined to `T` on `S`. -/
theorem card_confined {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    (confined S T).card = (T.card ^ 5) ^ S.card * (n ^ 5) ^ (m - S.card) := by
  unfold confined
  rw [Fintype.card_piFinset]
  have h : ∀ v : Fin m, (if v ∈ S then Fintype.piFinset (fun _ : Fin 5 => T)
      else (Finset.univ : Finset (Fin 5 → Fin n))).card = if v ∈ S then T.card ^ 5 else n ^ 5 := by
    intro v
    split_ifs
    · rw [Fintype.card_piFinset_const]
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hc : (Finset.univ.filter fun v : Fin m => v ∉ S) = Sᶜ := by
    ext v
    simp
  rw [Finset.prod_congr rfl fun v _ => h v, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, hc, Finset.card_compl,
    Fintype.card_fin]

/-- The bad systems: those with a set `S` of at least `1` and at most `r` equations that
involve at most `3 * |S|` variables in total. -/
def bad (m n r : ℕ) : Finset (Fin m → Fin 5 → Fin n) :=
  (Finset.Icc 1 r).biUnion fun s => (Finset.powersetCard s Finset.univ).biUnion fun S =>
    (Finset.powersetCard (3 * s) Finset.univ).biUnion fun T => confined S T

/-- A system is bad if some set `S` of `1` to `r` equations is confined to a set `T` of
`3 * |S|` variables. -/
theorem mem_bad {m n r : ℕ} {f : Fin m → Fin 5 → Fin n} :
    f ∈ bad m n r ↔ ∃ S : Finset (Fin m), ∃ T : Finset (Fin n),
      1 ≤ S.card ∧ S.card ≤ r ∧ T.card = 3 * S.card ∧ ∀ v ∈ S, ∀ i, f v i ∈ T := by
  simp only [bad, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, mem_confined]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, S, rfl, T, hT, h⟩
    exact ⟨S, T, h1, h2, hT, h⟩
  · rintro ⟨S, T, h1, h2, hT, h⟩
    exact ⟨S.card, ⟨h1, h2⟩, S, rfl, T, hT, h⟩

/-- **The union bound.** The number of bad systems is at most the sum over `s` of
(the number of sets `S` of `s` equations) times (the number of sets `T` of `3 * s` variables)
times (the number of systems confined to `T` on `S`). -/
theorem card_bad_le (m n r : ℕ) : (bad m n r).card ≤ ∑ s ∈ Finset.Icc 1 r,
    m.choose s * (n.choose (3 * s) * (((3 * s) ^ 5) ^ s * (n ^ 5) ^ (m - s))) := by
  unfold bad
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
  refine Finset.card_biUnion_le.trans ?_
  have h1 : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
      ((Finset.powersetCard (3 * s) (Finset.univ : Finset (Fin n))).biUnion
        fun T => confined S T).card ≤
        n.choose (3 * s) * (((3 * s) ^ 5) ^ s * (n ^ 5) ^ (m - s)) := by
    intro S hS
    have hSc := (Finset.mem_powersetCard.mp hS).2
    refine Finset.card_biUnion_le.trans ?_
    have h2 : ∀ T ∈ Finset.powersetCard (3 * s) (Finset.univ : Finset (Fin n)),
        (confined S T).card = ((3 * s) ^ 5) ^ s * (n ^ 5) ^ (m - s) := by
      intro T hT
      rw [card_confined, (Finset.mem_powersetCard.mp hT).2, hSc]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-! ### The arithmetic of the union bound -/

/-- A weak form of Stirling's bound: `s ^ s ≤ 3 ^ s * s !`, from `s ^ s / s ! ≤ exp s`. -/
theorem pow_self_le (s : ℕ) : s ^ s ≤ 3 ^ s * s.factorial := by
  have h1 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 1))
    exact Finset.single_le_sum (f := fun i => (s : ℝ) ^ i / i.factorial)
      (fun i _ => by positivity) (Finset.self_mem_range_succ s)
  have h2 : Real.exp s ≤ 3 ^ s := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le s
  have hpos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have h3 : (s : ℝ) ^ s ≤ 3 ^ s * s.factorial := by
    rw [div_le_iff₀ hpos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos.le)
  exact_mod_cast h3

/-- The binomial bound `C(m, s) ≤ (3 * m / s) ^ s`, without division. -/
theorem choose_mul_pow_self_le (m s : ℕ) : m.choose s * s ^ s ≤ (3 * m) ^ s := by
  have h1 : s.factorial * m.choose s ≤ m ^ s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m s
  calc m.choose s * s ^ s ≤ m.choose s * (3 ^ s * s.factorial) :=
      Nat.mul_le_mul_left _ (pow_self_le s)
    _ = 3 ^ s * (s.factorial * m.choose s) := by ring
    _ ≤ 3 ^ s * m ^ s := Nat.mul_le_mul_left _ h1
    _ = (3 * m) ^ s := (mul_pow 3 m s).symm

/-- **One term of the union bound.** With `n + 1` equations in `n` variables and
`3000 * s ≤ n`, the term for sets of `s` equations is at most `2 ^ (-s)` times the number of
all systems. -/
theorem term_bound {n s : ℕ} (hs : 1 ≤ s) (hn : 3000 * s ≤ n) :
    2 ^ s * ((n + 1).choose s * (n.choose (3 * s) *
      (((3 * s) ^ 5) ^ s * (n ^ 5) ^ (n + 1 - s)))) ≤ (n ^ 5) ^ (n + 1) := by
  have hA := choose_mul_pow_self_le (n + 1) s
  have hB := choose_mul_pow_self_le n (3 * s)
  have hbase : 2 * (3 * (n + 1)) * (3 * n) ^ 3 * (3 * s) ^ 5 ≤ n ^ 5 * s * (3 * s) ^ 3 := by
    have h1 : 1458 * ((n + 1) * s) ≤ n * n :=
      calc 1458 * ((n + 1) * s) ≤ 1458 * (2 * n * s) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s (by omega))
        _ = n * (2916 * s) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
    calc 2 * (3 * (n + 1)) * (3 * n) ^ 3 * (3 * s) ^ 5
        = 1458 * ((n + 1) * s) * (27 * n ^ 3 * s ^ 4) := by ring
      _ ≤ n * n * (27 * n ^ 3 * s ^ 4) := Nat.mul_le_mul_right _ h1
      _ = n ^ 5 * s * (3 * s) ^ 3 := by ring
  have hP : 0 < s ^ s * (3 * s) ^ (3 * s) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hP
  have hsplit : (n ^ 5) ^ (n + 1) = (n ^ 5) ^ s * (n ^ 5) ^ (n + 1 - s) := by
    rw [← pow_add]
    congr 1
    omega
  calc s ^ s * (3 * s) ^ (3 * s) * (2 ^ s * ((n + 1).choose s * (n.choose (3 * s) *
        (((3 * s) ^ 5) ^ s * (n ^ 5) ^ (n + 1 - s)))))
      = 2 ^ s * ((n + 1).choose s * s ^ s) * (n.choose (3 * s) * (3 * s) ^ (3 * s)) *
        ((3 * s) ^ 5) ^ s * (n ^ 5) ^ (n + 1 - s) := by ring
    _ ≤ 2 ^ s * (3 * (n + 1)) ^ s * (3 * n) ^ (3 * s) * ((3 * s) ^ 5) ^ s *
        (n ^ 5) ^ (n + 1 - s) := by gcongr
    _ = (2 * (3 * (n + 1)) * (3 * n) ^ 3 * (3 * s) ^ 5) ^ s * (n ^ 5) ^ (n + 1 - s) := by
      rw [pow_mul (3 * n) 3 s, mul_pow (2 * (3 * (n + 1)) * (3 * n) ^ 3) ((3 * s) ^ 5) s,
        mul_pow (2 * (3 * (n + 1))) ((3 * n) ^ 3) s, mul_pow 2 (3 * (n + 1)) s]
    _ ≤ (n ^ 5 * s * (3 * s) ^ 3) ^ s * (n ^ 5) ^ (n + 1 - s) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase s)
    _ = s ^ s * (3 * s) ^ (3 * s) * (n ^ 5) ^ (n + 1) := by
      rw [hsplit, mul_pow, mul_pow, ← pow_mul (3 * s) 3 s]
      ring

/-- If the `s`-th term is at most `2 ^ (-s) * M` for `s = 1, …, r`, the sum of the terms is
less than `M`. -/
theorem sum_Icc_lt_of_two_pow_mul_le {t : ℕ → ℕ} {M : ℕ} (hM : 0 < M) (r : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ r → 2 ^ s * t s ≤ M) : ∑ s ∈ Finset.Icc 1 r, t s < M := by
  have key : ∀ r, (∀ s, 1 ≤ s → s ≤ r → 2 ^ s * t s ≤ M) →
      2 ^ r * (∑ s ∈ Finset.Icc 1 r, t s) + M ≤ 2 ^ r * M := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro h
      have ih' := ih fun s h1 h2 => h s h1 (by omega)
      have hlast := h (r + 1) (by omega) le_rfl
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [pow_succ] at hlast ⊢
      nlinarith [ih', hlast]
  have hk := key r h
  by_contra hcon
  rw [not_lt] at hcon
  have h2 := Nat.mul_le_mul_left (2 ^ r) hcon
  omega

/-- **Fewer bad systems than systems.** With `n + 1` equations in `n ≥ 1` variables and
`3000 * r ≤ n`, the bad systems are fewer than all `n ^ (5 * (n + 1))` systems. -/
theorem card_bad_lt {n r : ℕ} (hn : 0 < n) (hr : 3000 * r ≤ n) :
    (bad (n + 1) n r).card < (n ^ 5) ^ (n + 1) :=
  lt_of_le_of_lt (card_bad_le _ _ _)
    (sum_Icc_lt_of_two_pow_mul_le (by positivity) r fun _ h1 h2 => term_bound h1 (by omega))

/-- Some system is not bad. -/
theorem exists_notMem_bad {n r : ℕ} (hn : 0 < n) (hr : 3000 * r ≤ n) :
    ∃ f : Fin (n + 1) → Fin 5 → Fin n, f ∉ bad (n + 1) n r := by
  by_contra hcon
  have hall : ∀ f : Fin (n + 1) → Fin 5 → Fin n, f ∈ bad (n + 1) n r := fun f =>
    by_contra fun h => hcon ⟨f, h⟩
  have h1 : bad (n + 1) n r = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  have h2 := card_bad_lt hn hr
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at h2
  exact lt_irrefl _ h2

/-- **Neighbourhood expanders exist.** For `n ≥ 1` and `3000 * r ≤ n` there is a system of
`n + 1` equations in `n` variables, each with at most `5` variables, in which every nonempty
set `S` of at most `r` equations involves more than `3 * |S|` variables. -/
theorem exists_nbhd_expander {n r : ℕ} (hn : 0 < n) (hr : 3000 * r ≤ n) :
    ∃ f : Fin (n + 1) → Fin 5 → Fin n, ∀ S : Finset (Fin (n + 1)), S.Nonempty → S.card ≤ r →
      3 * S.card < (S.biUnion (tupleInc f)).card := by
  obtain ⟨f, hf⟩ := exists_notMem_bad hn hr
  refine ⟨f, fun S hne hS => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨T, hsub, -, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (S.biUnion (tupleInc f))) hcon
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  refine hf (mem_bad.mpr ⟨S, T, hne.card_pos, hS, hT, fun v hv i => hsub ?_⟩)
  exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- **Boundary expanders exist.** For `n ≥ 1` and `3000 * r ≤ n` there is a system of `n + 1`
equations in `n` variables, each with at most `5` variables, that is an `(r, 1)`-boundary
expander. The system is not explicit: its existence is proved by counting. -/
theorem exists_boundaryExpander {n r : ℕ} (hn : 0 < n) (hr : 3000 * r ≤ n) :
    ∃ inc : Fin (n + 1) → Finset (Fin n), (∀ v, (inc v).card ≤ 5) ∧
      BoundaryExpander inc r 1 := by
  obtain ⟨f, hf⟩ := exists_nbhd_expander hn hr
  exact ⟨tupleInc f, card_tupleInc_le f,
    boundaryExpander_of_nbhd (Δ := 5) (γ := 3) (card_tupleInc_le f)
      fun S hne hS => (hf S hne hS).le⟩

end Counting

/-! ## Formulas of linear size that need exponentially long refutations -/

section Hard

/-- **Hard formulas, with the expansion radius as a parameter.** For `r ≥ 2` and
`3000 * r ≤ n` there is an unsatisfiable CNF in `n` variables with at most `16 * (n + 1)`
clauses, each with at most `5` literals, all of whose DAG-like resolution refutations have at
least `2 ^ ((r / 2 - 5) ^ 2 / (16 * n))` lines. -/
theorem exists_hard_cnf_param {n r : ℕ} (hr2 : 2 ≤ r) (hr : 3000 * r ≤ n) :
    ∃ φ : CNF (Fin n), φ.length ≤ 16 * (n + 1) ∧ (∀ c ∈ φ, c.length ≤ 5) ∧ ¬ Satisfiable φ ∧
      ∀ L : List (Finset (Lit (Fin n))), Dag φ L → ∅ ∈ L →
        2 ^ ((r / 2 - 5) ^ 2 / (16 * n)) ≤ L.length := by
  obtain ⟨inc, hΔ, hexp⟩ := exists_boundaryExpander (n := n) (r := r) (by omega) hr
  obtain ⟨χ, hunsat⟩ := exists_unsat_charge inc (by simp)
  refine ⟨tseitin inc χ, ?_, length_le_of_mem_tseitin hΔ, hunsat, fun L hL h0 => ?_⟩
  · have h := length_tseitin_le (χ := χ) hΔ
    rw [Fintype.card_fin] at h
    have e : (2 : ℕ) ^ (5 - 1) = 16 := by norm_num
    rw [e] at h
    omega
  · have h := dag_lower_bound_of_expander (χ := χ) hr2 le_rfl hΔ hexp hL h0
    rw [Fintype.card_fin] at h
    have e : 1 * (r / 2 + 1) - (5 + 1) = r / 2 - 5 := by omega
    rw [e] at h
    exact h

/-- **Resolution lower bound exponential in the size of the formula.** For every `n ≥ 72000`
there is an unsatisfiable CNF in `n` variables with at most `17 * n` clauses, each with at most
`5` literals, all of whose DAG-like resolution refutations have at least
`2 ^ (n / 2304000000)` lines. The formula is a system of `n + 1` linear equations over
`ZMod 2` with at most `5` variables each. It is not explicit: the system is obtained by
counting, and its right-hand side by a cardinality argument. -/
theorem exists_hard_cnf {n : ℕ} (hn : 72000 ≤ n) :
    ∃ φ : CNF (Fin n), φ.length ≤ 17 * n ∧ (∀ c ∈ φ, c.length ≤ 5) ∧ ¬ Satisfiable φ ∧
      ∀ L : List (Finset (Lit (Fin n))), Dag φ L → ∅ ∈ L →
        2 ^ (n / 2304000000) ≤ L.length := by
  obtain ⟨φ, hlen, hw, hunsat, hlow⟩ :=
    exists_hard_cnf_param (n := n) (r := n / 3000) (by omega) (Nat.mul_div_le n 3000)
  refine ⟨φ, by omega, hw, hunsat, fun L hL h0 =>
    le_trans (Nat.pow_le_pow_right two_pos ?_) (hlow L hL h0)⟩
  obtain ⟨k, hk⟩ : ∃ k, k = n / 12000 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n / 2304000000 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = n / 3000 / 2 - 5 := ⟨_, rfl⟩
  rw [← hq, ← hD, Nat.le_div_iff_mul_le (by omega)]
  have hq1 : 192000 * q ≤ k := by omega
  have hn1 : n ≤ 12000 * (k + 1) := by omega
  have hD1 : k + 1 ≤ D := by omega
  calc q * (16 * n) ≤ q * (16 * (12000 * (k + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn1)
    _ = 192000 * q * (k + 1) := by ring
    _ ≤ k * (k + 1) := Nat.mul_le_mul_right _ hq1
    _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
    _ ≤ D * D := Nat.mul_le_mul hD1 hD1
    _ = D ^ 2 := (sq D).symm

/-- The same family, with the lower bound stated for the least number of lines of a
refutation; a refutation exists because the formula is unsatisfiable. -/
theorem exists_hard_cnf_minDagSize {n : ℕ} (hn : 72000 ≤ n) :
    ∃ φ : CNF (Fin n), φ.length ≤ 17 * n ∧ (∀ c ∈ φ, c.length ≤ 5) ∧
      (∃ s, DagRefutes φ s) ∧ 2 ^ (n / 2304000000) ≤ minDagSize φ := by
  obtain ⟨φ, hlen, hw, hunsat, hlow⟩ := exists_hard_cnf hn
  obtain ⟨L, hL, h0, hle⟩ := dagRefutes_minDagSize hunsat
  exact ⟨φ, hlen, hw, (unsat_iff_exists_dagRefutes φ).mp hunsat, (hlow L hL h0).trans hle⟩

/-- **Exponential in the size of the formula, literally.** For every `n ≥ 72000` there is an
unsatisfiable CNF with clauses of at most `5` literals such that every DAG-like resolution
refutation has at least `2 ^ (N / 195840000000)` lines, where `N` is the total number of
literal occurrences in the formula. -/
theorem exists_cnf_exponential_in_size {n : ℕ} (hn : 72000 ≤ n) :
    ∃ φ : CNF (Fin n), (∀ c ∈ φ, c.length ≤ 5) ∧ ¬ Satisfiable φ ∧
      ∀ L : List (Finset (Lit (Fin n))), Dag φ L → ∅ ∈ L →
        2 ^ ((φ.map List.length).sum / 195840000000) ≤ L.length := by
  obtain ⟨φ, hlen, hw, hunsat, hlow⟩ := exists_hard_cnf hn
  refine ⟨φ, hw, hunsat, fun L hL h0 =>
    le_trans (Nat.pow_le_pow_right two_pos ?_) (hlow L hL h0)⟩
  have hsize : (φ.map List.length).sum ≤ (φ.map List.length).length • 5 :=
    List.sum_le_length_nsmul _ _ fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hw c hc
  rw [List.length_map, smul_eq_mul] at hsize
  omega

end Hard

end PvsNP.RandomXor
