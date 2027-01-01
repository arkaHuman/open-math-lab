import Mathlib
import PvsNP.CSP

/-!
# The Paturi–Pudlák–Zane satisfiability coding lemma

This file formalizes the coding argument of Paturi, Pudlák and Zane ("Satisfiability coding
lemma", 1997) for CNF formulas `φ` on the variables `Fin n` whose clauses have at most `k`
literals, and its two classical consequences: the bound on the number of isolated solutions
of a `k`-CNF, and a lower bound for depth-3 circuits with bottom fan-in `k` that compute
parity.

## What is proved

* **Critical clauses** (`exists_critical`, `critical_iff`, `Critical.eq_of_sat`). If `x`
  satisfies `φ` and `x` with bit `i` flipped does not, some clause of `φ` is critical for `i`
  at `x`: the literal of `i` is the only literal of the clause that `x` satisfies.
* **The coding lemma, counting form** (`card_isoDirs_mul_factorial_le`, `coding_lemma`). An
  ordering is a permutation `π`, where `π j` is the time at which the variable `j` is
  processed. The variable `i` is `Forced` at `x` under `π` if a critical clause for `i` at
  `x` has all its other variables before `i`. If `x` is isolated in `j` directions, the
  average over all `n!` orderings of the number of forced variables is at least `j / k`:
  `j * n! ≤ k * ∑ π, #(forcedSet φ π x)`. For an isolated solution `j = n`.
* **The code** (`encode`, `decode`, `decode_encode`, `encode_prefix_free`, `length_encode`,
  `sum_length_encode_mul_add_le`). The code word of `x` lists the bits of the variables that
  are not forced, in the order `π`; it has `n - #(forcedSet φ π x)` bits. The decoder
  processes the variables in the same order and uses unit propagation on `φ` to fill in the
  forced ones. It recovers every solution from its code word, also when further bits follow
  the code word, so the code is prefix-free on the solutions of `φ`. For a solution of a
  `k`-CNF that is isolated in `j` directions the average length of the code word over all
  orderings is at most `n - j / k`.
* **Kraft's inequality for this code** (`kraft`, `kraft_encode`). For every ordering `π`,
  `∑ x ∈ solutions φ, 2 ^ #(forcedSet φ π x) ≤ 2 ^ n`.
* **The bound on isolated solutions** (`card_isolatedSolutions_pow_le`,
  `card_isolatedSolutions_le_rpow`, and the general forms `card_isolatedIn_pow_mul_le`,
  `card_isolatedIn_le_rpow`). A `k`-CNF with `k ≥ 1` has at most `2 ^ (n - n / k)` isolated
  solutions: `#(isolatedSolutions φ) ^ k ≤ 2 ^ (n * (k - 1))`. More generally it has at most
  `2 ^ (n - j / k)` solutions that are isolated in at least `j` directions.
* **Depth-3 lower bound for parity** (`parity_depth3`, `parity_depth3_rpow`,
  `evenParity_depth3`). If parity on `n ≥ 1` bits is an OR of `s` CNFs of width at most `k`,
  then `2 ^ n ≤ (2 * s) ^ k`, that is `s ≥ 2 ^ (n / k - 1)`. The same holds for the
  complement of parity.
* **The bounds are attained** when `k` divides `n` (`card_isolatedSolutions_attained`,
  `parity_depth3_attained_of_dvd`; for `k = n` also `card_isolatedSolutions_parityCNF`,
  `parity_depth3_attained`). These also show that the hypotheses of the theorems can be met.

## Idea of the proofs

A fixed element of a set of at most `k` variables comes last in at least a `1 / k` fraction
of the orderings (`factorial_le_card_last`); double counting gives the counting form. Two
different solutions first differ, in the order `π`, at a variable that is forced for neither
of them (`not_forced_of_agree`), so the sets of assignments that agree with a solution on
its non-forced variables are pairwise disjoint; their sizes are `2 ^ (forced)`, which gives
Kraft's inequality. Summing Kraft's inequality over all orderings and applying Jensen's
inequality for `t ↦ 2 ^ t` (`card_mul_two_rpow_le`) to each solution gives the bound. A CNF
that accepts only inputs of odd parity has only isolated solutions, and half of all inputs
have odd parity; this gives the depth-3 bound.

## What is not proved

These are bounds for `k`-CNFs and for depth-3 circuits with bounded bottom fan-in only. A
depth-3 circuit is given directly as a family of `s` CNFs of width at most `k` whose OR is
taken, and the bound is on the top fan-in `s`; there is no general circuit model here, and
the De Morgan translation to AND ∘ OR ∘ AND circuits is not formalized. Nothing is proved
about circuits of larger depth or with unbounded bottom fan-in. The PPZ satisfiability
algorithm and the analysis of its running time are not formalized. The file says nothing
about P versus NP.
-/

namespace PvsNP.PPZ

open PvsNP.SAT Finset

variable {n : ℕ}

/-! ## Flipping a bit, isolated solutions, critical clauses -/

/-- Whether an assignment satisfies a clause can be decided. -/
scoped instance (x : Fin n → Bool) (c : Clause (Fin n)) : Decidable (satClause x c) := by
  unfold satClause
  infer_instance

/-- Whether an assignment satisfies a CNF can be decided. -/
scoped instance (x : Fin n → Bool) (φ : CNF (Fin n)) : Decidable (satCNF x φ) := by
  unfold satCNF
  infer_instance

/-- The assignment `x` with bit `i` flipped. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

@[simp] theorem flip_same (x : Fin n → Bool) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

theorem flip_of_ne (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, Function.update_of_ne h]

theorem flip_flip (x : Fin n → Bool) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · rw [flip_of_ne _ h, flip_of_ne _ h]

/-- `x` is an isolated solution of `φ`: it satisfies `φ`, and flipping any one bit gives an
assignment that does not. -/
def Isolated (φ : CNF (Fin n)) (x : Fin n → Bool) : Prop :=
  satCNF x φ ∧ ∀ i, ¬ satCNF (flip x i) φ

instance (φ : CNF (Fin n)) (x : Fin n → Bool) : Decidable (Isolated φ x) := by
  unfold Isolated
  infer_instance

/-- `c` is a critical clause for the variable `i` at `x`: it contains the literal `(i, x i)`,
which `x` satisfies, and every other literal of `c` is on another variable and false under `x`. -/
def Critical (x : Fin n → Bool) (i : Fin n) (c : Clause (Fin n)) : Prop :=
  (i, x i) ∈ c ∧ ∀ l ∈ c, l ≠ (i, x i) → l.1 ≠ i ∧ x l.1 ≠ l.2

instance (x : Fin n → Bool) (i : Fin n) (c : Clause (Fin n)) : Decidable (Critical x i c) := by
  unfold Critical
  infer_instance

/-- In a critical clause for `i` at `x`, the literal `(i, x i)` is the only one `x` satisfies. -/
theorem Critical.eq_of_sat {x : Fin n → Bool} {i : Fin n} {c : Clause (Fin n)}
    (h : Critical x i c) {l : Lit (Fin n)} (hl : l ∈ c) (hs : x l.1 = l.2) : l = (i, x i) := by
  by_contra hne
  exact (h.2 l hl hne).2 hs

/-- A clause is critical for `i` at `x` exactly when `x` satisfies it and `x` with bit `i`
flipped does not. -/
theorem critical_iff (x : Fin n → Bool) (i : Fin n) (c : Clause (Fin n)) :
    Critical x i c ↔ satClause x c ∧ ¬ satClause (flip x i) c := by
  constructor
  · rintro ⟨hmem, hrest⟩
    refine ⟨⟨(i, x i), hmem, rfl⟩, ?_⟩
    rintro ⟨l, hl, hsat⟩
    by_cases hli : l = (i, x i)
    · subst hli
      simp at hsat
    · obtain ⟨h1, h2⟩ := hrest l hl hli
      rw [flip_of_ne _ h1] at hsat
      exact h2 hsat
  · rintro ⟨⟨l, hl, hsat⟩, hflip⟩
    have key : ∀ l' ∈ c, l'.1 ≠ i → x l'.1 ≠ l'.2 := by
      intro l' hl' hne hs
      exact hflip ⟨l', hl', by rw [flip_of_ne _ hne]; exact hs⟩
    have hl1 : l.1 = i := by
      by_contra hne
      exact key l hl hne hsat
    have hleq : l = (i, x i) := by
      rw [← hl1, hsat]
    refine ⟨hleq ▸ hl, fun l' hl' hne' => ?_⟩
    have h1 : l'.1 ≠ i := by
      intro h1
      apply hflip
      refine ⟨l', hl', ?_⟩
      rw [h1, flip_same]
      have h2 : l'.2 ≠ x i := by
        intro h2
        exact hne' (Prod.ext h1 h2)
      cases hb : l'.2 <;> cases hxi : x i <;> simp_all
    exact ⟨h1, key l' hl' h1⟩

/-- **Critical clauses.** If `x` satisfies `φ` and flipping bit `i` gives an assignment that
does not, then `φ` has a critical clause for `i` at `x`. -/
theorem exists_critical {φ : CNF (Fin n)} {x : Fin n → Bool} {i : Fin n}
    (hx : satCNF x φ) (hi : ¬ satCNF (flip x i) φ) : ∃ c ∈ φ, Critical x i c := by
  unfold satCNF at hi
  push Not at hi
  obtain ⟨c, hc, hnc⟩ := hi
  exact ⟨c, hc, (critical_iff x i c).mpr ⟨hx c hc, hnc⟩⟩

/-! ## Orderings and forced variables -/

/-- The variable `i` is forced at `x` under the ordering `π` (where `π j` is the time at which
the variable `j` is processed): some critical clause of `φ` for `i` at `x` has all its other
variables processed before `i`. -/
def Forced (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (i : Fin n) : Prop :=
  ∃ c ∈ φ, Critical x i c ∧ ∀ l ∈ c, l.1 ≠ i → π l.1 < π i

instance (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    Decidable (Forced φ π x i) := by
  unfold Forced
  infer_instance

/-- The satisfying assignments of `φ`. -/
def solutions (φ : CNF (Fin n)) : Finset (Fin n → Bool) :=
  univ.filter fun x => satCNF x φ

/-- The directions in which `x` is isolated: flipping the bit falsifies `φ`. -/
def isoDirs (φ : CNF (Fin n)) (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => ¬ satCNF (flip x i) φ

/-- The variables that are forced at `x` under the ordering `π`. -/
def forcedSet (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    Finset (Fin n) :=
  univ.filter fun i => Forced φ π x i

/-- The orderings under which the variable `i` is forced at `x`. -/
def forcedPerms (φ : CNF (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π => Forced φ π x i

/-- The solutions of `φ` that are isolated in at least `j` directions. -/
def isolatedIn (φ : CNF (Fin n)) (j : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun x => satCNF x φ ∧ j ≤ #(isoDirs φ x)

/-- The isolated solutions of `φ`. -/
def isolatedSolutions (φ : CNF (Fin n)) : Finset (Fin n → Bool) :=
  univ.filter fun x => Isolated φ x

@[simp] theorem mem_solutions {φ : CNF (Fin n)} {x : Fin n → Bool} :
    x ∈ solutions φ ↔ satCNF x φ := by
  simp [solutions]

@[simp] theorem mem_isoDirs {φ : CNF (Fin n)} {x : Fin n → Bool} {i : Fin n} :
    i ∈ isoDirs φ x ↔ ¬ satCNF (flip x i) φ := by
  simp [isoDirs]

@[simp] theorem mem_forcedSet {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x : Fin n → Bool}
    {i : Fin n} : i ∈ forcedSet φ π x ↔ Forced φ π x i := by
  simp [forcedSet]

@[simp] theorem mem_forcedPerms {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x : Fin n → Bool}
    {i : Fin n} : π ∈ forcedPerms φ x i ↔ Forced φ π x i := by
  simp [forcedPerms]

@[simp] theorem mem_isolatedIn {φ : CNF (Fin n)} {j : ℕ} {x : Fin n → Bool} :
    x ∈ isolatedIn φ j ↔ satCNF x φ ∧ j ≤ #(isoDirs φ x) := by
  simp [isolatedIn]

@[simp] theorem mem_isolatedSolutions {φ : CNF (Fin n)} {x : Fin n → Bool} :
    x ∈ isolatedSolutions φ ↔ Isolated φ x := by
  simp [isolatedSolutions]

/-! ## The coding lemma, counting form -/

/-- Among all orderings, a fixed element `i` of a set `T` of variables comes last in `T` in at
least a `1 / #T` fraction. -/
theorem factorial_le_card_last (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) :
    n.factorial ≤ #T * #{π : Equiv.Perm (Fin n) | ∀ j ∈ T, π j ≤ π i} := by
  classical
  set A : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun t => univ.filter fun π => ∀ j ∈ T, π j ≤ π t with hA
  have hcover : (univ : Finset (Equiv.Perm (Fin n))) ⊆ T.biUnion A := by
    intro π _
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T π ⟨i, hi⟩
    exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨mem_univ _, hmax⟩⟩
  have hle : ∀ t ∈ T, #(A t) ≤ #(A i) := by
    intro t ht
    refine card_le_card_of_injOn (fun π => π * Equiv.swap t i) ?_ ?_
    · intro π hπ
      have hπ' : ∀ j ∈ T, π j ≤ π t := (mem_filter.mp hπ).2
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
      change π (Equiv.swap t i j) ≤ π (Equiv.swap t i i)
      rw [Equiv.swap_apply_right]
      apply hπ'
      by_cases h1 : j = t
      · rw [h1, Equiv.swap_apply_left]
        exact hi
      · by_cases h2 : j = i
        · rw [h2, Equiv.swap_apply_right]
          exact ht
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hj
    · intro π _ π' _ h
      exact mul_right_cancel h
  calc n.factorial = #(univ : Finset (Equiv.Perm (Fin n))) := by
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ #(T.biUnion A) := card_le_card hcover
    _ ≤ ∑ t ∈ T, #(A t) := card_biUnion_le
    _ ≤ #T • #(A i) := sum_le_card_nsmul _ _ _ hle
    _ = #T * #(A i) := smul_eq_mul _ _

/-- If `x` is a solution of a `k`-CNF that is isolated in direction `i`, then `i` is forced at
`x` under at least a `1 / k` fraction of the orderings. -/
theorem factorial_le_card_forcedPerms {φ : CNF (Fin n)} {k : ℕ} (hw : ∀ c ∈ φ, c.length ≤ k)
    {x : Fin n → Bool} {i : Fin n} (hx : satCNF x φ) (hi : ¬ satCNF (flip x i) φ) :
    n.factorial ≤ k * #(forcedPerms φ x i) := by
  classical
  obtain ⟨c, hc, hcrit⟩ := exists_critical hx hi
  set T : Finset (Fin n) := (c.map Prod.fst).toFinset with hT
  have hiT : i ∈ T := by
    rw [hT, List.mem_toFinset]
    exact List.mem_map.mpr ⟨(i, x i), hcrit.1, rfl⟩
  have hTk : #T ≤ k := by
    calc #T ≤ (c.map Prod.fst).length := List.toFinset_card_le _
      _ = c.length := List.length_map _
      _ ≤ k := hw c hc
  have hsub : ({π : Equiv.Perm (Fin n) | ∀ j ∈ T, π j ≤ π i} : Finset _) ⊆
      forcedPerms φ x i := by
    intro π hπ
    have hπ' : ∀ j ∈ T, π j ≤ π i := (mem_filter.mp hπ).2
    refine mem_forcedPerms.mpr ⟨c, hc, hcrit, fun l hl hne => ?_⟩
    have hlT : l.1 ∈ T := by
      rw [hT, List.mem_toFinset]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    exact lt_of_le_of_ne (hπ' _ hlT) fun h => hne (π.injective h)
  calc n.factorial ≤ #T * #{π : Equiv.Perm (Fin n) | ∀ j ∈ T, π j ≤ π i} :=
        factorial_le_card_last T hiT
    _ ≤ k * #(forcedPerms φ x i) := Nat.mul_le_mul hTk (card_le_card hsub)

/-- Double counting: forced variables summed over orderings, or orderings summed over
variables. -/
theorem sum_card_forcedSet (φ : CNF (Fin n)) (x : Fin n → Bool) :
    ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) = ∑ i : Fin n, #(forcedPerms φ x i) := by
  classical
  simp only [forcedSet, forcedPerms, card_filter]
  exact sum_comm

/-- **The coding lemma, counting form.** If `x` is a solution of a `k`-CNF that is isolated in
`#(isoDirs φ x)` directions, then the average over all orderings of the number of forced
variables is at least `#(isoDirs φ x) / k`. -/
theorem card_isoDirs_mul_factorial_le {φ : CNF (Fin n)} {k : ℕ} (hw : ∀ c ∈ φ, c.length ≤ k)
    {x : Fin n → Bool} (hx : satCNF x φ) :
    #(isoDirs φ x) * n.factorial ≤ k * ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) := by
  rw [sum_card_forcedSet, mul_sum]
  calc #(isoDirs φ x) * n.factorial = ∑ _i ∈ isoDirs φ x, n.factorial := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ isoDirs φ x, k * #(forcedPerms φ x i) :=
        sum_le_sum fun i hi => factorial_le_card_forcedPerms hw hx (mem_isoDirs.mp hi)
    _ ≤ ∑ i : Fin n, k * #(forcedPerms φ x i) :=
        sum_le_sum_of_subset (subset_univ _)

/-- An isolated solution is isolated in all `n` directions. -/
theorem Isolated.card_isoDirs {φ : CNF (Fin n)} {x : Fin n → Bool} (h : Isolated φ x) :
    #(isoDirs φ x) = n := by
  have : isoDirs φ x = univ := by
    ext i
    simp [h.2 i]
  rw [this, card_univ, Fintype.card_fin]

/-- **The coding lemma for isolated solutions.** For an isolated solution of a `k`-CNF the
average over all orderings of the number of forced variables is at least `n / k`. -/
theorem coding_lemma {φ : CNF (Fin n)} {k : ℕ} (hw : ∀ c ∈ φ, c.length ≤ k)
    {x : Fin n → Bool} (hx : Isolated φ x) :
    n * n.factorial ≤ ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) * k := by
  have h := card_isoDirs_mul_factorial_le hw hx.1
  rw [hx.card_isoDirs, mul_sum] at h
  simpa [mul_comm] using h

/-! ## The code is prefix-free: Kraft's inequality for a fixed ordering -/

/-- Two different assignments have a first variable, in the ordering `π`, at which they
differ. -/
theorem exists_first_diff (π : Equiv.Perm (Fin n)) {x x' : Fin n → Bool} (h : x ≠ x') :
    ∃ i, x i ≠ x' i ∧ ∀ j, π j < π i → x j = x' j := by
  classical
  have hne : (univ.filter fun i => x i ≠ x' i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ π hne
  refine ⟨i, (mem_filter.mp hi).2, fun j hj => ?_⟩
  by_contra hne'
  exact absurd (hmin j (mem_filter.mpr ⟨mem_univ _, hne'⟩)) (not_le.mpr hj)

/-- If another solution `x'` agrees with `x` on all variables before `i` and differs at `i`,
then `i` is not forced at `x`: its value cannot be deduced from the earlier ones. -/
theorem not_forced_of_agree {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x x' : Fin n → Bool}
    {i : Fin n} (hx' : satCNF x' φ) (hagree : ∀ j, π j < π i → x j = x' j)
    (hne : x i ≠ x' i) : ¬ Forced φ π x i := by
  rintro ⟨c, hc, hcrit, hbefore⟩
  obtain ⟨l, hl, hsat⟩ := hx' c hc
  by_cases hli : l = (i, x i)
  · subst hli
    exact hne hsat.symm
  · obtain ⟨h1, h2⟩ := hcrit.2 l hl hli
    exact h2 ((hagree _ (hbefore l hl h1)).trans hsat)

/-- Whether `i` is forced at `x` depends only on the values of `x` at `i` and at the variables
before `i`. -/
theorem forced_congr {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x x' : Fin n → Bool}
    {i : Fin n} (hagree : ∀ j, π j ≤ π i → x j = x' j) (h : Forced φ π x i) :
    Forced φ π x' i := by
  obtain ⟨c, hc, hcrit, hbefore⟩ := h
  have hi : x i = x' i := hagree i le_rfl
  refine ⟨c, hc, ⟨hi ▸ hcrit.1, fun l hl hne => ?_⟩, hbefore⟩
  obtain ⟨h1, h2⟩ := hcrit.2 l hl (hi ▸ hne)
  exact ⟨h1, fun h3 => h2 ((hagree _ (hbefore l hl h1).le).trans h3)⟩

/-- The cylinder of `x`: all assignments that agree with `x` on the variables that are not
forced at `x`. These are the strings that extend the code word of `x`. -/
def cyl (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  Fintype.piFinset fun i => if Forced φ π x i then (univ : Finset Bool) else {x i}

theorem mem_cyl {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x z : Fin n → Bool} :
    z ∈ cyl φ π x ↔ ∀ i, ¬ Forced φ π x i → z i = x i := by
  classical
  unfold cyl
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : Forced φ π x i <;> simp [h]

/-- The cylinder of `x` has `2 ^ (number of forced variables)` elements. -/
theorem card_cyl (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    #(cyl φ π x) = 2 ^ #(forcedSet φ π x) := by
  classical
  unfold cyl forcedSet
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin n, #(if Forced φ π x i then (univ : Finset Bool) else {x i}) =
      if Forced φ π x i then 2 else 1 := by
    intro i
    by_cases h : Forced φ π x i <;> simp [h]
  simp only [this]
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- The cylinders of two different solutions are disjoint: the code is prefix-free. -/
theorem cyl_disjoint {φ : CNF (Fin n)} (π : Equiv.Perm (Fin n)) {x x' : Fin n → Bool}
    (hx : satCNF x φ) (hx' : satCNF x' φ) (hne : x ≠ x') :
    Disjoint (cyl φ π x) (cyl φ π x') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, hagree⟩ := exists_first_diff π hne
  have h1 : ¬ Forced φ π x i := not_forced_of_agree hx' hagree hi
  have h2 : ¬ Forced φ π x' i :=
    not_forced_of_agree hx (fun j hj => (hagree j hj).symm) (Ne.symm hi)
  exact hi ((mem_cyl.mp hz i h1).symm.trans (mem_cyl.mp hz' i h2))

/-- **Kraft's inequality for the PPZ code.** For every ordering `π`, the sum over all
solutions `x` of `2 ^ (number of variables forced at x)` is at most `2 ^ n`. Equivalently
`∑ 2 ^ (-(length of the code word of x)) ≤ 1`. -/
theorem kraft (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∑ x ∈ solutions φ, 2 ^ #(forcedSet φ π x) ≤ 2 ^ n := by
  classical
  calc ∑ x ∈ solutions φ, 2 ^ #(forcedSet φ π x)
      = ∑ x ∈ solutions φ, #(cyl φ π x) := sum_congr rfl fun x _ => (card_cyl φ π x).symm
    _ = #((solutions φ).biUnion (cyl φ π)) := by
        rw [card_biUnion]
        intro x hx x' hx' hne
        exact cyl_disjoint π (mem_solutions.mp hx) (mem_solutions.mp hx') hne
    _ ≤ #(univ : Finset (Fin n → Bool)) := card_le_card (subset_univ _)
    _ = 2 ^ n := by rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ## The code itself: encoder, decoder by unit propagation, prefix-freeness -/

/-- The variables in the order in which `π` processes them: `π.symm 0, π.symm 1, …`. -/
def order (π : Equiv.Perm (Fin n)) : List (Fin n) := (List.finRange n).map π.symm

theorem mem_order (π : Equiv.Perm (Fin n)) (i : Fin n) : i ∈ order π :=
  List.mem_map.mpr ⟨π i, List.mem_finRange _, π.symm_apply_apply i⟩

theorem nodup_order (π : Equiv.Perm (Fin n)) : (order π).Nodup :=
  (List.nodup_finRange n).map π.symm.injective

theorem pairwise_order (π : Equiv.Perm (Fin n)) : (order π).Pairwise fun a b => π a < π b := by
  unfold order
  rw [List.pairwise_map]
  simp only [Equiv.apply_symm_apply]
  exact List.pairwise_lt_finRange n

/-- The bits of `x` at the variables of the list `vs` that are not forced, in the order of
`vs`. -/
def encodeOn (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (vs : List (Fin n)) : List Bool :=
  (vs.filter fun v => ¬ Forced φ π x v).map x

/-- **The PPZ code word** of `x` under the ordering `π`: the bits of the variables that are
not forced, listed in the order `π`. -/
def encode (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) : List Bool :=
  encodeOn φ π x (order π)

theorem encodeOn_cons_of_forced {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x : Fin n → Bool}
    {v : Fin n} (h : Forced φ π x v) (vs : List (Fin n)) :
    encodeOn φ π x (v :: vs) = encodeOn φ π x vs := by
  simp [encodeOn, h]

theorem encodeOn_cons_of_not_forced {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)}
    {x : Fin n → Bool} {v : Fin n} (h : ¬ Forced φ π x v) (vs : List (Fin n)) :
    encodeOn φ π x (v :: vs) = x v :: encodeOn φ π x vs := by
  simp [encodeOn, h]

/-- The code word of `x` has one bit for every variable that is not forced. -/
theorem length_encode (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (encode φ π x).length + #(forcedSet φ π x) = n := by
  have hnd : ((order π).filter fun v => ¬ Forced φ π x v).Nodup := (nodup_order π).filter _
  have hset : ((order π).filter fun v => ¬ Forced φ π x v).toFinset =
      univ.filter fun i => ¬ Forced φ π x i := by
    ext i
    simp [mem_order]
  have hlen : (encode φ π x).length = #(univ.filter fun i => ¬ Forced φ π x i) := by
    rw [← hset, List.toFinset_card_of_nodup hnd]
    simp [encode, encodeOn]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (Forced φ π x)
  rw [card_univ, Fintype.card_fin] at h
  rw [hlen, forcedSet, add_comm]
  exact h

/-- Unit propagation: some clause of `φ` contains the literal `(v, b)`, and all its other
literals are on variables processed before `v` and are false under `y`. Every solution that
agrees with `y` before `v` then gives `v` the value `b`. -/
def Propagates (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (y : Fin n → Bool) (v : Fin n)
    (b : Bool) : Prop :=
  ∃ c ∈ φ, (v, b) ∈ c ∧ ∀ l ∈ c, l ≠ (v, b) → l.1 ≠ v ∧ π l.1 < π v ∧ y l.1 ≠ l.2

instance (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (y : Fin n → Bool) (v : Fin n) (b : Bool) :
    Decidable (Propagates φ π y v b) := by
  unfold Propagates
  infer_instance

/-- Unit propagation is sound: if `y` agrees with the solution `x` before `v` and propagation
gives `v` the value `b`, then `b = x v`, and `v` is forced at `x`. -/
theorem Propagates.eq_and_forced {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)}
    {x y : Fin n → Bool} {v : Fin n} {b : Bool} (hx : satCNF x φ)
    (hy : ∀ j, π j < π v → y j = x j) (h : Propagates φ π y v b) :
    b = x v ∧ Forced φ π x v := by
  obtain ⟨c, hc, hmem, hrest⟩ := h
  obtain ⟨l, hl, hsat⟩ := hx c hc
  have hleq : l = (v, b) := by
    by_contra hne
    obtain ⟨-, h2, h3⟩ := hrest l hl hne
    exact h3 ((hy _ h2).trans hsat)
  have hb : x v = b := by
    rw [hleq] at hsat
    exact hsat
  subst hb
  refine ⟨rfl, c, hc, ⟨hmem, fun l' hl' hne => ?_⟩, fun l' hl' hne => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrest l' hl' hne
    exact ⟨h1, fun h => h3 ((hy _ h2).trans h)⟩
  · exact (hrest l' hl' fun h => hne (by rw [h])).2.1

/-- Unit propagation is complete for forced variables: if `y` agrees with `x` before `v` and
`v` is forced at `x`, then propagation gives `v` the value `x v`. -/
theorem Forced.propagates {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x y : Fin n → Bool}
    {v : Fin n} (hy : ∀ j, π j < π v → y j = x j) (h : Forced φ π x v) :
    Propagates φ π y v (x v) := by
  obtain ⟨c, hc, hcrit, hbefore⟩ := h
  refine ⟨c, hc, hcrit.1, fun l hl hne => ?_⟩
  obtain ⟨h1, h2⟩ := hcrit.2 l hl hne
  exact ⟨h1, hbefore l hl h1, fun h => h2 ((hy _ (hbefore l hl h1)).symm.trans h)⟩

/-- The decoder on the remaining variables `vs`: `y` holds the values found so far. A variable
whose value follows by unit propagation gets that value; any other variable takes the next
bit of the input. -/
def decodeAux (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    List (Fin n) → (Fin n → Bool) → List Bool → Fin n → Bool
  | [], y, _ => y
  | v :: vs, y, bits =>
    if Propagates φ π y v true then decodeAux φ π vs (Function.update y v true) bits
    else if Propagates φ π y v false then decodeAux φ π vs (Function.update y v false) bits
    else decodeAux φ π vs (Function.update y v (bits.headD false)) bits.tail

/-- **The PPZ decoder**: process the variables in the order `π`, by unit propagation on `φ`
where possible, reading a bit of the code word otherwise. -/
def decode (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (bits : List Bool) : Fin n → Bool :=
  decodeAux φ π (order π) (fun _ => false) bits

/-- One step of the decoder on a code word: the variable `v` gets its value in `x`. -/
theorem decodeAux_cons_encodeOn {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)}
    {x y : Fin n → Bool} {v : Fin n} (hx : satCNF x φ) (hy : ∀ j, π j < π v → y j = x j)
    (vs : List (Fin n)) (r : List Bool) :
    decodeAux φ π (v :: vs) y (encodeOn φ π x (v :: vs) ++ r) =
      decodeAux φ π vs (Function.update y v (x v)) (encodeOn φ π x vs ++ r) := by
  by_cases hF : Forced φ π x v
  · rw [encodeOn_cons_of_forced hF]
    have hp : Propagates φ π y v (x v) := hF.propagates hy
    cases hxv : x v
    · rw [hxv] at hp
      have ht : ¬ Propagates φ π y v true := fun h => by
        have := (h.eq_and_forced hx hy).1
        rw [hxv] at this
        exact Bool.noConfusion this
      simp only [decodeAux, ht, hp, ↓reduceIte]
    · rw [hxv] at hp
      simp only [decodeAux, hp, ↓reduceIte]
  · rw [encodeOn_cons_of_not_forced hF]
    have ht : ¬ Propagates φ π y v true := fun h => hF (h.eq_and_forced hx hy).2
    have hf : ¬ Propagates φ π y v false := fun h => hF (h.eq_and_forced hx hy).2
    simp only [decodeAux, ht, hf, ↓reduceIte, List.cons_append, List.headD_cons,
      List.tail_cons]

/-- The decoder inverts the encoder, also when further bits follow the code word. -/
theorem decodeAux_encodeOn {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x : Fin n → Bool}
    (hx : satCNF x φ) (r : List Bool) (vs : List (Fin n)) :
    ∀ y : Fin n → Bool, vs.Pairwise (fun a b => π a < π b) → (∀ j, j ∉ vs → y j = x j) →
      decodeAux φ π vs y (encodeOn φ π x vs ++ r) = x := by
  induction vs with
  | nil =>
    intro y _ hy
    funext j
    exact hy j List.not_mem_nil
  | cons v vs ih =>
    intro y hsorted hy
    have hlt : ∀ w ∈ vs, π v < π w := (List.pairwise_cons.mp hsorted).1
    have hbefore : ∀ j, π j < π v → y j = x j := by
      intro j hj
      apply hy
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · rw [h] at hj
        exact lt_irrefl _ hj
      · exact lt_asymm hj (hlt j h)
    rw [decodeAux_cons_encodeOn hx hbefore]
    refine ih _ (List.pairwise_cons.mp hsorted).2 fun j hj => ?_
    by_cases hjv : j = v
    · rw [hjv, Function.update_self]
    · rw [Function.update_of_ne hjv]
      exact hy j fun hmem => (List.mem_cons.mp hmem).elim hjv hj

/-- Decoding a code word followed by arbitrary further bits returns the encoded solution. -/
theorem decode_encode_append {φ : CNF (Fin n)} (π : Equiv.Perm (Fin n)) {x : Fin n → Bool}
    (hx : satCNF x φ) (r : List Bool) : decode φ π (encode φ π x ++ r) = x :=
  decodeAux_encodeOn hx r (order π) _ (pairwise_order π) fun j hj => absurd (mem_order π j) hj

/-- **The coding lemma, decoding form.** For every solution `x` of `φ` and every ordering
`π`, the decoder recovers `x` from its code word. -/
theorem decode_encode {φ : CNF (Fin n)} (π : Equiv.Perm (Fin n)) {x : Fin n → Bool}
    (hx : satCNF x φ) : decode φ π (encode φ π x) = x := by
  have h := decode_encode_append π hx []
  rwa [List.append_nil] at h

/-- **The code is prefix-free** on the solutions of `φ`: if the code word of one solution is a
prefix of the code word of another, the two solutions are equal. -/
theorem encode_prefix_free {φ : CNF (Fin n)} (π : Equiv.Perm (Fin n)) {x x' : Fin n → Bool}
    (hx : satCNF x φ) (hx' : satCNF x' φ) (h : encode φ π x <+: encode φ π x') : x = x' := by
  obtain ⟨r, hr⟩ := h
  rw [← decode_encode_append π hx r, hr, decode_encode π hx']

/-- The encoding is injective on the solutions of `φ`. -/
theorem encode_injOn (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    Set.InjOn (encode φ π) {x | satCNF x φ} := fun _ hx _ hx' h =>
  encode_prefix_free π hx hx' (h ▸ List.prefix_refl _)

/-- Kraft's inequality in terms of code lengths: `∑ 2 ^ (n - length) ≤ 2 ^ n`, summed over
the solutions of `φ`. -/
theorem kraft_encode (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∑ x ∈ solutions φ, 2 ^ (n - (encode φ π x).length) ≤ 2 ^ n := by
  have h : ∀ x, n - (encode φ π x).length = #(forcedSet φ π x) := fun x => by
    have := length_encode φ π x
    omega
  simp only [h]
  exact kraft φ π

/-- **The coding lemma, code-length form.** If `x` is a solution of a `k`-CNF that is isolated
in `j = #(isoDirs φ x)` directions, then the average over all orderings of the length of its
code word is at most `n - j / k`: with `L` the sum of the lengths over all `n!` orderings,
`L * k + j * n! ≤ n * k * n!`. -/
theorem sum_length_encode_mul_add_le {φ : CNF (Fin n)} {k : ℕ} (hw : ∀ c ∈ φ, c.length ≤ k)
    {x : Fin n → Bool} (hx : satCNF x φ) :
    (∑ π : Equiv.Perm (Fin n), (encode φ π x).length) * k + #(isoDirs φ x) * n.factorial ≤
      n * k * n.factorial := by
  have hsum : ∑ π : Equiv.Perm (Fin n), (encode φ π x).length +
      ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) = n.factorial * n := by
    rw [← sum_add_distrib]
    simp only [length_encode]
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  calc (∑ π : Equiv.Perm (Fin n), (encode φ π x).length) * k + #(isoDirs φ x) * n.factorial
      ≤ (∑ π : Equiv.Perm (Fin n), (encode φ π x).length) * k +
          k * ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) :=
        Nat.add_le_add_left (card_isoDirs_mul_factorial_le hw hx) _
    _ = k * (∑ π : Equiv.Perm (Fin n), (encode φ π x).length +
          ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x)) := by ring
    _ = n * k * n.factorial := by
        rw [hsum]
        ring

/-! ## The bound on isolated solutions -/

/-- Jensen's inequality for `t ↦ 2 ^ t`: the sum of `2 ^ f i` over `N` indices is at least
`N * 2 ^ (average of f)`. -/
theorem card_mul_two_rpow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ) :
    (#s : ℝ) * (2 : ℝ) ^ ((∑ i ∈ s, (f i : ℝ)) / #s) ≤ ∑ i ∈ s, (2 : ℝ) ^ (f i) := by
  have hpos : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).map_sum_le (t := s)
    (w := fun _ => (1 : ℝ) / #s) (p := fun i => (f i : ℝ))
    (fun _ _ => by positivity) (by simp [hpos.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, Real.rpow_natCast] at h
  rw [one_div, inv_mul_eq_div] at h
  calc (#s : ℝ) * (2 : ℝ) ^ ((∑ i ∈ s, (f i : ℝ)) / #s)
      ≤ (#s : ℝ) * ((#s : ℝ)⁻¹ * ∑ i ∈ s, (2 : ℝ) ^ (f i)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = ∑ i ∈ s, (2 : ℝ) ^ (f i) := by field_simp

/-- For a solution of a `k`-CNF that is isolated in at least `j` directions, the sum over all
orderings of `2 ^ (number of forced variables)` is at least `n! * 2 ^ (j / k)`. -/
theorem factorial_mul_two_rpow_le {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) {x : Fin n → Bool} (hx : satCNF x φ) {j : ℕ}
    (hj : j ≤ #(isoDirs φ x)) :
    (n.factorial : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k) ≤
      ∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ #(forcedSet φ π x) := by
  have hN : #(univ : Finset (Equiv.Perm (Fin n))) = n.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have hJ := card_mul_two_rpow_le (univ : Finset (Equiv.Perm (Fin n))) univ_nonempty
    (fun π => #(forcedSet φ π x))
  rw [hN] at hJ
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hJ
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hNpos : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_div_iff₀ hkpos hNpos]
  have h' : j * n.factorial ≤ k * ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) :=
    le_trans (Nat.mul_le_mul_right _ hj) (card_isoDirs_mul_factorial_le hw hx)
  have h'' : ((j * n.factorial : ℕ) : ℝ) ≤
      ((k * ∑ π : Equiv.Perm (Fin n), #(forcedSet φ π x) : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  linarith

/-- The PPZ bound with a real exponent, product form: `N * 2 ^ (j / k) ≤ 2 ^ n` for the number
`N` of solutions of a `k`-CNF that are isolated in at least `j` directions. -/
theorem card_isolatedIn_mul_rpow_le {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) (j : ℕ) :
    (#(isolatedIn φ j) : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k) ≤ 2 ^ n := by
  have hNpos : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hsub : isolatedIn φ j ⊆ solutions φ :=
    fun x hx => mem_solutions.mpr (mem_isolatedIn.mp hx).1
  have h1 : (#(isolatedIn φ j) : ℝ) * ((n.factorial : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k)) ≤
      (n.factorial : ℝ) * 2 ^ n := by
    calc (#(isolatedIn φ j) : ℝ) * ((n.factorial : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k))
        = ∑ _x ∈ isolatedIn φ j, ((n.factorial : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ isolatedIn φ j, ∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ #(forcedSet φ π x) :=
          sum_le_sum fun x hx => factorial_mul_two_rpow_le hk hw (mem_isolatedIn.mp hx).1
            (mem_isolatedIn.mp hx).2
      _ ≤ ∑ x ∈ solutions φ, ∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ #(forcedSet φ π x) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ π : Equiv.Perm (Fin n), ∑ x ∈ solutions φ, (2 : ℝ) ^ #(forcedSet φ π x) :=
          sum_comm
      _ ≤ ∑ _π : Equiv.Perm (Fin n), (2 : ℝ) ^ n :=
          sum_le_sum fun π _ => by exact_mod_cast kraft φ π
      _ = (n.factorial : ℝ) * 2 ^ n := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (n.factorial : ℝ) * ((#(isolatedIn φ j) : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k)) ≤
      (n.factorial : ℝ) * 2 ^ n := by linarith
  exact le_of_mul_le_mul_left h2 hNpos

/-- **The PPZ bound, general form, real exponent.** A `k`-CNF on `n` variables has at most
`2 ^ (n - j / k)` solutions that are isolated in at least `j` directions. -/
theorem card_isolatedIn_le_rpow {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) (j : ℕ) :
    (#(isolatedIn φ j) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (j : ℝ) / k) := by
  have h := card_isolatedIn_mul_rpow_le hk hw j
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / k) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, le_div_iff₀ hpos]
  exact h

/-- **The PPZ bound, general form, in integers.** If `N` is the number of solutions of a
`k`-CNF on `n` variables that are isolated in at least `j` directions, then
`N ^ k * 2 ^ j ≤ 2 ^ (n * k)`. -/
theorem card_isolatedIn_pow_mul_le {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) (j : ℕ) :
    #(isolatedIn φ j) ^ k * 2 ^ j ≤ 2 ^ (n * k) := by
  have h2 := card_isolatedIn_mul_rpow_le hk hw j
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((2 : ℝ) ^ ((j : ℝ) / k)) ^ k = 2 ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hk0,
      Real.rpow_natCast]
  have h4 : ((#(isolatedIn φ j) : ℝ) * (2 : ℝ) ^ ((j : ℝ) / k)) ^ k ≤ ((2 : ℝ) ^ n) ^ k :=
    pow_le_pow_left₀ (by positivity) h2 k
  rw [mul_pow, h3, ← pow_mul] at h4
  exact_mod_cast h4

/-- Every isolated solution is isolated in at least `n` directions. -/
theorem isolatedSolutions_subset (φ : CNF (Fin n)) : isolatedSolutions φ ⊆ isolatedIn φ n := by
  intro x hx
  have hx' := mem_isolatedSolutions.mp hx
  exact mem_isolatedIn.mpr ⟨hx'.1, hx'.card_isoDirs.ge⟩

/-- **The PPZ bound on isolated solutions, real exponent.** A `k`-CNF on `n` variables has at
most `2 ^ (n - n / k)` isolated solutions. -/
theorem card_isolatedSolutions_le_rpow {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) :
    (#(isolatedSolutions φ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / k) :=
  le_trans (by exact_mod_cast card_le_card (isolatedSolutions_subset φ))
    (card_isolatedIn_le_rpow hk hw n)

/-- **The PPZ bound on isolated solutions.** A `k`-CNF on `n` variables has at most
`2 ^ (n - n / k)` isolated solutions; in integers, `N ^ k ≤ 2 ^ (n * (k - 1))`. -/
theorem card_isolatedSolutions_pow_le {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) :
    #(isolatedSolutions φ) ^ k ≤ 2 ^ (n * (k - 1)) := by
  have hexp : n * k = n * (k - 1) + n := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h' : #(isolatedSolutions φ) ^ k * 2 ^ n ≤ 2 ^ (n * (k - 1)) * 2 ^ n := by
    calc #(isolatedSolutions φ) ^ k * 2 ^ n
        ≤ #(isolatedIn φ n) ^ k * 2 ^ n :=
          Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (card_le_card (isolatedSolutions_subset φ)) k)
      _ ≤ 2 ^ (n * k) := card_isolatedIn_pow_mul_le hk hw n
      _ = 2 ^ (n * (k - 1)) * 2 ^ n := by rw [← pow_add, ← hexp]
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

/-- Sanity check, `k = 1`: a conjunction of literals has at most one isolated solution. -/
theorem card_isolatedSolutions_le_one {φ : CNF (Fin n)} (hw : ∀ c ∈ φ, c.length ≤ 1) :
    #(isolatedSolutions φ) ≤ 1 := by
  simpa using card_isolatedSolutions_pow_le (k := 1) le_rfl hw

/-! ## Parity and depth-3 circuits with bounded bottom fan-in -/

/-- The assignment `x` has an odd number of true bits. -/
def OddParity (x : Fin n → Bool) : Prop := Odd #{i | x i = true}

instance : DecidablePred (OddParity (n := n)) := fun x => by
  unfold OddParity
  infer_instance

/-- Flipping one bit changes the parity. -/
theorem oddParity_flip (x : Fin n → Bool) (i : Fin n) :
    OddParity (flip x i) ↔ ¬ OddParity x := by
  unfold OddParity
  rw [card_filter, card_filter, ← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ (fun j => if x j = true then 1 else 0) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (if flip x i j = true then 1 else 0) =
      ∑ j ∈ univ.erase i, (if x j = true then 1 else 0) :=
    sum_congr rfl fun j hj => by rw [flip_of_ne _ (ne_of_mem_erase hj)]
  rw [this, flip_same]
  cases hxi : x i <;> simp only [Nat.odd_iff] <;> simp <;> omega

/-- For `n ≥ 1`, flipping the first bit matches the assignments of even parity with those of
odd parity. -/
theorem card_not_oddParity (hn : 0 < n) :
    #{x : Fin n → Bool | ¬ OddParity x} = #{x : Fin n → Bool | OddParity x} := by
  refine card_nbij' (fun x => flip x ⟨0, hn⟩) (fun x => flip x ⟨0, hn⟩) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (oddParity_flip x _).mpr hx'⟩
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, fun h => (oddParity_flip x _).mp h hx'⟩
  · intro x _
    exact flip_flip x _
  · intro x _
    exact flip_flip x _

/-- For `n ≥ 1`, exactly half of the `2 ^ n` assignments have odd parity. -/
theorem two_mul_card_oddParity (hn : 0 < n) :
    2 * #{x : Fin n → Bool | OddParity x} = 2 ^ n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool))) OddParity
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_not_oddParity hn] at h
  rw [← h, two_mul]

/-- For `n ≥ 1`, exactly half of the `2 ^ n` assignments have even parity. -/
theorem two_mul_card_not_oddParity (hn : 0 < n) :
    2 * #{x : Fin n → Bool | ¬ OddParity x} = 2 ^ n := by
  rw [card_not_oddParity hn, two_mul_card_oddParity hn]

/-- For `n ≥ 1`, there are `2 ^ (n - 1)` assignments of odd parity. -/
theorem card_oddParity (hn : 0 < n) : #{x : Fin n → Bool | OddParity x} = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := two_mul_card_oddParity hn
  rw [pow_succ, mul_comm] at h2
  rw [Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h2

/-- If all solutions of `φ` have the same parity, then every solution is isolated. -/
theorem isolated_of_same_parity {φ : CNF (Fin n)}
    (hφ : ∀ x y, satCNF x φ → satCNF y φ → (OddParity x ↔ OddParity y))
    {x : Fin n → Bool} (hx : satCNF x φ) : Isolated φ x := by
  refine ⟨hx, fun i h => ?_⟩
  have h1 := hφ _ _ h hx
  have h2 := oddParity_flip x i
  tauto

/-- A solution of a CNF that accepts only inputs of odd parity is isolated. -/
theorem isolated_of_oddParity {φ : CNF (Fin n)} (hφ : ∀ x, satCNF x φ → OddParity x)
    {x : Fin n → Bool} (hx : satCNF x φ) : Isolated φ x :=
  ⟨hx, fun i h => (oddParity_flip x i).mp (hφ _ h) (hφ _ hx)⟩

/-- A `k`-CNF that accepts only inputs of odd parity has at most `2 ^ (n - n / k)` solutions. -/
theorem card_solutions_pow_le_of_oddParity {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) (hφ : ∀ x, satCNF x φ → OddParity x) :
    #(solutions φ) ^ k ≤ 2 ^ (n * (k - 1)) := by
  have hsub : solutions φ ⊆ isolatedSolutions φ := fun x hx =>
    mem_isolatedSolutions.mpr (isolated_of_oddParity hφ (mem_solutions.mp hx))
  exact le_trans (Nat.pow_le_pow_left (card_le_card hsub) k)
    (card_isolatedSolutions_pow_le hk hw)

/-- The counting step behind the depth-3 bounds. If the solution sets of `s` CNFs of width at
most `k`, all of whose solutions are isolated, together contain at least half of the `2 ^ n`
inputs, then `2 ^ n ≤ (2 * s) ^ k`. -/
theorem two_pow_le_of_isolated_cover {k s : ℕ} (hk : 1 ≤ k) (Φ : Fin s → CNF (Fin n))
    (hw : ∀ j, ∀ c ∈ Φ j, c.length ≤ k)
    (hiso : ∀ j x, satCNF x (Φ j) → Isolated (Φ j) x)
    (hcover : 2 ^ n ≤ 2 * #((univ : Finset (Fin s)).biUnion fun j => solutions (Φ j))) :
    2 ^ n ≤ (2 * s) ^ k := by
  have hsum : 2 ^ n ≤ 2 * ∑ j : Fin s, #(solutions (Φ j)) :=
    hcover.trans (Nat.mul_le_mul_left _ card_biUnion_le)
  have hbound : ∀ j, #(solutions (Φ j)) ^ k ≤ 2 ^ (n * (k - 1)) := fun j =>
    le_trans (Nat.pow_le_pow_left (card_le_card fun x hx =>
      mem_isolatedSolutions.mpr (hiso j x (mem_solutions.mp hx))) k)
      (card_isolatedSolutions_pow_le hk (hw j))
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp at hsum
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨j0, -, hmax⟩ := exists_max_image (univ : Finset (Fin s))
    (fun j => #(solutions (Φ j))) univ_nonempty
  have hsum' : 2 ^ n ≤ 2 * s * #(solutions (Φ j0)) := by
    calc 2 ^ n ≤ 2 * ∑ j : Fin s, #(solutions (Φ j)) := hsum
      _ ≤ 2 * (#(univ : Finset (Fin s)) • #(solutions (Φ j0))) :=
          Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hmax)
      _ = 2 * s * #(solutions (Φ j0)) := by
          rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hexp : n * k = n * (k - 1) + n := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hfinal : 2 ^ (n * (k - 1)) * 2 ^ n ≤ 2 ^ (n * (k - 1)) * (2 * s) ^ k := by
    calc 2 ^ (n * (k - 1)) * 2 ^ n = (2 ^ n) ^ k := by rw [← pow_add, ← hexp, pow_mul]
      _ ≤ (2 * s * #(solutions (Φ j0))) ^ k := Nat.pow_le_pow_left hsum' k
      _ = (2 * s) ^ k * #(solutions (Φ j0)) ^ k := mul_pow _ _ _
      _ ≤ (2 * s) ^ k * 2 ^ (n * (k - 1)) := Nat.mul_le_mul_left _ (hbound j0)
      _ = 2 ^ (n * (k - 1)) * (2 * s) ^ k := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

/-- **Depth-3 lower bound for parity.** If parity on `n ≥ 1` bits is an OR of `s` many
`k`-CNFs (a depth-3 circuit OR ∘ AND ∘ OR with bottom fan-in `k` and top fan-in `s`), then
`2 ^ n ≤ (2 * s) ^ k`, that is `s ≥ 2 ^ (n / k - 1)`. -/
theorem parity_depth3 {k s : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (Φ : Fin s → CNF (Fin n))
    (hw : ∀ j, ∀ c ∈ Φ j, c.length ≤ k)
    (hΦ : ∀ x, OddParity x ↔ ∃ j, satCNF x (Φ j)) :
    2 ^ n ≤ (2 * s) ^ k := by
  refine two_pow_le_of_isolated_cover hk Φ hw
    (fun j x hx => isolated_of_oddParity (fun y hy => (hΦ y).mpr ⟨j, hy⟩) hx) ?_
  rw [← two_mul_card_oddParity hn]
  refine Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_)
  obtain ⟨j, hj⟩ := (hΦ x).mp (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨j, mem_univ _, mem_solutions.mpr hj⟩

/-- **Depth-3 lower bound for the complement of parity.** The same bound holds if the OR of
`s` many `k`-CNFs accepts exactly the inputs of even parity. (By De Morgan's laws this is
the case of AND ∘ OR ∘ AND circuits with bottom fan-in `k` that compute parity; that
translation is not formalized.) -/
theorem evenParity_depth3 {k s : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (Φ : Fin s → CNF (Fin n))
    (hw : ∀ j, ∀ c ∈ Φ j, c.length ≤ k)
    (hΦ : ∀ x, ¬ OddParity x ↔ ∃ j, satCNF x (Φ j)) :
    2 ^ n ≤ (2 * s) ^ k := by
  refine two_pow_le_of_isolated_cover hk Φ hw (fun j x hx =>
    isolated_of_same_parity (fun a b ha hb =>
      iff_of_false ((hΦ a).mpr ⟨j, ha⟩) ((hΦ b).mpr ⟨j, hb⟩)) hx) ?_
  rw [← two_mul_card_not_oddParity hn]
  refine Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_)
  obtain ⟨j, hj⟩ := (hΦ x).mp (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨j, mem_univ _, mem_solutions.mpr hj⟩

/-- The depth-3 bound in the form with both sides multiplied out:
`2 ^ (n * k) ≤ (2 * s) ^ k * 2 ^ (n * (k - 1))`. -/
theorem parity_depth3_mul {k s : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (Φ : Fin s → CNF (Fin n))
    (hw : ∀ j, ∀ c ∈ Φ j, c.length ≤ k)
    (hΦ : ∀ x, OddParity x ↔ ∃ j, satCNF x (Φ j)) :
    2 ^ (n * k) ≤ (2 * s) ^ k * 2 ^ (n * (k - 1)) := by
  have hexp : n * k = n + n * (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [hexp, pow_add]
  exact Nat.mul_le_mul_right _ (parity_depth3 hn hk Φ hw hΦ)

/-- **Depth-3 lower bound for parity, real exponent.** An OR of `s` many `k`-CNFs that
computes parity on `n ≥ 1` bits has `s ≥ 2 ^ (n / k - 1)`. -/
theorem parity_depth3_rpow {k s : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (Φ : Fin s → CNF (Fin n))
    (hw : ∀ j, ∀ c ∈ Φ j, c.length ≤ k)
    (hΦ : ∀ x, OddParity x ↔ ∃ j, satCNF x (Φ j)) :
    (2 : ℝ) ^ ((n : ℝ) / k - 1) ≤ s := by
  have h : ((2 ^ n : ℕ) : ℝ) ≤ (((2 * s) ^ k : ℕ) : ℝ) := by
    exact_mod_cast parity_depth3 hn hk Φ hw hΦ
  push_cast at h
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((2 : ℝ) ^ ((n : ℝ) / k)) ^ k = 2 ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hk0,
      Real.rpow_natCast]
  have h4 : (2 : ℝ) ^ ((n : ℝ) / k) ≤ 2 * s := by
    by_contra hlt
    rw [not_le] at hlt
    have h5 : (2 * (s : ℝ)) ^ k < ((2 : ℝ) ^ ((n : ℝ) / k)) ^ k :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    rw [h3] at h5
    exact absurd h (not_le.mpr h5)
  rw [Real.rpow_sub_one (by norm_num)]
  linarith

/-! ## The bounds are attained: parity as one CNF of width `n` -/

/-- Parity on `n` bits as a single CNF whose clauses all have width `n`. -/
noncomputable def parityCNF (n : ℕ) : CNF (Fin n) := ofRel id OddParity

theorem satCNF_parityCNF (x : Fin n → Bool) : satCNF x (parityCNF n) ↔ OddParity x :=
  satCNF_ofRel x id OddParity

theorem length_le_of_mem_parityCNF : ∀ c ∈ parityCNF n, c.length ≤ n := fun c hc =>
  (width_ofRel id OddParity c hc).le

/-- The bound on isolated solutions is attained for `k = n`: the parity CNF has `2 ^ (n - 1)`
isolated solutions. -/
theorem card_isolatedSolutions_parityCNF (hn : 0 < n) :
    #(isolatedSolutions (parityCNF n)) ^ n = 2 ^ (n * (n - 1)) := by
  have hset : isolatedSolutions (parityCNF n) = ({x : Fin n → Bool | OddParity x} : Finset _) := by
    ext x
    rw [mem_isolatedSolutions, mem_filter]
    constructor
    · intro h
      exact ⟨mem_univ _, (satCNF_parityCNF x).mp h.1⟩
    · intro h
      exact isolated_of_oddParity (fun y hy => (satCNF_parityCNF y).mp hy)
        ((satCNF_parityCNF x).mpr h.2)
  rw [hset, card_oddParity hn, ← pow_mul, mul_comm]

/-- The hypotheses of `parity_depth3` can be met, and its bound is attained, for `k = n` and
`s = 1`: parity is one CNF of width `n`, and `2 ^ n ≤ (2 * 1) ^ n` is an equality. -/
theorem parity_depth3_attained (n : ℕ) :
    ∃ Φ : Fin 1 → CNF (Fin n), (∀ j, ∀ c ∈ Φ j, c.length ≤ n) ∧
      (∀ x, OddParity x ↔ ∃ j, satCNF x (Φ j)) ∧ 2 ^ n = (2 * 1) ^ n :=
  ⟨fun _ => parityCNF n, fun _ => length_le_of_mem_parityCNF,
    fun x => ⟨fun h => ⟨0, (satCNF_parityCNF x).mpr h⟩, fun ⟨_, h⟩ => (satCNF_parityCNF x).mp h⟩,
    by rw [mul_one]⟩

/-! ## The bounds are attained whenever `k` divides `n`: parities of blocks -/

variable {m k : ℕ}

/-- The restriction of an assignment of `m * k` variables to the `b`-th block of `k`
variables. -/
def block (x : Fin (m * k) → Bool) (b : Fin m) : Fin k → Bool :=
  fun i => x (finProdFinEquiv (b, i))

/-- The parity of an assignment is odd exactly when an odd number of its blocks are odd. -/
theorem oddParity_iff_blocks (x : Fin (m * k) → Bool) :
    OddParity x ↔ Odd #{b : Fin m | OddParity (block x b)} := by
  have hsum : #{v : Fin (m * k) | x v = true} = ∑ b : Fin m, #{i : Fin k | block x b i = true} := by
    rw [card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  unfold OddParity
  rw [hsum, odd_sum_iff_odd_card_odd]

/-- The CNF of width `k` on `m * k` variables that asks the `b`-th block to satisfy `R b`, for
every block `b`. -/
noncomputable def blockCNF (R : Fin m → (Fin k → Bool) → Prop) : CNF (Fin (m * k)) :=
  (List.finRange m).flatMap fun b => ofRel (fun i => finProdFinEquiv (b, i)) (R b)

theorem satCNF_blockCNF (R : Fin m → (Fin k → Bool) → Prop) (x : Fin (m * k) → Bool) :
    satCNF x (blockCNF R) ↔ ∀ b, R b (block x b) := by
  constructor
  · intro h b
    refine (satCNF_ofRel x (fun i => finProdFinEquiv (b, i)) (R b)).mp fun c hc => ?_
    exact h c (List.mem_flatMap.mpr ⟨b, List.mem_finRange b, hc⟩)
  · intro h c hc
    obtain ⟨b, -, hcb⟩ := List.mem_flatMap.mp hc
    exact (satCNF_ofRel x (fun i => finProdFinEquiv (b, i)) (R b)).mpr (h b) c hcb

theorem length_le_of_mem_blockCNF (R : Fin m → (Fin k → Bool) → Prop) :
    ∀ c ∈ blockCNF R, c.length ≤ k := by
  intro c hc
  obtain ⟨b, -, hcb⟩ := List.mem_flatMap.mp hc
  exact (width_ofRel _ _ c hcb).le

/-- The number of assignments all of whose `m` blocks of `k ≥ 1` variables have odd parity. -/
theorem card_solutions_blockCNF (hk : 0 < k) :
    #(solutions (blockCNF fun (_ : Fin m) (y : Fin k → Bool) => OddParity y)) =
      (2 ^ (k - 1)) ^ m := by
  have hbij : #(solutions (blockCNF fun (_ : Fin m) (y : Fin k → Bool) => OddParity y)) =
      #(Fintype.piFinset fun _ : Fin m => ({y : Fin k → Bool | OddParity y} : Finset _)) := by
    refine card_nbij' (fun x => block x)
      (fun y v => y (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := (satCNF_blockCNF _ x).mp (mem_solutions.mp hx)
      exact Fintype.mem_piFinset.mpr fun b => mem_filter.mpr ⟨mem_univ _, hx' b⟩
    · intro y hy
      have hy' := Fintype.mem_piFinset.mp hy
      refine mem_solutions.mpr ((satCNF_blockCNF _ _).mpr fun b => ?_)
      have hb : block (fun v : Fin (m * k) =>
          y (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2) b = y b := by
        funext i
        simp [block]
      rw [hb]
      exact (mem_filter.mp (hy' b)).2
    · intro x _
      funext v
      change x (finProdFinEquiv ((finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2)) = x v
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    · intro y _
      funext b i
      simp [block]
  rw [hbij, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_oddParity hk]

/-- **The bound on isolated solutions is attained whenever `k` divides `n`.** For `n = m * k`
there is a `k`-CNF on `n` variables with exactly `2 ^ (n - n / k)` isolated solutions: the
CNF that asks every block of `k` variables to have odd parity. -/
theorem card_isolatedSolutions_attained (m : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ φ : CNF (Fin (m * k)), (∀ c ∈ φ, c.length ≤ k) ∧
      #(isolatedSolutions φ) ^ k = 2 ^ (m * k * (k - 1)) := by
  refine ⟨blockCNF fun _ y => OddParity y, length_le_of_mem_blockCNF _, ?_⟩
  have hpar : ∀ x : Fin (m * k) → Bool,
      satCNF x (blockCNF fun (_ : Fin m) (y : Fin k → Bool) => OddParity y) →
        (OddParity x ↔ Odd m) := by
    intro x hx
    have hx' := (satCNF_blockCNF _ x).mp hx
    have hall : ({b : Fin m | OddParity (block x b)} : Finset _) = univ :=
      filter_true_of_mem fun b _ => hx' b
    rw [oddParity_iff_blocks, hall, card_univ, Fintype.card_fin]
  have hset : isolatedSolutions (blockCNF fun (_ : Fin m) (y : Fin k → Bool) => OddParity y) =
      solutions (blockCNF fun (_ : Fin m) (y : Fin k → Bool) => OddParity y) := by
    ext x
    rw [mem_isolatedSolutions, mem_solutions]
    exact ⟨fun h => h.1, fun h =>
      isolated_of_same_parity (fun a b ha hb => (hpar a ha).trans (hpar b hb).symm) h⟩
  rw [hset, card_solutions_blockCNF hk, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- **The depth-3 bound for parity is attained whenever `k` divides `n`.** For `n = m * k`
with `m ≥ 1`, parity on `n` bits is an OR of `2 ^ (m - 1) = 2 ^ (n / k - 1)` CNFs of width
`k`: one for every way of giving the `m` blocks parities with an odd number of odd blocks.
For this `s` the inequality of `parity_depth3` is an equality. -/
theorem parity_depth3_attained_of_dvd {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∃ Φ : Fin (2 ^ (m - 1)) → CNF (Fin (m * k)), (∀ j, ∀ c ∈ Φ j, c.length ≤ k) ∧
      (∀ x, OddParity x ↔ ∃ j, satCNF x (Φ j)) ∧
      2 ^ (m * k) = (2 * 2 ^ (m - 1)) ^ k := by
  have hcard : Fintype.card {p : Fin m → Bool // OddParity p} = 2 ^ (m - 1) := by
    rw [Fintype.card_subtype, card_oddParity hm]
  let e : {p : Fin m → Bool // OddParity p} ≃ Fin (2 ^ (m - 1)) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => blockCNF fun b y => (OddParity y ↔ (e.symm j).1 b = true),
    fun j => length_le_of_mem_blockCNF _, fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · have hp : OddParity fun b : Fin m => decide (OddParity (block x b)) := by
      have hset : (univ.filter fun b : Fin m => decide (OddParity (block x b)) = true) =
          univ.filter fun b : Fin m => OddParity (block x b) :=
        filter_congr fun b _ => decide_eq_true_iff
      change Odd #(univ.filter fun b : Fin m => decide (OddParity (block x b)) = true)
      rw [hset]
      exact (oddParity_iff_blocks x).mp hx
    refine ⟨e ⟨_, hp⟩, (satCNF_blockCNF _ x).mpr fun b => ?_⟩
    rw [Equiv.symm_apply_apply]
    simp
  · rintro ⟨j, hj⟩
    have hj' := (satCNF_blockCNF _ x).mp hj
    have hset : (univ.filter fun b : Fin m => OddParity (block x b)) =
        univ.filter fun b : Fin m => (e.symm j).1 b = true := filter_congr fun b _ => hj' b
    rw [oddParity_iff_blocks, hset]
    exact (e.symm j).2
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← pow_succ', pow_mul]

end PvsNP.PPZ
