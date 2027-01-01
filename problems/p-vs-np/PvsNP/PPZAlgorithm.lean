import Mathlib
import PvsNP.CSP
import PvsNP.PPZ

/-!
# The Paturi–Pudlák–Zane algorithm: success probability of one run

This file analyses one run of the randomized `k`-SAT algorithm of Paturi, Pudlák and Zane,
as a counting statement about its random inputs. It builds on the coding lemma of
`PvsNP/PPZ.lean`.

## The algorithm

The random input is an ordering `π : Equiv.Perm (Fin n)` (`π j` is the time at which the
variable `j` is processed) and a bit string `y : Fin n → Bool`. The run `ppz φ π y` processes
the variables in the order `π`. When it reaches the variable `v`: if some clause of `φ`
contains a literal on `v` and all its other literals are on earlier variables and false
under the values set so far (a unit clause of the simplified formula, `Propagates`), the
variable gets the value that satisfies this clause; otherwise it gets the value `y v`. There
are `n! * 2 ^ n` random inputs (`card_inputs`).

## What is proved

* **A run that agrees with a solution on its non-forced bits finds it** (`ppz_eq_of_agree`,
  `two_pow_card_forcedSet_le`). If `x` satisfies `φ` and `y i = x i` for all `i` that are
  not forced at `x` under `π`, then `ppz φ π y = x`. So for fixed `π` at least
  `2 ^ #(forcedSet φ π x)` of the `2 ^ n` strings `y` give the output `x`.
* **The key inequality** (`two_pow_le_sum_isoDirs`, from `two_pow_card_le_sum_isolated` for
  arbitrary nonempty sets of points of the cube). For a satisfiable `φ`,
  `2 ^ n ≤ ∑ x ∈ solutions φ, 2 ^ #(isoDirs φ x)`.
* **Finding a given solution** (`factorial_pow_mul_le_card_findSet_pow`). For a solution `x`
  of a `k`-CNF, `k ≥ 1`, that is isolated in `I` directions, the number `N` of random inputs
  on which the run outputs `x` satisfies `n! ^ k * 2 ^ I ≤ N ^ k`: probability at least
  `2 ^ (-(n - I / k))`.
* **Success probability of one run** (`ppz_success`, `ppz_success_mul`, `ppz_success_prob`,
  `factorial_mul_rpow_le_card_successSet`). For a satisfiable `k`-CNF with `k ≥ 1`, the
  number `W` of random inputs on which the run outputs a satisfying assignment satisfies
  `n! ^ k * 2 ^ n ≤ W ^ k`, that is `W / (n! * 2 ^ n) ≥ 2 ^ (-(n - n / k))`.
* **Independent runs** (`card_allFail`, `allFail_prob_le`). Exactly
  `(n! * 2 ^ n - W) ^ t` of the `t`-tuples of random inputs make all `t` runs fail, a
  fraction of at most `(1 - 2 ^ (-(n - n / k))) ^ t`.
* **Sanity checks** (`successSet_eq_empty`, `ppz_sat_of_width_one`,
  `ppz_success_parityCNF`). No run succeeds on an unsatisfiable formula; every run succeeds
  on a satisfiable conjunction of literals; the hypotheses of `ppz_success` can be met.

## Idea of the proofs

For a fixed ordering, the sets of strings `y` that agree with a solution on its non-forced
variables are pairwise disjoint and have `2 ^ (forced)` elements, so the number of successful
`y` is at least `∑ x, 2 ^ (forced)`. Summing over all orderings, Jensen's inequality for
`t ↦ 2 ^ t` and the coding lemma give at least `n! * ∑ x, 2 ^ (I x / k)` successful inputs.
Since `(∑ b) ^ k ≥ ∑ b ^ k` for nonnegative `b`, the key inequality turns this into
`n! * 2 ^ (n / k)`. The key inequality is proved by induction on a set of directions: if all
points of the set agree in the new direction they are all isolated in it, which gives a
factor `2`; otherwise the two halves are nonempty and each contributes.

## What is not proved

This is a counting analysis of the success probability of one run, and of `t` independent
runs. Running time and machine models are not formalized: nothing here says how long a run
takes, and the bound `2 ^ (n - n / k)` on the expected number of runs is not stated as a
running-time theorem. PPZ is an exponential-time algorithm, and the file says nothing about
P versus NP. (The exponential time hypothesis, which asks whether such exponents can be
improved to `o(n)`, is context only and is not formalized.)
-/

namespace PvsNP.PPZ

open PvsNP.SAT Finset

variable {n : ℕ}

/-! ## The algorithm -/

/-- The PPZ algorithm on the remaining variables `vs`: `a` holds the values set so far. If
the formula simplified by `a` has a unit clause on the next variable `v`, that clause decides
the value of `v`; otherwise `v` gets the random bit `y v`. -/
def ppzAux (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (y : Fin n → Bool) :
    List (Fin n) → (Fin n → Bool) → Fin n → Bool
  | [], a => a
  | v :: vs, a =>
    if Propagates φ π a v true then ppzAux φ π y vs (Function.update a v true)
    else if Propagates φ π a v false then ppzAux φ π y vs (Function.update a v false)
    else ppzAux φ π y vs (Function.update a v (y v))

/-- **One run of the PPZ algorithm** on the formula `φ`, with random ordering `π` (`π j` is
the time at which the variable `j` is processed) and random bits `y`. -/
def ppz (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) (y : Fin n → Bool) : Fin n → Bool :=
  ppzAux φ π y (order π) (fun _ => false)

/-- One step of the algorithm towards a solution `x`: if the values set so far agree with
`x`, and the random bit of `v` is right in case `v` is not forced, then `v` gets the value
`x v`. -/
theorem ppzAux_cons {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x y a : Fin n → Bool}
    {v : Fin n} (hx : satCNF x φ) (ha : ∀ j, π j < π v → a j = x j)
    (hy : ¬ Forced φ π x v → y v = x v) (vs : List (Fin n)) :
    ppzAux φ π y (v :: vs) a = ppzAux φ π y vs (Function.update a v (x v)) := by
  by_cases hF : Forced φ π x v
  · have hp : Propagates φ π a v (x v) := hF.propagates ha
    cases hxv : x v
    · rw [hxv] at hp
      have ht : ¬ Propagates φ π a v true := fun h => by
        have := (h.eq_and_forced hx ha).1
        rw [hxv] at this
        exact Bool.noConfusion this
      simp only [ppzAux, ht, hp, ↓reduceIte]
    · rw [hxv] at hp
      simp only [ppzAux, hp, ↓reduceIte]
  · have ht : ¬ Propagates φ π a v true := fun h => hF (h.eq_and_forced hx ha).2
    have hf : ¬ Propagates φ π a v false := fun h => hF (h.eq_and_forced hx ha).2
    simp only [ppzAux, ht, hf, ↓reduceIte, hy hF]

/-- The algorithm on a sorted list of remaining variables reaches the solution `x`, if the
values set so far agree with `x` and the random bits of the non-forced variables do. -/
theorem ppzAux_eq {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x y : Fin n → Bool}
    (hx : satCNF x φ) (hy : ∀ i, ¬ Forced φ π x i → y i = x i) (vs : List (Fin n)) :
    ∀ a : Fin n → Bool, vs.Pairwise (fun u w => π u < π w) → (∀ j, j ∉ vs → a j = x j) →
      ppzAux φ π y vs a = x := by
  induction vs with
  | nil =>
    intro a _ ha
    funext j
    exact ha j List.not_mem_nil
  | cons v vs ih =>
    intro a hsorted ha
    have hlt : ∀ w ∈ vs, π v < π w := (List.pairwise_cons.mp hsorted).1
    have hbefore : ∀ j, π j < π v → a j = x j := by
      intro j hj
      apply ha
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · rw [h] at hj
        exact lt_irrefl _ hj
      · exact lt_asymm hj (hlt j h)
    rw [ppzAux_cons hx hbefore (hy v)]
    refine ih _ (List.pairwise_cons.mp hsorted).2 fun j hj => ?_
    by_cases hjv : j = v
    · rw [hjv, Function.update_self]
    · rw [Function.update_of_ne hjv]
      exact ha j fun hmem => (List.mem_cons.mp hmem).elim hjv hj

/-- **A run that agrees with a solution on its non-forced bits finds it.** If `x` satisfies
`φ` and `y i = x i` for every variable `i` that is not forced at `x` under `π`, then the run
with ordering `π` and random bits `y` outputs `x`. -/
theorem ppz_eq_of_agree {φ : CNF (Fin n)} {π : Equiv.Perm (Fin n)} {x y : Fin n → Bool}
    (hx : satCNF x φ) (hy : ∀ i, ¬ Forced φ π x i → y i = x i) : ppz φ π y = x :=
  ppzAux_eq hx hy (order π) _ (pairwise_order π) fun j hj => absurd (mem_order π j) hj

/-- With a solution as its random bits, the run outputs that solution. -/
theorem ppz_self {φ : CNF (Fin n)} (π : Equiv.Perm (Fin n)) {x : Fin n → Bool}
    (hx : satCNF x φ) : ppz φ π x = x :=
  ppz_eq_of_agree hx fun _ _ => rfl

/-- For a solution `x` and an ordering `π`, at least `2 ^ (number of forced variables)` of
the `2 ^ n` bit strings `y` make the run output `x`: probability at least
`2 ^ (-(n - #forced))` over `y`. -/
theorem two_pow_card_forcedSet_le {φ : CNF (Fin n)} (π : Equiv.Perm (Fin n))
    {x : Fin n → Bool} (hx : satCNF x φ) :
    2 ^ #(forcedSet φ π x) ≤ #{y : Fin n → Bool | ppz φ π y = x} := by
  rw [← card_cyl]
  refine card_le_card fun y hy => ?_
  exact mem_filter.mpr ⟨mem_univ _, ppz_eq_of_agree hx (mem_cyl.mp hy)⟩

/-- For every ordering `π`, the number of bit strings `y` for which the run outputs a solution
is at least the sum over all solutions `x` of `2 ^ (number of variables forced at x)`. -/
theorem sum_two_pow_le_card_sat (φ : CNF (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∑ x ∈ solutions φ, 2 ^ #(forcedSet φ π x) ≤
      #{y : Fin n → Bool | satCNF (ppz φ π y) φ} := by
  calc ∑ x ∈ solutions φ, 2 ^ #(forcedSet φ π x)
      = ∑ x ∈ solutions φ, #(cyl φ π x) := sum_congr rfl fun x _ => (card_cyl φ π x).symm
    _ = #((solutions φ).biUnion (cyl φ π)) := by
        rw [card_biUnion]
        intro x hx x' hx' hne
        exact cyl_disjoint π (mem_solutions.mp hx) (mem_solutions.mp hx') hne
    _ ≤ #{y : Fin n → Bool | satCNF (ppz φ π y) φ} := by
        refine card_le_card fun y hy => ?_
        obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
        have hx' := mem_solutions.mp hx
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [ppz_eq_of_agree hx' (mem_cyl.mp hyx)]
        exact hx'

/-! ## The key inequality on isolated directions -/

/-- For a nonempty set `S` of points of the cube and a set `D` of directions: the sum over
`x ∈ S` of `2 ^ (number of directions in D in which x is isolated in S)` is at least
`2 ^ #D`. -/
theorem two_pow_card_le_sum_isolated (D : Finset (Fin n)) :
    ∀ S : Finset (Fin n → Bool), S.Nonempty →
      2 ^ #D ≤ ∑ x ∈ S, 2 ^ #(D.filter fun i => flip x i ∉ S) := by
  induction D using Finset.induction_on with
  | empty =>
    intro S hS
    simpa using hS.card_pos
  | insert d D hd ih =>
    intro S hS
    have hcard : #(insert d D) = #D + 1 := card_insert_of_notMem hd
    -- the part of `S` with a fixed value at `d` is a set to which the induction applies
    have key : ∀ b : Bool, (S.filter fun z => z d = b).Nonempty →
        2 ^ #D ≤ ∑ x ∈ S.filter (fun z => z d = b), 2 ^ #(D.filter fun i => flip x i ∉ S) := by
      intro b hb
      refine (ih _ hb).trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      have hxb : x d = b := (mem_filter.mp hx).2
      have hfil : (D.filter fun i => flip x i ∉ S.filter fun z => z d = b) =
          D.filter fun i => flip x i ∉ S := by
        refine filter_congr fun i hi => ?_
        have hdi : d ≠ i := fun h => hd (h ▸ hi)
        rw [mem_filter, flip_of_ne x hdi]
        exact not_congr ⟨fun h => h.1, fun h => ⟨h, hxb⟩⟩
      rw [hfil]
    by_cases hall : ∀ x ∈ S, flip x d ∉ S
    · -- every point is isolated in direction `d`: a factor `2`
      calc 2 ^ #(insert d D) = 2 * 2 ^ #D := by rw [hcard, pow_succ']
        _ ≤ 2 * ∑ x ∈ S, 2 ^ #(D.filter fun i => flip x i ∉ S) :=
            Nat.mul_le_mul_left _ (ih S hS)
        _ = ∑ x ∈ S, 2 ^ #((insert d D).filter fun i => flip x i ∉ S) := by
            rw [mul_sum]
            refine sum_congr rfl fun x hx => ?_
            have hnot : d ∉ D.filter fun i => flip x i ∉ S := fun h => hd (mem_filter.mp h).1
            have hins : ((insert d D).filter fun i => flip x i ∉ S) =
                insert d (D.filter fun i => flip x i ∉ S) := by
              rw [filter_insert]
              simp only [hall x hx, not_false_eq_true, ↓reduceIte]
            rw [hins, card_insert_of_notMem hnot, pow_succ']
    · -- some point has its neighbour in direction `d` in `S`: both halves are nonempty
      push Not at hall
      obtain ⟨x0, hx0, hx0'⟩ := hall
      have h1 : (S.filter fun z => z d = x0 d).Nonempty := ⟨x0, mem_filter.mpr ⟨hx0, rfl⟩⟩
      have h2 : (S.filter fun z => z d = !x0 d).Nonempty :=
        ⟨flip x0 d, mem_filter.mpr ⟨hx0', flip_same x0 d⟩⟩
      have hnot : (S.filter fun z => ¬ z d = x0 d) = S.filter fun z => z d = !x0 d := by
        refine filter_congr fun z _ => ?_
        cases z d <;> cases x0 d <;> simp
      calc 2 ^ #(insert d D) = 2 ^ #D + 2 ^ #D := by rw [hcard, pow_succ, mul_two]
        _ ≤ ∑ x ∈ S.filter (fun z => z d = x0 d), 2 ^ #(D.filter fun i => flip x i ∉ S) +
            ∑ x ∈ S.filter (fun z => ¬ z d = x0 d), 2 ^ #(D.filter fun i => flip x i ∉ S) := by
            rw [hnot]
            exact Nat.add_le_add (key _ h1) (key _ h2)
        _ = ∑ x ∈ S, 2 ^ #(D.filter fun i => flip x i ∉ S) :=
            sum_filter_add_sum_filter_not S _ _
        _ ≤ ∑ x ∈ S, 2 ^ #((insert d D).filter fun i => flip x i ∉ S) :=
            sum_le_sum fun x _ => Nat.pow_le_pow_right (by norm_num)
              (card_le_card (filter_subset_filter _ (subset_insert d D)))

/-- **The key inequality.** For a satisfiable `φ`, the sum over all solutions `x` of
`2 ^ (number of directions in which x is isolated)` is at least `2 ^ n`. -/
theorem two_pow_le_sum_isoDirs {φ : CNF (Fin n)} (hφ : Satisfiable φ) :
    2 ^ n ≤ ∑ x ∈ solutions φ, 2 ^ #(isoDirs φ x) := by
  obtain ⟨x0, hx0⟩ := hφ
  have h := two_pow_card_le_sum_isolated (univ : Finset (Fin n)) (solutions φ)
    ⟨x0, mem_solutions.mpr hx0⟩
  rw [card_univ, Fintype.card_fin] at h
  refine h.trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  have : (univ.filter fun i => flip x i ∉ solutions φ) = isoDirs φ x := by
    ext i
    simp
  rw [this]

/-! ## The success probability of one run -/

/-- The random inputs `(π, y)` on which the run outputs a satisfying assignment. -/
def successSet (φ : CNF (Fin n)) : Finset (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
  univ.filter fun p => satCNF (ppz φ p.1 p.2) φ

/-- The random inputs `(π, y)` on which the run outputs the assignment `x`. -/
def findSet (φ : CNF (Fin n)) (x : Fin n → Bool) :
    Finset (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
  univ.filter fun p => ppz φ p.1 p.2 = x

@[simp] theorem mem_successSet {φ : CNF (Fin n)} {p : Equiv.Perm (Fin n) × (Fin n → Bool)} :
    p ∈ successSet φ ↔ satCNF (ppz φ p.1 p.2) φ := by
  simp [successSet]

@[simp] theorem mem_findSet {φ : CNF (Fin n)} {x : Fin n → Bool}
    {p : Equiv.Perm (Fin n) × (Fin n → Bool)} : p ∈ findSet φ x ↔ ppz φ p.1 p.2 = x := by
  simp [findSet]

/-- There are `n! * 2 ^ n` random inputs `(π, y)`. -/
theorem card_inputs (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) = n.factorial * 2 ^ n := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

theorem card_successSet (φ : CNF (Fin n)) :
    #(successSet φ) = ∑ π : Equiv.Perm (Fin n), #{y : Fin n → Bool | satCNF (ppz φ π y) φ} := by
  unfold successSet
  simp only [card_filter]
  exact Fintype.sum_prod_type _

theorem card_findSet (φ : CNF (Fin n)) (x : Fin n → Bool) :
    #(findSet φ x) = ∑ π : Equiv.Perm (Fin n), #{y : Fin n → Bool | ppz φ π y = x} := by
  unfold findSet
  simp only [card_filter]
  exact Fintype.sum_prod_type _

/-- For nonnegative reals and `k ≥ 1`: `∑ b i ^ k ≤ (∑ b i) ^ k`. -/
theorem sum_pow_le_pow_sum_of_nonneg {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ s, b i ^ k ≤ (∑ i ∈ s, b i) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hB : 0 ≤ ∑ i ∈ s, b i := sum_nonneg hb
  calc ∑ i ∈ s, b i ^ (m + 1)
      ≤ ∑ i ∈ s, (∑ j ∈ s, b j) ^ m * b i := by
        refine sum_le_sum fun i hi => ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hb i hi) (single_le_sum hb hi) m) (hb i hi)
    _ = (∑ i ∈ s, b i) ^ (m + 1) := by rw [← mul_sum, pow_succ]

/-- The probability of finding a given solution, real exponent: for a solution `x` of a
`k`-CNF, at least `n! * 2 ^ (I / k)` of the random inputs make the run output `x`, where `I`
is the number of directions in which `x` is isolated. -/
theorem factorial_mul_rpow_le_card_findSet {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) {x : Fin n → Bool} (hx : satCNF x φ) :
    (n.factorial : ℝ) * (2 : ℝ) ^ ((#(isoDirs φ x) : ℝ) / k) ≤ #(findSet φ x) := by
  have h1 : ∑ π : Equiv.Perm (Fin n), 2 ^ #(forcedSet φ π x) ≤ #(findSet φ x) := by
    rw [card_findSet]
    exact sum_le_sum fun π _ => two_pow_card_forcedSet_le π hx
  have h2 : (∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ #(forcedSet φ π x)) ≤ (#(findSet φ x) : ℝ) := by
    exact_mod_cast h1
  exact (factorial_mul_two_rpow_le hk hw hx le_rfl).trans h2

/-- **The probability of finding a given solution.** For a solution `x` of a `k`-CNF that is
isolated in `I` directions, the run outputs `x` with probability at least
`2 ^ (-(n - I / k))`: with `N` the number of random inputs on which it does,
`n! ^ k * 2 ^ I ≤ N ^ k`. -/
theorem factorial_pow_mul_le_card_findSet_pow {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) {x : Fin n → Bool} (hx : satCNF x φ) :
    n.factorial ^ k * 2 ^ #(isoDirs φ x) ≤ #(findSet φ x) ^ k := by
  have h := factorial_mul_rpow_le_card_findSet hk hw hx
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((2 : ℝ) ^ ((#(isoDirs φ x) : ℝ) / k)) ^ k = 2 ^ #(isoDirs φ x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hk0,
      Real.rpow_natCast]
  have h4 := pow_le_pow_left₀ (by positivity) h k
  rw [mul_pow, h3] at h4
  exact_mod_cast h4

/-- The random inputs on which the run succeeds, against the solutions: at least
`n! * ∑ x, 2 ^ (I x / k)` inputs succeed, where `I x` is the number of directions in which
the solution `x` is isolated. -/
theorem factorial_mul_sum_rpow_le_card_successSet {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) :
    (n.factorial : ℝ) * ∑ x ∈ solutions φ, (2 : ℝ) ^ ((#(isoDirs φ x) : ℝ) / k) ≤
      #(successSet φ) := by
  have h1 : ∑ π : Equiv.Perm (Fin n), ∑ x ∈ solutions φ, 2 ^ #(forcedSet φ π x) ≤
      #(successSet φ) := by
    rw [card_successSet]
    exact sum_le_sum fun π _ => sum_two_pow_le_card_sat φ π
  have h2 : (∑ π : Equiv.Perm (Fin n), ∑ x ∈ solutions φ, (2 : ℝ) ^ #(forcedSet φ π x)) ≤
      (#(successSet φ) : ℝ) := by
    exact_mod_cast h1
  refine le_trans ?_ h2
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun x hx => factorial_mul_two_rpow_le hk hw (mem_solutions.mp hx) le_rfl

/-- For a satisfiable `k`-CNF, `∑ x, 2 ^ (I x / k) ≥ 2 ^ (n / k)` over the solutions `x`. -/
theorem two_rpow_le_sum_rpow {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hφ : Satisfiable φ) :
    (2 : ℝ) ^ ((n : ℝ) / k) ≤ ∑ x ∈ solutions φ, (2 : ℝ) ^ ((#(isoDirs φ x) : ℝ) / k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hroot : ∀ t : ℕ, ((2 : ℝ) ^ ((t : ℝ) / k)) ^ k = 2 ^ t := fun t => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hk0,
      Real.rpow_natCast]
  have h1 : ((2 ^ n : ℕ) : ℝ) ≤ ((∑ x ∈ solutions φ, 2 ^ #(isoDirs φ x) : ℕ) : ℝ) := by
    exact_mod_cast two_pow_le_sum_isoDirs hφ
  push_cast at h1
  have h2 : ∑ x ∈ solutions φ, ((2 : ℝ) ^ ((#(isoDirs φ x) : ℝ) / k)) ^ k ≤
      (∑ x ∈ solutions φ, (2 : ℝ) ^ ((#(isoDirs φ x) : ℝ) / k)) ^ k :=
    sum_pow_le_pow_sum_of_nonneg _ _ (fun _ _ => by positivity) hk
  simp only [hroot] at h2
  refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0)
    (sum_nonneg fun _ _ => by positivity) ?_
  rw [hroot]
  exact h1.trans h2

/-- **Success probability of one run, real exponent.** For a satisfiable `k`-CNF with
`k ≥ 1` on `n` variables, at least `n! * 2 ^ (n / k)` of the `n! * 2 ^ n` random inputs
`(π, y)` make the run output a satisfying assignment. -/
theorem factorial_mul_rpow_le_card_successSet {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hw : ∀ c ∈ φ, c.length ≤ k) (hφ : Satisfiable φ) :
    (n.factorial : ℝ) * (2 : ℝ) ^ ((n : ℝ) / k) ≤ #(successSet φ) :=
  (mul_le_mul_of_nonneg_left (two_rpow_le_sum_rpow hk hφ) (by positivity)).trans
    (factorial_mul_sum_rpow_le_card_successSet hk hw)

/-- **Success probability of one run of PPZ.** For a satisfiable `k`-CNF with `k ≥ 1` on `n`
variables, one run outputs a satisfying assignment with probability at least
`2 ^ (-(n - n / k))`: with `W` the number of random inputs `(π, y)` on which it does,
`n! ^ k * 2 ^ n ≤ W ^ k`. -/
theorem ppz_success {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hw : ∀ c ∈ φ, c.length ≤ k)
    (hφ : Satisfiable φ) : n.factorial ^ k * 2 ^ n ≤ #(successSet φ) ^ k := by
  have h := factorial_mul_rpow_le_card_successSet hk hw hφ
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((2 : ℝ) ^ ((n : ℝ) / k)) ^ k = 2 ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hk0,
      Real.rpow_natCast]
  have h4 := pow_le_pow_left₀ (by positivity) h k
  rw [mul_pow, h3] at h4
  exact_mod_cast h4

/-- The same bound with the total number `n! * 2 ^ n` of random inputs on the left:
`(n! * 2 ^ n) ^ k ≤ W ^ k * 2 ^ (n * (k - 1))`. -/
theorem ppz_success_mul {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hw : ∀ c ∈ φ, c.length ≤ k)
    (hφ : Satisfiable φ) :
    (n.factorial * 2 ^ n) ^ k ≤ #(successSet φ) ^ k * 2 ^ (n * (k - 1)) := by
  have hexp : n * k = n + n * (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  calc (n.factorial * 2 ^ n) ^ k = n.factorial ^ k * 2 ^ n * 2 ^ (n * (k - 1)) := by
        rw [mul_pow, ← pow_mul, hexp, pow_add, mul_assoc]
    _ ≤ #(successSet φ) ^ k * 2 ^ (n * (k - 1)) :=
        Nat.mul_le_mul_right _ (ppz_success hk hw hφ)

/-- **Success probability of one run, as a probability.** The fraction of random inputs on
which the run outputs a satisfying assignment is at least `2 ^ (-(n - n / k))`. -/
theorem ppz_success_prob {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hw : ∀ c ∈ φ, c.length ≤ k)
    (hφ : Satisfiable φ) :
    (2 : ℝ) ^ (-((n : ℝ) - (n : ℝ) / k)) ≤
      (#(successSet φ) : ℝ) / ((n.factorial : ℝ) * 2 ^ n) := by
  have h := factorial_mul_rpow_le_card_successSet hk hw hφ
  have hN : (0 : ℝ) < (n.factorial : ℝ) * 2 ^ n := by positivity
  have hsplit : (2 : ℝ) ^ (-((n : ℝ) - (n : ℝ) / k)) = (2 : ℝ) ^ ((n : ℝ) / k) / 2 ^ n := by
    rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_natCast]
  rw [hsplit, le_div_iff₀ hN]
  calc (2 : ℝ) ^ ((n : ℝ) / k) / 2 ^ n * ((n.factorial : ℝ) * 2 ^ n)
      = (n.factorial : ℝ) * (2 : ℝ) ^ ((n : ℝ) / k) := by field_simp
    _ ≤ #(successSet φ) := h

/-! ## Sanity checks -/

/-- If `φ` is unsatisfiable, no run outputs a satisfying assignment. -/
theorem successSet_eq_empty {φ : CNF (Fin n)} (hφ : ¬ Satisfiable φ) : successSet φ = ∅ := by
  ext p
  simp only [mem_successSet, notMem_empty, iff_false]
  exact fun h => hφ ⟨_, h⟩

/-- For `k = 1`: on a satisfiable conjunction of literals, every run outputs a satisfying
assignment. -/
theorem ppz_sat_of_width_one {φ : CNF (Fin n)} (hw : ∀ c ∈ φ, c.length ≤ 1)
    (hφ : Satisfiable φ) (π : Equiv.Perm (Fin n)) (y : Fin n → Bool) :
    satCNF (ppz φ π y) φ := by
  have h := ppz_success (k := 1) le_rfl hw hφ
  rw [pow_one, pow_one, ← card_inputs] at h
  have huniv : successSet φ = univ :=
    (successSet φ).eq_univ_of_card (le_antisymm (card_le_univ _) h)
  have hmem : (π, y) ∈ successSet φ := huniv ▸ mem_univ _
  exact mem_successSet.mp hmem

/-- The hypotheses of `ppz_success` can be met with `k = n ≥ 1`: the parity CNF is
satisfiable and has width `n`. -/
theorem ppz_success_parityCNF (hn : 0 < n) :
    n.factorial ^ n * 2 ^ n ≤ #(successSet (parityCNF n)) ^ n := by
  have hpos : 0 < #{x : Fin n → Bool | OddParity x} := by
    rw [card_oddParity hn]
    positivity
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  exact ppz_success hn length_le_of_mem_parityCNF
    ⟨x, (satCNF_parityCNF x).mpr (mem_filter.mp hx).2⟩

/-! ## Independent runs -/

/-- The `t`-tuples of random inputs on which all `t` runs fail. -/
def allFail (φ : CNF (Fin n)) (t : ℕ) :
    Finset (Fin t → Equiv.Perm (Fin n) × (Fin n → Bool)) :=
  univ.filter fun f => ∀ r, ¬ satCNF (ppz φ (f r).1 (f r).2) φ

/-- The number of `t`-tuples of random inputs on which all runs fail is the `t`-th power of
the number of random inputs on which one run fails. -/
theorem card_allFail (φ : CNF (Fin n)) (t : ℕ) :
    #(allFail φ t) = (n.factorial * 2 ^ n - #(successSet φ)) ^ t := by
  have hpi : allFail φ t = Fintype.piFinset fun _ : Fin t =>
      (univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
        ¬ satCNF (ppz φ p.1 p.2) φ) := by
    ext f
    simp [allFail, Fintype.mem_piFinset]
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Equiv.Perm (Fin n) × (Fin n → Bool))))
    (fun p => satCNF (ppz φ p.1 p.2) φ)
  rw [card_univ, card_inputs] at hsplit
  have hfail : #(univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      ¬ satCNF (ppz φ p.1 p.2) φ) = n.factorial * 2 ^ n - #(successSet φ) := by
    unfold successSet
    omega
  rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hfail]

/-- **Failure probability of `t` independent runs.** For a satisfiable `k`-CNF with `k ≥ 1`,
the fraction of `t`-tuples of random inputs on which all `t` runs fail is at most
`(1 - 2 ^ (-(n - n / k))) ^ t`. -/
theorem allFail_prob_le {φ : CNF (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hw : ∀ c ∈ φ, c.length ≤ k)
    (hφ : Satisfiable φ) (t : ℕ) :
    (#(allFail φ t) : ℝ) / ((n.factorial : ℝ) * 2 ^ n) ^ t ≤
      (1 - (2 : ℝ) ^ (-((n : ℝ) - (n : ℝ) / k))) ^ t := by
  have hN : (0 : ℝ) < (n.factorial : ℝ) * 2 ^ n := by positivity
  have hle : #(successSet φ) ≤ n.factorial * 2 ^ n := by
    rw [← card_inputs]
    exact card_le_univ _
  have hcast : (#(allFail φ t) : ℝ) =
      ((n.factorial : ℝ) * 2 ^ n - (#(successSet φ) : ℝ)) ^ t := by
    rw [card_allFail]
    push_cast [Nat.cast_sub hle]
    ring
  have hW : (#(successSet φ) : ℝ) ≤ (n.factorial : ℝ) * 2 ^ n := by exact_mod_cast hle
  rw [hcast, ← div_pow]
  refine pow_le_pow_left₀ (div_nonneg (by linarith) hN.le) ?_ t
  rw [sub_div, div_self hN.ne']
  have hp := ppz_success_prob hk hw hφ
  linarith

end PvsNP.PPZ
