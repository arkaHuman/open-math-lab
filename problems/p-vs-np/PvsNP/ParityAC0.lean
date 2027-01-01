import Mathlib
import PvsNP.Switching

/-!
# Parity is not computed by small constant-depth circuits

This file derives the classical lower bound for parity against unbounded fan-in circuits of
constant depth (the class AC⁰) from the switching lemma of `PvsNP.Switching`.

## Circuits and the size measure

`Ckt n` is the type of unbounded fan-in formulas over the literals of `n` variables: `lit i b`
(variable `i` has value `b`), and `and cs`, `or cs` for arbitrary lists `cs` of formulas.
Negations occur at the literals only, which loses no generality by De Morgan's laws. Formulas
need not be layered or alternating. `Ckt.depth` counts gates on the longest path (literals
have depth `0`). `Ckt.size` is the number of AND/OR gates of the formula, as a tree; literals
are free. A circuit with shared gates is modelled by a list `G` of gates closed under taking
inputs (`Ckt.SubClosed`); its size is `G.length`, so a gate that is used several times is
counted once.

## Main results

* Depth 2, directly (Step A). In a DNF computing parity or its negation every satisfiable
  term mentions all `n` variables (`mem_vars_of_evalDNF_eq_parity`), so the DNF has width at
  least `n` (`le_width_of_evalDNF_eq_parity`) and at least `2 ^ (n - 1)` terms
  (`two_pow_le_length_of_parity`); the same for CNFs (`two_pow_le_length_of_parity_cnf`).
  This is tight: `parityDNF` has exactly `2 ^ (n - 1)` terms.
* Decision trees (Step B): a decision tree computing parity or its negation on the inputs
  agreeing with a restriction `ρ` has depth at least the number of free variables of `ρ`
  (`card_stars_le_depth_of_parity`).
* `ext_switching`: the switching lemma among the restrictions that extend a given one.
  `exists_good_restriction`: one round of the restriction argument, with a union bound.
* Constant depth: let `t ≥ 2` and `n ≥ 17 * t * (16 * t + 1) ^ (d - 2)`. A circuit of depth at
  most `d` computing the parity of `n` bits has at least `2 ^ t` gates
  (`parity_circuit_lower_bound` for circuits with shared gates, `parity_lower_bound` for
  formulas). In simpler form (`parity_circuit_lower_bound_pow`, `parity_lower_bound_pow`):
  `n ≥ (17 * t) ^ (d - 1)` forces size at least `2 ^ t`, i.e. the size is at least
  `2 ^ (n ^ (1 / (d - 1)) / 17)`, the classical shape of the bound. `parity_depth_three` is
  the case `d = 3`.
* `parity_circuit_superpolynomial`, `parity_superpolynomial`: for `d ≥ 2`, `c ≥ 1` and
  `n ≥ 2 ^ (34 * c * (d - 1) ^ 2)`, every circuit (or formula) of depth at most `d` computing
  the parity of `n` bits has more than `n ^ c` gates. So no family of constant depth and
  polynomial size computes parity: parity is not in AC⁰.
* `exists_parity_ckt`: parity of `n ≥ 1` bits has a depth-2 formula with `2 ^ (n - 1) + 1`
  gates, so the hypotheses of the lower bounds are satisfiable.

## Idea of the proof

Fix a circuit with fewer than `2 ^ t` gates. Keep the invariant "under the current
restriction, every gate of depth at most `j` is computed by a decision tree of depth less
than `t`". A decision tree of depth less than `t` is a DNF of width less than `t` (one term
per accepting path) and so is its negation; hence a gate of depth `j + 1` is, under the
current restriction, an OR of such DNFs, or the negation of one. By the switching lemma all
but a `2 ^ (-t)` fraction of the further restrictions that keep one variable in `16 * t + 1`
free turn this DNF into a decision tree of depth less than `t` again. As there are fewer
than `2 ^ t` gates, one further restriction works for all gates of depth `j + 1` at once
(`exists_restriction_of_level`). The first round is cheaper: gates of depth `1` are DNFs of
width `1`, and keeping one variable in `17` is enough. After `d - 1` rounds `t` variables are
still free, and the output gate or its negation is a DNF of width less than `t` on them.
Such a DNF cannot compute parity: flip a free variable that a satisfied term does not mention
(`card_stars_le_of_parity`).

## What is not proved

This is a lower bound for constant-depth circuits only, with unoptimized constants; it is
not Håstad's optimal bound. It gives nothing for circuits of unbounded depth, and it says
nothing about P versus NP.
-/

namespace PvsNP.AC0

open Finset PvsNP.Switching

variable {n : ℕ}

/-! ## Parity -/

/-- The parity of `n` bits: `true` exactly when an odd number of the bits are `true`. -/
def parity (x : Fin n → Bool) : Bool := decide (Odd #{i | x i = true})

/-- The input `x` with bit `i` flipped. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

theorem flip_of_ne {x : Fin n → Bool} {i j : Fin n} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, Function.update_of_ne h]

theorem flip_self (x : Fin n → Bool) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

theorem flip_flip (x : Fin n → Bool) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip]
  · simp [flip_of_ne h]

/-- Flipping one bit changes the parity. -/
theorem parity_flip (x : Fin n → Bool) (i : Fin n) : parity (flip x i) = !parity x := by
  have key : ∀ y : Fin n → Bool, y i = false → parity (flip y i) = !parity y := by
    intro y hy
    have h1 : ({j | flip y i j = true} : Finset (Fin n)) =
        insert i ({j | y j = true} : Finset (Fin n)) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [flip_self, hy]
      · simp [flip_of_ne hj, hj]
    have h2 : i ∉ ({j | y j = true} : Finset (Fin n)) := by simp [hy]
    unfold parity
    rw [h1, Finset.card_insert_of_notMem h2]
    simp only [Nat.odd_add_one, decide_not]
  cases hx : x i
  · exact key x hx
  · have := key (flip x i) (by simp [flip_self, hx])
    rw [flip_flip] at this
    rw [this]
    simp

/-- The restriction that leaves every variable free. -/
def allStar (n : ℕ) : Restr n := fun _ => none

theorem agrees_allStar (x : Fin n → Bool) : Agrees (allStar n) x := by
  intro i b h
  cases h

theorem card_stars_allStar : #(stars (allStar n)) = n := by
  simp [stars, allStar]

/-- The total assignment that extends `ρ` by `false` on the free variables. -/
def completion (ρ : Restr n) : Fin n → Bool := fun i => (ρ i).getD false

theorem agrees_completion (ρ : Restr n) : Agrees ρ (completion ρ) := by
  intro i b h
  simp [completion, h]

theorem agrees_flip {ρ : Restr n} {x : Fin n → Bool} {i : Fin n} (hx : Agrees ρ x)
    (hi : ρ i = none) : Agrees ρ (flip x i) := by
  intro j b hj
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hj
    cases hj
  rw [flip_of_ne hne]
  exact hx j b hj

theorem mem_stars {ρ : Restr n} {i : Fin n} : i ∈ stars ρ ↔ ρ i = none := by
  simp [stars]

/-- If `ρ` leaves a variable free, both parities occur among the inputs agreeing with `ρ`. -/
theorem exists_agrees_parity {ρ : Restr n} {i : Fin n} (hi : ρ i = none) (c : Bool) :
    ∃ x, Agrees ρ x ∧ parity x = c := by
  by_cases h : parity (completion ρ) = c
  · exact ⟨_, agrees_completion ρ, h⟩
  · refine ⟨flip (completion ρ) i, agrees_flip (agrees_completion ρ) hi, ?_⟩
    rw [parity_flip]
    cases hp : parity (completion ρ) <;> cases c <;> simp_all

/-- The number of inputs of each parity. -/
theorem card_parity_eq (hn : 1 ≤ n) (c : Bool) :
    #{x : Fin n → Bool | parity x = c} = 2 ^ (n - 1) := by
  have i₀ : Fin n := ⟨0, hn⟩
  have hbij : #{x : Fin n → Bool | parity x = c} = #{x : Fin n → Bool | ¬ parity x = c} := by
    apply Finset.card_nbij' (fun x => flip x i₀) (fun x => flip x i₀)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      rw [parity_flip, hx.2]
      cases c <;> simp
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      rw [parity_flip]
      cases hp : parity x <;> cases c <;> simp_all
    · intro x _
      exact flip_flip x i₀
    · intro x _
      exact flip_flip x i₀
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    (fun x => parity x = c)
  have hcard : #(univ : Finset (Fin n → Bool)) = 2 ^ n := by simp
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-! ## Step A: DNFs for parity are wide and long -/

theorem sat_flip {T : Term n} {x : Fin n → Bool} {i : Fin n} (hi : i ∉ vars T)
    (h : ∀ l ∈ T, x l.1 = l.2) : ∀ l ∈ T, flip x i l.1 = l.2 := by
  intro l hl
  have hne : l.1 ≠ i := fun e => hi (e ▸ fst_mem_vars hl)
  rw [flip_of_ne hne]
  exact h l hl

/-- If a DNF computes parity (`b = false`) or its negation (`b = true`) on the inputs agreeing
with `ρ`, then every term satisfied by such an input mentions every free variable of `ρ`. -/
theorem mem_vars_of_parity {F : List (Term n)} {ρ : Restr n} {b : Bool}
    (hF : ∀ x, Agrees ρ x → evalDNF F x = xor (parity x) b) {x : Fin n → Bool}
    (hx : Agrees ρ x) {T : Term n} (hT : T ∈ F) (hsat : ∀ l ∈ T, x l.1 = l.2) {i : Fin n}
    (hi : ρ i = none) : i ∈ vars T := by
  by_contra hni
  have h1 : evalDNF F x = true := (evalDNF_eq_true_iff F x).2 ⟨T, hT, hsat⟩
  have h2 : evalDNF F (flip x i) = true :=
    (evalDNF_eq_true_iff F _).2 ⟨T, hT, sat_flip hni hsat⟩
  rw [hF x hx] at h1
  rw [hF _ (agrees_flip hx hi), parity_flip] at h2
  cases hp : parity x <;> cases b <;> simp_all

/-- A DNF of width at most `k` cannot compute parity or its negation on the inputs agreeing
with a restriction that has more than `k` free variables. -/
theorem card_stars_le_of_parity {F : List (Term n)} {k : ℕ} (hk : ∀ T ∈ F, T.length ≤ k)
    {ρ : Restr n} {b : Bool} (hF : ∀ x, Agrees ρ x → evalDNF F x = xor (parity x) b) :
    #(stars ρ) ≤ k := by
  rcases Finset.eq_empty_or_nonempty (stars ρ) with h0 | ⟨i, hi⟩
  · simp [h0]
  obtain ⟨x, hx, hpx⟩ := exists_agrees_parity (mem_stars.1 hi) (!b)
  have h1 : evalDNF F x = true := by
    rw [hF x hx, hpx]
    cases b <;> rfl
  obtain ⟨T, hT, hsat⟩ := (evalDNF_eq_true_iff F x).1 h1
  have hsub : stars ρ ⊆ (vars T).toFinset := by
    intro j hj
    rw [List.mem_toFinset]
    exact mem_vars_of_parity hF hx hT hsat (mem_stars.1 hj)
  calc #(stars ρ) ≤ #(vars T).toFinset := Finset.card_le_card hsub
    _ ≤ (vars T).length := List.toFinset_card_le _
    _ = T.length := by simp [vars]
    _ ≤ k := hk T hT

/-- **Step A, terms.** In a DNF computing parity or its negation, every satisfiable term
mentions all `n` variables. -/
theorem mem_vars_of_evalDNF_eq_parity {F : List (Term n)} {b : Bool}
    (hF : ∀ x, evalDNF F x = xor (parity x) b) {T : Term n} (hT : T ∈ F) {x : Fin n → Bool}
    (hsat : ∀ l ∈ T, x l.1 = l.2) (i : Fin n) : i ∈ vars T :=
  mem_vars_of_parity (ρ := allStar n) (fun x _ => hF x) (agrees_allStar x) hT hsat rfl

/-- If every term of a DNF computing parity or its negation on `n` variables has at most `k`
literals, then `n ≤ k`: such a DNF has width at least `n`. -/
theorem le_width_of_evalDNF_eq_parity {F : List (Term n)} {k : ℕ} (hk : ∀ T ∈ F, T.length ≤ k)
    {b : Bool} (hF : ∀ x, evalDNF F x = xor (parity x) b) : n ≤ k := by
  have := card_stars_le_of_parity (ρ := allStar n) hk (fun x _ => hF x)
  rwa [card_stars_allStar] at this

/-- **Step A, size.** A DNF computing parity or its negation on `n ≥ 1` variables has at
least `2 ^ (n - 1)` terms. -/
theorem two_pow_le_length_of_parity (hn : 1 ≤ n) {F : List (Term n)} {b : Bool}
    (hF : ∀ x, evalDNF F x = xor (parity x) b) : 2 ^ (n - 1) ≤ F.length := by
  have hex : ∀ x : Fin n → Bool, parity x = !b → ∃ T ∈ F, ∀ l ∈ T, x l.1 = l.2 := by
    intro x hx
    apply (evalDNF_eq_true_iff F x).1
    rw [hF, hx]
    cases b <;> rfl
  choose! g hg using hex
  rw [← card_parity_eq hn (!b)]
  calc #{x : Fin n → Bool | parity x = !b} ≤ #F.toFinset := by
        apply Finset.card_le_card_of_injOn g
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          simpa using (hg x hx.2).1
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          funext i
          have hi := mem_vars_of_evalDNF_eq_parity hF (hg x hx.2).1 (hg x hx.2).2 i
          obtain ⟨l, hl, rfl⟩ := mem_vars.1 hi
          rw [(hg x hx.2).2 l hl, ← (hg y hy.2).2 l (hxy ▸ hl)]
    _ ≤ F.length := List.toFinset_card_le F

/-- The term that is true exactly on the input `x`. -/
def fullTerm (x : Fin n → Bool) : Term n := (List.finRange n).map fun i => (i, x i)

theorem sat_fullTerm_iff (x y : Fin n → Bool) : (∀ l ∈ fullTerm x, y l.1 = l.2) ↔ y = x := by
  simp [fullTerm, funext_iff]

/-- The DNF with one full term for every input of odd parity. -/
noncomputable def parityDNF (n : ℕ) : List (Term n) :=
  ({x | parity x = true} : Finset (Fin n → Bool)).toList.map fullTerm

/-- **Step A is tight.** Parity is computed by a DNF with `2 ^ (n - 1)` terms. -/
theorem evalDNF_parityDNF (x : Fin n → Bool) : evalDNF (parityDNF n) x = parity x := by
  rw [Bool.eq_iff_iff, evalDNF_eq_true_iff]
  constructor
  · rintro ⟨T, hT, hsat⟩
    simp only [parityDNF, List.mem_map, Finset.mem_toList, Finset.mem_filter, mem_univ,
      true_and] at hT
    obtain ⟨y, hy, rfl⟩ := hT
    rw [(sat_fullTerm_iff y x).1 hsat]
    exact hy
  · intro hx
    refine ⟨fullTerm x, ?_, (sat_fullTerm_iff x x).2 rfl⟩
    simp only [parityDNF, List.mem_map, Finset.mem_toList, Finset.mem_filter, mem_univ,
      true_and]
    exact ⟨x, hx, rfl⟩

theorem length_parityDNF (hn : 1 ≤ n) : (parityDNF n).length = 2 ^ (n - 1) := by
  simp [parityDNF, card_parity_eq hn]

/-- The value of a CNF: a conjunction of clauses, each clause a disjunction of literals. -/
def evalCNF (G : List (Term n)) (x : Fin n → Bool) : Bool :=
  G.all fun cl => cl.any fun l => x l.1 == l.2

/-- The term whose literals are the negations of the literals of a clause. -/
def negTerm (T : Term n) : Term n := T.map fun l => (l.1, !l.2)

/-- De Morgan: a CNF is the negation of the DNF of the negated clauses. -/
theorem evalCNF_eq_not_evalDNF (G : List (Term n)) (x : Fin n → Bool) :
    evalCNF G x = !evalDNF (G.map negTerm) x := by
  have h : ∀ cl : Term n, (cl.any fun l => x l.1 == l.2) = !evalTerm (negTerm cl) x := by
    intro cl
    induction cl with
    | nil => rfl
    | cons l cl ih =>
      simp only [List.any_cons, ih, evalTerm, negTerm, List.map_cons, List.all_cons]
      cases x l.1 <;> cases l.2 <;> simp
  induction G with
  | nil => rfl
  | cons cl G ih =>
    simp only [evalCNF, List.all_cons, List.map_cons, evalDNF, List.any_cons, h] at ih ⊢
    rw [ih]
    simp

/-- **Step A for CNFs.** A CNF computing parity or its negation on `n ≥ 1` variables has at
least `2 ^ (n - 1)` clauses. -/
theorem two_pow_le_length_of_parity_cnf (hn : 1 ≤ n) {G : List (Term n)} {b : Bool}
    (hG : ∀ x, evalCNF G x = xor (parity x) b) : 2 ^ (n - 1) ≤ G.length := by
  have h := two_pow_le_length_of_parity hn (F := G.map negTerm) (b := !b) (fun x => by
    have hx := hG x
    rw [evalCNF_eq_not_evalDNF] at hx
    cases h1 : evalDNF (G.map negTerm) x <;> cases h2 : parity x <;> cases b <;> simp_all)
  simpa using h

/-! ## Step B: decision trees for parity query every free variable -/

/-- A decision tree whose depth is less than the number of free variables of `ρ` gives the
same answer on two inputs that agree with `ρ` and differ in exactly one bit. -/
theorem exists_flip_eval_eq (t : DTree n) :
    ∀ ρ : Restr n, t.depth < #(stars ρ) →
      ∃ x i, Agrees ρ x ∧ ρ i = none ∧ t.eval (flip x i) = t.eval x := by
  induction t with
  | leaf b =>
    intro ρ h
    obtain ⟨i, hi⟩ : (stars ρ).Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨completion ρ, i, agrees_completion ρ, mem_stars.1 hi, rfl⟩
  | query j t₀ t₁ ih₀ ih₁ =>
    intro ρ h
    simp only [DTree.depth] at h
    cases hj : ρ j with
    | some c =>
      cases c with
      | false =>
        obtain ⟨x, i, hx, hi, he⟩ := ih₀ ρ (by omega)
        refine ⟨x, i, hx, hi, ?_⟩
        have hxj : x j = false := hx j false hj
        have hji : j ≠ i := by
          rintro rfl
          rw [hi] at hj
          cases hj
        simp [DTree.eval, flip_of_ne hji, hxj, he]
      | true =>
        obtain ⟨x, i, hx, hi, he⟩ := ih₁ ρ (by omega)
        refine ⟨x, i, hx, hi, ?_⟩
        have hxj : x j = true := hx j true hj
        have hji : j ≠ i := by
          rintro rfl
          rw [hi] at hj
          cases hj
        simp [DTree.eval, flip_of_ne hji, hxj, he]
    | none =>
      have hstars : #(stars (Function.update ρ j (some false))) + 1 = #(stars ρ) := by
        have e : stars (Function.update ρ j (some false)) = (stars ρ).erase j := by
          ext a
          by_cases ha : a = j
          · subst ha
            simp [stars]
          · simp [stars, ha]
        rw [e]
        exact Finset.card_erase_add_one (mem_stars.2 hj)
      obtain ⟨x, i, hx, hi, he⟩ := ih₀ (Function.update ρ j (some false)) (by omega)
      have hij : i ≠ j := by
        rintro rfl
        simp at hi
      have hxj : x j = false := hx j false (by simp)
      have hx' : Agrees ρ x := by
        intro a b hab
        have haj : a ≠ j := by
          rintro rfl
          rw [hj] at hab
          cases hab
        exact hx a b (by rw [Function.update_of_ne haj]; exact hab)
      refine ⟨x, i, hx', by rwa [Function.update_of_ne hij] at hi, ?_⟩
      simp [DTree.eval, flip_of_ne hij.symm, hxj, he]

/-- **Step B.** A decision tree computing parity or its negation on all inputs agreeing with
`ρ` has depth at least the number of free variables of `ρ`. -/
theorem card_stars_le_depth_of_parity {t : DTree n} {ρ : Restr n} {b : Bool}
    (h : ∀ x, Agrees ρ x → t.eval x = xor (parity x) b) : #(stars ρ) ≤ t.depth := by
  by_contra hlt
  obtain ⟨x, i, hx, hi, he⟩ := exists_flip_eval_eq t ρ (not_le.1 hlt)
  rw [h x hx, h _ (agrees_flip hx hi), parity_flip] at he
  cases hp : parity x <;> cases b <;> simp_all

/-! ## The switching lemma relative to a base restriction -/

/-- `ρ` extends `ρ₀`: it agrees with `ρ₀` on every variable that `ρ₀` sets. -/
def Extends (ρ₀ ρ : Restr n) : Prop := ∀ i, ρ₀ i ≠ none → ρ i = ρ₀ i

instance (ρ₀ ρ : Restr n) : Decidable (Extends ρ₀ ρ) := by
  unfold Extends; infer_instance

theorem Extends.agrees {ρ₀ ρ : Restr n} (h : Extends ρ₀ ρ) {x : Fin n → Bool}
    (hx : Agrees ρ x) : Agrees ρ₀ x := by
  intro i b hb
  exact hx i b (by rw [h i (by rw [hb]; simp), hb])

theorem Extends.stars_subset {ρ₀ ρ : Restr n} (h : Extends ρ₀ ρ) : stars ρ ⊆ stars ρ₀ := by
  intro i hi
  rw [mem_stars] at hi ⊢
  by_contra h0
  rw [h i h0] at hi
  exact h0 hi

theorem extends_allStar (ρ : Restr n) : Extends (allStar n) ρ := fun _ h => absurd rfl h

/-- The restrictions that extend `ρ₀` and have exactly `ℓ` free variables. -/
def RExt (ρ₀ : Restr n) (ℓ : ℕ) : Finset (Restr n) := {ρ ∈ R n ℓ | Extends ρ₀ ρ}

theorem mem_RExt {ρ₀ ρ : Restr n} {ℓ : ℕ} :
    ρ ∈ RExt ρ₀ ℓ ↔ #(stars ρ) = ℓ ∧ Extends ρ₀ ρ := by
  simp [RExt, mem_R]

/-- **Switching lemma relative to `ρ₀`, counting form.** Razborov's encoding of a restriction
extends it, so the count of `PvsNP.Switching.card_depth_ge_le` also holds among the
restrictions extending a fixed `ρ₀`. -/
theorem card_ext_depth_ge_le (ρ₀ : Restr n) (F : List (Term n)) (k : ℕ)
    (hk : ∀ T ∈ F, T.length ≤ k) (hnd : ∀ T ∈ F, (vars T).Nodup) (ℓ s : ℕ) :
    #{ρ ∈ RExt ρ₀ ℓ | s ≤ depth F ρ} ≤ #(RExt ρ₀ (ℓ - s)) * (4 * k) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : ({ρ ∈ RExt ρ₀ ℓ | s ≤ depth F ρ} : Finset (Restr n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ _
      rw [depth_eq_zero_of_width_zero F hk ρ]
      omega
    simp [h0]
  have : NeZero k := ⟨hk0.ne'⟩
  let C : Finset (List (Fin k × Bool × Bool)) :=
    (Finset.univ : Finset (List.Vector (Fin k × Bool × Bool) s)).image List.Vector.toList
  have hC : #C ≤ (4 * k) ^ s := by
    calc #C ≤ #(Finset.univ : Finset (List.Vector (Fin k × Bool × Bool) s)) :=
          Finset.card_image_le
      _ = (4 * k) ^ s := by
          rw [Finset.card_univ, card_vector]
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          ring
  calc #{ρ ∈ RExt ρ₀ ℓ | s ≤ depth F ρ} ≤ #(RExt ρ₀ (ℓ - s) ×ˢ C) := by
        apply Finset.card_le_card_of_injOn (fun ρ => enc k F ρ s)
        · intro ρ hρ
          rw [Finset.mem_coe, Finset.mem_filter, mem_RExt] at hρ
          rw [Finset.mem_coe, Finset.mem_product, mem_RExt]
          beta_reduce
          have := card_stars_enc k F hnd ρ s hs hρ.2
          refine ⟨⟨by omega, fun i hi => ?_⟩, ?_⟩
          · rw [enc_extends k F ρ s i (by rw [hρ.1.2 i hi]; exact hi), hρ.1.2 i hi]
          · exact Finset.mem_image.2 ⟨⟨_, length_enc k F ρ s hs hρ.2⟩, Finset.mem_univ _, rfl⟩
        · intro ρ₁ h₁ ρ₂ h₂ he
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          exact enc_injective k F hk hnd ρ₁ ρ₂ s hs h₁.2 h₂.2 he
    _ = #(RExt ρ₀ (ℓ - s)) * #C := Finset.card_product _ _
    _ ≤ #(RExt ρ₀ (ℓ - s)) * (4 * k) ^ s := Nat.mul_le_mul_left _ hC

/-- The number of extensions of `ρ₀` with a prescribed set `S` of free variables. -/
theorem card_ext_stars_eq (ρ₀ : Restr n) (S : Finset (Fin n)) (hS : S ⊆ stars ρ₀) :
    #{ρ : Restr n | Extends ρ₀ ρ ∧ stars ρ = S} = 2 ^ (#(stars ρ₀) - #S) := by
  have h : ({ρ : Restr n | Extends ρ₀ ρ ∧ stars ρ = S} : Finset (Restr n)) =
      Fintype.piFinset fun i => if i ∈ S then {none}
        else if i ∈ stars ρ₀ then {some false, some true} else {ρ₀ i} := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hext, rfl⟩ i
      by_cases hi : i ∈ stars ρ
      · simp only [hi, ↓reduceIte, mem_singleton]
        exact mem_stars.1 hi
      · simp only [hi, ↓reduceIte]
        by_cases h0 : i ∈ stars ρ₀
        · simp only [h0, ↓reduceIte, mem_insert, mem_singleton]
          rw [mem_stars] at hi
          cases h : ρ i with
          | none => exact absurd h hi
          | some b => cases b <;> simp
        · simp only [h0, ↓reduceIte, mem_singleton]
          exact hext i (by rwa [mem_stars] at h0)
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi0 : i ∉ stars ρ₀ := by rwa [mem_stars]
        have hiS : i ∉ S := fun hh => hi0 (hS hh)
        have := h i
        simpa only [hiS, hi0, ↓reduceIte, mem_singleton] using this
      · ext i
        have := h i
        rw [mem_stars]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, mem_singleton] at this
          simp [this, hi]
        · simp only [hi, ↓reduceIte] at this
          simp only [hi, iff_false]
          by_cases h0 : i ∈ stars ρ₀
          · simp only [h0, ↓reduceIte, mem_insert, mem_singleton] at this
            rcases this with h | h <;> simp [h]
          · simp only [h0, ↓reduceIte, mem_singleton] at this
            rw [this]
            rwa [mem_stars] at h0
  have hc : ∀ i : Fin n, #(if i ∈ S then ({none} : Finset (Option Bool))
      else if i ∈ stars ρ₀ then {some false, some true} else {ρ₀ i}) =
      if i ∈ stars ρ₀ \ S then 2 else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · by_cases h0 : i ∈ stars ρ₀
      · simp only [hi, h0, ↓reduceIte, mem_sdiff, not_false_eq_true, and_self]
        rfl
      · simp [hi, h0]
  rw [h, Fintype.card_piFinset]
  simp only [hc]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
    Finset.card_sdiff_of_subset hS]

/-- The number of extensions of `ρ₀` with exactly `ℓ` free variables. -/
theorem card_RExt (ρ₀ : Restr n) (ℓ : ℕ) :
    #(RExt ρ₀ ℓ) = (#(stars ρ₀)).choose ℓ * 2 ^ (#(stars ρ₀) - ℓ) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := RExt ρ₀ ℓ)
    (t := powersetCard ℓ (stars ρ₀)) (f := stars)
    (fun ρ hρ => by
      rw [Finset.mem_coe, mem_RExt] at hρ
      rw [Finset.mem_coe, mem_powersetCard]
      exact ⟨hρ.2.stars_subset, hρ.1⟩)
  have h2 : ∀ S ∈ powersetCard ℓ (stars ρ₀),
      #{ρ ∈ RExt ρ₀ ℓ | stars ρ = S} = 2 ^ (#(stars ρ₀) - ℓ) := by
    intro S hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hS
    have e : ({ρ ∈ RExt ρ₀ ℓ | stars ρ = S} : Finset (Restr n)) =
        ({ρ : Restr n | Extends ρ₀ ρ ∧ stars ρ = S} : Finset (Restr n)) := by
      ext ρ
      simp only [mem_filter, mem_univ, true_and, mem_RExt]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2, hcard], h.1⟩, h.2⟩⟩
    rw [e, card_ext_stars_eq ρ₀ S hsub, hcard]
  rw [h, Finset.sum_congr rfl h2, Finset.sum_const, card_powersetCard, smul_eq_mul]

/-- **Switching lemma relative to `ρ₀`, probability form** (cleared of denominators): among
the extensions of `ρ₀` with exactly `ℓ` free variables, where `ρ₀` has `m` free variables,
the fraction of those with `s ≤ depth F ρ` is at most `(8 k ℓ / (m - ℓ)) ^ s`. -/
theorem ext_switching (ρ₀ : Restr n) (F : List (Term n)) (k : ℕ) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) (ℓ s : ℕ) :
    #{ρ ∈ RExt ρ₀ ℓ | s ≤ depth F ρ} * (#(stars ρ₀) - ℓ) ^ s ≤
      #(RExt ρ₀ ℓ) * (8 * k * ℓ) ^ s := by
  by_cases hs : s ≤ ℓ
  · have hratio : #(RExt ρ₀ (ℓ - s)) * (#(stars ρ₀) - ℓ) ^ s ≤ #(RExt ρ₀ ℓ) * (2 * ℓ) ^ s := by
      rw [card_RExt, card_RExt, ← card_R, ← card_R]
      exact card_R_sub_mul_le _ ℓ s hs
    calc #{ρ ∈ RExt ρ₀ ℓ | s ≤ depth F ρ} * (#(stars ρ₀) - ℓ) ^ s
        ≤ #(RExt ρ₀ (ℓ - s)) * (4 * k) ^ s * (#(stars ρ₀) - ℓ) ^ s :=
          Nat.mul_le_mul_right _ (card_ext_depth_ge_le ρ₀ F k hk hnd ℓ s)
      _ = #(RExt ρ₀ (ℓ - s)) * (#(stars ρ₀) - ℓ) ^ s * (4 * k) ^ s := by ring
      _ ≤ #(RExt ρ₀ ℓ) * (2 * ℓ) ^ s * (4 * k) ^ s := Nat.mul_le_mul_right _ hratio
      _ = #(RExt ρ₀ ℓ) * (8 * k * ℓ) ^ s := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          ring
  · have h0 : ({ρ ∈ RExt ρ₀ ℓ | s ≤ depth F ρ} : Finset (Restr n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ hρ
      have := depth_le_card_stars F hnd ρ
      rw [(mem_RExt.1 hρ).1] at this
      omega
    simp [h0]

/-! ## Shallow decision trees and narrow DNFs -/

/-- A Boolean function of `n` bits. -/
abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool

/-- On the inputs agreeing with `ρ`, `f` is computed by a decision tree of depth less than
`t`. -/
def Shallow (ρ : Restr n) (t : ℕ) (f : BoolFn n) : Prop :=
  ∃ tr : DTree n, tr.depth < t ∧ ∀ x, Agrees ρ x → tr.eval x = f x

/-- On the inputs agreeing with `ρ`, `f` is computed by a DNF whose terms have at most `k`
literals, on distinct variables. -/
def HasDNF (ρ : Restr n) (k : ℕ) (f : BoolFn n) : Prop :=
  ∃ F : List (Term n), (∀ T ∈ F, T.length ≤ k) ∧ (∀ T ∈ F, (vars T).Nodup) ∧
    ∀ x, Agrees ρ x → evalDNF F x = f x

/-- On the inputs agreeing with `ρ`, `f` or its negation is computed by a DNF of width at
most `k`. -/
def Rep (ρ : Restr n) (k : ℕ) (f : BoolFn n) : Prop :=
  ∃ b : Bool, HasDNF ρ k fun x => xor (f x) b

/-- The decision tree with all answers negated. -/
def negTree : DTree n → DTree n
  | .leaf b => .leaf (!b)
  | .query i t₀ t₁ => .query i (negTree t₀) (negTree t₁)

theorem eval_negTree (t : DTree n) (x : Fin n → Bool) : (negTree t).eval x = !t.eval x := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [negTree, DTree.eval, ih₀, ih₁]
    split_ifs <;> rfl

theorem depth_negTree (t : DTree n) : (negTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | query i t₀ t₁ ih₀ ih₁ => simp only [negTree, DTree.depth, ih₀, ih₁]

theorem Shallow.mono_ext {ρ₀ ρ : Restr n} {t : ℕ} {f : BoolFn n} (h : Shallow ρ₀ t f)
    (hext : Extends ρ₀ ρ) : Shallow ρ t f := by
  obtain ⟨tr, hd, he⟩ := h
  exact ⟨tr, hd, fun x hx => he x (hext.agrees hx)⟩

theorem Shallow.mono {ρ : Restr n} {t t' : ℕ} {f : BoolFn n} (h : Shallow ρ t f)
    (ht : t ≤ t') : Shallow ρ t' f := by
  obtain ⟨tr, hd, he⟩ := h
  exact ⟨tr, by omega, he⟩

theorem Shallow.not {ρ : Restr n} {t : ℕ} {f : BoolFn n} (h : Shallow ρ t f) :
    Shallow ρ t fun x => !f x := by
  obtain ⟨tr, hd, he⟩ := h
  exact ⟨negTree tr, by rw [depth_negTree]; exact hd,
    fun x hx => by rw [eval_negTree, he x hx]⟩

theorem Shallow.xor {ρ : Restr n} {t : ℕ} {f : BoolFn n} (h : Shallow ρ t f) (b : Bool) :
    Shallow ρ t fun x => xor (f x) b := by
  cases b
  · simpa using h
  · simpa using h.not

theorem HasDNF.mono {ρ : Restr n} {k k' : ℕ} {f : BoolFn n} (h : HasDNF ρ k f)
    (hk : k ≤ k') : HasDNF ρ k' f := by
  obtain ⟨F, hw, hnd, he⟩ := h
  exact ⟨F, fun T hT => (hw T hT).trans hk, hnd, he⟩

theorem HasDNF.congr {ρ : Restr n} {k : ℕ} {f g : BoolFn n} (h : HasDNF ρ k f)
    (hfg : ∀ x, f x = g x) : HasDNF ρ k g := by
  obtain ⟨F, hw, hnd, he⟩ := h
  exact ⟨F, hw, hnd, fun x hx => by rw [he x hx, hfg x]⟩

theorem Rep.mono {ρ : Restr n} {k k' : ℕ} {f : BoolFn n} (h : Rep ρ k f) (hk : k ≤ k') :
    Rep ρ k' f := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb.mono hk⟩

/-- A disjunction of functions with DNFs of width `k` has a DNF of width `k`. -/
theorem HasDNF.any {ρ : Restr n} {k : ℕ} :
    ∀ fs : List (BoolFn n), (∀ f ∈ fs, HasDNF ρ k f) →
      HasDNF ρ k fun x => fs.any fun f => f x
  | [], _ => ⟨[], by simp, by simp, fun x _ => by simp [evalDNF]⟩
  | f :: fs, h => by
    obtain ⟨F₁, hk₁, hn₁, he₁⟩ := h f (by simp)
    obtain ⟨F₂, hk₂, hn₂, he₂⟩ := HasDNF.any fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨F₁ ++ F₂, fun T hT => ?_, fun T hT => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 hT with h | h
      · exact hk₁ T h
      · exact hk₂ T h
    · rcases List.mem_append.1 hT with h | h
      · exact hn₁ T h
      · exact hn₂ T h
    · have e : evalDNF (F₁ ++ F₂) x = (evalDNF F₁ x || evalDNF F₂ x) := by simp [evalDNF]
      rw [e, he₁ x hx, he₂ x hx]
      simp

/-- The accepting paths of a decision tree, as terms. `A` is the list of literals on the path
so far; a variable that was already queried on the path is not queried again. -/
def paths : DTree n → Term n → List (Term n)
  | .leaf b, A => if b then [A] else []
  | .query i t₀ t₁, A =>
    if i ∈ vars A then (if sat A i then paths t₁ A else paths t₀ A)
    else paths t₀ ((i, false) :: A) ++ paths t₁ ((i, true) :: A)

theorem length_le_of_mem_paths (t : DTree n) :
    ∀ (A T : Term n), T ∈ paths t A → T.length ≤ A.length + t.depth := by
  induction t with
  | leaf b =>
    intro A T hT
    cases b <;> simp_all [paths]
  | query i t₀ t₁ ih₀ ih₁ =>
    intro A T hT
    simp only [paths] at hT
    simp only [DTree.depth]
    split_ifs at hT with h1 h2
    · have := ih₁ A T hT
      omega
    · have := ih₀ A T hT
      omega
    · rcases List.mem_append.1 hT with h | h
      · have := ih₀ _ T h
        simp only [List.length_cons] at this
        omega
      · have := ih₁ _ T h
        simp only [List.length_cons] at this
        omega

theorem nodup_of_mem_paths (t : DTree n) :
    ∀ (A T : Term n), (vars A).Nodup → T ∈ paths t A → (vars T).Nodup := by
  induction t with
  | leaf b =>
    intro A T hA hT
    cases b <;> simp_all [paths]
  | query i t₀ t₁ ih₀ ih₁ =>
    intro A T hA hT
    simp only [paths] at hT
    split_ifs at hT with h1 h2
    · exact ih₁ A T hA hT
    · exact ih₀ A T hA hT
    · have hA' : ∀ b : Bool, (vars ((i, b) :: A)).Nodup := fun b =>
        List.nodup_cons.2 ⟨h1, hA⟩
      rcases List.mem_append.1 hT with h | h
      · exact ih₀ _ T (hA' false) h
      · exact ih₁ _ T (hA' true) h

theorem subset_of_mem_paths (t : DTree n) :
    ∀ (A T : Term n), T ∈ paths t A → ∀ l ∈ A, l ∈ T := by
  induction t with
  | leaf b =>
    intro A T hT
    cases b <;> simp_all [paths]
  | query i t₀ t₁ ih₀ ih₁ =>
    intro A T hT l hl
    simp only [paths] at hT
    split_ifs at hT with h1 h2
    · exact ih₁ A T hT l hl
    · exact ih₀ A T hT l hl
    · rcases List.mem_append.1 hT with h | h
      · exact ih₀ _ T h l (List.mem_cons_of_mem _ hl)
      · exact ih₁ _ T h l (List.mem_cons_of_mem _ hl)

/-- An input satisfying the path so far is accepted by the tree exactly when it satisfies
one of the accepting paths. -/
theorem exists_mem_paths_iff (t : DTree n) (x : Fin n → Bool) :
    ∀ A : Term n, (vars A).Nodup → (∀ l ∈ A, x l.1 = l.2) →
      ((∃ T ∈ paths t A, ∀ l ∈ T, x l.1 = l.2) ↔ t.eval x = true) := by
  induction t with
  | leaf b =>
    intro A hA hx
    cases b
    · simp [paths, DTree.eval]
    · simpa [paths, DTree.eval] using hx
  | query i t₀ t₁ ih₀ ih₁ =>
    intro A hA hx
    simp only [paths, DTree.eval]
    by_cases h1 : i ∈ vars A
    · obtain ⟨l, hl, rfl⟩ := mem_vars.1 h1
      have hs : sat A l.1 = x l.1 := by rw [sat_eq hA hl, hx l hl]
      simp only [h1, ↓reduceIte, hs]
      cases hxi : x l.1
      · simpa using ih₀ A hA hx
      · simpa using ih₁ A hA hx
    · simp only [h1, ↓reduceIte]
      have hA' : ∀ b : Bool, (vars ((i, b) :: A)).Nodup := fun b =>
        List.nodup_cons.2 ⟨h1, hA⟩
      have hx' : ∀ l ∈ (i, x i) :: A, x l.1 = l.2 := by
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · rfl
        · exact hx l hl
      have hno : ∀ (t' : DTree n) (T : Term n), T ∈ paths t' ((i, !x i) :: A) →
          ¬ ∀ l ∈ T, x l.1 = l.2 := by
        intro t' T hT hsat
        have := hsat _ (subset_of_mem_paths t' _ T hT (i, !x i) (by simp))
        simp at this
      cases hxi : x i
      · rw [hxi] at hx' hno
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ih₀ _ (hA' false) hx']
        constructor
        · rintro ⟨T, hT, hsat⟩
          rcases List.mem_append.1 hT with h | h
          · exact ⟨T, h, hsat⟩
          · exact absurd hsat (hno t₁ T h)
        · rintro ⟨T, hT, hsat⟩
          exact ⟨T, List.mem_append_left _ hT, hsat⟩
      · rw [hxi] at hx' hno
        simp only [↓reduceIte]
        rw [← ih₁ _ (hA' true) hx']
        constructor
        · rintro ⟨T, hT, hsat⟩
          rcases List.mem_append.1 hT with h | h
          · exact absurd hsat (hno t₀ T h)
          · exact ⟨T, h, hsat⟩
        · rintro ⟨T, hT, hsat⟩
          exact ⟨T, List.mem_append_right _ hT, hsat⟩

/-- The DNF of the accepting paths computes the same function as the tree. -/
theorem evalDNF_paths (t : DTree n) (x : Fin n → Bool) :
    evalDNF (paths t []) x = t.eval x := by
  rw [Bool.eq_iff_iff, evalDNF_eq_true_iff]
  exact exists_mem_paths_iff t x [] (by simp [vars]) (by simp)

/-- A function computed by a decision tree of depth at most `k` has a DNF of width `k`. -/
theorem HasDNF.of_shallow {ρ : Restr n} {k : ℕ} {f : BoolFn n} (h : Shallow ρ (k + 1) f) :
    HasDNF ρ k f := by
  obtain ⟨tr, hd, he⟩ := h
  refine ⟨paths tr [], fun T hT => ?_, fun T hT => ?_, fun x hx => ?_⟩
  · have := length_le_of_mem_paths tr [] T hT
    simp only [List.length_nil] at this
    omega
  · exact nodup_of_mem_paths tr [] T (by simp [vars]) hT
  · rw [evalDNF_paths, he x hx]

/-! ## One round of restriction -/

/-- If `f` or its negation has a `k`-DNF relative to `ρ₀`, then few extensions of `ρ₀` with
`ℓ` free variables fail to make `f` a decision tree of depth less than `s`. -/
theorem card_not_shallow_le {ρ₀ : Restr n} {k : ℕ} {f : BoolFn n} (hf : Rep ρ₀ k f)
    (ℓ s : ℕ) (S : Finset (Restr n)) (hS : S ⊆ RExt ρ₀ ℓ) (hbad : ∀ ρ ∈ S, ¬ Shallow ρ s f) :
    #S * (#(stars ρ₀) - ℓ) ^ s ≤ #(RExt ρ₀ ℓ) * (8 * k * ℓ) ^ s := by
  obtain ⟨b, F, hk, hnd, he⟩ := hf
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun ρ hρ => ?_))
    (ext_switching ρ₀ F k hk hnd ℓ s)
  rw [Finset.mem_filter]
  refine ⟨hS hρ, ?_⟩
  by_contra hlt
  apply hbad ρ hρ
  obtain ⟨tr, htr, e⟩ := exists_dtree F ρ
  have hext := (mem_RExt.1 (hS hρ)).2
  have h1 : Shallow ρ s fun x => xor (f x) b :=
    ⟨tr, by omega, fun x hx => by rw [e x hx, he x (hext.agrees hx)]⟩
  have h2 := h1.xor b
  simpa using h2

/-- Union bound over a list of functions. -/
theorem card_bad_union_le {ρ₀ : Restr n} {k : ℕ} (ℓ s : ℕ) :
    ∀ fs : List (BoolFn n), (∀ f ∈ fs, Rep ρ₀ k f) → ∀ S : Finset (Restr n),
      S ⊆ RExt ρ₀ ℓ → (∀ ρ ∈ S, ∃ f ∈ fs, ¬ Shallow ρ s f) →
      #S * (#(stars ρ₀) - ℓ) ^ s ≤ fs.length * (#(RExt ρ₀ ℓ) * (8 * k * ℓ) ^ s)
  | [], _, S, _, hbad => by
    have h0 : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro ρ hρ
      obtain ⟨f, hf, -⟩ := hbad ρ hρ
      simp at hf
    simp [h0]
  | f :: fs, hfs, S, hS, hbad => by
    classical
    have h1 := card_not_shallow_le (hfs f (by simp)) ℓ s (S.filter fun ρ => ¬ Shallow ρ s f)
      ((Finset.filter_subset _ _).trans hS) (fun ρ hρ => (Finset.mem_filter.1 hρ).2)
    have h2 := card_bad_union_le ℓ s fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      (S.filter fun ρ => Shallow ρ s f) ((Finset.filter_subset _ _).trans hS)
      (fun ρ hρ => by
        obtain ⟨hρS, hsh⟩ := Finset.mem_filter.1 hρ
        obtain ⟨g, hg, hng⟩ := hbad ρ hρS
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hsh hng
        · exact ⟨g, hg, hng⟩)
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun ρ => Shallow ρ s f)
    rw [← h3, List.length_cons, add_mul, add_mul, one_mul]
    exact Nat.add_le_add h2 h1

/-- **One round.** Let `ρ₀` have `m` free variables and let `fs` be a list of functions, each
of which (or its negation) has a `k`-DNF relative to `ρ₀`. If
`fs.length * (8 k ℓ) ^ s < (m - ℓ) ^ s`, some extension of `ρ₀` with exactly `ℓ` free
variables turns every function of the list into a decision tree of depth less than `s`. -/
theorem exists_good_restriction {ρ₀ : Restr n} {k s ℓ : ℕ} (fs : List (BoolFn n))
    (hfs : ∀ f ∈ fs, Rep ρ₀ k f) (hℓ : ℓ ≤ #(stars ρ₀))
    (hcount : fs.length * (8 * k * ℓ) ^ s < (#(stars ρ₀) - ℓ) ^ s) :
    ∃ ρ, #(stars ρ) = ℓ ∧ Extends ρ₀ ρ ∧ ∀ f ∈ fs, Shallow ρ s f := by
  by_contra hno
  push Not at hno
  have h := card_bad_union_le ℓ s fs hfs (RExt ρ₀ ℓ) (subset_refl _) (fun ρ hρ => by
    obtain ⟨h1, h2⟩ := mem_RExt.1 hρ
    exact hno ρ h1 h2)
  have hpos : 0 < #(RExt ρ₀ ℓ) := by
    rw [card_RExt]
    exact Nat.mul_pos (Nat.choose_pos hℓ) (by positivity)
  have h1 : #(RExt ρ₀ ℓ) * (fs.length * (8 * k * ℓ) ^ s) <
      #(RExt ρ₀ ℓ) * (#(stars ρ₀) - ℓ) ^ s := Nat.mul_lt_mul_of_pos_left hcount hpos
  have h2 : fs.length * (#(RExt ρ₀ ℓ) * (8 * k * ℓ) ^ s) =
      #(RExt ρ₀ ℓ) * (fs.length * (8 * k * ℓ) ^ s) := by ring
  rw [h2] at h
  exact absurd h (not_le.2 h1)

/-! ## Circuits -/

/-- Unbounded fan-in Boolean formulas over the literals of `n` variables: `lit i b` is true
when variable `i` has value `b`; `and` and `or` take any finite list of inputs. Negations
occur at the literals only. -/
inductive Ckt (n : ℕ) : Type
  | lit (i : Fin n) (b : Bool) : Ckt n
  | and (cs : List (Ckt n)) : Ckt n
  | or (cs : List (Ckt n)) : Ckt n

namespace Ckt

/-- The value of a circuit on an input. -/
def eval : Ckt n → (Fin n → Bool) → Bool
  | lit i b, x => x i == b
  | and cs, x => cs.all fun c => c.eval x
  | or cs, x => cs.any fun c => c.eval x

/-- The depth: literals have depth `0`, a gate is one deeper than its deepest input. -/
def depth : Ckt n → ℕ
  | lit _ _ => 0
  | and cs => 1 + (cs.map fun c => c.depth).foldr max 0
  | or cs => 1 + (cs.map fun c => c.depth).foldr max 0

/-- The inputs of the top gate (none for a literal). -/
def children : Ckt n → List (Ckt n)
  | lit _ _ => []
  | and cs => cs
  | or cs => cs

/-- All AND/OR gates of the formula, the top gate first (as a tree: a subformula that occurs
twice is listed twice). -/
def gates : Ckt n → List (Ckt n)
  | lit _ _ => []
  | and cs => and cs :: cs.flatMap fun c => c.gates
  | or cs => or cs :: cs.flatMap fun c => c.gates

/-- The size of a formula: its number of AND/OR gates. Literals are free. -/
def size (C : Ckt n) : ℕ := C.gates.length

@[simp] theorem eval_lit (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (lit i b).eval x = (x i == b) := by rw [eval]

@[simp] theorem eval_and (cs : List (Ckt n)) (x : Fin n → Bool) :
    (and cs).eval x = cs.all fun c => c.eval x := by rw [eval]

@[simp] theorem eval_or (cs : List (Ckt n)) (x : Fin n → Bool) :
    (or cs).eval x = cs.any fun c => c.eval x := by rw [eval]

theorem depth_lit (i : Fin n) (b : Bool) : (lit i b).depth = 0 := by rw [depth]

theorem depth_and (cs : List (Ckt n)) :
    (and cs).depth = 1 + (cs.map fun c => c.depth).foldr max 0 := by rw [depth]

theorem depth_or (cs : List (Ckt n)) :
    (or cs).depth = 1 + (cs.map fun c => c.depth).foldr max 0 := by rw [depth]

theorem gates_lit (i : Fin n) (b : Bool) : (lit i b).gates = [] := by rw [gates]

theorem gates_and (cs : List (Ckt n)) :
    (and cs).gates = and cs :: cs.flatMap fun c => c.gates := by rw [gates]

theorem gates_or (cs : List (Ckt n)) :
    (or cs).gates = or cs :: cs.flatMap fun c => c.gates := by rw [gates]

/-- Structural induction on formulas. -/
theorem induction' {P : Ckt n → Prop} (hlit : ∀ i b, P (lit i b))
    (hand : ∀ cs, (∀ c ∈ cs, P c) → P (and cs)) (hor : ∀ cs, (∀ c ∈ cs, P c) → P (or cs)) :
    ∀ C, P C :=
  Ckt.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c) hlit (fun cs ih => hand cs ih)
    (fun cs ih => hor cs ih) (by simp) (fun c cs hc hcs => by
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · exact hc
      · exact hcs c' h)

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem depth_lt_of_mem_children {C c : Ckt n} (h : c ∈ C.children) : c.depth < C.depth := by
  cases C with
  | lit i b => simp [children] at h
  | and cs =>
    have := le_foldr_max (List.mem_map.2 ⟨c, h, rfl⟩ : c.depth ∈ cs.map fun c => c.depth)
    rw [depth_and]
    omega
  | or cs =>
    have := le_foldr_max (List.mem_map.2 ⟨c, h, rfl⟩ : c.depth ∈ cs.map fun c => c.depth)
    rw [depth_or]
    omega

theorem eq_lit_of_depth_eq_zero {C : Ckt n} (h : C.depth = 0) : ∃ i b, C = lit i b := by
  cases C with
  | lit i b => exact ⟨i, b, rfl⟩
  | and cs =>
    rw [depth_and] at h
    omega
  | or cs =>
    rw [depth_or] at h
    omega

theorem mem_gates_self_or_lit (C : Ckt n) : C ∈ C.gates ∨ ∃ i b, C = lit i b := by
  cases C with
  | lit i b => exact Or.inr ⟨i, b, rfl⟩
  | and cs =>
    left
    rw [gates_and]
    exact List.mem_cons_self
  | or cs =>
    left
    rw [gates_or]
    exact List.mem_cons_self

theorem gates_subset_of_mem_children {C c : Ckt n} (hc : c ∈ C.children) {g : Ckt n}
    (hg : g ∈ c.gates) : g ∈ C.gates := by
  cases C with
  | lit i b => simp [children] at hc
  | and cs =>
    rw [gates_and]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hg⟩)
  | or cs =>
    rw [gates_or]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hg⟩)

/-- A list of circuits is closed under inputs: every input of a member is a member or a
literal. Such a list is a circuit in the usual sense (a DAG): a gate used several times is
listed, and counted, once. -/
def SubClosed (G : List (Ckt n)) : Prop :=
  ∀ g ∈ G, ∀ c ∈ g.children, c ∈ G ∨ ∃ i b, c = lit i b

theorem children_mem_gates (C : Ckt n) :
    ∀ c ∈ C.children, c ∈ C.gates ∨ ∃ i b, c = lit i b := by
  intro c hc
  rcases mem_gates_self_or_lit c with h | h
  · exact Or.inl (gates_subset_of_mem_children hc h)
  · exact Or.inr h

/-- The gates of a formula form a list closed under inputs. -/
theorem subClosed_gates : ∀ C : Ckt n, SubClosed C.gates := by
  refine induction' ?_ ?_ ?_
  · intro i b g hg
    rw [gates_lit] at hg
    simp at hg
  · intro cs ih g hg c hc
    rw [gates_and] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact children_mem_gates _ c hc
    · obtain ⟨c', hc', hg'⟩ := List.mem_flatMap.1 hg
      rcases ih c' hc' g hg' c hc with h | h
      · exact Or.inl (gates_subset_of_mem_children (C := and cs) hc' h)
      · exact Or.inr h
  · intro cs ih g hg c hc
    rw [gates_or] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact children_mem_gates _ c hc
    · obtain ⟨c', hc', hg'⟩ := List.mem_flatMap.1 hg
      rcases ih c' hc' g hg' c hc with h | h
      · exact Or.inl (gates_subset_of_mem_children (C := or cs) hc' h)
      · exact Or.inr h

/-- A literal is computed by a decision tree of depth `1`. -/
theorem shallow_lit (ρ : Restr n) (i : Fin n) (b : Bool) : Shallow ρ 2 (lit i b).eval :=
  ⟨.query i (.leaf (!b)) (.leaf b), by simp [DTree.depth], fun x _ => by
    cases hx : x i <;> cases b <;> simp [DTree.eval, hx]⟩

/-- If the inputs of the top gate are decision trees of depth at most `k` (relative to `ρ`),
then the circuit or its negation is a `k`-DNF (relative to `ρ`). -/
theorem rep_of_children {ρ : Restr n} {k : ℕ} (hk : 1 ≤ k) (C : Ckt n)
    (h : ∀ c ∈ C.children, Shallow ρ (k + 1) c.eval) : Rep ρ k C.eval := by
  cases C with
  | lit i b =>
    refine ⟨false, [[(i, b)]], fun T hT => ?_, fun T hT => ?_, fun x _ => ?_⟩
    · rw [List.mem_singleton] at hT
      subst hT
      simpa using hk
    · rw [List.mem_singleton] at hT
      subst hT
      simp [vars]
    · simp [evalDNF, evalTerm]
  | or cs =>
    refine ⟨false, ?_⟩
    have hany := HasDNF.any (ρ := ρ) (k := k) (cs.map fun c => c.eval) (by
      intro f hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact HasDNF.of_shallow (h c hc))
    exact hany.congr fun x => by simp [List.any_map, Function.comp_def]
  | and cs =>
    refine ⟨true, ?_⟩
    have hany := HasDNF.any (ρ := ρ) (k := k) (cs.map fun c => fun x => !c.eval x) (by
      intro f hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact HasDNF.of_shallow (h c hc).not)
    exact hany.congr fun x => by
      simp [List.any_map, Function.comp_def, List.not_all_eq_any_not]

end Ckt

open Ckt

/-! ## The lower bound -/

/-- The arithmetic of the union bound. -/
theorem count_lt {M k m t X : ℕ} (hM : M < 2 ^ t) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hX : 16 * k * m ≤ X) : M * (8 * k * m) ^ t < X ^ t := by
  have hpos : 0 < (8 * k * m) ^ t := pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hk) hm) t
  calc M * (8 * k * m) ^ t < 2 ^ t * (8 * k * m) ^ t := Nat.mul_lt_mul_of_pos_right hM hpos
    _ = (16 * k * m) ^ t := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ X ^ t := Nat.pow_le_pow_left hX t

/-- **Iterated restrictions.** Let `G` be a list of fewer than `2 ^ t` gates, closed under
inputs. If `17 * m * (16 * t + 1) ^ j ≤ n`, there is a restriction with exactly `m` free
variables under which every gate of `G` of depth at most `j + 1` is computed by a decision
tree of depth less than `t`. -/
theorem exists_restriction_of_level {t : ℕ} (ht : 2 ≤ t) {G : List (Ckt n)} (hG : SubClosed G)
    (hsize : G.length < 2 ^ t) :
    ∀ j m : ℕ, 1 ≤ m → 17 * m * (16 * t + 1) ^ j ≤ n →
      ∃ ρ : Restr n, #(stars ρ) = m ∧ ∀ g ∈ G, g.depth ≤ j + 1 → Shallow ρ t g.eval := by
  intro j
  induction j with
  | zero =>
    intro m hm hn
    rw [pow_zero, mul_one] at hn
    have hrep : ∀ f ∈ (G.filter fun g => g.depth ≤ 1).map (fun g => g.eval),
        Rep (allStar n) 1 f := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      obtain ⟨-, hgd⟩ := List.mem_filter.1 hg
      have hgd' : g.depth ≤ 1 := by simpa using hgd
      refine rep_of_children le_rfl g fun c hc => ?_
      have hlt := depth_lt_of_mem_children hc
      obtain ⟨i, b, rfl⟩ := eq_lit_of_depth_eq_zero (by omega : c.depth = 0)
      exact shallow_lit _ i b
    obtain ⟨ρ, hρ, -, hsh⟩ := exists_good_restriction (ρ₀ := allStar n) (k := 1) (s := t)
      (ℓ := m) _ hrep (by rw [card_stars_allStar]; omega) (by
        rw [card_stars_allStar]
        refine count_lt (lt_of_le_of_lt ?_ hsize) le_rfl hm (by omega)
        rw [List.length_map]
        exact List.length_filter_le _ _)
    exact ⟨ρ, hρ, fun g hg hd =>
      hsh _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simpa using hd⟩, rfl⟩)⟩
  | succ j ih =>
    intro m hm hn
    obtain ⟨ρ₀, hρ₀, hsh₀⟩ := ih (m * (16 * t + 1)) (Nat.mul_pos hm (by omega)) (by
      calc 17 * (m * (16 * t + 1)) * (16 * t + 1) ^ j
          = 17 * m * (16 * t + 1) ^ (j + 1) := by ring
        _ ≤ n := hn)
    have hrep : ∀ f ∈ (G.filter fun g => g.depth ≤ j + 2).map (fun g => g.eval),
        Rep ρ₀ t f := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      obtain ⟨hgG, hgd⟩ := List.mem_filter.1 hg
      have hgd' : g.depth ≤ j + 2 := by simpa using hgd
      refine (rep_of_children (k := t - 1) (by omega) g fun c hc => ?_).mono (by omega)
      have hlt := depth_lt_of_mem_children hc
      have e : t - 1 + 1 = t := by omega
      rw [e]
      rcases hG g hgG c hc with hcG | ⟨i, b, rfl⟩
      · exact hsh₀ c hcG (by omega)
      · exact (shallow_lit ρ₀ i b).mono ht
    obtain ⟨ρ, hρ, -, hsh⟩ := exists_good_restriction (ρ₀ := ρ₀) (k := t) (s := t)
      (ℓ := m) _ hrep (by rw [hρ₀]; exact Nat.le_mul_of_pos_right m (by omega)) (by
        rw [hρ₀]
        refine count_lt (lt_of_le_of_lt ?_ hsize) (by omega) hm ?_
        · rw [List.length_map]
          exact List.length_filter_le _ _
        · have e : m * (16 * t + 1) - m = 16 * t * m := Nat.sub_eq_of_eq_add (by ring)
          rw [e])
    exact ⟨ρ, hρ, fun g hg hd =>
      hsh _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simpa using hd⟩, rfl⟩)⟩

/-- The core of the lower bound: `G` is a list of gates closed under inputs that contains
the gate inputs of `C`. -/
theorem two_pow_le_length_of_children {d t : ℕ} (ht : 2 ≤ t)
    (hn : 17 * t * (16 * t + 1) ^ (d - 2) ≤ n) {G : List (Ckt n)} (hG : SubClosed G)
    {C : Ckt n} (hC : ∀ c ∈ C.children, c ∈ G ∨ ∃ i b, c = lit i b) (hd : C.depth ≤ d)
    {b : Bool} (hpar : ∀ x, C.eval x = xor (parity x) b) : 2 ^ t ≤ G.length := by
  by_contra hlt
  obtain ⟨ρ, hρ, hsh⟩ :=
    exists_restriction_of_level ht hG (not_le.1 hlt) (d - 2) t (by omega) hn
  have hrep : Rep ρ (t - 1) C.eval := by
    refine rep_of_children (by omega) C fun c hc => ?_
    have hlt := depth_lt_of_mem_children hc
    have e : t - 1 + 1 = t := by omega
    rw [e]
    rcases hC c hc with hcG | ⟨i, b, rfl⟩
    · exact hsh c hcG (by omega)
    · exact (shallow_lit ρ i b).mono ht
  obtain ⟨b', F, hw, -, he⟩ := hrep
  have := card_stars_le_of_parity (ρ := ρ) (b := xor b b') hw (fun x hx => by
    rw [he x hx]
    beta_reduce
    rw [hpar x]
    cases parity x <;> cases b <;> cases b' <;> rfl)
  omega

theorem sq_le_two_pow {w : ℕ} (hw : 4 ≤ w) : w ^ 2 ≤ 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ w hw ih =>
    rw [pow_succ 2 w]
    nlinarith

/-- A power of a multiple of `u + 1` is below `2 ^ u` once `u` is large. -/
theorem pow_mul_succ_le_two_pow {c e u : ℕ} (hc : 1 ≤ c) (he : 1 ≤ e)
    (hu : 34 * c * e ^ 2 ≤ u) : (17 * c * (u + 1)) ^ e ≤ 2 ^ u := by
  obtain ⟨w, hw⟩ : ∃ w, w = u / e := ⟨_, rfl⟩
  have hwe : w * e ≤ u := by
    rw [hw]
    exact Nat.div_mul_le_self u e
  have hu1 : u + 1 ≤ e * (w + 1) := by
    rw [hw]
    exact Nat.lt_mul_div_succ u he
  have hw34 : 34 * c * e ≤ w := by
    rw [hw, Nat.le_div_iff_mul_le he]
    calc 34 * c * e * e = 34 * c * e ^ 2 := by ring
      _ ≤ u := hu
  have hce : 1 ≤ c * e := Nat.mul_pos hc he
  have hw4 : 4 ≤ w := by nlinarith
  have h1 : 17 * c * (u + 1) ≤ w ^ 2 := by
    calc 17 * c * (u + 1) ≤ 17 * c * (e * (w + 1)) := Nat.mul_le_mul_left _ hu1
      _ = 17 * (c * e) * w + 17 * (c * e) := by ring
      _ ≤ 17 * (c * e) * w + 17 * (c * e) * w := by nlinarith
      _ = 34 * c * e * w := by ring
      _ ≤ w * w := Nat.mul_le_mul_right _ hw34
      _ = w ^ 2 := by ring
  calc (17 * c * (u + 1)) ^ e ≤ (w ^ 2) ^ e := Nat.pow_le_pow_left h1 e
    _ ≤ (2 ^ w) ^ e := Nat.pow_le_pow_left (sq_le_two_pow hw4) e
    _ = 2 ^ (w * e) := by rw [← pow_mul]
    _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hwe

/-- The core bound in a simpler form: `n ≥ (17 t) ^ (d - 1)` forces `2 ^ t` gates. -/
theorem two_pow_le_length_of_children_pow {d t : ℕ} (hd2 : 2 ≤ d) (ht : 2 ≤ t)
    (hn : (17 * t) ^ (d - 1) ≤ n) {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : ∀ c ∈ C.children, c ∈ G ∨ ∃ i b, c = lit i b) (hd : C.depth ≤ d) {b : Bool}
    (hpar : ∀ x, C.eval x = xor (parity x) b) : 2 ^ t ≤ G.length := by
  refine two_pow_le_length_of_children ht (le_trans ?_ hn) hG hC hd hpar
  have e : d - 1 = d - 2 + 1 := by omega
  rw [e, pow_succ]
  calc 17 * t * (16 * t + 1) ^ (d - 2) ≤ 17 * t * (17 * t) ^ (d - 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (17 * t) ^ (d - 2) * (17 * t) := by ring

/-- The core bound in superpolynomial form: more than `n ^ c` gates for large `n`. -/
theorem pow_lt_length_of_children {d c : ℕ} (hd2 : 2 ≤ d) (hc : 1 ≤ c)
    (hn : 2 ^ (34 * c * (d - 1) ^ 2) ≤ n) {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : ∀ c ∈ C.children, c ∈ G ∨ ∃ i b, c = lit i b) (hd : C.depth ≤ d) {b : Bool}
    (hpar : ∀ x, C.eval x = xor (parity x) b) : n ^ c < G.length := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : 0 < 2 ^ (34 * c * (d - 1) ^ 2) := by positivity
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.log 2 n := ⟨_, rfl⟩
  have hlo : 2 ^ u ≤ n := by
    rw [hu]
    exact Nat.pow_log_le_self 2 hn0
  have hhi : n < 2 ^ (u + 1) := by
    rw [hu]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hu34 : 34 * c * (d - 1) ^ 2 ≤ u := by
    rw [hu]
    exact Nat.le_log_of_pow_le (by norm_num) hn
  have hd1 : 1 ≤ d - 1 := by omega
  have ht : 2 ≤ c * (u + 1) := by nlinarith
  have h1 := pow_mul_succ_le_two_pow hc hd1 hu34
  have hsize := two_pow_le_length_of_children_pow hd2 ht (by
    calc (17 * (c * (u + 1))) ^ (d - 1) = (17 * c * (u + 1)) ^ (d - 1) := by rw [mul_assoc]
      _ ≤ 2 ^ u := h1
      _ ≤ n := hlo) hG hC hd hpar
  calc n ^ c < (2 ^ (u + 1)) ^ c := Nat.pow_lt_pow_left hhi (by omega)
    _ = 2 ^ (c * (u + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ G.length := hsize

/-! ### Circuits with shared gates -/

/-- **Parity needs large constant-depth circuits (circuit form).** Let `G` be a list of
gates closed under inputs (a circuit; shared gates are counted once) and let `C ∈ G` have
depth at most `d` and compute parity (`b = false`) or its negation (`b = true`) on
`n ≥ 17 * t * (16 * t + 1) ^ (d - 2)` variables, where `t ≥ 2`. Then `G` has at least `2 ^ t`
gates. -/
theorem parity_circuit_lower_bound {d t : ℕ} (ht : 2 ≤ t)
    (hn : 17 * t * (16 * t + 1) ^ (d - 2) ≤ n) {G : List (Ckt n)} (hG : SubClosed G)
    {C : Ckt n} (hC : C ∈ G) (hd : C.depth ≤ d) {b : Bool}
    (hpar : ∀ x, C.eval x = xor (parity x) b) : 2 ^ t ≤ G.length :=
  two_pow_le_length_of_children ht hn hG (hG C hC) hd hpar

/-- The circuit bound in a simpler form: for `d ≥ 2` and `n ≥ (17 t) ^ (d - 1)` the circuit
has at least `2 ^ t` gates, that is, at least `2 ^ (n ^ (1 / (d - 1)) / 17)` gates. -/
theorem parity_circuit_lower_bound_pow {d t : ℕ} (hd2 : 2 ≤ d) (ht : 2 ≤ t)
    (hn : (17 * t) ^ (d - 1) ≤ n) {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : C ∈ G) (hd : C.depth ≤ d) {b : Bool} (hpar : ∀ x, C.eval x = xor (parity x) b) :
    2 ^ t ≤ G.length :=
  two_pow_le_length_of_children_pow hd2 ht hn hG (hG C hC) hd hpar

/-- **Parity is not in AC⁰** (explicit threshold). For every depth `d ≥ 2` and exponent
`c ≥ 1`, a circuit of depth at most `d` (a list `G` of gates closed under inputs, with output
`C ∈ G`) that computes parity or its negation on `n ≥ 2 ^ (34 * c * (d - 1) ^ 2)` bits has
more than `n ^ c` gates. -/
theorem parity_circuit_superpolynomial {d c : ℕ} (hd2 : 2 ≤ d) (hc : 1 ≤ c)
    (hn : 2 ^ (34 * c * (d - 1) ^ 2) ≤ n) {G : List (Ckt n)} (hG : SubClosed G) {C : Ckt n}
    (hC : C ∈ G) (hd : C.depth ≤ d) {b : Bool} (hpar : ∀ x, C.eval x = xor (parity x) b) :
    n ^ c < G.length :=
  pow_lt_length_of_children hd2 hc hn hG (hG C hC) hd hpar

/-! ### Formulas -/

/-- **Parity needs large constant-depth circuits (formula form).** A formula of depth at
most `d` that computes the parity of `n ≥ 17 * t * (16 * t + 1) ^ (d - 2)` bits, where
`t ≥ 2`, has at least `2 ^ t` AND/OR gates. -/
theorem parity_lower_bound {d t : ℕ} (ht : 2 ≤ t) (hn : 17 * t * (16 * t + 1) ^ (d - 2) ≤ n)
    (C : Ckt n) (hd : C.depth ≤ d) (hpar : ∀ x, C.eval x = parity x) : 2 ^ t ≤ C.size :=
  two_pow_le_length_of_children ht hn (subClosed_gates C) (children_mem_gates C) hd
    (b := false) (by simpa using hpar)

/-- The formula bound in a simpler form: `n ≥ (17 t) ^ (d - 1)` forces size at least `2 ^ t`,
that is, size at least `2 ^ (n ^ (1 / (d - 1)) / 17)`. -/
theorem parity_lower_bound_pow {d t : ℕ} (hd2 : 2 ≤ d) (ht : 2 ≤ t)
    (hn : (17 * t) ^ (d - 1) ≤ n) (C : Ckt n) (hd : C.depth ≤ d)
    (hpar : ∀ x, C.eval x = parity x) : 2 ^ t ≤ C.size :=
  two_pow_le_length_of_children_pow hd2 ht hn (subClosed_gates C) (children_mem_gates C) hd
    (b := false) (by simpa using hpar)

/-- **Depth 3.** A depth-3 formula computing the parity of `n ≥ 17 * t * (16 * t + 1)` bits,
`t ≥ 2`, has at least `2 ^ t` gates: size `2 ^ Ω(√n)`. -/
theorem parity_depth_three {t : ℕ} (ht : 2 ≤ t) (hn : 17 * t * (16 * t + 1) ≤ n) (C : Ckt n)
    (hd : C.depth ≤ 3) (hpar : ∀ x, C.eval x = parity x) : 2 ^ t ≤ C.size :=
  parity_lower_bound (d := 3) ht (by simpa using hn) C hd hpar

/-- **Superpolynomial formula size.** For every depth `d ≥ 2` and every exponent `c ≥ 1`, a
formula of depth at most `d` computing the parity of `n ≥ 2 ^ (34 * c * (d - 1) ^ 2)` bits has
more than `n ^ c` gates. -/
theorem parity_superpolynomial {d c : ℕ} (hd2 : 2 ≤ d) (hc : 1 ≤ c)
    (hn : 2 ^ (34 * c * (d - 1) ^ 2) ≤ n) (C : Ckt n) (hd : C.depth ≤ d)
    (hpar : ∀ x, C.eval x = parity x) : n ^ c < C.size :=
  pow_lt_length_of_children hd2 hc hn (subClosed_gates C) (children_mem_gates C) hd
    (b := false) (by simpa using hpar)

/-! ## Sanity checks: parity has a depth-2 circuit of size `2 ^ (n - 1) + 1` -/

namespace Ckt

/-- The depth-2 formula of a DNF: an OR of ANDs of literals. -/
def ofDNF (F : List (Term n)) : Ckt n := or (F.map fun T => and (T.map fun l => lit l.1 l.2))

theorem eval_ofDNF (F : List (Term n)) (x : Fin n → Bool) :
    (ofDNF F).eval x = evalDNF F x := by
  simp [ofDNF, evalDNF, evalTerm, List.any_map, List.all_map, Function.comp_def]

theorem depth_ofDNF_le (F : List (Term n)) : (ofDNF F).depth ≤ 2 := by
  have h1 : ∀ T : Term n, (and (T.map fun l => lit l.1 l.2)).depth ≤ 1 := by
    intro T
    rw [depth_and]
    have : (List.map (fun c : Ckt n => c.depth) (T.map fun l => lit l.1 l.2)).foldr max 0 ≤ 0 := by
      apply foldr_max_le
      intro a ha
      simp only [List.mem_map, exists_exists_and_eq_and] at ha
      obtain ⟨l, -, rfl⟩ := ha
      rw [depth_lit]
    omega
  rw [ofDNF, depth_or]
  have : (List.map (fun c : Ckt n => c.depth)
      (F.map fun T => and (T.map fun l => lit l.1 l.2))).foldr max 0 ≤ 1 := by
    apply foldr_max_le
    intro a ha
    simp only [List.mem_map, exists_exists_and_eq_and] at ha
    obtain ⟨T, -, rfl⟩ := ha
    exact h1 T
  omega

theorem size_ofDNF (F : List (Term n)) : (ofDNF F).size = F.length + 1 := by
  have hT : ∀ T : Term n, (and (T.map fun l => lit l.1 l.2)).gates.length = 1 := by
    intro T
    rw [gates_and, List.length_cons, List.length_flatMap]
    simp [Function.comp_def, gates_lit]
  unfold size ofDNF
  rw [gates_or, List.length_cons, List.length_flatMap]
  simp [Function.comp_def, hT]

end Ckt

/-- **The lower bounds are not vacuous.** Parity of `n ≥ 1` bits is computed by a formula of
depth `2` with `2 ^ (n - 1) + 1` gates. -/
theorem exists_parity_ckt (hn : 1 ≤ n) :
    ∃ C : Ckt n, C.depth ≤ 2 ∧ C.size = 2 ^ (n - 1) + 1 ∧ ∀ x, C.eval x = parity x :=
  ⟨ofDNF (parityDNF n), depth_ofDNF_le _, by rw [size_ofDNF, length_parityDNF hn],
    fun x => by rw [eval_ofDNF, evalDNF_parityDNF]⟩

/-- The hypotheses of `parity_lower_bound` hold together for a concrete formula (depth `2`,
`t = 2`, `n = 34`). -/
example : 2 ^ 2 ≤ (ofDNF (parityDNF 34)).size :=
  parity_lower_bound (d := 2) (t := 2) le_rfl (by norm_num) _ (depth_ofDNF_le _)
    (fun x => by rw [eval_ofDNF, evalDNF_parityDNF])

end PvsNP.AC0
