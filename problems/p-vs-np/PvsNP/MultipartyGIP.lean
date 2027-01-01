import Mathlib
import PvsNP.Discrepancy

/-!
# The generalized inner product with numbers on the forehead (Babai–Nisan–Szegedy)

`k` players want to compute a function of an input `x : Fin k → X`. The value `x i` is written
on the forehead of player `i`: player `i` sees every `x j` with `j ≠ i`, but not `x i`. The
players announce bits to all, one at a time; the cost of a protocol is the number of bits
announced in the worst case. For `k = 2` this is the two-party model of `PvsNP.Comm`.

The *generalized inner product* of `k` vectors of `n` bits is `gip x = ∑ j, ∏ i, x i j` in
`ZMod 2`: the parity of the number of coordinates in which all `k` vectors have a one. This
file proves the lower bound of Babai, Nisan and Szegedy: `k` players need at least
`n / 4 ^ (k - 1)` bits to compute it.

Most statements are for `k + 1` players, which keeps subtraction out of the exponents;
`gip_disc_of_pos` and `gip_cost_of_pos` restate the two main results in terms of the number
`k ≥ 1` of players.

## Part 1: the model

* `Blind i b`: the function `b` of the input does not depend on coordinate `i`.
* `Prot k X Z`: protocol trees. At a node some player `i` announces a bit `b x`, where
  `Blind i b`. `Prot.eval`, `Prot.cost` (the depth), `Prot.leaves`,
  `Prot.leaves_le_two_pow_cost`.
* `cyl C`, `IsCylInt`: cylinder intersections, the sets `{x | ∀ i, C i x}` with each `C i`
  blind to coordinate `i`. `isCylInt_two_iff`: for two players these are the rectangles.
* `Prot.exists_cyl_partition`: a protocol with `ℓ` leaves cuts the inputs into `ℓ` pairwise
  disjoint cylinder intersections, on each of which its answer is constant. `Prot.leafCyls`
  lists them, and `Prot.countP_leafCyls` says that every input reaches exactly one.
* `corr_pow_le`: hence the correlation of a protocol with any function `F` is at most `leaves`
  times the largest sum of `F` over a cylinder intersection.

## Part 2: the discrepancy bound

* `gip_disc_of_blind`, `gip_disc`: for `k + 1` players and every cylinder intersection `S`,
  the sum `D = ∑ x ∈ S, (-1) ^ gip x` satisfies
  `|D| ^ (2 ^ k) * 2 ^ (k n) ≤ (2 ^ n) ^ ((k + 1) 2 ^ k) * (2 ^ k - 1) ^ n`,
  that is `(|D| / number of inputs) ^ (2 ^ k) ≤ (1 - 2 ^ (-k)) ^ n`, in exact integers.
* `gip_disc_two`: for two players this is Lindsey's bound `D ^ 2 ≤ (2 ^ n) ^ 3`.
  `gip_disc_three`: for three players, `D ^ 4 * 4 ^ n ≤ (2 ^ n) ^ 12 * 3 ^ n`.
* `disc_masked`: the statement that is proved by induction, for the generalized inner product
  restricted to the coordinates selected by a mask `m`.

Proof idea. Induction on the number of players. Write the sum as a sum, over the inputs `x'`
of the other players, of `φ₀ x'` times a sum over the input `u` of the first player; here `φ₀`
is the condition of the first player, which does not depend on `u`. Cauchy–Schwarz removes
`φ₀` and squares the inner sum, which becomes a sum over pairs `(u, v)`. Since
`(-1) ^ (gip (u, x') + gip (v, x'))` is the sign of the generalized inner product of `x'`
restricted to the coordinates where `u` and `v` differ, each pair contributes a sum of the same
kind for one player fewer (`pairSum`, `sq_sum_le_pairSum`). The induction hypothesis bounds it
in terms of the number of those coordinates. A power mean inequality (`pow_sum_mul_card_le`)
moves the power inside the sum over the pairs, and the sum of the bounds over all pairs is
computed exactly (`sum_rho_mul`). With one player the sum is a character sum (`disc_base`).

## Part 3: the lower bound

* `corr_gip`: for every protocol `p` for `k + 1` players, correct or not,
  `|∑ x, ± 1| ^ (2 ^ k) * 2 ^ (k n) ≤ leaves ^ (2 ^ k) * (2 ^ n) ^ ((k + 1) 2 ^ k) *
  (2 ^ k - 1) ^ n`, with `+ 1` where `p` answers `gip x`.
* `gip_leaves`: if `p` computes `gip`, then `2 ^ (k n) ≤ leaves ^ (2 ^ k) * (2 ^ k - 1) ^ n`.
* `gip_cost`: hence `2 ^ n ≤ leaves ^ (4 ^ k)` and `n ≤ 4 ^ k * cost`.
* `gip_leaves_of_advantage`, `gip_cost_of_three_quarters`: the same for protocols that are
  right on most inputs. `randomized_gip_cost`: hence for randomized protocols with shared
  random bits and error at most `1 / 4`, `n ≤ 4 ^ k * (cost + 1)`.

## Part 4: sanity

* `gipProt`, `gip_cost_gap`: for `k + 2` players there is a protocol of cost `n + 1` (one
  player announces a vector that he sees, then its owner announces the answer). So the lower
  bound is a statement about a real gap, between `n / 4 ^ (k + 1)` and `n + 1`.
* `not_one_player`: a single player cannot compute `gip` at all when `n ≥ 1`. So the
  hypothesis "`p` computes `gip`" can be met exactly when there are at least two players (or
  `n = 0`), and the lower bounds have content only then.

## What is not proved here

* The bound `n / 4 ^ (k - 1)` is below one bit as soon as `4 ^ (k - 1) > n`; in particular it
  says nothing for `k > log₂ n` players. Some decay in `k` is necessary: Grolmusz gave a
  protocol of cost about `k n / 2 ^ k`. Neither that protocol nor the known improvements of the
  bound to the form `n / 2 ^ k` are formalized.
* This is about one function in one communication model. The interest of the model for circuit
  complexity is that functions with small `ACC⁰` circuits have cheap protocols for
  polylogarithmically many players (Yao; Beigel–Tarui; Håstad–Goldmann), so a strong lower
  bound for an explicit function and more than polylogarithmically many players would give a
  lower bound against `ACC⁰`. That link is not formalized here, and the bound of this file
  stops at `log n` players, well short of what would be needed.
* Nothing in this file bears on P versus NP.
-/

namespace PvsNP.NOF

open PvsNP.Discrepancy

theorem abs_sgn (b : ZMod 2) : |sgn b| = 1 := by
  have h : sgn b = 1 ∨ sgn b = -1 := by
    revert b
    decide
  rcases h with h | h <;> rw [h] <;> simp

/-! ## Part 1: the model -/

section Model

variable {k : ℕ} {X Z : Type}

/-- `b` is `i`-blind: it does not depend on coordinate `i` of the input, the one written on
the forehead of player `i`. -/
def Blind {β : Type} (i : Fin k) (b : (Fin k → X) → β) : Prop :=
  ∀ (x : Fin k → X) (a : X), b (Function.update x i a) = b x

theorem blind_const {β : Type} (i : Fin k) (c : β) : Blind i (fun _ : Fin k → X => c) :=
  fun _ _ => rfl

theorem Blind.not {i : Fin k} {b : (Fin k → X) → Bool} (hb : Blind i b) :
    Blind i (fun x => !b x) := fun x a => by
  show (!b (Function.update x i a)) = !b x
  rw [hb x a]

end Model

/-- A deterministic protocol for `k` players with the numbers on their foreheads: at each
inner node some player `i` announces one bit, computed by an `i`-blind function. -/
inductive Prot (k : ℕ) (X Z : Type)
  /-- stop with an answer -/
  | leaf : Z → Prot k X Z
  /-- player `i` announces the bit `b x`, which may not depend on `x i` -/
  | node (i : Fin k) (b : (Fin k → X) → Bool) (hb : Blind i b) (l r : Prot k X Z) : Prot k X Z

section Model

variable {k : ℕ} {X Z : Type}

namespace Prot

/-- The answer of the protocol. -/
def eval : Prot k X Z → (Fin k → X) → Z
  | leaf z, _ => z
  | node _ b _ l r, x => if b x then r.eval x else l.eval x

/-- The number of bits announced in the worst case. -/
def cost : Prot k X Z → ℕ
  | leaf _ => 0
  | node _ _ _ l r => max l.cost r.cost + 1

/-- The number of leaves. -/
def leaves : Prot k X Z → ℕ
  | leaf _ => 1
  | node _ _ _ l r => l.leaves + r.leaves

theorem leaves_pos (p : Prot k X Z) : 0 < p.leaves := by
  induction p with
  | leaf z => exact Nat.one_pos
  | node i b hb l r ihl _ => exact Nat.add_pos_left ihl _

theorem leaves_le_two_pow_cost (p : Prot k X Z) : p.leaves ≤ 2 ^ p.cost := by
  induction p with
  | leaf z => simp [leaves, cost]
  | node i b hb l r ihl ihr =>
    have hl : 2 ^ l.cost ≤ 2 ^ max l.cost r.cost :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.cost ≤ 2 ^ max l.cost r.cost :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, cost, pow_succ]
    omega

end Prot

/-! ### Cylinder intersections -/

/-- The cylinder intersection given by the conditions `C i`: the inputs that satisfy all of
them. It deserves the name when each `C i` is `i`-blind. -/
def cyl (C : Fin k → (Fin k → X) → Bool) : Set (Fin k → X) := {x | ∀ i, C i x = true}

/-- A set of inputs is a cylinder intersection: it is cut out by `k` conditions, the `i`-th of
which does not depend on coordinate `i`. -/
def IsCylInt (S : Set (Fin k → X)) : Prop :=
  ∃ C : Fin k → (Fin k → X) → Bool, (∀ i, Blind i (C i)) ∧ S = cyl C

/-- Add to the conditions `C` one more condition `b` for player `i`. -/
def restrict (C : Fin k → (Fin k → X) → Bool) (i : Fin k) (b : (Fin k → X) → Bool) :
    Fin k → (Fin k → X) → Bool :=
  Function.update C i (fun x => C i x && b x)

theorem blind_restrict {C : Fin k → (Fin k → X) → Bool} {i : Fin k} {b : (Fin k → X) → Bool}
    (hC : ∀ j, Blind j (C j)) (hb : Blind i b) : ∀ j, Blind j (restrict C i b j) := by
  intro j
  by_cases hj : j = i
  · subst hj
    intro x a
    simp only [restrict, Function.update_self]
    rw [hC j x a, hb x a]
  · intro x a
    simp only [restrict, Function.update_of_ne hj]
    exact hC j x a

theorem forall_restrict_iff {C : Fin k → (Fin k → X) → Bool} {i : Fin k}
    {b : (Fin k → X) → Bool} {x : Fin k → X} :
    (∀ j, restrict C i b j x = true) ↔ (∀ j, C j x = true) ∧ b x = true := by
  constructor
  · intro h
    have hi := h i
    simp only [restrict, Function.update_self, Bool.and_eq_true] at hi
    refine ⟨fun j => ?_, hi.2⟩
    by_cases hj : j = i
    · subst hj
      exact hi.1
    · have hj' := h j
      simpa only [restrict, Function.update_of_ne hj] using hj'
  · rintro ⟨h, hbx⟩ j
    by_cases hj : j = i
    · subst hj
      simp [restrict, h j, hbx]
    · simpa only [restrict, Function.update_of_ne hj] using h j

theorem mem_cyl_restrict {C : Fin k → (Fin k → X) → Bool} {i : Fin k}
    {b : (Fin k → X) → Bool} {x : Fin k → X} :
    x ∈ cyl (restrict C i b) ↔ x ∈ cyl C ∧ b x = true :=
  forall_restrict_iff

/-! ### The leaves of a protocol are cylinder intersections -/

namespace Prot

/-- The leaves of a protocol, from left to right: for each leaf the conditions describing the
inputs that reach it, and its answer. -/
def leafCyls : Prot k X Z → List ((Fin k → (Fin k → X) → Bool) × Z)
  | leaf z => [(fun _ _ => true, z)]
  | node i b _ l r =>
      l.leafCyls.map (fun c => (restrict c.1 i (fun x => !b x), c.2)) ++
        r.leafCyls.map (fun c => (restrict c.1 i b, c.2))

theorem length_leafCyls (p : Prot k X Z) : p.leafCyls.length = p.leaves := by
  induction p with
  | leaf z => rfl
  | node i b hb l r ihl ihr => simp [leafCyls, leaves, ihl, ihr]

/-- The inputs reaching a leaf form a cylinder intersection. -/
theorem blind_leafCyls (p : Prot k X Z) : ∀ c ∈ p.leafCyls, ∀ j, Blind j (c.1 j) := by
  induction p with
  | leaf z =>
    intro c hc j
    simp only [leafCyls, List.mem_singleton] at hc
    subst hc
    exact blind_const j true
  | node i b hb l r ihl ihr =>
    intro c hc
    simp only [leafCyls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · exact blind_restrict (ihl c' hc') hb.not
    · exact blind_restrict (ihr c' hc') hb

/-- The protocol gives one answer on all inputs reaching a leaf. -/
theorem eval_of_mem_leafCyls (p : Prot k X Z) :
    ∀ c ∈ p.leafCyls, ∀ x ∈ cyl c.1, p.eval x = c.2 := by
  induction p with
  | leaf z =>
    intro c hc x _
    simp only [leafCyls, List.mem_singleton] at hc
    subst hc
    rfl
  | node i b hb l r ihl ihr =>
    intro c hc x hx
    simp only [leafCyls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · obtain ⟨hx', hbx⟩ := mem_cyl_restrict.mp hx
      have hbx' : b x = false := by simpa using hbx
      simp only [eval, hbx', Bool.false_eq_true, ↓reduceIte]
      exact ihl c' hc' x hx'
    · obtain ⟨hx', hbx⟩ := mem_cyl_restrict.mp hx
      simp only [eval, hbx, ↓reduceIte]
      exact ihr c' hc' x hx'

theorem countP_map_restrict_of_true (L : List ((Fin k → (Fin k → X) → Bool) × Z)) (i : Fin k)
    (b : (Fin k → X) → Bool) (x : Fin k → X) (hbx : b x = true) :
    (L.map fun c => (restrict c.1 i b, c.2)).countP (fun c => decide (∀ j, c.1 j x = true)) =
      L.countP (fun c => decide (∀ j, c.1 j x = true)) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [List.map_cons, List.countP_cons, ih, forall_restrict_iff, hbx, and_true]

theorem countP_map_restrict_of_false (L : List ((Fin k → (Fin k → X) → Bool) × Z)) (i : Fin k)
    (b : (Fin k → X) → Bool) (x : Fin k → X) (hbx : b x = false) :
    (L.map fun c => (restrict c.1 i b, c.2)).countP (fun c => decide (∀ j, c.1 j x = true)) =
      0 := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp [ih, forall_restrict_iff, hbx]

/-- **The leaves partition the inputs.** Every input reaches exactly one leaf. Together with
`length_leafCyls`, `blind_leafCyls` and `eval_of_mem_leafCyls`: a protocol with `ℓ` leaves cuts
the inputs into `ℓ` cylinder intersections, on each of which its answer is constant. -/
theorem countP_leafCyls (p : Prot k X Z) (x : Fin k → X) :
    p.leafCyls.countP (fun c => decide (∀ j, c.1 j x = true)) = 1 := by
  induction p with
  | leaf z => simp [leafCyls]
  | node i b hb l r ihl ihr =>
    simp only [leafCyls, List.countP_append]
    cases hbx : b x
    · rw [countP_map_restrict_of_true _ i (fun x => !b x) x (by simp [hbx]),
        countP_map_restrict_of_false _ i b x hbx, ihl]
    · rw [countP_map_restrict_of_false _ i (fun x => !b x) x (by simp [hbx]),
        countP_map_restrict_of_true _ i b x hbx, ihr]

/-- Two different leaves are reached by disjoint sets of inputs. -/
theorem pairwise_leafCyls (p : Prot k X Z) :
    p.leafCyls.Pairwise fun c d => Disjoint (cyl c.1) (cyl d.1) := by
  induction p with
  | leaf z => simp [leafCyls]
  | node i b hb l r ihl ihr =>
    simp only [leafCyls, List.pairwise_append, List.pairwise_map, List.mem_map]
    refine ⟨ihl.imp ?_, ihr.imp ?_, ?_⟩
    · intro c d hcd
      exact hcd.mono (fun x hx => (mem_cyl_restrict.mp hx).1)
        fun x hx => (mem_cyl_restrict.mp hx).1
    · intro c d hcd
      exact hcd.mono (fun x hx => (mem_cyl_restrict.mp hx).1)
        fun x hx => (mem_cyl_restrict.mp hx).1
    · rintro _ ⟨c, _, rfl⟩ _ ⟨d, _, rfl⟩
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 := (mem_cyl_restrict.mp hx).2
      have h2 := (mem_cyl_restrict.mp hx').2
      simp [h2] at h1

/-- **Protocols partition the inputs into cylinder intersections.** A protocol with `ℓ` leaves
cuts the set of all inputs into `ℓ` pairwise disjoint cylinder intersections, on each of which
its answer is constant. -/
theorem exists_cyl_partition (p : Prot k X Z) :
    ∃ L : List (Set (Fin k → X) × Z), L.length = p.leaves ∧
      (∀ c ∈ L, IsCylInt c.1 ∧ ∀ x ∈ c.1, p.eval x = c.2) ∧
      (∀ x, ∃ c ∈ L, x ∈ c.1) ∧ L.Pairwise fun c d => Disjoint c.1 d.1 := by
  refine ⟨p.leafCyls.map fun c => (cyl c.1, c.2), ?_, ?_, ?_, ?_⟩
  · simp [length_leafCyls]
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨⟨c'.1, blind_leafCyls p c' hc', rfl⟩, eval_of_mem_leafCyls p c' hc'⟩
  · intro x
    have h := countP_leafCyls p x
    have hpos : 0 < p.leafCyls.countP (fun c => decide (∀ j, c.1 j x = true)) := by omega
    obtain ⟨c, hc, hx⟩ := List.countP_pos_iff.mp hpos
    have hx' : ∀ j, c.1 j x = true := of_decide_eq_true hx
    exact ⟨(cyl c.1, c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, hx'⟩
  · rw [List.pairwise_map]
    exact pairwise_leafCyls p

/-- With one player nothing can be computed: the only player sees none of the input. -/
theorem eval_one_player (p : Prot 1 X Z) (x y : Fin 1 → X) : p.eval x = p.eval y := by
  have hxy : Function.update y 0 (x 0) = x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  induction p with
  | leaf z => rfl
  | node i b hb l r ihl ihr =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hbxy : b x = b y := by
      have h := hb y (x 0)
      rwa [hxy] at h
    simp only [eval, hbxy, ihl, ihr]

end Prot

/-- **Two players: cylinder intersections are rectangles.** For `k = 2` a condition that is
blind to one coordinate depends only on the other one. -/
theorem isCylInt_two_iff (S : Set (Fin 2 → X)) :
    IsCylInt S ↔ ∃ A B : Set X, S = {x | x 0 ∈ A ∧ x 1 ∈ B} := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨{a | C 1 (fun _ => a) = true}, {b | C 0 (fun _ => b) = true}, ?_⟩
    have h1 : ∀ x : Fin 2 → X, C 1 x = C 1 (fun _ => x 0) := by
      intro x
      have hx : (fun _ => x 0) = Function.update x 1 (x 0) := by
        funext j
        fin_cases j <;> simp
      rw [hx, hC 1 x (x 0)]
    have h0 : ∀ x : Fin 2 → X, C 0 x = C 0 (fun _ => x 1) := by
      intro x
      have hx : (fun _ => x 1) = Function.update x 0 (x 1) := by
        funext j
        fin_cases j <;> simp
      rw [hx, hC 0 x (x 1)]
    ext x
    simp only [cyl, Set.mem_ofPred_eq, Fin.forall_fin_two]
    rw [h1 x, h0 x]
    exact and_comm
  · rintro ⟨A, B, rfl⟩
    classical
    refine ⟨![fun x => decide (x 1 ∈ B), fun x => decide (x 0 ∈ A)], ?_, ?_⟩
    · intro i x a
      fin_cases i <;> simp
    · ext x
      simp [cyl, Fin.forall_fin_two, and_comm]

/-! ### Discrepancy bounds the correlation of a protocol -/

/-- The indicator of the cylinder intersection `cyl C`, as an integer. -/
def ind (C : Fin k → (Fin k → X) → Bool) (x : Fin k → X) : ℤ :=
  if ∀ i, C i x = true then 1 else 0

theorem ind_true (x : Fin k → X) : ind (fun _ _ => true) x = 1 := by
  simp [ind]

theorem ind_restrict_of_true (C : Fin k → (Fin k → X) → Bool) (i : Fin k)
    (b : (Fin k → X) → Bool) (x : Fin k → X) (hbx : b x = true) :
    ind (restrict C i b) x = ind C x := by
  simp only [ind, forall_restrict_iff, hbx, and_true]

theorem ind_restrict_of_false (C : Fin k → (Fin k → X) → Bool) (i : Fin k)
    (b : (Fin k → X) → Bool) (x : Fin k → X) (hbx : b x = false) :
    ind (restrict C i b) x = 0 := by
  simp [ind, forall_restrict_iff, hbx]

variable [Fintype X]

/-- Summing against `ind C` is summing over the cylinder intersection `cyl C`. -/
theorem sum_mul_ind (F : (Fin k → X) → ℤ) (C : Fin k → (Fin k → X) → Bool) :
    ∑ x, F x * ind C x = ∑ x ∈ Finset.univ.filter (fun x => ∀ i, C i x = true), F x := by
  simp [ind, Finset.sum_filter]

/-- **Protocols and discrepancy.** If the sum of `F` over every cylinder intersection is at
most `D` in absolute value, then for every protocol `p` with one-bit answers the sum of
`± F x`, the sign being the answer of `p`, over any cylinder intersection is at most
`leaves * D` in absolute value. -/
theorem abs_sum_le_leaves_mul (F : (Fin k → X) → ℤ) (D : ℤ)
    (hD : ∀ C : Fin k → (Fin k → X) → Bool, (∀ i, Blind i (C i)) →
      |∑ x, F x * ind C x| ≤ D)
    (p : Prot k X (ZMod 2)) :
    ∀ C : Fin k → (Fin k → X) → Bool, (∀ i, Blind i (C i)) →
      |∑ x, sgn (p.eval x) * F x * ind C x| ≤ (p.leaves : ℤ) * D := by
  induction p with
  | leaf z =>
    intro C hC
    have hsum : ∑ x, sgn ((Prot.leaf z : Prot k X (ZMod 2)).eval x) * F x * ind C x =
        sgn z * ∑ x, F x * ind C x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Prot.eval]
      ring
    rw [hsum, abs_mul, abs_sgn, one_mul]
    simpa [Prot.leaves] using hD C hC
  | node i b hb l r ihl ihr =>
    intro C hC
    have hsplit : ∑ x, sgn ((Prot.node i b hb l r).eval x) * F x * ind C x =
        ∑ x, sgn (r.eval x) * F x * ind (restrict C i b) x +
          ∑ x, sgn (l.eval x) * F x * ind (restrict C i fun x => !b x) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hbx : b x
      · rw [ind_restrict_of_false C i b x hbx,
          ind_restrict_of_true C i (fun x => !b x) x (by simp [hbx])]
        simp [Prot.eval, hbx]
      · rw [ind_restrict_of_true C i b x hbx,
          ind_restrict_of_false C i (fun x => !b x) x (by simp [hbx])]
        simp [Prot.eval, hbx]
    rw [hsplit]
    have hr := ihr _ (blind_restrict hC hb)
    have hl := ihl _ (blind_restrict hC hb.not)
    calc |∑ x, sgn (r.eval x) * F x * ind (restrict C i b) x +
          ∑ x, sgn (l.eval x) * F x * ind (restrict C i fun x => !b x) x|
        ≤ |∑ x, sgn (r.eval x) * F x * ind (restrict C i b) x| +
          |∑ x, sgn (l.eval x) * F x * ind (restrict C i fun x => !b x) x| := abs_add_le _ _
      _ ≤ (r.leaves : ℤ) * D + (l.leaves : ℤ) * D := add_le_add hr hl
      _ = ((Prot.node i b hb l r).leaves : ℤ) * D := by
          simp only [Prot.leaves]
          push_cast
          ring

/-- Among the finitely many cylinder intersections, one has the largest sum of `F` in absolute
value. -/
theorem exists_max_cyl (F : (Fin k → X) → ℤ) :
    ∃ C₀ : Fin k → (Fin k → X) → Bool, (∀ i, Blind i (C₀ i)) ∧
      ∀ C : Fin k → (Fin k → X) → Bool, (∀ i, Blind i (C i)) →
        |∑ x, F x * ind C x| ≤ |∑ x, F x * ind C₀ x| := by
  classical
  obtain ⟨C₀, hC₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun C : Fin k → (Fin k → X) → Bool => ∀ i, Blind i (C i))
    (fun C => |∑ x, F x * ind C x|)
    ⟨fun _ _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => blind_const i true⟩⟩
  exact ⟨C₀, (Finset.mem_filter.mp hC₀).2, fun C hC =>
    hmax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)⟩

/-- **Protocols and discrepancy, in power form.** If every cylinder intersection satisfies
`|∑ F| ^ P * A ≤ B`, then every protocol `p` with one-bit answers satisfies
`|∑ x, ± F x| ^ P * A ≤ leaves ^ P * B`, the sign being the answer of `p`. -/
theorem corr_pow_le (F : (Fin k → X) → ℤ) (P : ℕ) (A B : ℤ) (hA : 0 ≤ A)
    (hcyl : ∀ C : Fin k → (Fin k → X) → Bool, (∀ i, Blind i (C i)) →
      |∑ x, F x * ind C x| ^ P * A ≤ B)
    (p : Prot k X (ZMod 2)) :
    |∑ x, sgn (p.eval x) * F x| ^ P * A ≤ (p.leaves : ℤ) ^ P * B := by
  obtain ⟨C₀, hC₀, hmax⟩ := exists_max_cyl F
  have h := abs_sum_le_leaves_mul F _ hmax p (fun _ _ => true) fun i => blind_const i true
  simp only [ind_true, mul_one] at h
  have hpow : |∑ x, sgn (p.eval x) * F x| ^ P ≤
      ((p.leaves : ℤ) * |∑ x, F x * ind C₀ x|) ^ P := pow_le_pow_left₀ (abs_nonneg _) h P
  calc |∑ x, sgn (p.eval x) * F x| ^ P * A
      ≤ ((p.leaves : ℤ) * |∑ x, F x * ind C₀ x|) ^ P * A := mul_le_mul_of_nonneg_right hpow hA
    _ = (p.leaves : ℤ) ^ P * (|∑ x, F x * ind C₀ x| ^ P * A) := by
        rw [mul_pow]
        ring
    _ ≤ (p.leaves : ℤ) ^ P * B := mul_le_mul_of_nonneg_left (hcyl C₀ hC₀) (by positivity)

end Model

/-! ## Part 2: the discrepancy of the generalized inner product -/

section GIP

variable {n : ℕ}

/-- The generalized inner product restricted to the coordinates selected by the mask `m`. -/
def gipm {k : ℕ} (m : V n) (x : Fin k → V n) : ZMod 2 := ∑ j, m j * ∏ i, x i j

/-- The generalized inner product of `k` vectors of `n` bits: the parity of the number of
coordinates in which all `k` vectors have a one. -/
def gip {k : ℕ} (x : Fin k → V n) : ZMod 2 := ∑ j, ∏ i, x i j

theorem gipm_one {k : ℕ} (x : Fin k → V n) : gipm 1 x = gip x := by
  simp [gipm, gip]

theorem gipm_cons {k : ℕ} (m u : V n) (x : Fin k → V n) :
    gipm m (Fin.cons u x : Fin (k + 1) → V n) = gipm (m * u) x := by
  simp [gipm, Fin.prod_univ_succ, mul_assoc]

theorem gipm_add {k : ℕ} (m m' : V n) (x : Fin k → V n) :
    gipm (m + m') x = gipm m x + gipm m' x := by
  simp [gipm, add_mul, Finset.sum_add_distrib]

/-- The weight `(2 ^ k) ^ (n - |m|) * (2 ^ k - 1) ^ |m|` of a mask `m` with `|m|` ones. -/
def rho (k : ℕ) (m : V n) : ℤ := ∏ j, (if m j = 0 then 2 ^ k else 2 ^ k - 1)

theorem rho_one (k : ℕ) : rho k (1 : V n) = (2 ^ k - 1) ^ n := by
  simp [rho]

theorem rho_zero_eq (m : V n) : rho 0 m = if m = 0 then 1 else 0 := by
  unfold rho
  split_ifs with hm
  · subst hm
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
    have hj' : m j ≠ 0 := hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])

/-- Averaging the weight over a random second mask: `∑ z, rho k (m * z) = rho (k + 1) m`. -/
theorem sum_rho_mul (k : ℕ) (m : V n) : ∑ z : V n, rho k (m * z) = rho (k + 1) m := by
  have h := Fintype.prod_sum
    (fun (j : Fin n) (b : ZMod 2) => if m j * b = 0 then (2 : ℤ) ^ k else 2 ^ k - 1)
  have h2 : ∀ g : ZMod 2 → ℤ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  unfold rho
  simp only [Pi.mul_apply]
  rw [← h]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h2]
  have h01 : m j = 0 ∨ m j = 1 := by
    generalize m j = b
    revert b
    decide
  rcases h01 with hm | hm <;> simp [hm, pow_succ] <;> ring

/-- A power mean inequality for exponents that are powers of two, by repeated Cauchy–Schwarz:
`(∑ a i) ^ (2 ^ j) * |s| ≤ |s| ^ (2 ^ j) * ∑ a i ^ (2 ^ j)`. -/
theorem pow_sum_mul_card_le {ι : Type} (s : Finset ι) : ∀ (j : ℕ) (a : ι → ℤ),
    (∑ i ∈ s, a i) ^ (2 ^ j) * s.card ≤ (s.card : ℤ) ^ (2 ^ j) * ∑ i ∈ s, a i ^ (2 ^ j)
  | 0, a => by simp [mul_comm]
  | j + 1, a => by
    have ih := pow_sum_mul_card_le s j (fun i => a i ^ 2)
    have hcs : (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, a i ^ 2 := sq_sum_le_card_mul_sum_sq
    have h1 : ((∑ i ∈ s, a i) ^ 2) ^ (2 ^ j) ≤ ((s.card : ℤ) * ∑ i ∈ s, a i ^ 2) ^ (2 ^ j) :=
      pow_le_pow_left₀ (sq_nonneg _) hcs _
    have e1 : (∑ i ∈ s, a i) ^ (2 ^ (j + 1)) = ((∑ i ∈ s, a i) ^ 2) ^ (2 ^ j) := by
      rw [← pow_mul, pow_succ, mul_comm]
    have e2 : ∀ i, (a i ^ 2) ^ (2 ^ j) = a i ^ (2 ^ (j + 1)) := fun i => by
      rw [← pow_mul, pow_succ, mul_comm]
    have e3 : (s.card : ℤ) ^ (2 ^ (j + 1)) = (s.card : ℤ) ^ (2 ^ j) * (s.card : ℤ) ^ (2 ^ j) := by
      rw [← pow_add, pow_succ, mul_two]
    simp only [e2] at ih
    rw [e1, e3]
    calc ((∑ i ∈ s, a i) ^ 2) ^ (2 ^ j) * s.card
        ≤ ((s.card : ℤ) * ∑ i ∈ s, a i ^ 2) ^ (2 ^ j) * s.card :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (s.card : ℤ) ^ (2 ^ j) * ((∑ i ∈ s, a i ^ 2) ^ (2 ^ j) * s.card) := by
          rw [mul_pow]
          ring
      _ ≤ (s.card : ℤ) ^ (2 ^ j) *
            ((s.card : ℤ) ^ (2 ^ j) * ∑ i ∈ s, a i ^ (2 ^ (j + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (s.card : ℤ) ^ (2 ^ j) * (s.card : ℤ) ^ (2 ^ j) * ∑ i ∈ s, a i ^ (2 ^ (j + 1)) := by
          ring

/-- Splitting off the first coordinate of the input. -/
theorem sum_cons {X : Type} [Fintype X] {k : ℕ} (G : (Fin (k + 1) → X) → ℤ) :
    ∑ x, G x = ∑ x' : Fin k → X, ∑ u : X, G (Fin.cons u x') := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => X).sum_comp G, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- The sum left after Cauchy–Schwarz has removed the condition of the first player and doubled
that player's input into the pair `(u, v)`: a sum of the same kind for one player fewer, with
the mask `m * (u + v)`. -/
def pairSum {k : ℕ} (m : V n) (φ : Fin (k + 1) → (Fin (k + 1) → V n) → ℤ) (u v : V n) : ℤ :=
  ∑ x' : Fin k → V n, sgn (gipm (m * (u + v)) x') *
    ∏ i : Fin k, (φ i.succ (Fin.cons u x') * φ i.succ (Fin.cons v x'))

/-- **The Cauchy–Schwarz step.** The square of the sum for `k + 1` players is at most
`(2 ^ n) ^ k` times the sum of the `pairSum`s, in which the first player has disappeared. -/
theorem sq_sum_le_pairSum {k : ℕ} (m : V n) (φ : Fin (k + 1) → (Fin (k + 1) → V n) → ℤ)
    (hb : Blind 0 (φ 0)) (h01 : ∀ x, φ 0 x = 0 ∨ φ 0 x = 1) :
    (∑ x, sgn (gipm m x) * ∏ i, φ i x) ^ 2 ≤
      ((2 : ℤ) ^ n) ^ k * ∑ p : V n × V n, pairSum m φ p.1 p.2 := by
  have hS : ∑ x, sgn (gipm m x) * ∏ i, φ i x =
      ∑ x' : Fin k → V n, φ 0 (Fin.cons 0 x') *
        ∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x') := by
    rw [sum_cons]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h0 : φ 0 (Fin.cons u x') = φ 0 (Fin.cons 0 x') := by
      have h := hb (Fin.cons 0 x') u
      rwa [Fin.update_cons_zero] at h
    rw [gipm_cons, Fin.prod_univ_succ, h0]
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x' : Fin k → V n => φ 0 (Fin.cons 0 x'))
    (fun x' : Fin k → V n =>
      ∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x'))
  have hcard : ∑ x' : Fin k → V n, φ 0 (Fin.cons 0 x') ^ 2 ≤ ((2 : ℤ) ^ n) ^ k := by
    have h1 : ∀ x' : Fin k → V n, φ 0 (Fin.cons 0 x') ^ 2 ≤ 1 := fun x' => by
      rcases h01 (Fin.cons 0 x') with h | h <;> rw [h] <;> norm_num
    calc ∑ x' : Fin k → V n, φ 0 (Fin.cons 0 x') ^ 2
        ≤ ∑ _x' : Fin k → V n, (1 : ℤ) := Finset.sum_le_sum fun x' _ => h1 x'
      _ = ((2 : ℤ) ^ n) ^ k := by simp
  have hterm : ∀ x' : Fin k → V n,
      (∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x')) ^ 2 =
        ∑ u : V n, ∑ v : V n, sgn (gipm (m * (u + v)) x') *
          ∏ i : Fin k, (φ i.succ (Fin.cons u x') * φ i.succ (Fin.cons v x')) := by
    intro x'
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [mul_add, gipm_add, sgn_add, Finset.prod_mul_distrib]
    ring
  have hT2 : ∑ x' : Fin k → V n,
      (∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x')) ^ 2 =
        ∑ p : V n × V n, pairSum m φ p.1 p.2 := by
    calc ∑ x' : Fin k → V n,
          (∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x')) ^ 2
        = ∑ x' : Fin k → V n, ∑ u : V n, ∑ v : V n, sgn (gipm (m * (u + v)) x') *
            ∏ i : Fin k, (φ i.succ (Fin.cons u x') * φ i.succ (Fin.cons v x')) :=
          Finset.sum_congr rfl fun x' _ => hterm x'
      _ = ∑ u : V n, ∑ x' : Fin k → V n, ∑ v : V n, sgn (gipm (m * (u + v)) x') *
            ∏ i : Fin k, (φ i.succ (Fin.cons u x') * φ i.succ (Fin.cons v x')) :=
          Finset.sum_comm
      _ = ∑ u : V n, ∑ v : V n, pairSum m φ u v :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ p : V n × V n, pairSum m φ p.1 p.2 := by rw [Fintype.sum_prod_type]
  rw [hS]
  calc (∑ x' : Fin k → V n, φ 0 (Fin.cons 0 x') *
          ∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x')) ^ 2
      ≤ (∑ x' : Fin k → V n, φ 0 (Fin.cons 0 x') ^ 2) * ∑ x' : Fin k → V n,
          (∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x')) ^ 2 :=
        hCS
    _ ≤ ((2 : ℤ) ^ n) ^ k * ∑ x' : Fin k → V n,
          (∑ u : V n, sgn (gipm (m * u) x') * ∏ i : Fin k, φ i.succ (Fin.cons u x')) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ((2 : ℤ) ^ n) ^ k * ∑ p : V n × V n, pairSum m φ p.1 p.2 := by rw [hT2]

/-- One player: a blind condition is constant, and the signs of a parity sum to `0` unless the
mask is empty. -/
theorem disc_base (m : V n) (φ : Fin 1 → (Fin 1 → V n) → ℤ) (hb : ∀ i, Blind i (φ i))
    (h01 : ∀ i x, φ i x = 0 ∨ φ i x = 1) :
    |∑ x, sgn (gipm m x) * ∏ i, φ i x| ^ (2 ^ 0) * (2 ^ 0) ^ n ≤
      ((2 : ℤ) ^ n) ^ ((0 + 1) * 2 ^ 0) * rho 0 m := by
  have hφ : ∀ x : Fin 1 → V n, φ 0 x = φ 0 (fun _ => 0) := by
    intro x
    have hx : x = Function.update (fun _ => (0 : V n)) 0 (x 0) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp
    conv_lhs => rw [hx]
    exact hb 0 _ _
  have hg : ∀ x : Fin 1 → V n, sgn (gipm m x) = H (x 0) m := by
    intro x
    rw [H_eq_sgn]
    congr 1
    simp [gipm, ip, mul_comm]
  have hsum : ∑ x : Fin 1 → V n, sgn (gipm m x) * ∏ i, φ i x =
      (∑ u : V n, H u m) * φ 0 (fun _ => 0) := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (V n)) _ _ fun x => ?_
    rw [hg x, Fin.prod_univ_one, hφ x]
    rfl
  rw [hsum, sum_H_left, rho_zero_eq]
  simp only [pow_zero, pow_one, one_pow, mul_one, zero_add]
  split_ifs with hm
  · rcases h01 0 (fun _ => 0) with h | h <;> rw [h] <;> simp
  · simp

/-- The sum `pairSum` is of the kind covered by the bound for one player fewer. -/
theorem pairSum_pow_le (k : ℕ)
    (ih : ∀ (m : V n) (φ : Fin (k + 1) → (Fin (k + 1) → V n) → ℤ), (∀ i, Blind i (φ i)) →
      (∀ i x, φ i x = 0 ∨ φ i x = 1) →
      |∑ x, sgn (gipm m x) * ∏ i, φ i x| ^ (2 ^ k) * (2 ^ k) ^ n ≤
        ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * rho k m)
    (m : V n) (φ : Fin (k + 1 + 1) → (Fin (k + 1 + 1) → V n) → ℤ) (hb : ∀ i, Blind i (φ i))
    (h01 : ∀ i x, φ i x = 0 ∨ φ i x = 1) (u v : V n) :
    |pairSum m φ u v| ^ (2 ^ k) * (2 ^ k) ^ n ≤
      ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * rho k (m * (u + v)) := by
  refine ih (m * (u + v))
    (fun i x' => φ i.succ (Fin.cons u x') * φ i.succ (Fin.cons v x')) ?_ ?_
  · intro i x' a
    show φ i.succ (Fin.cons u (Function.update x' i a)) *
      φ i.succ (Fin.cons v (Function.update x' i a)) = _
    rw [Fin.cons_update, Fin.cons_update, hb i.succ, hb i.succ]
  · intro i x'
    rcases h01 i.succ (Fin.cons u x') with h | h <;>
      rcases h01 i.succ (Fin.cons v x') with h' | h' <;> simp [h, h']

/-- The induction step: from `k + 1` players to `k + 2` players. -/
theorem disc_step (k : ℕ)
    (ih : ∀ (m : V n) (φ : Fin (k + 1) → (Fin (k + 1) → V n) → ℤ), (∀ i, Blind i (φ i)) →
      (∀ i x, φ i x = 0 ∨ φ i x = 1) →
      |∑ x, sgn (gipm m x) * ∏ i, φ i x| ^ (2 ^ k) * (2 ^ k) ^ n ≤
        ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * rho k m)
    (m : V n) (φ : Fin (k + 1 + 1) → (Fin (k + 1 + 1) → V n) → ℤ) (hb : ∀ i, Blind i (φ i))
    (h01 : ∀ i x, φ i x = 0 ∨ φ i x = 1) :
    |∑ x, sgn (gipm m x) * ∏ i, φ i x| ^ (2 ^ (k + 1)) * (2 ^ (k + 1)) ^ n ≤
      ((2 : ℤ) ^ n) ^ ((k + 1 + 1) * 2 ^ (k + 1)) * rho (k + 1) m := by
  have hA := sq_sum_le_pairSum m φ (hb 0) (h01 0)
  have hB := fun p : V n × V n => pairSum_pow_le k ih m φ hb h01 p.1 p.2
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 ^ n := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ x, sgn (gipm m x) * ∏ i, φ i x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ∑ p : V n × V n, |pairSum m φ p.1 p.2| := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = ∑ p : V n × V n, |pairSum m φ p.1 p.2| ^ (2 ^ k) := ⟨_, rfl⟩
  rw [← hN, ← hS] at hA
  rw [← hN, ← hS]
  have hNpos : 0 < N := by
    rw [hN]
    positivity
  have hQnn : 0 ≤ Q := by
    rw [hQ]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hWnn : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hrnn : 0 ≤ rho (k + 1) m := by
    unfold rho
    refine Finset.prod_nonneg fun j _ => ?_
    have h1 : (1 : ℤ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    split_ifs <;> linarith
  have h1 : S ^ 2 ≤ N ^ (k + 1) * Q := by
    refine hA.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hQ]
    exact Finset.sum_le_sum fun p _ => le_abs_self _
  have h2 : (S ^ 2) ^ (2 ^ k) ≤ (N ^ (k + 1)) ^ (2 ^ k) * Q ^ (2 ^ k) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg S) h1 _
  have h3 : Q ^ (2 ^ k) * (N * N) ≤ (N * N) ^ (2 ^ k) * W := by
    have h := pow_sum_mul_card_le (Finset.univ : Finset (V n × V n)) k
      (fun p => |pairSum m φ p.1 p.2|)
    have hc : ((Finset.univ : Finset (V n × V n)).card : ℤ) = N * N := by
      rw [hN]
      simp
    rw [hc, ← hQ, ← hW] at h
    exact h
  have hrho : ∑ p : V n × V n, rho k (m * (p.1 + p.2)) = N * rho (k + 1) m := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : V n, ∑ v : V n, rho k (m * (u + v)) = rho (k + 1) m := fun u => by
      rw [← sum_rho_mul k m]
      exact Equiv.sum_comp (Equiv.addLeft u) fun z => rho k (m * z)
    simp only [hinner, Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul]
    rw [hN]
    push_cast
    ring
  have h4 : W * (2 ^ k) ^ n ≤ N ^ ((k + 1) * 2 ^ k) * (N * rho (k + 1) m) := by
    rw [hW, Finset.sum_mul, ← hrho, Finset.mul_sum, hN]
    exact Finset.sum_le_sum fun p _ => hB p
  have hgoal : (S ^ 2) ^ (2 ^ k) * ((2 ^ k) ^ n * N) * (N * N) ≤
      N ^ ((k + 1 + 1) * 2 ^ (k + 1)) * rho (k + 1) m * (N * N) := by
    calc (S ^ 2) ^ (2 ^ k) * ((2 ^ k) ^ n * N) * (N * N)
        ≤ (N ^ (k + 1)) ^ (2 ^ k) * Q ^ (2 ^ k) * ((2 ^ k) ^ n * N) * (N * N) := by
          gcongr
      _ = (N ^ (k + 1)) ^ (2 ^ k) * (Q ^ (2 ^ k) * (N * N)) * ((2 ^ k) ^ n * N) := by ring
      _ ≤ (N ^ (k + 1)) ^ (2 ^ k) * ((N * N) ^ (2 ^ k) * W) * ((2 ^ k) ^ n * N) := by
          gcongr
      _ = (N ^ (k + 1)) ^ (2 ^ k) * (N * N) ^ (2 ^ k) * N * (W * (2 ^ k) ^ n) := by ring
      _ ≤ (N ^ (k + 1)) ^ (2 ^ k) * (N * N) ^ (2 ^ k) * N *
            (N ^ ((k + 1) * 2 ^ k) * (N * rho (k + 1) m)) := by
          gcongr
      _ = N ^ ((k + 1 + 1) * 2 ^ (k + 1)) * rho (k + 1) m * (N * N) := by ring
  have hfin : (S ^ 2) ^ (2 ^ k) * ((2 ^ k) ^ n * N) ≤
      N ^ ((k + 1 + 1) * 2 ^ (k + 1)) * rho (k + 1) m :=
    le_of_mul_le_mul_right hgoal (by positivity)
  have e1 : |S| ^ (2 ^ (k + 1)) = (S ^ 2) ^ (2 ^ k) := by
    rw [← sq_abs, ← pow_mul, pow_succ, mul_comm]
  have e2 : ((2 : ℤ) ^ (k + 1)) ^ n = (2 ^ k) ^ n * N := by
    rw [hN, pow_succ, mul_pow]
  rw [e1, e2]
  exact hfin

/-- **The discrepancy of the generalized inner product, with a mask.** For `k + 1` players, any
mask `m` and any `0/1`-valued functions `φ i`, the `i`-th blind to coordinate `i`:
`|∑ x, (-1) ^ gipm m x * ∏ i, φ i x| ^ (2 ^ k) ≤ (2 ^ n) ^ ((k + 1) 2 ^ k) (1 - 2 ^ (-k)) ^ |m|`,
written without division. -/
theorem disc_masked : ∀ (k : ℕ) (m : V n) (φ : Fin (k + 1) → (Fin (k + 1) → V n) → ℤ),
    (∀ i, Blind i (φ i)) → (∀ i x, φ i x = 0 ∨ φ i x = 1) →
    |∑ x, sgn (gipm m x) * ∏ i, φ i x| ^ (2 ^ k) * (2 ^ k) ^ n ≤
      ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * rho k m
  | 0, m, φ, hb, h01 => disc_base m φ hb h01
  | k + 1, m, φ, hb, h01 => disc_step k (disc_masked k) m φ hb h01

/-- **The discrepancy of the generalized inner product (Babai, Nisan, Szegedy).** For `k + 1`
players and `0/1`-valued functions `φ i`, the `i`-th blind to coordinate `i`, the sum
`D = ∑ x, (-1) ^ gip x * ∏ i, φ i x` satisfies
`|D| ^ (2 ^ k) * 2 ^ (k n) ≤ (2 ^ n) ^ ((k + 1) 2 ^ k) * (2 ^ k - 1) ^ n`. -/
theorem gip_disc_of_blind (k : ℕ) (φ : Fin (k + 1) → (Fin (k + 1) → V n) → ℤ)
    (hb : ∀ i, Blind i (φ i)) (h01 : ∀ i x, φ i x = 0 ∨ φ i x = 1) :
    |∑ x, sgn (gip x) * ∏ i, φ i x| ^ (2 ^ k) * 2 ^ (k * n) ≤
      ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * (2 ^ k - 1) ^ n := by
  have h := disc_masked k (1 : V n) φ hb h01
  simp only [gipm_one, rho_one] at h
  rwa [← pow_mul] at h

/-- **The discrepancy of the generalized inner product over a cylinder intersection.** The sum
`D` of `(-1) ^ gip x` over a cylinder intersection of `k + 1` players satisfies
`|D| ^ (2 ^ k) * 2 ^ (k n) ≤ (2 ^ n) ^ ((k + 1) 2 ^ k) * (2 ^ k - 1) ^ n`. -/
theorem gip_disc (k : ℕ) (C : Fin (k + 1) → (Fin (k + 1) → V n) → Bool)
    (hC : ∀ i, Blind i (C i)) :
    |∑ x, sgn (gip x) * ind C x| ^ (2 ^ k) * 2 ^ (k * n) ≤
      ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * (2 ^ k - 1) ^ n := by
  have h := gip_disc_of_blind k (fun i x => if C i x = true then (1 : ℤ) else 0)
    (fun i x a => by
      show (if C i (Function.update x i a) = true then (1 : ℤ) else 0) = _
      rw [hC i x a])
    (fun i x => by split_ifs <;> simp)
  have hprod : ∀ x : Fin (k + 1) → V n,
      ∏ i, (if C i x = true then (1 : ℤ) else 0) = ind C x := fun x => by
    unfold ind
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => by simp [h i]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simpa only [hprod] using h

/-- The discrepancy bound for `k ≥ 1` players, written in terms of `k`. -/
theorem gip_disc_of_pos (k : ℕ) (hk : 0 < k) (C : Fin k → (Fin k → V n) → Bool)
    (hC : ∀ i, Blind i (C i)) :
    |∑ x, sgn (gip x) * ind C x| ^ (2 ^ (k - 1)) * 2 ^ ((k - 1) * n) ≤
      ((2 : ℤ) ^ n) ^ (k * 2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    exact gip_disc k C hC

/-- **Two players.** The bound is Lindsey's: over a rectangle of a `2 ^ n × 2 ^ n` Hadamard
matrix, `(∑ ±1) ^ 2 ≤ (2 ^ n) ^ 3`. -/
theorem gip_disc_two (C : Fin 2 → (Fin 2 → V n) → Bool) (hC : ∀ i, Blind i (C i)) :
    (∑ x, sgn (gip x) * ind C x) ^ 2 ≤ ((2 : ℤ) ^ n) ^ 3 := by
  have h := gip_disc 1 C hC
  have e : ((2 : ℤ) ^ 1 - 1) ^ n = 1 := by norm_num
  rw [e] at h
  simp only [pow_one, one_mul, mul_one, sq_abs] at h
  refine le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : (0 : ℤ) < 2 ^ n)
  ring

/-- **Three players.** `(∑ ±1) ^ 4 ≤ (2 ^ n) ^ 12 * (3 / 4) ^ n` over every cylinder
intersection, written without division. -/
theorem gip_disc_three (C : Fin 3 → (Fin 3 → V n) → Bool) (hC : ∀ i, Blind i (C i)) :
    (∑ x, sgn (gip x) * ind C x) ^ 4 * 4 ^ n ≤ ((2 : ℤ) ^ n) ^ 12 * 3 ^ n := by
  have h := gip_disc 2 C hC
  have e1 : ((2 : ℤ) ^ 2 - 1) ^ n = 3 ^ n := by norm_num
  have e2 : (2 : ℤ) ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  have e3 : |∑ x, sgn (gip x) * ind C x| ^ (2 ^ 2) = (∑ x, sgn (gip x) * ind C x) ^ 4 :=
    Even.pow_abs (by decide) _
  rw [e1, e2, e3] at h
  exact h

/-! ## Part 3: the lower bound -/

/-- **Correlation bound.** Any protocol `p` for `k + 1` players, correct or not, has small
correlation with the generalized inner product:
`|∑ x, ±1| ^ (2 ^ k) * 2 ^ (k n) ≤ leaves ^ (2 ^ k) * (2 ^ n) ^ ((k + 1) 2 ^ k) * (2 ^ k - 1) ^ n`,
with `+1` where `p` answers `gip x` and `-1` elsewhere. -/
theorem corr_gip (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2)) :
    |∑ x, sgn (p.eval x) * sgn (gip x)| ^ (2 ^ k) * 2 ^ (k * n) ≤
      (p.leaves : ℤ) ^ (2 ^ k) * (((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) * (2 ^ k - 1) ^ n) :=
  corr_pow_le (fun x => sgn (gip x)) (2 ^ k) (2 ^ (k * n)) _ (by positivity)
    (fun C hC => gip_disc k C hC) p

/-- If the correlation of `p` with the generalized inner product is at least a `1 / t` fraction
of the number of inputs, then `2 ^ (k n) ≤ (t * leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n`. -/
theorem leaves_pow_ge_of_corr (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2)) (t : ℕ)
    (ht : ((2 : ℤ) ^ n) ^ (k + 1) ≤ t * |∑ x, sgn (p.eval x) * sgn (gip x)|) :
    (2 : ℤ) ^ (k * n) ≤ ((t : ℤ) * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n := by
  have h := corr_gip k p
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = |∑ x, sgn (p.eval x) * sgn (gip x)| := ⟨_, rfl⟩
  rw [← hc] at h ht
  have hcnn : 0 ≤ c := by
    rw [hc]
    exact abs_nonneg _
  have hpow : (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) ≤ ((t : ℤ) * c) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by positivity) ht _
  have hpos : (0 : ℤ) < (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) := by positivity
  have e : ((2 : ℤ) ^ n) ^ ((k + 1) * 2 ^ k) = (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) :=
    pow_mul _ _ _
  rw [e] at h
  have key : (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) * 2 ^ (k * n) ≤
      (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) *
        (((t : ℤ) * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n) := by
    calc (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) * 2 ^ (k * n)
        ≤ ((t : ℤ) * c) ^ (2 ^ k) * 2 ^ (k * n) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (t : ℤ) ^ (2 ^ k) * (c ^ (2 ^ k) * 2 ^ (k * n)) := by
          rw [mul_pow]
          ring
      _ ≤ (t : ℤ) ^ (2 ^ k) * ((p.leaves : ℤ) ^ (2 ^ k) *
            ((((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) * (2 ^ k - 1) ^ n)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (((2 : ℤ) ^ n) ^ (k + 1)) ^ (2 ^ k) *
            (((t : ℤ) * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n) := by
          rw [mul_pow]
          ring
  exact le_of_mul_le_mul_left key hpos

theorem add_mul_pow_le (a : ℕ) : ∀ p : ℕ, (a + p) * a ^ p ≤ a * (a + 1) ^ p
  | 0 => by simp
  | p + 1 => by
    have ih := add_mul_pow_le a p
    calc (a + (p + 1)) * a ^ (p + 1) = ((a + (p + 1)) * a) * a ^ p := by ring
      _ ≤ ((a + 1) * (a + p)) * a ^ p := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a + 1) * ((a + p) * a ^ p) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ p) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (p + 1) := by ring

/-- `(1 + 1 / a) ^ (a + 1) ≥ 2`, without division. -/
theorem two_mul_pow_le (a : ℕ) : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    simp
  · have h := add_mul_pow_le a (a + 1)
    have h2 : a * (2 * a ^ (a + 1)) ≤ a * (a + 1) ^ (a + 1) := by
      calc a * (2 * a ^ (a + 1)) = (a + a) * a ^ (a + 1) := by ring
        _ ≤ (a + (a + 1)) * a ^ (a + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ a * (a + 1) ^ (a + 1) := h
    exact Nat.le_of_mul_le_mul_left h2 hpos

/-- From the bound with the factor `(1 - 2 ^ (-k)) ^ n` to a clean one: since
`(1 - 1 / M) ^ M ≤ 1 / 2`, the inequality `2 ^ (k n) ≤ L ^ (2 ^ k) * (2 ^ k - 1) ^ n` gives
`2 ^ n ≤ L ^ (4 ^ k)`. -/
theorem two_pow_le_of_pow (k n L : ℕ) (hL : 1 ≤ L)
    (h : 2 ^ (k * n) ≤ L ^ (2 ^ k) * (2 ^ k - 1) ^ n) : 2 ^ n ≤ L ^ (4 ^ k) := by
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ k = a + 1 :=
    ⟨2 ^ k - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have h4 : 4 ^ k = (a + 1) * (a + 1) := by
    rw [← ha, ← mul_pow]
    norm_num
  rw [pow_mul, ha, Nat.add_sub_cancel] at h
  rw [h4]
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simpa using hL
    · exfalso
      simp [Nat.ne_of_gt hn] at h
  · have h1 : ((a + 1) ^ n) ^ (a + 1) ≤ (L ^ (a + 1) * a ^ n) ^ (a + 1) :=
      Nat.pow_le_pow_left h _
    have h2 : (2 * a ^ (a + 1)) ^ n ≤ ((a + 1) ^ (a + 1)) ^ n :=
      Nat.pow_le_pow_left (two_mul_pow_le a) _
    have key : 2 ^ n * (a ^ (a + 1)) ^ n ≤ L ^ ((a + 1) * (a + 1)) * (a ^ (a + 1)) ^ n := by
      calc 2 ^ n * (a ^ (a + 1)) ^ n = (2 * a ^ (a + 1)) ^ n := by rw [mul_pow]
        _ ≤ ((a + 1) ^ (a + 1)) ^ n := h2
        _ = ((a + 1) ^ n) ^ (a + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (L ^ (a + 1) * a ^ n) ^ (a + 1) := h1
        _ = L ^ ((a + 1) * (a + 1)) * (a ^ (a + 1)) ^ n := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n]
    exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- The same step for a protocol: natural numbers, and the clean bound. -/
theorem two_pow_le_of_corr (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2)) (t : ℕ) (ht0 : 1 ≤ t)
    (ht : ((2 : ℤ) ^ n) ^ (k + 1) ≤ t * |∑ x, sgn (p.eval x) * sgn (gip x)|) :
    2 ^ (k * n) ≤ (t * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n ∧
      2 ^ n ≤ (t * p.leaves) ^ (4 ^ k) := by
  have h := leaves_pow_ge_of_corr k p t ht
  have hc : ((2 ^ k - 1 : ℕ) : ℤ) = 2 ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  have hnat : 2 ^ (k * n) ≤ (t * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n := by
    have : ((2 ^ (k * n) : ℕ) : ℤ) ≤ (((t * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, hc, Nat.cast_ofNat]
      exact h
    exact_mod_cast this
  exact ⟨hnat, two_pow_le_of_pow k n (t * p.leaves)
    (Nat.mul_pos ht0 p.leaves_pos) hnat⟩

theorem sum_sgn_mul_self_gip (k : ℕ) :
    ∑ x : Fin k → V n, sgn (gip x) * sgn (gip x) = ((2 : ℤ) ^ n) ^ k := by
  simp [sgn_mul_self]

/-- **The Babai–Nisan–Szegedy lower bound.** Every protocol for `k + 1` players that computes
the generalized inner product of vectors of `n` bits satisfies
`2 ^ (k n) ≤ leaves ^ (2 ^ k) * (2 ^ k - 1) ^ n`. -/
theorem gip_leaves (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2)) (hp : p.eval = gip) :
    2 ^ (k * n) ≤ p.leaves ^ (2 ^ k) * (2 ^ k - 1) ^ n := by
  have hsum : ∑ x : Fin (k + 1) → V n, sgn (p.eval x) * sgn (gip x) = ((2 : ℤ) ^ n) ^ (k + 1) := by
    rw [hp]
    exact sum_sgn_mul_self_gip (k + 1)
  have h := (two_pow_le_of_corr k p 1 le_rfl (by
    rw [hsum, abs_of_nonneg (by positivity)]
    simp)).1
  simpa using h

/-- **The lower bound on the cost.** Every protocol for `k + 1` players that computes the
generalized inner product of vectors of `n` bits has at least `2 ^ (n / 4 ^ k)` leaves, and so
announces at least `n / 4 ^ k` bits. -/
theorem gip_cost (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2)) (hp : p.eval = gip) :
    2 ^ n ≤ p.leaves ^ (4 ^ k) ∧ n ≤ 4 ^ k * p.cost := by
  have h := two_pow_le_of_pow k n p.leaves p.leaves_pos (gip_leaves k p hp)
  refine ⟨h, ?_⟩
  have h2 : 2 ^ n ≤ 2 ^ (4 ^ k * p.cost) := by
    calc 2 ^ n ≤ p.leaves ^ (4 ^ k) := h
      _ ≤ (2 ^ p.cost) ^ (4 ^ k) := Nat.pow_le_pow_left p.leaves_le_two_pow_cost _
      _ = 2 ^ (4 ^ k * p.cost) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- The lower bounds for `k ≥ 1` players, written in terms of `k`. -/
theorem gip_cost_of_pos (k : ℕ) (hk : 0 < k) (p : Prot k (V n) (ZMod 2)) (hp : p.eval = gip) :
    2 ^ ((k - 1) * n) ≤ p.leaves ^ (2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n ∧
      2 ^ n ≤ p.leaves ^ (4 ^ (k - 1)) ∧ n ≤ 4 ^ (k - 1) * p.cost := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    exact ⟨gip_leaves k p hp, gip_cost k p hp⟩

/-! ### Protocols that are right on most inputs, and randomized protocols -/

/-- The number of inputs on which the protocol answers the generalized inner product. -/
def agree {k : ℕ} (p : Prot k (V n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun x => p.eval x = gip x).card

theorem sum_sgn_eval_mul_sgn_gip {k : ℕ} (p : Prot k (V n) (ZMod 2)) :
    ∑ x, sgn (p.eval x) * sgn (gip x) = 2 * (agree p : ℤ) - ((2 : ℤ) ^ n) ^ k := by
  have h : ∀ x, sgn (p.eval x) * sgn (gip x) =
      2 * (if p.eval x = gip x then (1 : ℤ) else 0) - 1 := fun x => by
    rw [sgn_mul_sgn]
    split_ifs <;> norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, agree]
  simp

/-- **Distributional lower bound.** If a protocol for `k + 1` players answers the generalized
inner product on at least a `1 / 2 + 1 / (2 t)` fraction of the inputs, then
`2 ^ (k n) ≤ (t * leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n`, and so `2 ^ n ≤ (t * leaves) ^ (4 ^ k)`. -/
theorem gip_leaves_of_advantage (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2)) (t : ℕ) (ht : 1 ≤ t)
    (hadv : (t + 1) * (2 ^ n) ^ (k + 1) ≤ 2 * t * agree p) :
    2 ^ (k * n) ≤ (t * p.leaves) ^ (2 ^ k) * (2 ^ k - 1) ^ n ∧
      2 ^ n ≤ (t * p.leaves) ^ (4 ^ k) := by
  refine two_pow_le_of_corr k p t ht ?_
  rw [sum_sgn_eval_mul_sgn_gip]
  have hadv' : ((t : ℤ) + 1) * ((2 : ℤ) ^ n) ^ (k + 1) ≤ 2 * t * agree p := by
    exact_mod_cast hadv
  have habs := le_abs_self (2 * (agree p : ℤ) - ((2 : ℤ) ^ n) ^ (k + 1))
  calc ((2 : ℤ) ^ n) ^ (k + 1)
      ≤ (t : ℤ) * (2 * (agree p : ℤ) - ((2 : ℤ) ^ n) ^ (k + 1)) := by linarith
    _ ≤ (t : ℤ) * |2 * (agree p : ℤ) - ((2 : ℤ) ^ n) ^ (k + 1)| :=
        mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg t)

/-- A protocol for `k + 1` players that answers the generalized inner product on at least
three quarters of the inputs has at least `2 ^ (n / 4 ^ k) / 2` leaves, and announces at least
`n / 4 ^ k - 1` bits. -/
theorem gip_cost_of_three_quarters (k : ℕ) (p : Prot (k + 1) (V n) (ZMod 2))
    (hp : 3 * (2 ^ n) ^ (k + 1) ≤ 4 * agree p) :
    2 ^ n ≤ (2 * p.leaves) ^ (4 ^ k) ∧ n ≤ 4 ^ k * (p.cost + 1) := by
  have h := (gip_leaves_of_advantage k p 2 (by norm_num) (by omega)).2
  refine ⟨h, ?_⟩
  have hl : 2 * p.leaves ≤ 2 ^ (p.cost + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right 2 p.leaves_le_two_pow_cost
  have h2 : 2 ^ n ≤ 2 ^ (4 ^ k * (p.cost + 1)) := by
    calc 2 ^ n ≤ (2 * p.leaves) ^ (4 ^ k) := h
      _ ≤ (2 ^ (p.cost + 1)) ^ (4 ^ k) := Nat.pow_le_pow_left hl _
      _ = 2 ^ (4 ^ k * (p.cost + 1)) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- **Averaging over the random string.** Let `p r` be a family of protocols indexed by a
finite nonempty set `R` of random strings. If on every input at least an `a / b` fraction of
the random strings give the right answer, then some single protocol `p r` is right on at least
an `a / b` fraction of the inputs. -/
theorem exists_agree_of_randomized {k : ℕ} {R : Type} [Fintype R] [Nonempty R]
    (p : R → Prot k (V n) (ZMod 2)) (a b : ℕ)
    (h : ∀ x, a * Fintype.card R ≤
      b * (Finset.univ.filter fun r => (p r).eval x = gip x).card) :
    ∃ r, a * (2 ^ n) ^ k ≤ b * agree (p r) := by
  by_contra hcon
  have hcon' : ∀ r, b * agree (p r) < a * (2 ^ n) ^ k := fun r =>
    not_le.mp fun hr => hcon ⟨r, hr⟩
  have hlt : b * ∑ r : R, agree (p r) < ∑ _r : R, a * (2 ^ n) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hcon' r
  have hsw : ∑ r : R, agree (p r) = ∑ x : Fin k → V n,
      (Finset.univ.filter fun r => (p r).eval x = gip x).card := by
    simp only [agree, Finset.card_filter]
    exact Finset.sum_comm
  have hge : ∑ _x : Fin k → V n, a * Fintype.card R ≤ b * ∑ r : R, agree (p r) := by
    rw [hsw, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => h x
  have hcard : Fintype.card (Fin k → V n) = (2 ^ n) ^ k := by simp
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard] at hge hlt
  have hcomm : (2 ^ n) ^ k * (a * Fintype.card R) = Fintype.card R * (a * (2 ^ n) ^ k) := by
    ring
  omega

/-- **Randomized lower bound.** If a randomized protocol for `k + 1` players with shared random
bits answers the generalized inner product with probability at least `3 / 4` on every input,
then one of its deterministic protocols announces at least `n / 4 ^ k - 1` bits. -/
theorem randomized_gip_cost {R : Type} [Fintype R] [Nonempty R] (k : ℕ)
    (p : R → Prot (k + 1) (V n) (ZMod 2))
    (h : ∀ x, 3 * Fintype.card R ≤
      4 * (Finset.univ.filter fun r => (p r).eval x = gip x).card) :
    ∃ r, 2 ^ n ≤ (2 * (p r).leaves) ^ (4 ^ k) ∧ n ≤ 4 ^ k * ((p r).cost + 1) := by
  obtain ⟨r, hr⟩ := exists_agree_of_randomized p 3 4 h
  exact ⟨r, gip_cost_of_three_quarters k (p r) hr⟩

end GIP

/-! ## Part 4: the obvious protocol -/

section Upper

variable {k : ℕ} {X Z : Type}

/-- Player `i` announces the `c` bits `σ x`, none of which depends on `x i`; then the players
run the protocol `cont (σ x)`. -/
def tell (i : Fin k) : (c : ℕ) → (σ : (Fin k → X) → Fin c → Bool) →
    (∀ j, Blind i fun x => σ x j) → ((Fin c → Bool) → Prot k X Z) → Prot k X Z
  | 0, _, _, cont => cont Fin.elim0
  | c + 1, σ, hσ, cont =>
    Prot.node i (fun x => σ x 0) (hσ 0)
      (tell i c (fun x j => σ x j.succ) (fun j => hσ j.succ) fun t => cont (Fin.cons false t))
      (tell i c (fun x j => σ x j.succ) (fun j => hσ j.succ) fun t => cont (Fin.cons true t))

theorem tell_eval (i : Fin k) : ∀ (c : ℕ) (σ : (Fin k → X) → Fin c → Bool)
    (hσ : ∀ j, Blind i fun x => σ x j) (cont : (Fin c → Bool) → Prot k X Z) (x : Fin k → X),
    (tell i c σ hσ cont).eval x = (cont (σ x)).eval x
  | 0, σ, hσ, cont, x => by
    have h0 : σ x = Fin.elim0 := Subsingleton.elim _ _
    rw [tell, h0]
  | c + 1, σ, hσ, cont, x => by
    have hc : (Fin.cons (σ x 0) (fun j => σ x j.succ) : Fin (c + 1) → Bool) = σ x :=
      Fin.cons_self_tail _
    rw [tell]
    simp only [Prot.eval]
    split_ifs with h
    · rw [tell_eval i c]
      conv_rhs => rw [← hc, h]
    · rw [tell_eval i c]
      have h' : σ x 0 = false := by simpa using h
      conv_rhs => rw [← hc, h']

theorem tell_cost (i : Fin k) (m : ℕ) : ∀ (c : ℕ) (σ : (Fin k → X) → Fin c → Bool)
    (hσ : ∀ j, Blind i fun x => σ x j) (cont : (Fin c → Bool) → Prot k X Z),
    (∀ t, (cont t).cost = m) → (tell i c σ hσ cont).cost = c + m
  | 0, σ, hσ, cont, h => by simpa [tell] using h _
  | c + 1, σ, hσ, cont, h => by
    have h0 := tell_cost i m c (fun x j => σ x j.succ) (fun j => hσ j.succ)
      (fun t => cont (Fin.cons false t)) fun t => h _
    have h1 := tell_cost i m c (fun x j => σ x j.succ) (fun j => hσ j.succ)
      (fun t => cont (Fin.cons true t)) fun t => h _
    rw [tell]
    simp only [Prot.cost, h0, h1]
    omega

end Upper

section GIPUpper

/-- Player `0` sees every bit on the forehead of player `1`. -/
theorem blind_bit (k : ℕ) {n : ℕ} (j : Fin n) :
    Blind (0 : Fin (k + 2)) fun x : Fin (k + 2) → V n => decide (x 1 j = 1) := by
  intro x a
  show decide (Function.update x 0 a 1 j = 1) = decide (x 1 j = 1)
  rw [Function.update_of_ne one_ne_zero]

/-- Once the vector `w` on the forehead of player `i` is known, player `i` can compute the
generalized inner product. -/
theorem blind_gip_update {k n : ℕ} (i : Fin k) (w : V n) :
    Blind i fun x : Fin k → V n => decide (gip (Function.update x i w) = 1) := by
  intro x a
  show decide (gip (Function.update (Function.update x i a) i w) = 1) = _
  rw [Function.update_idem]

/-- The obvious protocol for at least two players: player `0` announces the `n` bits written on
the forehead of player `1`; then player `1` knows the whole input and announces the answer. -/
def gipProt (k n : ℕ) : Prot (k + 2) (V n) (ZMod 2) :=
  tell 0 n (fun x j => decide (x 1 j = 1)) (blind_bit k) fun t =>
    Prot.node 1
      (fun x => decide (gip (Function.update x 1 fun j => if t j = true then 1 else 0) = 1))
      (blind_gip_update 1 fun j => if t j = true then 1 else 0) (Prot.leaf 0) (Prot.leaf 1)

theorem gipProt_eval (k n : ℕ) : (gipProt k n).eval = gip := by
  funext x
  have hb : ∀ b : ZMod 2, (if decide (b = 1) = true then (1 : ZMod 2) else 0) = b := by decide
  have hx : Function.update x 1
      (fun j => if decide (x 1 j = 1) = true then (1 : ZMod 2) else 0) = x := by
    funext i
    by_cases hi : i = 1
    · subst hi
      rw [Function.update_self]
      funext j
      exact hb _
    · rw [Function.update_of_ne hi]
  rw [gipProt, tell_eval]
  show (if decide (gip (Function.update x 1
    fun j => if decide (x 1 j = 1) = true then (1 : ZMod 2) else 0) = 1) = true
      then (1 : ZMod 2) else 0) = gip x
  rw [hx]
  exact hb _

theorem gipProt_cost (k n : ℕ) : (gipProt k n).cost = n + 1 := by
  rw [gipProt]
  exact tell_cost 0 1 n _ _ _ fun t => rfl

/-- **The gap that the lower bound leaves.** For `k + 2` players and vectors of `n` bits the
generalized inner product has a protocol of cost `n + 1`, and every protocol for it has cost at
least `n / 4 ^ (k + 1)`. -/
theorem gip_cost_gap (k n : ℕ) :
    (∃ p : Prot (k + 2) (V n) (ZMod 2), p.eval = gip ∧ p.cost = n + 1) ∧
      ∀ p : Prot (k + 2) (V n) (ZMod 2), p.eval = gip → n ≤ 4 ^ (k + 1) * p.cost :=
  ⟨⟨gipProt k n, gipProt_eval k n, gipProt_cost k n⟩, fun p hp => (gip_cost (k + 1) p hp).2⟩

/-- One player cannot compute the generalized inner product (for one player, the parity of the
bits on that player's own forehead), unless `n = 0`. -/
theorem not_one_player {n : ℕ} (hn : 0 < n) (p : Prot 1 (V n) (ZMod 2)) : p.eval ≠ gip := by
  intro hp
  have h := p.eval_one_player (fun _ => Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod 2)) fun _ => 0
  rw [hp] at h
  simp [gip] at h

theorem agree_gipProt (k n : ℕ) : agree (gipProt k n) = (2 ^ n) ^ (k + 2) := by
  simp [agree, gipProt_eval]

/-- The hypothesis of `randomized_gip_cost` can be met: the obvious protocol, which ignores the
random string, is always right. -/
theorem randomized_gip_cost_hyp (k n : ℕ) (x : Fin (k + 2) → V n) :
    3 * Fintype.card Unit ≤
      4 * (Finset.univ.filter fun _r : Unit => (gipProt k n).eval x = gip x).card := by
  simp [gipProt_eval]

/-- A numerical instance: three players holding vectors of `1600` bits must announce at least
`100` bits. -/
example (p : Prot 3 (V 1600) (ZMod 2)) (hp : p.eval = gip) : 100 ≤ p.cost := by
  have h := (gip_cost 2 p hp).2
  norm_num at h
  omega

end GIPUpper

end PvsNP.NOF
