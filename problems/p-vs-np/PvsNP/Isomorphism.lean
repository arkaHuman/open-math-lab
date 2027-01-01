import Mathlib

/-!
# Berman–Hartmanis isomorphisms and short advice for selective sets

This file proves, in combinatorial form, the constructions behind two theorems of structural
complexity theory: the Berman–Hartmanis theorem (sets that are reducible to each other by
one-one length-increasing reductions are isomorphic) and Ko's theorem (selective sets have
short advice).  No machine model and no notion of polynomial time appear; see "What is not
proved" at the end.

## Part 1: the Berman–Hartmanis construction

Setting: types `X`, `Y` with size functions `sX : X → ℕ`, `sY : Y → ℕ` (strings and their
lengths), sets `A ⊆ X`, `B ⊆ Y`, and maps `f : X → Y`, `g : Y → X` that are one-one and
size-increasing (`sX x < sY (f x)`, `sY y < sX (g y)`) and reduce `A` to `B` and `B` to `A`
(`x ∈ A ↔ f x ∈ B`, `y ∈ B ↔ g y ∈ A`).

* `berman_hartmanis`: there is a bijection `h : X ≃ Y` with `x ∈ A ↔ h x ∈ B`; moreover
  `h x = f x` or `g (h x) = x`, and `h.symm y = g y` or `f (h.symm y) = y`.
* The bijection is explicit.  Given partial inverses `finv`, `ginv` (Mathlib's
  `Function.IsPartialInv`: `finv y = some x ↔ f x = y`), `bhEquiv` is the bijection with
  forward map `fwd` and inverse `bwd`; `mem_iff_bhEquiv_mem`, `bhEquiv_eq_or` and
  `bhEquiv_symm_eq_or` are its properties.  Both maps run the chain test `xStopsInX` /
  `yStopsInX` (`stopsInX`), a recursion with fuel that traces the chain of preimages
  `x, g⁻¹ x, f⁻¹ (g⁻¹ x), …`.
* Fuel bound: `xStopsInX_eq_of_le`, `yStopsInX_eq_of_le` (the chain test gives the same
  answer for every fuel that is at least the size), hence `bhEquiv_apply_of_le` and
  `bhEquiv_symm_apply_of_le`.
* Cost: `fwdCount` and `bwdCount` compute the two maps and count their evaluations of the
  partial inverses; `bhEquiv_eq_fwdCount`, `fwdCount_snd_le` (at most `sX x` evaluations for
  `h x`) and `bhEquiv_symm_eq_bwdCount`, `bwdCount_snd_le` (at most `sY y` for `h.symm y`).
* Paddable sets: `IsPadding`; `IsPadding.reduction` (padding turns any reduction into a
  one-one size-increasing reduction); `paddable_iso` (two sets with padding functions that
  are reducible to each other by arbitrary maps are isomorphic); `isPadding_cylinder` and
  `cylinder_iso` give an instance.

Proof idea: the Schröder–Bernstein argument with finite chains.  Going from an element to
its preimage under `g` or `f` strictly decreases the size, so the chain of preimages of `x`
stops after at most `sX x` steps, at an element of `X` without `g`-preimage or at an element
of `Y` without `f`-preimage.  `h` maps `x` to `f x` when the chain of `x` stops in `X` and
to the `g`-preimage of `x` when it stops in `Y`.  The chains of `x` and `f x`, and of `y`
and `g y`, stop at the same element (`yStopsInX_f`, `xStopsInX_g`), which gives the two
inverse laws; membership is preserved because both `f` and `g` are reductions.

## Part 2: selective sets have short advice (Ko)

A selector for `L ⊆ X` (`IsSelector L sel`) is a map `sel : X → X → X` that returns one of
its arguments, and a member of `L` whenever one of the arguments is in `L`.

* `exists_beats_half`: if any two distinct vertices of a nonempty finite set `S` are
  comparable by `beats` (for example in a tournament), some vertex beats at least half of
  the others: `|S| - 1 ≤ 2 * |{y ∈ S | y ≠ v ∧ beats v y}|`.
* `exists_dominating`, `exists_dominating_log`: there is `D ⊆ S` with `2 ^ |D| ≤ |S| + 1`,
  that is `|D| ≤ ⌊log₂ (|S| + 1)⌋`, such that every vertex of `S` is in `D` or beaten by a
  member of `D`.
* `IsSelector.exists_advice_of_subset`, `IsSelector.exists_advice`: for a finite slice `T`
  there is an advice set `D ⊆ T ∩ L` with `2 ^ |D| ≤ |T| + 1` such that for all `z ∈ T`:
  `z ∈ L ↔ ∃ d ∈ D, sel d z = z ∨ sel z d = z`.  `IsSelector.exists_advice_of_symm`: for a
  symmetric selector the test is `sel d z = z`; `IsSelector.symmetrize` makes a selector
  symmetric with the help of a linear order.
* `IsSelector.advice_bitStrings`: for `L ⊆ List Bool` and every length `n` there are at most
  `n + 1` advice strings of length `n` (at most `(n + 1) * n` bits) that decide membership
  in `L` for all strings of length `n` in this way.
* Contrast: `exists_isSelector` (without a bound on the cost of the selector every set is
  selective); `isSelector_min`, `isSelector_min_Iic` (lower sets of a linear order have the
  selector `min`); `leftCut`, `mem_leftCut_iff`, `isSelector_leftCut`, `leftCut_injective`,
  `not_countable_selective` (the left cuts of the infinite binary sequences are uncountably
  many sets of bit strings, all with the lexicographic minimum as selector);
  `countable_computablePred`, `exists_selective_not_computable` (one of them is not
  computable in the sense of Mathlib's `ComputablePred`).

Proof idea.  For the tournament lemma count the ordered pairs: every unordered pair is
beaten in at least one direction, so the numbers of beaten vertices sum to at least
`|S| (|S| - 1) / 2` and one of them is at least the average.  Removing such a vertex
together with the vertices it beats leaves at most `(|S| - 1) / 2` vertices; repeating this
gives the dominating set.  For the advice, let `S = T ∩ L` and let `d` beat `z` when
`sel d z = z` or `sel z d = z`; any two elements are comparable because the selector returns
one of its arguments.  A member `z` of `S` is in the dominating set `D` or beaten by a
member of `D`; conversely, if `z` is selected against some `d ∈ D ⊆ L`, then `z ∈ L`,
because the selector returns a member of `L` when one argument is in `L`.

## What is not proved

* Turing machines, polynomial time and the classes P, NP and P/poly are not defined.  The
  polynomial-time computability of `f`, `g`, their partial inverses, the padding functions
  and the selector is not formalized.  The theorems count evaluations of the partial
  inverses and advice strings only.  Hence "p-isomorphic" and "P-selective sets are in
  P/poly" are not proved as statements about complexity classes; only their combinatorial
  cores are.
* `exists_selective_not_computable` shows non-computability of a set; that the selector
  `min` is computable is evident but not proved here.
* The Berman–Hartmanis isomorphism CONJECTURE (all NP-complete sets are p-isomorphic) is
  open and is NOT claimed here.  It would imply P ≠ NP.  Nothing in this file says anything
  about whether P equals NP.
-/

open Finset Function

namespace PvsNP.Iso

/-! ## Part 1: the Berman–Hartmanis construction -/

section Chains

variable {X Y : Type*}

/-- `stopsInX ginv finv k z`: trace the chain of preimages of `z` (an element of `X` or of
`Y`) for at most `k` steps, alternately under `g` and `f`; `true` when the chain stops at an
element of `X` (an element without `g`-preimage), or when the fuel `k` runs out at an
element of `X`. -/
def stopsInX (ginv : X → Option Y) (finv : Y → Option X) : ℕ → X ⊕ Y → Bool
  | 0, .inl _ => true
  | 0, .inr _ => false
  | k + 1, .inl x =>
    match ginv x with
    | none => true
    | some y => stopsInX ginv finv k (.inr y)
  | k + 1, .inr y =>
    match finv y with
    | none => false
    | some x => stopsInX ginv finv k (.inl x)

/-- `stopsInX` together with the number of evaluations of the partial inverses it makes. -/
def trace (ginv : X → Option Y) (finv : Y → Option X) : ℕ → X ⊕ Y → Bool × ℕ
  | 0, .inl _ => (true, 0)
  | 0, .inr _ => (false, 0)
  | k + 1, .inl x =>
    match ginv x with
    | none => (true, 1)
    | some y => ((trace ginv finv k (.inr y)).1, (trace ginv finv k (.inr y)).2 + 1)
  | k + 1, .inr y =>
    match finv y with
    | none => (false, 1)
    | some x => ((trace ginv finv k (.inl x)).1, (trace ginv finv k (.inl x)).2 + 1)

variable (ginv : X → Option Y) (finv : Y → Option X)

/-- The chain test for `x : X` with fuel `k`: does the chain of preimages
`x, g⁻¹ x, f⁻¹ (g⁻¹ x), …` stop in `X`? -/
def xStopsInX (k : ℕ) (x : X) : Bool := stopsInX ginv finv k (.inl x)

/-- The chain test for `y : Y` with fuel `k`: does the chain of preimages
`y, f⁻¹ y, g⁻¹ (f⁻¹ y), …` stop in `X`? -/
def yStopsInX (k : ℕ) (y : Y) : Bool := stopsInX ginv finv k (.inr y)

/-- The chain test for `x : X` together with its number of evaluations of the partial
inverses. -/
def xTrace (k : ℕ) (x : X) : Bool × ℕ := trace ginv finv k (.inl x)

/-- The chain test for `y : Y` together with its number of evaluations of the partial
inverses. -/
def yTrace (k : ℕ) (y : Y) : Bool × ℕ := trace ginv finv k (.inr y)

/-- Without fuel, the chain of `x : X` counts as stopping in `X`. -/
theorem xStopsInX_zero (x : X) : xStopsInX ginv finv 0 x = true := rfl

/-- Without fuel, the chain of `y : Y` counts as stopping in `Y`. -/
theorem yStopsInX_zero (y : Y) : yStopsInX ginv finv 0 y = false := rfl

/-- One step of the chain test for `x : X`: evaluate `ginv x`. -/
theorem xStopsInX_succ (k : ℕ) (x : X) :
    xStopsInX ginv finv (k + 1) x =
      match ginv x with
      | none => true
      | some y => yStopsInX ginv finv k y := rfl

/-- One step of the chain test for `y : Y`: evaluate `finv y`. -/
theorem yStopsInX_succ (k : ℕ) (y : Y) :
    yStopsInX ginv finv (k + 1) y =
      match finv y with
      | none => false
      | some x => xStopsInX ginv finv k x := rfl

/-- Without fuel no partial inverse is evaluated (for `x : X`). -/
theorem xTrace_zero (x : X) : xTrace ginv finv 0 x = (true, 0) := rfl

/-- Without fuel no partial inverse is evaluated (for `y : Y`). -/
theorem yTrace_zero (y : Y) : yTrace ginv finv 0 y = (false, 0) := rfl

/-- One step of the counting chain test for `x : X`. -/
theorem xTrace_succ (k : ℕ) (x : X) :
    xTrace ginv finv (k + 1) x =
      match ginv x with
      | none => (true, 1)
      | some y => ((yTrace ginv finv k y).1, (yTrace ginv finv k y).2 + 1) := rfl

/-- One step of the counting chain test for `y : Y`. -/
theorem yTrace_succ (k : ℕ) (y : Y) :
    yTrace ginv finv (k + 1) y =
      match finv y with
      | none => (false, 1)
      | some x => ((xTrace ginv finv k x).1, (xTrace ginv finv k x).2 + 1) := rfl

/-- The first components of the traces are the chain tests (joint statement). -/
theorem trace_fst (k : ℕ) :
    (∀ x, (xTrace ginv finv k x).1 = xStopsInX ginv finv k x) ∧
      ∀ y, (yTrace ginv finv k y).1 = yStopsInX ginv finv k y := by
  induction k with
  | zero => exact ⟨fun x => rfl, fun y => rfl⟩
  | succ k ih =>
    refine ⟨fun x => ?_, fun y => ?_⟩
    · cases h : ginv x <;> simp [xTrace_succ, xStopsInX_succ, h, ih.2]
    · cases h : finv y <;> simp [yTrace_succ, yStopsInX_succ, h, ih.1]

/-- The traces count at most `k` evaluations with fuel `k` (joint statement). -/
theorem trace_snd_le (k : ℕ) :
    (∀ x, (xTrace ginv finv k x).2 ≤ k) ∧ ∀ y, (yTrace ginv finv k y).2 ≤ k := by
  induction k with
  | zero => exact ⟨fun x => by simp [xTrace_zero], fun y => by simp [yTrace_zero]⟩
  | succ k ih =>
    refine ⟨fun x => ?_, fun y => ?_⟩
    · cases h : ginv x <;> simp [xTrace_succ, h, ih.2]
    · cases h : finv y <;> simp [yTrace_succ, h, ih.1]

/-- The first component of `xTrace` is `xStopsInX`. -/
theorem xTrace_fst (k : ℕ) (x : X) : (xTrace ginv finv k x).1 = xStopsInX ginv finv k x :=
  (trace_fst ginv finv k).1 x

/-- The first component of `yTrace` is `yStopsInX`. -/
theorem yTrace_fst (k : ℕ) (y : Y) : (yTrace ginv finv k y).1 = yStopsInX ginv finv k y :=
  (trace_fst ginv finv k).2 y

/-- **Cost.** With fuel `k`, the chain test for `x : X` evaluates the partial inverses at
most `k` times. -/
theorem xTrace_snd_le (k : ℕ) (x : X) : (xTrace ginv finv k x).2 ≤ k :=
  (trace_snd_le ginv finv k).1 x

/-- **Cost.** With fuel `k`, the chain test for `y : Y` evaluates the partial inverses at
most `k` times. -/
theorem yTrace_snd_le (k : ℕ) (y : Y) : (yTrace ginv finv k y).2 ≤ k :=
  (trace_snd_le ginv finv k).2 y

variable {ginv finv}

/-- An element of `X` without `g`-preimage is the end of its own chain. -/
theorem xStopsInX_of_none {x : X} (h : ginv x = none) (k : ℕ) :
    xStopsInX ginv finv k x = true := by
  cases k with
  | zero => rfl
  | succ k => simp [xStopsInX_succ, h]

/-- An element of `Y` without `f`-preimage is the end of its own chain. -/
theorem yStopsInX_of_none {y : Y} (h : finv y = none) (k : ℕ) :
    yStopsInX ginv finv k y = false := by
  cases k with
  | zero => rfl
  | succ k => simp [yStopsInX_succ, h]

end Chains

section Iso

variable {X Y : Type*} {sX : X → ℕ} {sY : Y → ℕ} {f : X → Y} {g : Y → X}
  {finv : Y → Option X} {ginv : X → Option Y}

/-- Once the fuel is at least the size, one more unit of fuel does not change the answer. -/
theorem stopsInX_stable (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (k : ℕ) :
    (∀ x, sX x ≤ k → xStopsInX ginv finv (k + 1) x = xStopsInX ginv finv k x) ∧
      ∀ y, sY y ≤ k → yStopsInX ginv finv (k + 1) y = yStopsInX ginv finv k y := by
  induction k with
  | zero =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · cases h : ginv x with
      | none => simp [xStopsInX_zero, xStopsInX_succ, h]
      | some y =>
        have := hgs y
        rw [(hgi y x).1 h] at this
        omega
    · cases h : finv y with
      | none => simp [yStopsInX_zero, yStopsInX_succ, h]
      | some x =>
        have := hfs x
        rw [(hfi x y).1 h] at this
        omega
  | succ k ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · cases h : ginv x with
      | none => simp [xStopsInX_succ, h]
      | some y =>
        have h1 := hgs y
        rw [(hgi y x).1 h] at h1
        have h2 := ih.2 y (by omega)
        simp only [xStopsInX_succ, h]
        exact h2
    · cases h : finv y with
      | none => simp [yStopsInX_succ, h]
      | some x =>
        have h1 := hfs x
        rw [(hfi x y).1 h] at h1
        have h2 := ih.1 x (by omega)
        simp only [yStopsInX_succ, h]
        exact h2

/-- **Fuel bound for `X`.** The chain test for `x : X` gives the same answer for every fuel
`k ≥ sX x`: the chain of preimages of `x` stops after at most `sX x` steps. -/
theorem xStopsInX_eq_of_le (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) {x : X} {k : ℕ}
    (hk : sX x ≤ k) : xStopsInX ginv finv k x = xStopsInX ginv finv (sX x) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, (stopsInX_stable hfi hgi hfs hgs (sX x + d)).1 x (by omega)]
    exact ih (by omega)

/-- **Fuel bound for `Y`.** The chain test for `y : Y` gives the same answer for every fuel
`k ≥ sY y`. -/
theorem yStopsInX_eq_of_le (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) {y : Y} {k : ℕ}
    (hk : sY y ≤ k) : yStopsInX ginv finv k y = yStopsInX ginv finv (sY y) y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, (stopsInX_stable hfi hgi hfs hgs (sY y + d)).2 y (by omega)]
    exact ih (by omega)

/-- The chain of `g y` is the chain of `y` with one more element. -/
theorem xStopsInX_g (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (y : Y) :
    xStopsInX ginv finv (sX (g y)) (g y) = yStopsInX ginv finv (sY y) y := by
  have h1 := hgs y
  obtain ⟨k, hk⟩ : ∃ k, sX (g y) = k + 1 := ⟨sX (g y) - 1, by omega⟩
  rw [hk]
  simp only [xStopsInX_succ, hgi.eq y]
  exact yStopsInX_eq_of_le hfi hgi hfs hgs (by omega)

/-- The chain of `f x` is the chain of `x` with one more element. -/
theorem yStopsInX_f (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (x : X) :
    yStopsInX ginv finv (sY (f x)) (f x) = xStopsInX ginv finv (sX x) x := by
  have h1 := hfs x
  obtain ⟨k, hk⟩ : ∃ k, sY (f x) = k + 1 := ⟨sY (f x) - 1, by omega⟩
  rw [hk]
  simp only [yStopsInX_succ, hfi.eq x]
  exact xStopsInX_eq_of_le hfi hgi hfs hgs (by omega)

/-- **The forward map** `X → Y`: `f x` when the chain of `x` stops in `X`, and the
`g`-preimage of `x` otherwise (the default `f x` of `getD` is never used).  The chain test
runs with fuel `sX x`. -/
def fwd (sX : X → ℕ) (f : X → Y) (ginv : X → Option Y) (finv : Y → Option X) (x : X) : Y :=
  if xStopsInX ginv finv (sX x) x = true then f x else (ginv x).getD (f x)

/-- **The backward map** `Y → X`: the `f`-preimage of `y` when the chain of `y` stops in
`X`, and `g y` otherwise.  The chain test runs with fuel `sY y`. -/
def bwd (sY : Y → ℕ) (g : Y → X) (ginv : X → Option Y) (finv : Y → Option X) (y : Y) : X :=
  if yStopsInX ginv finv (sY y) y = true then (finv y).getD (g y) else g y

/-- The forward map sends `x` to `f x` or to a `g`-preimage of `x`. -/
theorem fwd_eq_or (hgi : IsPartialInv g ginv) (x : X) :
    fwd sX f ginv finv x = f x ∨ g (fwd sX f ginv finv x) = x := by
  unfold fwd
  split_ifs with h
  · exact Or.inl rfl
  · cases hy : ginv x with
    | none => exact absurd (xStopsInX_of_none hy _) h
    | some y => exact Or.inr ((hgi y x).1 hy)

/-- The backward map sends `y` to `g y` or to an `f`-preimage of `y`. -/
theorem bwd_eq_or (hfi : IsPartialInv f finv) (y : Y) :
    bwd sY g ginv finv y = g y ∨ f (bwd sY g ginv finv y) = y := by
  unfold bwd
  split_ifs with h
  · cases hx : finv y with
    | none => rw [yStopsInX_of_none hx] at h; exact absurd h (by simp)
    | some x => exact Or.inr ((hfi x y).1 hx)
  · exact Or.inl rfl

/-- The backward map undoes the forward map. -/
theorem bwd_fwd (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (x : X) :
    bwd sY g ginv finv (fwd sX f ginv finv x) = x := by
  cases h : xStopsInX ginv finv (sX x) x with
  | true =>
    have h1 : fwd sX f ginv finv x = f x := by simp [fwd, h]
    have h2 : yStopsInX ginv finv (sY (f x)) (f x) = true := by
      rw [yStopsInX_f hfi hgi hfs hgs, h]
    rw [h1]
    simp [bwd, h2, hfi.eq x]
  | false =>
    cases hy : ginv x with
    | none => rw [xStopsInX_of_none hy] at h; exact absurd h (by simp)
    | some y =>
      have hgy : g y = x := (hgi y x).1 hy
      have h1 : fwd sX f ginv finv x = y := by simp [fwd, h, hy]
      have h2 : yStopsInX ginv finv (sY y) y = false := by
        rw [← xStopsInX_g hfi hgi hfs hgs, hgy, h]
      rw [h1]
      simp [bwd, h2, hgy]

/-- The forward map undoes the backward map. -/
theorem fwd_bwd (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (y : Y) :
    fwd sX f ginv finv (bwd sY g ginv finv y) = y := by
  cases h : yStopsInX ginv finv (sY y) y with
  | true =>
    cases hx : finv y with
    | none => rw [yStopsInX_of_none hx] at h; exact absurd h (by simp)
    | some x =>
      have hfx : f x = y := (hfi x y).1 hx
      have h1 : bwd sY g ginv finv y = x := by simp [bwd, h, hx]
      have h2 : xStopsInX ginv finv (sX x) x = true := by
        rw [← yStopsInX_f hfi hgi hfs hgs, hfx, h]
      rw [h1]
      simp [fwd, h2, hfx]
  | false =>
    have h1 : bwd sY g ginv finv y = g y := by simp [bwd, h]
    have h2 : xStopsInX ginv finv (sX (g y)) (g y) = false := by
      rw [xStopsInX_g hfi hgi hfs hgs, h]
    rw [h1]
    simp [fwd, h2, hgi.eq y]

/-- **The Berman–Hartmanis bijection**, built from one-one size-increasing maps `f`, `g`
with partial inverses `finv`, `ginv`. -/
def bhEquiv (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) : X ≃ Y where
  toFun := fwd sX f ginv finv
  invFun := bwd sY g ginv finv
  left_inv := bwd_fwd hfi hgi hfs hgs
  right_inv := fwd_bwd hfi hgi hfs hgs

/-- **Fuel bound for the bijection.** For every fuel `k ≥ sX x`, the chain test with fuel
`k` followed by a case distinction computes `bhEquiv x`. -/
theorem bhEquiv_apply_of_le (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) {x : X} {k : ℕ}
    (hk : sX x ≤ k) :
    bhEquiv hfi hgi hfs hgs x =
      if xStopsInX ginv finv k x = true then f x else (ginv x).getD (f x) := by
  rw [xStopsInX_eq_of_le hfi hgi hfs hgs hk]
  rfl

/-- **Fuel bound for the inverse bijection.** For every fuel `k ≥ sY y`, the chain test with
fuel `k` followed by a case distinction computes `bhEquiv.symm y`. -/
theorem bhEquiv_symm_apply_of_le (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) {y : Y} {k : ℕ}
    (hk : sY y ≤ k) :
    (bhEquiv hfi hgi hfs hgs).symm y =
      if yStopsInX ginv finv k y = true then (finv y).getD (g y) else g y := by
  rw [yStopsInX_eq_of_le hfi hgi hfs hgs hk]
  rfl

/-- The forward map as a procedure that also counts its evaluations of the partial inverses:
one evaluation of `ginv x` (none when `sX x = 0`), then the chain test of the preimage with
fuel `sX x - 1`. -/
def fwdCount (sX : X → ℕ) (f : X → Y) (ginv : X → Option Y) (finv : Y → Option X) (x : X) :
    Y × ℕ :=
  match sX x with
  | 0 => (f x, 0)
  | k + 1 =>
    match ginv x with
    | none => (f x, 1)
    | some y =>
      (if (yTrace ginv finv k y).1 = true then f x else y, (yTrace ginv finv k y).2 + 1)

/-- The backward map as a procedure that also counts its evaluations of the partial
inverses. -/
def bwdCount (sY : Y → ℕ) (g : Y → X) (ginv : X → Option Y) (finv : Y → Option X) (y : Y) :
    X × ℕ :=
  match sY y with
  | 0 => (g y, 0)
  | k + 1 =>
    match finv y with
    | none => (g y, 1)
    | some x =>
      (if (xTrace ginv finv k x).1 = true then x else g y, (xTrace ginv finv k x).2 + 1)

/-- The counting procedure computes the forward map. -/
theorem fwdCount_fst (x : X) :
    (fwdCount sX f ginv finv x).1 = fwd sX f ginv finv x := by
  unfold fwdCount fwd
  cases hk : sX x with
  | zero => simp [xStopsInX_zero]
  | succ k => cases hy : ginv x <;> simp [xStopsInX_succ, hy, yTrace_fst]

/-- The counting procedure computes the backward map. -/
theorem bwdCount_fst (y : Y) :
    (bwdCount sY g ginv finv y).1 = bwd sY g ginv finv y := by
  unfold bwdCount bwd
  cases hk : sY y with
  | zero => simp [yStopsInX_zero]
  | succ k => cases hx : finv y <;> simp [yStopsInX_succ, hx, xTrace_fst]

/-- **Cost of the forward map**: at most `sX x` evaluations of the partial inverses. -/
theorem fwdCount_snd_le (x : X) : (fwdCount sX f ginv finv x).2 ≤ sX x := by
  unfold fwdCount
  cases hk : sX x with
  | zero => simp
  | succ k =>
    cases hy : ginv x with
    | none => simp
    | some y => simpa using yTrace_snd_le ginv finv k y

/-- **Cost of the backward map**: at most `sY y` evaluations of the partial inverses. -/
theorem bwdCount_snd_le (y : Y) : (bwdCount sY g ginv finv y).2 ≤ sY y := by
  unfold bwdCount
  cases hk : sY y with
  | zero => simp
  | succ k =>
    cases hx : finv y with
    | none => simp
    | some x => simpa using xTrace_snd_le ginv finv k x

/-- **The bijection is an explicit procedure** with at most `sX x` evaluations of the partial
inverses (`fwdCount_snd_le`). -/
theorem bhEquiv_eq_fwdCount (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (x : X) :
    bhEquiv hfi hgi hfs hgs x = (fwdCount sX f ginv finv x).1 :=
  (fwdCount_fst x).symm

/-- **The inverse bijection is an explicit procedure** with at most `sY y` evaluations of
the partial inverses (`bwdCount_snd_le`). -/
theorem bhEquiv_symm_eq_bwdCount (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (y : Y) :
    (bhEquiv hfi hgi hfs hgs).symm y = (bwdCount sY g ginv finv y).1 :=
  (bwdCount_fst y).symm

/-- `bhEquiv x` is `f x` or the `g`-preimage of `x`. -/
theorem bhEquiv_eq_or (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (x : X) :
    bhEquiv hfi hgi hfs hgs x = f x ∨ g (bhEquiv hfi hgi hfs hgs x) = x :=
  fwd_eq_or hgi x

/-- `bhEquiv.symm y` is `g y` or the `f`-preimage of `y`. -/
theorem bhEquiv_symm_eq_or (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) (y : Y) :
    (bhEquiv hfi hgi hfs hgs).symm y = g y ∨ f ((bhEquiv hfi hgi hfs hgs).symm y) = y :=
  bwd_eq_or hfi y

/-- **The bijection preserves membership** when `f` reduces `A` to `B` and `g` reduces `B`
to `A`. -/
theorem mem_iff_bhEquiv_mem (hfi : IsPartialInv f finv) (hgi : IsPartialInv g ginv)
    (hfs : ∀ x, sX x < sY (f x)) (hgs : ∀ y, sY y < sX (g y)) {A : Set X} {B : Set Y}
    (hfA : ∀ x, x ∈ A ↔ f x ∈ B) (hgB : ∀ y, y ∈ B ↔ g y ∈ A) (x : X) :
    x ∈ A ↔ bhEquiv hfi hgi hfs hgs x ∈ B := by
  rcases bhEquiv_eq_or hfi hgi hfs hgs x with h | h
  · rw [h]
    exact hfA x
  · rw [hgB, h]

/-- **Berman–Hartmanis, combinatorial core.** Let `f : X → Y` reduce `A` to `B` and
`g : Y → X` reduce `B` to `A`, both one-one and size-increasing.  Then there is a bijection
`h : X ≃ Y` with `x ∈ A ↔ h x ∈ B`, and `h x` is always `f x` or the `g`-preimage of `x`. -/
theorem berman_hartmanis (sX : X → ℕ) (sY : Y → ℕ) (A : Set X) (B : Set Y) (f : X → Y)
    (g : Y → X) (hf : Injective f) (hg : Injective g) (hfA : ∀ x, x ∈ A ↔ f x ∈ B)
    (hgB : ∀ y, y ∈ B ↔ g y ∈ A) (hfs : ∀ x, sX x < sY (f x))
    (hgs : ∀ y, sY y < sX (g y)) :
    ∃ h : X ≃ Y, (∀ x, x ∈ A ↔ h x ∈ B) ∧ (∀ x, h x = f x ∨ g (h x) = x) ∧
      ∀ y, h.symm y = g y ∨ f (h.symm y) = y :=
  ⟨bhEquiv hf.isPartialInv hg.isPartialInv hfs hgs,
    mem_iff_bhEquiv_mem hf.isPartialInv hg.isPartialInv hfs hgs hfA hgB,
    bhEquiv_eq_or hf.isPartialInv hg.isPartialInv hfs hgs,
    bhEquiv_symm_eq_or hf.isPartialInv hg.isPartialInv hfs hgs⟩

/-- The hypotheses of `berman_hartmanis` are satisfiable: the even and the odd numbers, with
the successor function as both reductions. -/
example : ∃ h : ℕ ≃ ℕ, (∀ x, Even x ↔ Odd (h x)) ∧ ∀ x, h x = x + 1 ∨ h x + 1 = x := by
  obtain ⟨h, h1, h2, -⟩ := berman_hartmanis id id {x : ℕ | Even x} {y : ℕ | Odd y}
    (· + 1) (· + 1) (add_left_injective 1) (add_left_injective 1)
    (fun x => by simp [Nat.odd_add_one]) (fun y => by simp [Nat.even_add_one])
    (fun x => Nat.lt_succ_self x) (fun y => Nat.lt_succ_self y)
  exact ⟨h, h1, h2⟩

/-- The same example computed by the explicit procedure, with the predecessor as partial
inverse of the successor: the values of the bijection on `0, …, 5` and the numbers of
evaluations of the partial inverse. -/
example : (List.range 6).map (fwdCount id (· + 1)
    (fun n => if n = 0 then none else some (n - 1))
    (fun n => if n = 0 then none else some (n - 1))) =
    [(1, 0), (0, 1), (3, 2), (2, 3), (5, 4), (4, 5)] := by
  decide

end Iso

/-! ### Paddable sets -/

section Padding

variable {X Y Z : Type*}

/-- `IsPadding sZ sY B p`: `p y z` is `y : Y` padded with `z : Z`.  Padding does not change
membership in `B`, the padded element is larger than the pad `z`, and the pad can be read
off the padded element. -/
structure IsPadding (sZ : Z → ℕ) (sY : Y → ℕ) (B : Set Y) (p : Y → Z → Y) : Prop where
  /-- Padding does not change membership. -/
  mem_iff : ∀ y z, p y z ∈ B ↔ y ∈ B
  /-- The padded element is larger than the pad. -/
  size_lt : ∀ y z, sZ z < sY (p y z)
  /-- The pad is determined by the padded element. -/
  pad_eq : ∀ y y' z z', p y z = p y' z' → z = z'

/-- A padding function that is one-one as a function of the pair is a padding in the sense
of `IsPadding`. -/
theorem IsPadding.of_injective2 {sZ : Z → ℕ} {sY : Y → ℕ} {B : Set Y} {p : Y → Z → Y}
    (hmem : ∀ y z, p y z ∈ B ↔ y ∈ B) (hsize : ∀ y z, sZ z < sY (p y z))
    (hinj : Injective2 p) : IsPadding sZ sY B p :=
  ⟨hmem, hsize, fun _ _ _ _ h => (hinj h).2⟩

/-- **Padding makes a reduction one-one and size-increasing.** If `f₀` reduces `A` to `B`
and `p` is a padding for `B`, then `x ↦ p (f₀ x) x` is a one-one size-increasing reduction
of `A` to `B`. -/
theorem IsPadding.reduction {sX : X → ℕ} {sY : Y → ℕ} {A : Set X} {B : Set Y}
    {p : Y → X → Y} (hp : IsPadding sX sY B p) {f₀ : X → Y} (hf₀ : ∀ x, x ∈ A ↔ f₀ x ∈ B) :
    Injective (fun x => p (f₀ x) x) ∧ (∀ x, x ∈ A ↔ p (f₀ x) x ∈ B) ∧
      ∀ x, sX x < sY (p (f₀ x) x) :=
  ⟨fun _ _ h => hp.pad_eq _ _ _ _ h, fun x => (hf₀ x).trans (hp.mem_iff _ _).symm,
    fun _ => hp.size_lt _ _⟩

/-- **Berman–Hartmanis for paddable sets, combinatorial core.** If `A` and `B` are reducible
to each other (by arbitrary maps `f₀`, `g₀`) and both have padding functions, then there is
a bijection `h` with `x ∈ A ↔ h x ∈ B`; `h x` is the padded image of `x` or the preimage of
`x` under the padded reduction in the other direction. -/
theorem paddable_iso (sX : X → ℕ) (sY : Y → ℕ) (A : Set X) (B : Set Y) (f₀ : X → Y)
    (g₀ : Y → X) (hf₀ : ∀ x, x ∈ A ↔ f₀ x ∈ B) (hg₀ : ∀ y, y ∈ B ↔ g₀ y ∈ A)
    (p : Y → X → Y) (q : X → Y → X) (hp : IsPadding sX sY B p) (hq : IsPadding sY sX A q) :
    ∃ h : X ≃ Y, (∀ x, x ∈ A ↔ h x ∈ B) ∧
      (∀ x, h x = p (f₀ x) x ∨ q (g₀ (h x)) (h x) = x) ∧
      ∀ y, h.symm y = q (g₀ y) y ∨ p (f₀ (h.symm y)) (h.symm y) = y :=
  berman_hartmanis sX sY A B (fun x => p (f₀ x) x) (fun y => q (g₀ y) y)
    (hp.reduction hf₀).1 (hq.reduction hg₀).1 (hp.reduction hf₀).2.1 (hq.reduction hg₀).2.1
    (hp.reduction hf₀).2.2 (hq.reduction hg₀).2.2

/-- The cylinder `{a : ℕ × ℕ | a.1 ∈ B₀}` over any set `B₀` has a padding function, so the
hypotheses of `paddable_iso` are satisfiable. -/
theorem isPadding_cylinder (B₀ : Set ℕ) :
    IsPadding (fun z : ℕ × ℕ => z.1 + z.2) (fun y : ℕ × ℕ => y.1 + y.2)
      {b : ℕ × ℕ | b.1 ∈ B₀} (fun y z => (y.1, Nat.pair z.1 z.2 + 1)) where
  mem_iff _ _ := Iff.rfl
  size_lt y z := by
    have := Nat.add_le_pair z.1 z.2
    show z.1 + z.2 < y.1 + (Nat.pair z.1 z.2 + 1)
    omega
  pad_eq y y' z z' h := by
    have h1 : Nat.pair z.1 z.2 = Nat.pair z'.1 z'.2 := by
      have := congrArg Prod.snd h
      simpa using this
    exact Prod.ext (Nat.pair_eq_pair.1 h1).1 (Nat.pair_eq_pair.1 h1).2

/-- **Sets reducible to each other have isomorphic cylinders.** If `A₀, B₀ ⊆ ℕ` are
reducible to each other by arbitrary maps, the cylinders `A₀ × ℕ` and `B₀ × ℕ` are
isomorphic. -/
theorem cylinder_iso (A₀ B₀ : Set ℕ) (φ ψ : ℕ → ℕ) (hφ : ∀ u, u ∈ A₀ ↔ φ u ∈ B₀)
    (hψ : ∀ v, v ∈ B₀ ↔ ψ v ∈ A₀) :
    ∃ h : ℕ × ℕ ≃ ℕ × ℕ, ∀ a, a.1 ∈ A₀ ↔ (h a).1 ∈ B₀ := by
  obtain ⟨h, hh, -⟩ := paddable_iso (fun z : ℕ × ℕ => z.1 + z.2) (fun y : ℕ × ℕ => y.1 + y.2)
    {a : ℕ × ℕ | a.1 ∈ A₀} {b : ℕ × ℕ | b.1 ∈ B₀} (fun a => (φ a.1, 0)) (fun b => (ψ b.1, 0))
    (fun a => hφ a.1) (fun b => hψ b.1) _ _ (isPadding_cylinder B₀) (isPadding_cylinder A₀)
  exact ⟨h, hh⟩

end Padding

/-! ## Part 2: selective sets have short advice -/

/-! ### Tournaments -/

section Tournament

variable {V : Type*}

/-- **A vertex that beats half of the others.** If any two distinct vertices of the nonempty
finite set `S` are comparable (`beats x y` or `beats y x`; in particular in a tournament),
some `v ∈ S` beats at least half of the other vertices of `S`. -/
theorem exists_beats_half [DecidableEq V] (beats : V → V → Prop) [DecidableRel beats]
    (S : Finset V) (hS : S.Nonempty)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → beats x y ∨ beats y x) :
    ∃ v ∈ S, #S - 1 ≤ 2 * #{y ∈ S | y ≠ v ∧ beats v y} := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ v ∈ S, 2 * #{y ∈ S | y ≠ v ∧ beats v y} < ∑ _v ∈ S, (#S - 1) :=
    sum_lt_sum_of_nonempty hS hcon
  have key : ∀ v ∈ S, ∀ y ∈ S, (if y ≠ v then 1 else 0 : ℕ) ≤
      (if y ≠ v ∧ beats v y then 1 else 0) + (if v ≠ y ∧ beats y v then 1 else 0) := by
    intro v hv y hy
    by_cases hyv : y = v
    · simp [hyv]
    · have hvy : v ≠ y := fun h => hyv h.symm
      rcases htot v hv y hy hvy with h | h
      · simp [hyv, h]
      · simp [hyv, hvy, h]
  have h2 : ∑ _v ∈ S, (#S - 1) ≤ ∑ v ∈ S, 2 * #{y ∈ S | y ≠ v ∧ beats v y} := by
    calc ∑ _v ∈ S, (#S - 1) = ∑ v ∈ S, ∑ y ∈ S, (if y ≠ v then 1 else 0 : ℕ) := by
          refine sum_congr rfl fun v hv => ?_
          rw [← card_filter, filter_ne', card_erase_of_mem hv]
      _ ≤ ∑ v ∈ S, ∑ y ∈ S, ((if y ≠ v ∧ beats v y then 1 else 0 : ℕ) +
            (if v ≠ y ∧ beats y v then 1 else 0)) :=
          sum_le_sum fun v hv => sum_le_sum fun y hy => key v hv y hy
      _ = ∑ v ∈ S, ∑ y ∈ S, (if y ≠ v ∧ beats v y then 1 else 0 : ℕ) +
            ∑ v ∈ S, ∑ y ∈ S, (if v ≠ y ∧ beats y v then 1 else 0 : ℕ) := by
          simp only [sum_add_distrib]
      _ = ∑ v ∈ S, ∑ y ∈ S, (if y ≠ v ∧ beats v y then 1 else 0 : ℕ) +
            ∑ y ∈ S, ∑ v ∈ S, (if v ≠ y ∧ beats y v then 1 else 0 : ℕ) := by
          congr 1
          exact sum_comm
      _ = ∑ v ∈ S, 2 * #{y ∈ S | y ≠ v ∧ beats v y} := by
          simp only [← card_filter, two_mul, sum_add_distrib]
  omega

/-- **Small dominating sets.** If any two distinct vertices of the finite set `S` are
comparable, there is `D ⊆ S` with `2 ^ |D| ≤ |S| + 1` such that every vertex of `S` is in
`D` or is beaten by a member of `D`. -/
theorem exists_dominating (beats : V → V → Prop) (S : Finset V)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → beats x y ∨ beats y x) :
    ∃ D ⊆ S, 2 ^ #D ≤ #S + 1 ∧ ∀ y ∈ S, y ∈ D ∨ ∃ d ∈ D, beats d y := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    · obtain ⟨v, hv, hhalf⟩ := exists_beats_half beats S hne htot
      have hsub : {y ∈ S | y ≠ v ∧ ¬ beats v y} ⊆ S := filter_subset _ _
      have hvS' : v ∉ {y ∈ S | y ≠ v ∧ ¬ beats v y} := by simp
      obtain ⟨D', hD'sub, hD'card, hD'dom⟩ := ih {y ∈ S | y ≠ v ∧ ¬ beats v y}
        ⟨hsub, fun h => hvS' (h hv)⟩ (fun x hx y hy => htot x (hsub hx) y (hsub hy))
      have hcount : #{y ∈ S | y ≠ v ∧ beats v y} + #{y ∈ S | y ≠ v ∧ ¬ beats v y} =
          #S - 1 := by
        rw [← card_erase_of_mem hv, ← filter_ne' S v,
          ← card_filter_add_card_filter_not (s := S.filter (· ≠ v)) (fun y => beats v y),
          filter_filter, filter_filter]
      have hvD' : v ∉ D' := fun h => hvS' (hD'sub h)
      refine ⟨insert v D', insert_subset hv (hD'sub.trans hsub), ?_, ?_⟩
      · rw [card_insert_of_notMem hvD', pow_succ]
        have := card_pos.2 hne
        omega
      · intro y hy
        by_cases hyv : y = v
        · exact Or.inl (hyv ▸ mem_insert_self v D')
        · by_cases hb : beats v y
          · exact Or.inr ⟨v, mem_insert_self v D', hb⟩
          · rcases hD'dom y (by simp [hy, hyv, hb]) with h | ⟨d, hd, hdy⟩
            · exact Or.inl (mem_insert_of_mem h)
            · exact Or.inr ⟨d, mem_insert_of_mem hd, hdy⟩

/-- The dominating set of `exists_dominating` has at most `⌊log₂ (|S| + 1)⌋` vertices. -/
theorem exists_dominating_log (beats : V → V → Prop) (S : Finset V)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → beats x y ∨ beats y x) :
    ∃ D ⊆ S, #D ≤ Nat.log 2 (#S + 1) ∧ ∀ y ∈ S, y ∈ D ∨ ∃ d ∈ D, beats d y := by
  obtain ⟨D, h1, h2, h3⟩ := exists_dominating beats S htot
  exact ⟨D, h1, Nat.le_log_of_pow_le one_lt_two h2, h3⟩

end Tournament

/-! ### Selectors and advice -/

section Selector

variable {X : Type*}

/-- `sel` is a selector for `L`: it returns one of its two arguments, and a member of `L`
whenever one of the arguments is in `L`. -/
structure IsSelector (L : Set X) (sel : X → X → X) : Prop where
  /-- The selector returns one of its arguments. -/
  eq_or : ∀ x y, sel x y = x ∨ sel x y = y
  /-- If one of the arguments is in `L`, the selected one is in `L`. -/
  mem : ∀ x y, x ∈ L ∨ y ∈ L → sel x y ∈ L

/-- A selector returns `x` on the pair `(x, x)`. -/
theorem IsSelector.self {L : Set X} {sel : X → X → X} (h : IsSelector L sel) (x : X) :
    sel x x = x :=
  (h.eq_or x x).elim id id

open Classical in
/-- Every set has a selector when no computability is required; the notion is restrictive
only together with a bound on the cost of the selector, which is not formalized here. -/
theorem exists_isSelector (L : Set X) : ∃ sel : X → X → X, IsSelector L sel := by
  refine ⟨fun x y => if x ∈ L then x else y, fun x y => ?_, fun x y hxy => ?_⟩
  · by_cases hx : x ∈ L <;> simp [hx]
  · by_cases hx : x ∈ L
    · simp [hx]
    · simpa [hx] using hxy.resolve_left hx

/-- **Advice for a finite part of a selective set.** Let `S` be a finite subset of `L`.
There is `D ⊆ S` with `2 ^ |D| ≤ |S| + 1` such that every `z ∈ S` is selected against some
`d ∈ D` (`sel d z = z` or `sel z d = z`), while every `z` selected against some `d ∈ D` is
in `L`. -/
theorem IsSelector.exists_advice_of_subset {L : Set X} {sel : X → X → X}
    (h : IsSelector L sel) (S : Finset X) (hS : ∀ x ∈ S, x ∈ L) :
    ∃ D ⊆ S, 2 ^ #D ≤ #S + 1 ∧ (∀ z ∈ S, ∃ d ∈ D, sel d z = z ∨ sel z d = z) ∧
      ∀ z, (∃ d ∈ D, sel d z = z ∨ sel z d = z) → z ∈ L := by
  obtain ⟨D, hD, hcard, hdom⟩ := exists_dominating (fun d z => sel d z = z ∨ sel z d = z) S
    (fun x _ y _ _ => by
      rcases h.eq_or x y with e | e
      · exact Or.inr (Or.inr e)
      · exact Or.inl (Or.inl e))
  refine ⟨D, hD, hcard, fun z hz => ?_, ?_⟩
  · rcases hdom z hz with hzD | hd
    · exact ⟨z, hzD, Or.inl (h.self z)⟩
    · exact hd
  · rintro z ⟨d, hd, e | e⟩
    · have := h.mem d z (Or.inl (hS d (hD hd)))
      rwa [e] at this
    · have := h.mem z d (Or.inr (hS d (hD hd)))
      rwa [e] at this

/-- **Selective sets have short advice (Ko), abstract form.** Let `sel` be a selector for
`L` and `T` a finite set (a "slice").  There is a set `D ⊆ T ∩ L` of advice elements with
`2 ^ |D| ≤ |T| + 1` such that for every `z ∈ T`: `z ∈ L` exactly when `z` is selected
against some advice element. -/
theorem IsSelector.exists_advice {L : Set X} {sel : X → X → X} (h : IsSelector L sel)
    (T : Finset X) :
    ∃ D ⊆ T, (∀ d ∈ D, d ∈ L) ∧ 2 ^ #D ≤ #T + 1 ∧
      ∀ z ∈ T, (z ∈ L ↔ ∃ d ∈ D, sel d z = z ∨ sel z d = z) := by
  classical
  obtain ⟨D, hD, hcard, hdom, hsound⟩ :=
    h.exists_advice_of_subset (T.filter (· ∈ L)) (fun x hx => (mem_filter.1 hx).2)
  exact ⟨D, hD.trans (filter_subset _ _), fun d hd => (mem_filter.1 (hD hd)).2,
    hcard.trans (Nat.succ_le_succ (card_filter_le _ _)),
    fun z hz => ⟨fun hzL => hdom z (mem_filter.2 ⟨hz, hzL⟩), hsound z⟩⟩

/-- The advice theorem for a symmetric selector: `z ∈ L` exactly when `sel d z = z` for some
advice element `d`. -/
theorem IsSelector.exists_advice_of_symm {L : Set X} {sel : X → X → X}
    (h : IsSelector L sel) (hsymm : ∀ x y, sel x y = sel y x) (T : Finset X) :
    ∃ D ⊆ T, (∀ d ∈ D, d ∈ L) ∧ 2 ^ #D ≤ #T + 1 ∧
      ∀ z ∈ T, (z ∈ L ↔ ∃ d ∈ D, sel d z = z) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h.exists_advice T
  refine ⟨D, h1, h2, h3, fun z hz => (h4 z hz).trans ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd, e | e⟩
    · exact ⟨d, hd, e⟩
    · exact ⟨d, hd, (hsymm d z).trans e⟩
  · rintro ⟨d, hd, e⟩
    exact ⟨d, hd, Or.inl e⟩

/-- A selector can be made symmetric with the help of a linear order on the elements. -/
theorem IsSelector.symmetrize [LinearOrder X] {L : Set X} {sel : X → X → X}
    (h : IsSelector L sel) :
    IsSelector L (fun x y => sel (min x y) (max x y)) ∧
      ∀ x y, sel (min x y) (max x y) = sel (min y x) (max y x) := by
  refine ⟨⟨fun x y => ?_, fun x y hxy => ?_⟩, fun x y => by rw [min_comm, max_comm]⟩
  · rcases le_total x y with hle | hle
    · simpa [hle] using h.eq_or x y
    · simpa [hle, or_comm] using h.eq_or y x
  · rcases le_total x y with hle | hle
    · simpa [hle] using h.mem x y hxy
    · simpa [hle] using h.mem y x hxy.symm

end Selector

/-! ### Bit strings -/

section BitStrings

/-- The finite set of all bit strings of length `n`. -/
def bitStrings (n : ℕ) : Finset (List Bool) :=
  (univ : Finset (List.Vector Bool n)).map
    (⟨Subtype.val, Subtype.val_injective⟩ : List.Vector Bool n ↪ List Bool)

/-- Membership in `bitStrings n`. -/
theorem mem_bitStrings {n : ℕ} {w : List Bool} : w ∈ bitStrings n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v, -, rfl⟩ := mem_map.1 hw
    exact v.2
  · intro hw
    exact mem_map.2 ⟨⟨w, hw⟩, mem_univ _, rfl⟩

/-- There are `2 ^ n` bit strings of length `n`. -/
theorem card_bitStrings (n : ℕ) : #(bitStrings n) = 2 ^ n := by
  rw [bitStrings, card_map, card_univ, card_vector, Fintype.card_bool]

/-- **Selective sets of bit strings have advice of `n + 1` strings (Ko).** Let `sel` be a
selector for `L ⊆ List Bool`.  For every length `n` there is a set `D` of at most `n + 1`
strings of length `n`, all in `L` (at most `(n + 1) * n` bits in total), such that for every
string `z` of length `n`: `z ∈ L` exactly when `sel d z = z` or `sel z d = z` for some
`d ∈ D`. -/
theorem IsSelector.advice_bitStrings {L : Set (List Bool)}
    {sel : List Bool → List Bool → List Bool} (h : IsSelector L sel) (n : ℕ) :
    ∃ D : Finset (List Bool), #D ≤ n + 1 ∧ (∀ d ∈ D, d ∈ L ∧ d.length = n) ∧
      ∑ d ∈ D, d.length ≤ (n + 1) * n ∧
      ∀ z : List Bool, z.length = n → (z ∈ L ↔ ∃ d ∈ D, sel d z = z ∨ sel z d = z) := by
  obtain ⟨D, hD, hL, hcard, hdec⟩ := h.exists_advice (bitStrings n)
  have hlen : ∀ d ∈ D, d.length = n := fun d hd => mem_bitStrings.1 (hD hd)
  have hD1 : #D ≤ n + 1 := by
    rw [card_bitStrings] at hcard
    have h1 : 2 ^ #D ≤ 2 ^ (n + 1) := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 h1
  refine ⟨D, hD1, fun d hd => ⟨hL d hd, hlen d hd⟩, ?_, fun z hz => hdec z (mem_bitStrings.2 hz)⟩
  rw [sum_congr rfl hlen, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right n hD1

end BitStrings

/-! ### Left cuts: many sets with one selector -/

section LeftCuts

/-- **Lower sets are selective.** A lower set of a linear order has the selector `min`. -/
theorem isSelector_min {X : Type*} [LinearOrder X] {L : Set X} (hL : IsLowerSet L) :
    IsSelector L min where
  eq_or x y := min_choice x y
  mem x y hxy := hxy.elim (fun hx => hL (min_le_left x y) hx) fun hy => hL (min_le_right x y) hy

/-- Every left cut `{x | x ≤ r}` of a linear order has the selector `min`. -/
theorem isSelector_min_Iic {X : Type*} [LinearOrder X] (r : X) : IsSelector (Set.Iic r) min :=
  isSelector_min (IsLowerSet.Iic r)

/-- The first `n` values of the infinite sequence `r`. -/
def pre (r : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map r

/-- **The left cut of an infinite binary sequence `r`**: the bit strings that are
lexicographically at most some finite prefix of `r`. -/
def leftCut (r : ℕ → Bool) : Set (List Bool) := {w | ∃ n, w ≤ pre r n}

/-- The left cut is a lower set of the lexicographic order. -/
theorem isLowerSet_leftCut (r : ℕ → Bool) : IsLowerSet (leftCut r) :=
  fun _ _ hba ⟨n, hn⟩ => ⟨n, hba.trans hn⟩

/-- **Every left cut is selective, with the same selector**: the lexicographic minimum. -/
theorem isSelector_leftCut (r : ℕ → Bool) : IsSelector (leftCut r) min :=
  isSelector_min (isLowerSet_leftCut r)

/-- The string of the first `n + 1` values. -/
theorem pre_succ (r : ℕ → Bool) (n : ℕ) : pre r (n + 1) = pre r n ++ [r n] := by
  simp [pre, List.range_succ]

/-- The strings of first values are prefixes of each other. -/
theorem pre_prefix (r : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : pre r n <+: pre r m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [pre_succ]
    exact ih.trans (List.prefix_append _ _)

/-- The string of the first `n` values has length `n`. -/
theorem length_pre (r : ℕ → Bool) (n : ℕ) : (pre r n).length = n := by
  simp [pre]

/-- Appending to the smaller of two strings of the same length keeps it smaller. -/
theorem append_lt_of_lt_of_length_eq : ∀ {u w : List Bool} (t : List Bool),
    u.length = w.length → u < w → u ++ t < w
  | [], [], _, _, h => absurd h (List.lt_irrefl _)
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | a :: u, b :: w, t, hl, h => by
    rw [List.cons_append, List.cons_lt_cons_iff]
    rcases List.cons_lt_cons_iff.1 h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, append_lt_of_lt_of_length_eq t (by simpa using hl) h2⟩

/-- **The left cut in standard form.** A string `w` is in the left cut of `r` exactly when
`w` is lexicographically at most the string of the first `|w|` values of `r`. -/
theorem mem_leftCut_iff (r : ℕ → Bool) (w : List Bool) :
    w ∈ leftCut r ↔ w ≤ pre r w.length := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hlt
    rw [not_le] at hlt
    refine not_lt.2 hn ?_
    rcases le_total n w.length with h | h
    · exact lt_of_le_of_lt (not_lt.1 (pre_prefix r h).le) hlt
    · obtain ⟨t, ht⟩ := pre_prefix r h
      rw [← ht]
      exact append_lt_of_lt_of_length_eq t (length_pre r _) hlt
  · exact fun h => ⟨w.length, h⟩

/-- If the `i`-th value of `r` is `false`, every prefix of `r` is lexicographically below the
string "first `i` values of `r`, then `true`". -/
theorem pre_lt_of_false {r : ℕ → Bool} {i : ℕ} (hi : r i = false) (n : ℕ) :
    pre r n < pre r i ++ [true] := by
  rcases le_or_gt n i with hn | hn
  · obtain ⟨t, ht⟩ := pre_prefix r hn
    rw [← ht, List.append_assoc]
    conv_lhs => rw [← List.append_nil (pre r n)]
    refine List.append_left_lt ?_
    cases t <;> simp
  · obtain ⟨t, ht⟩ := pre_prefix r (Nat.succ_le_of_lt hn)
    rw [← ht, pre_succ, hi, List.append_assoc]
    refine List.append_left_lt ?_
    rw [List.singleton_append, List.cons_lt_cons_iff]
    simp

/-- The sequence `r` can be read off its left cut. -/
theorem mem_leftCut_iff_true (r : ℕ → Bool) (i : ℕ) :
    pre r i ++ [true] ∈ leftCut r ↔ r i = true := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hi
    exact not_le.2 (pre_lt_of_false (Bool.not_eq_true _ ▸ hi) n) hn
  · intro hi
    exact ⟨i + 1, by rw [pre_succ, hi]⟩

/-- Different sequences have different left cuts. -/
theorem leftCut_injective : Injective leftCut := by
  intro r r' h
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hpre : pre r i = pre r' i :=
      List.map_congr_left fun j hj => ih j (List.mem_range.1 hj)
    have h1 := mem_leftCut_iff_true r i
    have h2 := mem_leftCut_iff_true r' i
    rw [h, hpre] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)

/-- **Uncountably many sets with one selector.** The sets of bit strings that have the
lexicographic minimum as a selector form an uncountable family. -/
theorem not_countable_selective :
    ¬ {L : Set (List Bool) | IsSelector L min}.Countable := by
  intro hc
  have hunc : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    simpa using Cardinal.aleph0_lt_continuum
  have : Countable {L : Set (List Bool) | IsSelector L min} := hc
  have hinj : Injective fun r : ℕ → Bool =>
      (⟨leftCut r, isSelector_leftCut r⟩ : {L : Set (List Bool) | IsSelector L min}) :=
    fun r r' hrr => leftCut_injective (congrArg Subtype.val hrr)
  exact not_countable (α := ℕ → Bool) hinj.countable

/-- The computable sets over a type form a countable family (computable in the sense of
Mathlib's `ComputablePred`). -/
theorem countable_computablePred {α : Type*} [Primcodable α] :
    {L : Set α | ComputablePred fun a => a ∈ L}.Countable := by
  have key : ∀ L : {L : Set α | ComputablePred fun a => a ∈ L}, ∃ c : Nat.Partrec.Code,
      ∀ a : α, a ∈ L.1 ↔ c.eval (Encodable.encode a) = Part.some 1 := by
    rintro ⟨L, inst, hcomp⟩
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hcomp
    refine ⟨c, fun a => ?_⟩
    rw [hc]
    by_cases ha : a ∈ L <;> simp [ha]
  choose F hF using key
  have hinj : Injective F := by
    intro L L' h
    apply Subtype.ext
    ext a
    rw [hF L a, hF L' a, h]
  exact hinj.countable

/-- **A selective set need not be computable.** Some set of bit strings has the
lexicographic minimum as a selector and is not computable (in the sense of Mathlib's
`ComputablePred`). -/
theorem exists_selective_not_computable :
    ∃ L : Set (List Bool), IsSelector L min ∧ ¬ ComputablePred fun w => w ∈ L := by
  by_contra hcon
  push Not at hcon
  exact not_countable_selective (countable_computablePred.mono fun L hL => hcon L hL)

end LeftCuts

end PvsNP.Iso
