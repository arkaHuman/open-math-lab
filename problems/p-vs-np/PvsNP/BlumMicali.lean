import Mathlib
import PvsNP.NisanWigderson
import PvsNP.HardCore

/-!
# The Blum–Micali–Yao generator from a permutation: distinguisher ⇒ inverter, counting form

This file formalizes the reduction behind the Blum–Micali–Yao pseudorandom generator, built
from a permutation `f` of `(ZMod 2)^n` and the Goldreich–Levin bit, as a counting statement
"a test that tells the generator from uniform bits yields an inverter for `f`". It holds for an
ARBITRARY permutation `f`; no hardness assumption is made or proved.

## Setting

`Vec n = Fin n → ZMod 2`. Seeds are pairs `(x, r) : Vec n × Vec n` (`2 * n` bits, `4 ^ n`
seeds). For `f : Vec n → Vec n`:

* `step f (x, r) = (f x, r)` is the state update `F`; it is a permutation of the seeds when `f`
  is one (`step_bijective`), so `F^[j] z` is uniform when `z` is (`card_filter_step_iterate`);
* `bit (x, r)` is the Goldreich–Levin bit `lin x r = ∑ i, x i * r i`, as a `Bool`;
* `gen f m z i = bit (F^[m - 1 - i] z)` for `i : Fin m` is the generator with `m` output bits,
  written in reverse order of generation as in Blum–Micali: the last bit is `bit z`, and
  `gen f (m + 1) z` is `gen f m (F z)` followed by `bit z` (`gen_last`, `gen_castSucc`).
  On a seed `(x, r)` bit `i` is `lin (f^[m - 1 - i] x) r` (`gen_apply`).

Probabilities are counts. As in `PvsNP.NisanWigderson`, a test `T : (Fin m → Bool) → Bool`
tells the generator from uniform with *gap* `|#{z | T (gen f m z)} * 2 ^ m - #{u | T u} * 4 ^ n|`;
dividing by `2 ^ m * 4 ^ n` gives the usual distinguishing advantage.

## Results

* Part 1, `card_next_bit_eq` (next-bit predictor ⇒ hard-core predictor). Let `f` be a
  permutation, `k : Fin m`, and let `Q` read its input only at the positions `< k`. Then
  `#{z | Q (gen f m z) = gen f m z k} = #{(x, r) | bitPredictor f Q k (f x) r = lin x r}`,
  where `bitPredictor f Q k y r` recomputes the output bits before position `k` from `(y, r)`
  by iterating `f` FORWARD (`earlier`, `gen_eq_earlier`) and then runs `Q`. The proof is the
  bijection `z ↦ F^[m - 1 - k] z` (`next_bit_iff`).
* Part 2, `exists_hardcore_predictor`: Yao's hybrid argument
  (`NW.exists_next_bit_predictor_fixed`) and Part 1 turn a test `T` with gap `Δ` into a
  predictor `testPredictor f T k c u₀` (one call to `T`, see `testPredictor_apply`) with
  `4 ^ n * 2 ^ m * m + 2 * Δ ≤ 2 * #{(x, r) | testPredictor f T k c u₀ (f x) r = lin x r} * m *
  2 ^ m`: it guesses `lin x r` from `(f x, r)` with probability `1/2 + Δ / (m * 2 ^ m * 4 ^ n)`.
* Part 2, `distinguisher_gives_inverter` (the main theorem): if moreover
  `m * 2 ^ m * 2 ^ n * t ≤ Δ` with `0 < t` (so `ε = t / 2 ^ n` is at most the advantage of `T`
  divided by `m`) and `2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2` (that is `2 ^ κ - 1 ≥ 2 * n / ε ^ 2`),
  then the Goldreich–Levin list-inverter `GL.inverter` of `PvsNP.HardCore` built from that
  predictor satisfies
  `t * (2 ^ n) ^ κ ≤ 2 * #{(x, s) | ∃ z ∈ inverter P (f x) s, f z = f x}`: it inverts `f` on at
  least an `ε / 2` fraction of the pairs (input, seed tuple), with lists of size at most `2 ^ κ`.
  `distinguisher_gives_inverter_mem` says that the list contains `x` itself;
  `card_inverts_eq_card_mem` shows that for injective `f` the two counts are equal.
* Part 3, `gap_lt_of_inverter_fails` (contrapositive, per test `T`): if for every `k`, `c`, `u₀`
  the inverter built from `testPredictor f T k c u₀` inverts `f` on fewer than an `ε / 2`
  fraction of the pairs, then the gap of `T` is less than `m * 2 ^ m * 2 ^ n * t`, i.e. the
  advantage of `T` is less than `m * ε`.
* `distinguisher_gives_inverter_fwd`: the same for the generator `genFwd f m` with its bits in
  the order of generation (`genFwd f m z i = bit (F^[i] z)`), by reversing the string.
* Sanity checks. `gap_id_eqTest` and `id_example`: for `f = id` all output bits equal
  `lin x r` (`gen_id`), the test "bit 0 = bit 1" has gap `4 ^ n * 2 ^ (m + 1)` on `m + 2` output
  bits, and the hypotheses of the main theorem hold whenever `2 * (m + 2) * t ≤ 2 ^ n`.
  `const_test_fails` and the example after it: for a constant test the hypotheses of the
  contrapositive hold for every `t ≥ 5` and a suitable `κ`.
* Stretch and unbounded tests. The seed has `2 * n` bits (`card_seed`) and the output `m` bits
  for any `m`. For `2 * n < m` the generator has fewer than `2 ^ m` outputs
  (`card_image_gen_lt`), and the test `imageTest f m` ("is the string an output of the
  generator?") has gap at least `4 ^ n * 2 ^ (m - 1)`, half of the largest possible value, for
  EVERY function `f` (`gap_imageTest`); accordingly `unbounded_test_inverts` gives an inverter
  for every permutation `f`. So an unbounded test always distinguishes, and the theorems here
  say something about pseudorandomness only when read with bounds on the computation of the
  test and of the inverter. Those bounds are not formalized.

How the inverter uses the test (interpretation; no running time is formalized): by
`GL.inverter_congr` and `GL.card_queries_le` the inverter evaluates the predictor at no more
than `(2 ^ κ - 1) * n` points, and by `testPredictor_apply` each evaluation is one call to `T`
on a string computed from fewer than `m` forward iterates of `f`.

## What is not formalized

This is the reduction behind the Blum–Micali–Yao generator in counting form, for an arbitrary
permutation `f`. One-way permutations, polynomial-time adversaries, running times, negligible
functions and pseudorandomness as complexity-theoretic notions are NOT formalized. The
statements are per test `T`, with explicit predictors and inverters built from `T`; they do not
quantify over "all efficient inverters", which would be vacuous without a bound on
computation. The existence of one-way functions (which would imply P ≠ NP) is not addressed,
and nothing in this file says anything about P versus NP.
-/

namespace PvsNP.BMY

open Finset PvsNP.BLR

variable {n m κ : ℕ}

/-- Bit strings of length `n`, as points of `(ZMod 2)^n`. -/
abbrev Vec (n : ℕ) : Type := Fin n → ZMod 2

/-! ## Definitions -/

/-- The state update `F (x, r) = (f x, r)` on seeds. -/
def step (f : Vec n → Vec n) (p : Vec n × Vec n) : Vec n × Vec n :=
  (f p.1, p.2)

/-- The Goldreich–Levin bit `b (x, r) = lin x r` (inner product mod 2), as a Boolean. -/
def bit (p : Vec n × Vec n) : Bool :=
  decide (lin p.1 p.2 = 1)

/-- A Boolean as an element of `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- The Blum–Micali generator with `m` output bits, in reverse order of generation: bit `i` is
the hard-core bit of the state `F^[m - 1 - i] z`. -/
def gen (f : Vec n → Vec n) (m : ℕ) (z : Vec n × Vec n) : Fin m → Bool :=
  fun i => bit ((step f)^[m - 1 - i] z)

/-- `toZ b = v` iff `b` is the Boolean "`v = 1`". -/
theorem toZ_eq_iff (b : Bool) (v : ZMod 2) : toZ b = v ↔ b = decide (v = 1) := by
  revert b v
  decide

/-! ## The state update is a permutation -/

/-- Iterating the state update iterates `f` on the first component. -/
theorem step_iterate (f : Vec n → Vec n) (j : ℕ) (p : Vec n × Vec n) :
    (step f)^[j] p = (f^[j] p.1, p.2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- If `f` is a permutation, so is the state update. -/
theorem step_bijective {f : Vec n → Vec n} (hf : Function.Bijective f) :
    Function.Bijective (step f) :=
  hf.prodMap Function.bijective_id

/-- If `f` is a permutation, so is every iterate of the state update. -/
theorem step_iterate_bijective {f : Vec n → Vec n} (hf : Function.Bijective f) (j : ℕ) :
    Function.Bijective (step f)^[j] :=
  (step_bijective hf).iterate j

/-- **Uniformity of the states.** For a permutation `f`, the state `F^[j] z` of a uniform seed
`z` is uniform: every property holds for as many `F^[j] z` as for `z`. -/
theorem card_filter_step_iterate {f : Vec n → Vec n} (hf : Function.Bijective f) (j : ℕ)
    (Q : Vec n × Vec n → Prop) [DecidablePred Q] :
    #{z | Q ((step f)^[j] z)} = #{z | Q z} :=
  Finset.card_bijective _ (step_iterate_bijective hf j) fun z => by
    simp only [mem_filter, mem_univ, true_and]

/-- There are `4 ^ n` seeds: a seed has `2 * n` bits. -/
theorem card_seed : Fintype.card (Vec n × Vec n) = 4 ^ n := by
  rw [Fintype.card_prod, GL.card_points, GL.four_pow_nat]

/-! ## The generator -/

/-- Bit `i` of the generator on the seed `(x, r)` is the inner product of `f^[m - 1 - i] x`
with `r`. -/
theorem gen_apply (f : Vec n → Vec n) (m : ℕ) (x r : Vec n) (i : Fin m) :
    gen f m (x, r) i = decide (lin (f^[m - 1 - i] x) r = 1) := by
  show bit ((step f)^[m - 1 - i] (x, r)) = _
  rw [step_iterate]
  rfl

/-- The last output bit is the hard-core bit of the seed. -/
theorem gen_last (f : Vec n → Vec n) (z : Vec n × Vec n) :
    gen f (m + 1) z (Fin.last m) = bit z := by
  show bit ((step f)^[m + 1 - 1 - (Fin.last m : ℕ)] z) = bit z
  have e : m + 1 - 1 - (Fin.last m : ℕ) = 0 := by simp
  rw [e]
  rfl

/-- The first `m` bits of the generator with `m + 1` output bits are the output of the
generator with `m` bits on the next state: `gen f (m + 1) z` is `gen f m (F z)` followed by
`bit z`. -/
theorem gen_castSucc (f : Vec n → Vec n) (z : Vec n × Vec n) (i : Fin m) :
    gen f (m + 1) z i.castSucc = gen f m (step f z) i := by
  show bit ((step f)^[m + 1 - 1 - (i.castSucc : ℕ)] z) = bit ((step f)^[m - 1 - i] (step f z))
  have e : m + 1 - 1 - (i.castSucc : ℕ) = (m - 1 - i).succ := by
    have := i.isLt
    simp only [Fin.val_castSucc]
    omega
  rw [e, Function.iterate_succ_apply]

/-! ## Part 1: a next-bit predictor gives a predictor for the hard-core bit -/

/-- The output bits before position `k`, recomputed from the state `q = F y` that follows the
state `y` whose hard-core bit is output bit `k`: position `i < k` holds `bit (F^[k - 1 - i] q)`.
(The positions `≥ k` hold `bit q`; they are never read.) -/
def earlier (f : Vec n → Vec n) (k : ℕ) (q : Vec n × Vec n) : Fin m → Bool :=
  fun i => bit ((step f)^[k - 1 - i] q)

/-- The output bits before position `k` are computed by `earlier` from the successor of the
state `F^[m - 1 - k] z` that produces bit `k`. -/
theorem gen_eq_earlier (f : Vec n → Vec n) (z : Vec n × Vec n) {k i : Fin m} (hik : i < k) :
    gen f m z i = earlier f k (step f ((step f)^[m - 1 - k] z)) i := by
  have h1 : (i : ℕ) < k := hik
  have h2 : (k : ℕ) < m := k.isLt
  have e : m - 1 - (i : ℕ) = (k - 1 - i) + (m - 1 - k).succ := by omega
  show bit ((step f)^[m - 1 - i] z) =
    bit ((step f)^[(k : ℕ) - 1 - i] (step f ((step f)^[m - 1 - k] z)))
  rw [e, Function.iterate_add_apply, Function.iterate_succ_apply']

/-- The predictor for the hard-core bit built from a next-bit predictor `Q` for position `k`:
given `y` (meant to be `f x`) and `r`, recompute the earlier output bits from the state `(y, r)`
and run `Q`. It never sees `x`. -/
def bitPredictor (f : Vec n → Vec n) (Q : (Fin m → Bool) → Bool) (k : ℕ) (y r : Vec n) : ZMod 2 :=
  toZ (Q (earlier f k (y, r)))

/-- `Q` guesses output bit `k` on the seed `z` iff the hard-core predictor built from `Q`
guesses the hard-core bit of the state `(x, r) = F^[m - 1 - k] z` from `(f x, r)`. -/
theorem next_bit_iff (f : Vec n → Vec n) (Q : (Fin m → Bool) → Bool) (k : Fin m)
    (hQ : ∀ w w' : Fin m → Bool, (∀ i : Fin m, i < k → w i = w' i) → Q w = Q w')
    (z : Vec n × Vec n) :
    Q (gen f m z) = gen f m z k ↔
      bitPredictor f Q k (f ((step f)^[m - 1 - k] z).1) ((step f)^[m - 1 - k] z).2 =
        lin ((step f)^[m - 1 - k] z).1 ((step f)^[m - 1 - k] z).2 := by
  rw [hQ (gen f m z) (earlier f k (step f ((step f)^[m - 1 - k] z)))
    fun i hi => gen_eq_earlier f z hi]
  unfold bitPredictor
  rw [toZ_eq_iff]
  rfl

/-- **Part 1: next-bit predictor ⇒ hard-core predictor.** Let `f` be a permutation and let `Q`
read its input only at the positions `< k`. The number of seeds `z` on which `Q` guesses output
bit `k` of the generator equals the number of pairs `(x, r)` on which `bitPredictor f Q k`
guesses `lin x r` from `(f x, r)`. -/
theorem card_next_bit_eq (f : Vec n → Vec n) (hf : Function.Bijective f)
    (Q : (Fin m → Bool) → Bool) (k : Fin m)
    (hQ : ∀ w w' : Fin m → Bool, (∀ i : Fin m, i < k → w i = w' i) → Q w = Q w') :
    #{z : Vec n × Vec n | Q (gen f m z) = gen f m z k} =
      #{p : Vec n × Vec n | bitPredictor f Q k (f p.1) p.2 = lin p.1 p.2} :=
  Finset.card_bijective _ (step_iterate_bijective hf (m - 1 - k)) fun z => by
    simp only [mem_filter, mem_univ, true_and]
    exact next_bit_iff f Q k hQ z

/-! ## Part 2: a distinguisher gives an inverter -/

/-- The predictor for the hard-core bit built from a test `T`, a position `k`, a bit `c` and
fixed bits `u₀`: the hard-core predictor obtained from the next-bit predictor
`NW.predictor T k c · u₀` of Yao's hybrid argument. -/
def testPredictor (f : Vec n → Vec n) (T : (Fin m → Bool) → Bool) (k : Fin m) (c : Bool)
    (u₀ : Fin m → Bool) : Vec n → Vec n → ZMod 2 :=
  bitPredictor f (fun w => NW.predictor T k c w u₀) k

/-- The predictor built from `T` in closed form: one call to `T`, on the string that holds
`lin (f^[k - 1 - i] y) r` at the positions `i < k` and the fixed bits `u₀` elsewhere. It uses
only forward iterates of `f` on its input `y`. -/
theorem testPredictor_apply (f : Vec n → Vec n) (T : (Fin m → Bool) → Bool) (k : Fin m)
    (c : Bool) (u₀ : Fin m → Bool) (y r : Vec n) :
    testPredictor f T k c u₀ y r =
      toZ (xor c (xor (u₀ k) (T fun i : Fin m =>
        if (i : ℕ) < k then decide (lin (f^[(k : ℕ) - 1 - i] y) r = 1) else u₀ i))) := by
  have h : NW.hybrid k (earlier f k (y, r)) u₀ =
      fun i : Fin m => if (i : ℕ) < k then decide (lin (f^[(k : ℕ) - 1 - i] y) r = 1)
        else u₀ i := by
    funext i
    show (if (i : ℕ) < k then bit ((step f)^[(k : ℕ) - 1 - i] (y, r)) else u₀ i) = _
    rw [step_iterate]
    rfl
  show toZ (xor c (xor (u₀ k) (T (NW.hybrid k (earlier f k (y, r)) u₀)))) = _
  rw [h]

/-- The predictor built from `T` is right on `(f x, r)` as often as the next-bit predictor of
the hybrid argument is right on the seeds. -/
theorem card_testPredictor (f : Vec n → Vec n) (hf : Function.Bijective f)
    (T : (Fin m → Bool) → Bool) (k : Fin m) (c : Bool) (u₀ : Fin m → Bool) :
    #{p : Vec n × Vec n | testPredictor f T k c u₀ (f p.1) p.2 = lin p.1 p.2} =
      #{z : Vec n × Vec n | NW.predictor T k c (gen f m z) u₀ = gen f m z k} :=
  (card_next_bit_eq f hf (fun w => NW.predictor T k c w u₀) k
    fun _ _ hw => NW.predictor_congr T k c hw u₀).symm

/-- **Distinguisher ⇒ hard-core predictor.** If the test `T` tells the generator of a
permutation `f` from uniform strings with gap `Δ`, then for some position `k`, bit `c` and fixed
bits `u₀` the predictor `testPredictor f T k c u₀` guesses `lin x r` from `(f x, r)` on at
least a `1/2 + Δ / (m * 2 ^ m * 4 ^ n)` fraction of the `4 ^ n` pairs `(x, r)`. -/
theorem exists_hardcore_predictor (f : Vec n → Vec n) (hf : Function.Bijective f)
    (T : (Fin m → Bool) → Bool) (Δ : ℕ) (hm : 0 < m)
    (hdist : (Δ : ℤ) ≤
      |(#{z : Vec n × Vec n | T (gen f m z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 4 ^ n|) :
    ∃ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      4 ^ n * 2 ^ m * m + 2 * Δ ≤
        2 * #{p : Vec n × Vec n | testPredictor f T k c u₀ (f p.1) p.2 = lin p.1 p.2} * m *
          2 ^ m := by
  obtain ⟨k, c, u₀, h⟩ := NW.exists_next_bit_predictor_fixed (gen f m) T Δ hm
    (by rw [card_seed]; push_cast; exact hdist)
  rw [card_seed] at h
  refine ⟨k, c, u₀, ?_⟩
  rw [card_testPredictor f hf]
  exact h

/-- **Distinguisher ⇒ inverter, membership form.** Under the hypotheses of
`distinguisher_gives_inverter`, the candidate list of the inverter for `f x` contains `x`
itself for at least `t * (2 ^ n) ^ κ / 2` of the pairs `(x, s)`. -/
theorem distinguisher_gives_inverter_mem (f : Vec n → Vec n) (hf : Function.Bijective f)
    (T : (Fin m → Bool) → Bool) (Δ t : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hdist : (Δ : ℤ) ≤
      |(#{z : Vec n × Vec n | T (gen f m z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 4 ^ n|)
    (hΔ : m * 2 ^ m * 2 ^ n * t ≤ Δ)
    (hκ : 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2) :
    ∃ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      t * (2 ^ n) ^ κ ≤
        2 * #{p : Vec n × (Fin κ → Vec n) |
          p.1 ∈ GL.inverter (testPredictor f T k c u₀) (f p.1) p.2} := by
  obtain ⟨k, c, u₀, h⟩ := exists_hardcore_predictor f hf T Δ hm hdist
  refine ⟨k, c, u₀, GL.hardcore_reduction_mem f _ t ht ?_ hκ⟩
  have hpos : 0 < m * 2 ^ m := Nat.mul_pos hm (by positivity)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (4 ^ n + 2 ^ n * (2 * t)) * (m * 2 ^ m)
      = 4 ^ n * 2 ^ m * m + 2 * (m * 2 ^ m * 2 ^ n * t) := by ring
    _ ≤ 4 ^ n * 2 ^ m * m + 2 * Δ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hΔ) _
    _ ≤ 2 * #{p : Vec n × Vec n | testPredictor f T k c u₀ (f p.1) p.2 = lin p.1 p.2} * m *
          2 ^ m := h
    _ = 2 * #{p : Vec n × Vec n | testPredictor f T k c u₀ (f p.1) p.2 = lin p.1 p.2} *
          (m * 2 ^ m) := by ring

/-- For an injective `f`, a list contains a preimage of `f x` iff it contains `x`. -/
theorem inverts_iff_mem {f : Vec n → Vec n} (hf : Function.Injective f) (L : Finset (Vec n))
    (x : Vec n) : (∃ z ∈ L, f z = f x) ↔ x ∈ L :=
  ⟨fun ⟨_, hz, hzx⟩ => hf hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩

/-- For an injective `f`, "the inverter's list contains a preimage of `f x`" and "the
inverter's list contains `x`" are counted by the same number. -/
theorem card_inverts_eq_card_mem {f : Vec n → Vec n} (hf : Function.Injective f)
    (P : Vec n → Vec n → ZMod 2) :
    #{p : Vec n × (Fin κ → Vec n) | ∃ z ∈ GL.inverter P (f p.1) p.2, f z = f p.1} =
      #{p : Vec n × (Fin κ → Vec n) | p.1 ∈ GL.inverter P (f p.1) p.2} :=
  congrArg card (filter_congr fun p _ => inverts_iff_mem hf _ p.1)

/-- **The Blum–Micali–Yao reduction (distinguisher ⇒ inverter), counting form.** Let `f` be a
permutation of `(ZMod 2)^n` and let the test `T` tell the `m` output bits of the generator
`gen f m` from uniform strings with gap `Δ`, that is
`|#{z | T (gen f m z)} * 2 ^ m - #{u | T u} * 4 ^ n| ≥ Δ`. Let `0 < t` with
`m * 2 ^ m * 2 ^ n * t ≤ Δ` (so `ε = t / 2 ^ n` is at most the advantage `Δ / (2 ^ m * 4 ^ n)` of
`T` divided by `m`) and let `2 ^ κ - 1 ≥ 2 * n * 4 ^ n / t ^ 2 = 2 * n / ε ^ 2`. Then for some
position `k`, bit `c` and fixed bits `u₀`, the Goldreich–Levin list-inverter built from the
predictor `testPredictor f T k c u₀`, which outputs at most `2 ^ κ` candidates, inverts `f` on
at least an `ε / 2` fraction of the `2 ^ n * (2 ^ n) ^ κ` pairs (input `x`, seed tuple `s`).
Since `f` is injective, inverting means finding `x` itself (`inverts_iff_mem`). -/
theorem distinguisher_gives_inverter (f : Vec n → Vec n) (hf : Function.Bijective f)
    (T : (Fin m → Bool) → Bool) (Δ t : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hdist : (Δ : ℤ) ≤
      |(#{z : Vec n × Vec n | T (gen f m z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 4 ^ n|)
    (hΔ : m * 2 ^ m * 2 ^ n * t ≤ Δ)
    (hκ : 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2) :
    ∃ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      t * (2 ^ n) ^ κ ≤
        2 * #{p : Vec n × (Fin κ → Vec n) |
          ∃ z ∈ GL.inverter (testPredictor f T k c u₀) (f p.1) p.2, f z = f p.1} := by
  obtain ⟨k, c, u₀, h⟩ := distinguisher_gives_inverter_mem f hf T Δ t hm ht hdist hΔ hκ
  refine ⟨k, c, u₀, ?_⟩
  rw [card_inverts_eq_card_mem hf.injective]
  exact h

/-! ## Part 3: the contrapositive -/

/-- **Contrapositive: if the inverters fail, the test does not distinguish.** Let `f` be a
permutation, `ε = t / 2 ^ n` and `2 ^ κ - 1 ≥ 2 * n / ε ^ 2`. If for every position `k`, bit `c`
and fixed bits `u₀` the list-inverter built from `testPredictor f T k c u₀` inverts `f` on
fewer than an `ε / 2` fraction of the pairs `(x, s)`, then the gap of the test `T` between the
generator and uniform strings is less than `m * 2 ^ m * 2 ^ n * t`: its distinguishing
advantage `gap / (2 ^ m * 4 ^ n)` is less than `m * ε`. The hypothesis speaks only about the
inverters built from `T`; no notion of efficient computation is involved. -/
theorem gap_lt_of_inverter_fails (f : Vec n → Vec n) (hf : Function.Bijective f)
    (T : (Fin m → Bool) → Bool) (t : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hκ : 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2)
    (hinv : ∀ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      2 * #{p : Vec n × (Fin κ → Vec n) |
        ∃ z ∈ GL.inverter (testPredictor f T k c u₀) (f p.1) p.2, f z = f p.1} <
          t * (2 ^ n) ^ κ) :
    |(#{z : Vec n × Vec n | T (gen f m z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 4 ^ n| < m * 2 ^ m * 2 ^ n * t := by
  by_contra hc
  obtain ⟨k, c, u₀, h⟩ := distinguisher_gives_inverter (κ := κ) f hf T (m * 2 ^ m * 2 ^ n * t) t
    hm ht (by push_cast; exact not_lt.mp hc) le_rfl hκ
  exact absurd h (not_le.mpr (hinv k c u₀))

/-! ## The output bits in the order of generation -/

/-- The generator with its output bits in the order of generation: bit `i` is the hard-core
bit of the state `F^[i] z`. -/
def genFwd (f : Vec n → Vec n) (m : ℕ) (z : Vec n × Vec n) : Fin m → Bool :=
  fun i => bit ((step f)^[i] z)

/-- The two orders differ by reversing the string. -/
theorem genFwd_eq (f : Vec n → Vec n) (m : ℕ) (z : Vec n × Vec n) :
    genFwd f m z = gen f m z ∘ Fin.rev := by
  funext i
  show bit ((step f)^[(i : ℕ)] z) = bit ((step f)^[m - 1 - (Fin.rev i : ℕ)] z)
  have e : m - 1 - (Fin.rev i : ℕ) = i := by
    have := i.isLt
    rw [Fin.val_rev]
    omega
  rw [e]

/-- A test and its composition with string reversal accept the same number of strings. -/
theorem card_filter_rev (T : (Fin m → Bool) → Bool) :
    #{u : Fin m → Bool | T (u ∘ Fin.rev) = true} = #{u : Fin m → Bool | T u = true} := by
  have hinv : Function.Involutive fun u : Fin m → Bool => u ∘ Fin.rev := by
    intro u
    funext i
    simp
  exact Finset.card_bijective _ hinv.bijective fun u => by
    simp only [mem_filter, mem_univ, true_and]

/-- **The reduction for the usual order of the output bits.** A test `T` that tells the
generator `genFwd f m` (bits in the order of generation) from uniform strings with gap `Δ` is,
composed with string reversal, a test with the same gap for `gen f m`; so under the hypotheses
of `distinguisher_gives_inverter` the inverter built from the reversed test inverts `f` on at
least an `ε / 2` fraction of the pairs. The order of the output bits does not matter. -/
theorem distinguisher_gives_inverter_fwd (f : Vec n → Vec n) (hf : Function.Bijective f)
    (T : (Fin m → Bool) → Bool) (Δ t : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hdist : (Δ : ℤ) ≤
      |(#{z : Vec n × Vec n | T (genFwd f m z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | T u = true} * 4 ^ n|)
    (hΔ : m * 2 ^ m * 2 ^ n * t ≤ Δ)
    (hκ : 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2) :
    ∃ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      t * (2 ^ n) ^ κ ≤
        2 * #{p : Vec n × (Fin κ → Vec n) |
          ∃ z ∈ GL.inverter (testPredictor f (fun u => T (u ∘ Fin.rev)) k c u₀) (f p.1) p.2,
            f z = f p.1} := by
  refine distinguisher_gives_inverter f hf (fun u => T (u ∘ Fin.rev)) Δ t hm ht ?_ hΔ hκ
  simp only [← genFwd_eq]
  rw [card_filter_rev]
  exact hdist

/-! ## Sanity check 1: the identity permutation -/

/-- For `f = id` every output bit is the hard-core bit of the seed. -/
theorem gen_id (m : ℕ) (z : Vec n × Vec n) (i : Fin m) : gen id m z i = bit z := by
  show bit ((step id)^[m - 1 - i] z) = bit z
  rw [step_iterate, Function.iterate_id]
  rfl

/-- The test "are the first two bits equal?" on strings of length `m + 2`. -/
def eqTest (u : Fin (m + 2) → Bool) : Bool :=
  u 0 == u 1

/-- Exactly half of the strings of length `m + 2` have equal first two bits. -/
theorem two_mul_card_eqTest :
    2 * #{u : Fin (m + 2) → Bool | eqTest u = true} = 2 ^ (m + 2) := by
  rw [NW.two_mul_card_filter_flip (0 : Fin (m + 2))]
  have h1 : ∀ u : Fin (m + 2) → Bool,
      ((if eqTest u = true then 1 else 0) +
        if eqTest (NW.flipAt 0 u) = true then 1 else 0) = 1 := by
    intro u
    have h2 : NW.flipAt 0 u 0 = !u 0 := by simp [NW.flipAt]
    have h3 : NW.flipAt 0 u 1 = u 1 := by simp [NW.flipAt]
    unfold eqTest
    rw [h2, h3]
    cases u 0 <;> cases u 1 <;> simp
  simp [h1]

/-- **Sanity check.** For `f = id` the generator repeats one bit, and the test "bit 0 = bit 1"
tells its `m + 2` output bits from uniform with gap exactly `4 ^ n * 2 ^ (m + 1)`, half of the
largest value `4 ^ n * 2 ^ (m + 2)` that a gap can take. -/
theorem gap_id_eqTest (n m : ℕ) :
    |(#{z : Vec n × Vec n | eqTest (gen id (m + 2) z) = true} : ℤ) * 2 ^ (m + 2) -
        #{u : Fin (m + 2) → Bool | eqTest u = true} * 4 ^ n| =
      ((4 ^ n * 2 ^ (m + 1) : ℕ) : ℤ) := by
  have hA : #{z : Vec n × Vec n | eqTest (gen id (m + 2) z) = true} = 4 ^ n := by
    have hall : ({z : Vec n × Vec n | eqTest (gen id (m + 2) z) = true} :
        Finset (Vec n × Vec n)) = univ :=
      filter_true_of_mem fun z _ => by simp [eqTest, gen_id]
    rw [hall, card_univ, card_seed]
  have hU : #{u : Fin (m + 2) → Bool | eqTest u = true} = 2 ^ (m + 1) := by
    have h := two_mul_card_eqTest (m := m)
    rw [pow_succ] at h
    omega
  have h3 : ((4 ^ n : ℕ) : ℤ) * 2 ^ (m + 2) - ((2 ^ (m + 1) : ℕ) : ℤ) * 4 ^ n =
      ((4 ^ n * 2 ^ (m + 1) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hA, hU, h3, Nat.abs_cast]

/-- **The hypotheses of the main theorem are satisfiable.** For `f = id`, the test
"bit 0 = bit 1" on `m + 2` output bits and every `t > 0` with `2 * (m + 2) * t ≤ 2 ^ n` (for
instance `m = 0`, `t = 1`, `n ≥ 2`), all hypotheses of `distinguisher_gives_inverter` hold with
`Δ = 4 ^ n * 2 ^ (m + 1)`, so its conclusion holds. This is consistent: the identity is
trivially invertible. -/
theorem id_example (n m t : ℕ) (ht : 0 < t) (h : 2 * (m + 2) * t ≤ 2 ^ n)
    (hκ : 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2) :
    ∃ (k : Fin (m + 2)) (c : Bool) (u₀ : Fin (m + 2) → Bool),
      t * (2 ^ n) ^ κ ≤
        2 * #{p : Vec n × (Fin κ → Vec n) |
          ∃ z ∈ GL.inverter (testPredictor id eqTest k c u₀) (id p.1) p.2, id z = id p.1} := by
  refine distinguisher_gives_inverter id Function.bijective_id eqTest (4 ^ n * 2 ^ (m + 1)) t
    (by omega) ht (le_of_eq (gap_id_eqTest n m).symm) ?_ hκ
  rw [GL.four_pow_nat]
  calc (m + 2) * 2 ^ (m + 2) * 2 ^ n * t
      = 2 ^ (m + 1) * 2 ^ n * (2 * (m + 2) * t) := by ring
    _ ≤ 2 ^ (m + 1) * 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ h
    _ = 2 ^ n * 2 ^ n * 2 ^ (m + 1) := by ring

/-- A concrete instance: for `n ≥ 2`, two output bits and `t = 1`, some `κ` satisfies all
hypotheses. -/
example (hn : 2 ≤ n) : ∃ (κ : ℕ) (k : Fin 2) (c : Bool) (u₀ : Fin 2 → Bool),
    1 * (2 ^ n) ^ κ ≤
      2 * #{p : Vec n × (Fin κ → Vec n) |
        ∃ z ∈ GL.inverter (testPredictor id eqTest k c u₀) (id p.1) p.2, id z = id p.1} := by
  obtain ⟨κ, hκ⟩ := GL.exists_k_large (2 * (n * 4 ^ n)) (1 ^ 2) (by norm_num)
  have h4 : 2 * (0 + 2) * 1 ≤ 2 ^ n :=
    calc 2 * (0 + 2) * 1 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact ⟨κ, id_example n 0 1 one_pos h4 hκ.le⟩

/-! ## Sanity check 2: a constant test, for the contrapositive -/

/-- The predictor built from a constant test is constant. -/
theorem testPredictor_const (f : Vec n → Vec n) (b : Bool) (k : Fin m) (c : Bool)
    (u₀ : Fin m → Bool) :
    testPredictor f (fun _ => b) k c u₀ = fun _ _ => toZ (xor c (xor (u₀ k) b)) :=
  rfl

/-- For a constant predictor the inverter's lists contain only constant vectors, so the list
for `f x` contains `x` for at most `2 * (2 ^ n) ^ κ` of the `2 ^ n * (2 ^ n) ^ κ` pairs. -/
theorem const_predictor_fails (f : Vec n → Vec n) (v : ZMod 2) :
    #{p : Vec n × (Fin κ → Vec n) | p.1 ∈ GL.inverter (fun _ _ : Vec n => v) (f p.1) p.2} ≤
      2 * (2 ^ n) ^ κ := by
  have hconst : ∀ (s : Fin κ → Vec n) (z : Vec n),
      z ∈ GL.candidates (fun _ : Vec n => v) s → ∀ i i', z i = z i' := by
    intro s z hz i i'
    obtain ⟨b, -, rfl⟩ := mem_image.mp hz
    rfl
  have hsub : ({p : Vec n × (Fin κ → Vec n) |
        p.1 ∈ GL.inverter (fun _ _ : Vec n => v) (f p.1) p.2} :
        Finset (Vec n × (Fin κ → Vec n))) ⊆
      ({(fun _ => 0), (fun _ => 1)} : Finset (Vec n)) ×ˢ (univ : Finset (Fin κ → Vec n)) := by
    intro p hp
    have hc := hconst p.2 p.1 (mem_filter.mp hp).2
    rw [mem_product, mem_insert, mem_singleton]
    refine ⟨?_, mem_univ _⟩
    rcases isEmpty_or_nonempty (Fin n) with hE | ⟨⟨i₀⟩⟩
    · left
      funext i
      exact (hE.false i).elim
    · have h01 : p.1 i₀ = 0 ∨ p.1 i₀ = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
      rcases h01 with h0 | h1
      · left
        funext i
        rw [hc i i₀, h0]
      · right
        funext i
        rw [hc i i₀, h1]
  calc _ ≤ #(({(fun _ => 0), (fun _ => 1)} : Finset (Vec n)) ×ˢ
          (univ : Finset (Fin κ → Vec n))) := card_le_card hsub
    _ = #({(fun _ => 0), (fun _ => 1)} : Finset (Vec n)) * (2 ^ n) ^ κ := by
        rw [card_product, card_univ, GL.card_seeds]
    _ ≤ 2 * (2 ^ n) ^ κ := Nat.mul_le_mul_right _ card_le_two

/-- For a constant test `T` and an injective `f`, every inverter built from `T` inverts `f` on
at most `2 * (2 ^ n) ^ κ` pairs. -/
theorem const_test_fails {f : Vec n → Vec n} (hf : Function.Injective f) (b : Bool)
    (k : Fin m) (c : Bool) (u₀ : Fin m → Bool) :
    #{p : Vec n × (Fin κ → Vec n) |
        ∃ z ∈ GL.inverter (testPredictor f (fun _ => b) k c u₀) (f p.1) p.2, f z = f p.1} ≤
      2 * (2 ^ n) ^ κ := by
  rw [card_inverts_eq_card_mem hf, testPredictor_const]
  exact const_predictor_fails f _

/-- **The hypotheses of the contrapositive are satisfiable.** For every permutation `f`, a
constant test `T` and every `t ≥ 5` there is `κ` for which the hypotheses `hκ` and `hinv` of
`gap_lt_of_inverter_fails` hold. (Its conclusion is then true for the plain reason that a
constant test has gap `0`.) -/
example (f : Vec n → Vec n) (hf : Function.Bijective f) (b : Bool) (t : ℕ) (ht : 5 ≤ t) :
    ∃ κ : ℕ, 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2 ∧
      ∀ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
        2 * #{p : Vec n × (Fin κ → Vec n) |
          ∃ z ∈ GL.inverter (testPredictor f (fun _ => b) k c u₀) (f p.1) p.2, f z = f p.1} <
            t * (2 ^ n) ^ κ := by
  obtain ⟨κ, hκ⟩ := GL.exists_k_large (2 * (n * 4 ^ n)) (t ^ 2) (pow_pos (by omega) 2)
  refine ⟨κ, hκ.le, fun k c u₀ => ?_⟩
  have h := const_test_fails (κ := κ) hf.injective b k c u₀
  have hpos : 0 < (2 ^ n) ^ κ := by positivity
  have h5 : 5 * (2 ^ n) ^ κ ≤ t * (2 ^ n) ^ κ := Nat.mul_le_mul_right _ ht
  omega

/-! ## Stretch: an unbounded test always distinguishes -/

/-- The test "is `u` an output of the generator?". It is not efficiently computable in
general: it searches all `4 ^ n` seeds. -/
def imageTest (f : Vec n → Vec n) (m : ℕ) (u : Fin m → Bool) : Bool :=
  decide (∃ z : Vec n × Vec n, gen f m z = u)

/-- The generator has at most `4 ^ n` outputs, whatever the number `m` of output bits. -/
theorem card_imageTest_le (f : Vec n → Vec n) (m : ℕ) :
    #{u : Fin m → Bool | imageTest f m u = true} ≤ 4 ^ n := by
  have hsub : ({u : Fin m → Bool | imageTest f m u = true} : Finset (Fin m → Bool)) ⊆
      univ.image (gen f m) := by
    intro u hu
    obtain ⟨z, hz⟩ := of_decide_eq_true (mem_filter.mp hu).2
    exact mem_image.mpr ⟨z, mem_univ _, hz⟩
  calc #{u : Fin m → Bool | imageTest f m u = true}
      ≤ #(univ.image (gen f m)) := card_le_card hsub
    _ ≤ #(univ : Finset (Vec n × Vec n)) := card_image_le
    _ = 4 ^ n := by rw [card_univ, card_seed]

/-- With more output bits than seed bits (`2 * n < m`), the outputs of the generator are fewer
than the `2 ^ m` strings of length `m`: `4 ^ n < 2 ^ m`. -/
theorem card_image_gen_lt (f : Vec n → Vec n) (hmn : 2 * n < m) :
    #(univ.image (gen f m)) < 2 ^ m :=
  calc #(univ.image (gen f m)) ≤ #(univ : Finset (Vec n × Vec n)) := card_image_le
    _ = 2 ^ (2 * n) := by rw [card_univ, card_seed, pow_mul]; norm_num
    _ < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hmn

/-- **Stretch.** If the generator outputs more bits than the seed has (`2 * n < m`), the test
"is the string an output of the generator?" tells its output from uniform with gap at least
`4 ^ n * 2 ^ (m - 1)`, half of the largest possible value `4 ^ n * 2 ^ m`. This holds for every
function `f`: a computationally unbounded test always distinguishes. -/
theorem gap_imageTest (f : Vec n → Vec n) (hmn : 2 * n < m) :
    ((4 ^ n * 2 ^ (m - 1) : ℕ) : ℤ) ≤
      |(#{z : Vec n × Vec n | imageTest f m (gen f m z) = true} : ℤ) * 2 ^ m -
        #{u : Fin m → Bool | imageTest f m u = true} * 4 ^ n| := by
  have hA : #{z : Vec n × Vec n | imageTest f m (gen f m z) = true} = 4 ^ n := by
    have hall : ({z : Vec n × Vec n | imageTest f m (gen f m z) = true} :
        Finset (Vec n × Vec n)) = univ :=
      filter_true_of_mem fun z _ => decide_eq_true ⟨z, rfl⟩
    rw [hall, card_univ, card_seed]
  have hU := card_imageTest_le f m
  have h4 : 4 ^ n ≤ 2 ^ (m - 1) :=
    calc 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  have h5 : #{u : Fin m → Bool | imageTest f m u = true} * 4 ^ n + 4 ^ n * 2 ^ (m - 1) ≤
      4 ^ n * 2 ^ m :=
    calc #{u : Fin m → Bool | imageTest f m u = true} * 4 ^ n + 4 ^ n * 2 ^ (m - 1)
        ≤ 2 ^ (m - 1) * 4 ^ n + 4 ^ n * 2 ^ (m - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (hU.trans h4)) _
      _ = 4 ^ n * 2 ^ m := by rw [h2]; ring
  have h6 : ((#{u : Fin m → Bool | imageTest f m u = true} * 4 ^ n + 4 ^ n * 2 ^ (m - 1) : ℕ) : ℤ)
      ≤ ((4 ^ n * 2 ^ m : ℕ) : ℤ) := by exact_mod_cast h5
  rw [hA]
  refine le_trans ?_ (le_abs_self _)
  push_cast at h6 ⊢
  linarith

/-- **An unbounded test yields an inverter for every permutation.** For a permutation `f`, more
output bits than seed bits (`2 * n < m`) and `0 < t` with `2 * m * t ≤ 2 ^ n` (for instance
`n = 5`, `m = 11`, `t = 1`), the hypotheses of `distinguisher_gives_inverter` hold for the test
`imageTest f m`, so the inverter built from it inverts `f` on a `t / 2 ^ (n + 1)` fraction of
the pairs. This is no surprise, since every permutation can be inverted by exhaustive search;
it shows that the reduction says something about pseudorandomness only for tests and inverters
of bounded complexity, a notion that is not formalized here. -/
theorem unbounded_test_inverts (f : Vec n → Vec n) (hf : Function.Bijective f)
    (hmn : 2 * n < m) (t : ℕ) (ht : 0 < t) (hmt : 2 * m * t ≤ 2 ^ n)
    (hκ : 2 * (n * 4 ^ n) ≤ (2 ^ κ - 1) * t ^ 2) :
    ∃ (k : Fin m) (c : Bool) (u₀ : Fin m → Bool),
      t * (2 ^ n) ^ κ ≤
        2 * #{p : Vec n × (Fin κ → Vec n) |
          ∃ z ∈ GL.inverter (testPredictor f (imageTest f m) k c u₀) (f p.1) p.2,
            f z = f p.1} := by
  refine distinguisher_gives_inverter f hf (imageTest f m) (4 ^ n * 2 ^ (m - 1)) t (by omega) ht
    (gap_imageTest f hmn) ?_ hκ
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  rw [GL.four_pow_nat, h2]
  calc m * (2 * 2 ^ (m - 1)) * 2 ^ n * t
      = 2 ^ (m - 1) * 2 ^ n * (2 * m * t) := by ring
    _ ≤ 2 ^ (m - 1) * 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hmt
    _ = 2 ^ n * 2 ^ n * 2 ^ (m - 1) := by ring

/-- The parameters of `unbounded_test_inverts` exist: `n = 5`, `m = 11`, `t = 1`. -/
example : ∃ n m t : ℕ, 0 < t ∧ 2 * n < m ∧ 2 * m * t ≤ 2 ^ n :=
  ⟨5, 11, 1, by norm_num, by norm_num, by norm_num⟩

end PvsNP.BMY
