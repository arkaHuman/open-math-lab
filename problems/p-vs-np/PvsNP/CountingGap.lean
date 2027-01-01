import PvsNP.CircuitSimulation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From counting at a fixed size to a decidable language

For each input length we enumerate truth tables, selecting the first one
missed by every circuit of size at most ⌊(2^n - 1)/(2n + 1)⌋. The enumeration
itself is executable. There is no polynomial running time claim for it.

The extra bit per gate in the counting estimate pays for taking the union
over gate counts, so no padding convention about the output wire is needed.
The resulting language defeats each polynomial size bound at *every*
sufficiently large input length. Its membership in NP is not established.
-/

namespace PvsNP.CountingGap
open Filter
open scoped Topology

abbrev Table (n : ℕ) := (Fin n → Bool) → Bool
abbrev Small (n s : ℕ) := Σ i : Fin (s + 1), Circuit n i.val

private theorem wire_bound (n s : ℕ) (hn : 1 ≤ n) (hs : (2 * n + 1) * s < 2 ^ n) :
    n + s ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have : 2 * s ≤ (2 * (m + 1) + 1) * s :=
    Nat.mul_le_mul_right s (by omega)
  omega

/-- Count circuits of all sizes from zero to `s`, including both endpoints. -/
theorem small_card_le (n s : ℕ) (hn : 1 ≤ n) (hs : (2 * n + 1) * s < 2 ^ n) :
    Fintype.card (Small n s) ≤ 2 ^ ((2 * n + 1) * s) := by
  have hwire := wire_bound n s hn hs
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (s + 1), (2 ^ n) ^ (2 * s) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : i.val ≤ s := by omega
      simp only [Circuit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      calc
        _ = (n + i.val) ^ (2 * i.val) := by rw [pow_mul, sq]
        _ ≤ (2 ^ n) ^ (2 * i.val) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 ^ n) ^ (2 * s) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (s + 1) * (2 ^ n) ^ (2 * s) := by simp
    _ ≤ 2 ^ s * (2 ^ n) ^ (2 * s) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ ((2 * n + 1) * s) := by
      rw [← pow_mul, ← pow_add]
      ring_nf

theorem exists_missed_table (n s : ℕ) (hn : 1 ≤ n) (hs : (2 * n + 1) * s < 2 ^ n) :
    ∃ f : Table n, ∀ i : Fin (s + 1), ∀ C : Circuit n i.val, C.eval ≠ f := by
  by_contra! h
  let E : Small n s → Table n := fun c => c.2.eval
  have surj : Function.Surjective E := by
    intro f
    obtain ⟨i, C, hC⟩ := h f
    exact ⟨⟨i, C⟩, hC⟩
  have hcard := (Fintype.card_le_of_surjective E surj).trans (small_card_le n s hn hs)
  simp only [Table, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hs).not_ge hcard

/-- Truth tables in a fixed order, determined recursively by their two restrictions. -/
def tables : (n : ℕ) → List (Table n)
  | 0 => [fun _ => false, fun _ => true]
  | n + 1 => (tables n).flatMap fun a => (tables n).map fun b x =>
      if x 0 then b (Fin.tail x) else a (Fin.tail x)

theorem mem_tables (n : ℕ) (f : Table n) : f ∈ tables n := by
  induction n with
  | zero =>
    let x : Fin 0 → Bool := Fin.elim0
    have h : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
    rw [h]
    cases f x <;> simp [tables]
  | succ n ih =>
    let a : Table n := fun y => f (Fin.cons false y)
    let b : Table n := fun y => f (Fin.cons true y)
    rw [tables]
    refine List.mem_flatMap.mpr ⟨a, ih a, List.mem_map.mpr ⟨b, ih b, ?_⟩⟩
    funext x
    have h := Fin.cons_self_tail x
    cases hx : x 0 <;> simp [hx, a, b] at h ⊢ <;> rw [h]

def avoids (n s : ℕ) (f : Table n) : Bool :=
  decide (∀ i : Fin (s + 1), ∀ C : Circuit n i.val, C.eval ≠ f)

/-- The default is unreachable under the hypothesis of `hard_spec`. -/
def hard (n s : ℕ) : Table n :=
  ((tables n).find? (avoids n s)).getD (fun _ => false)

theorem hard_spec (n s : ℕ) (hn : 1 ≤ n) (hs : (2 * n + 1) * s < 2 ^ n) :
    ∀ t ≤ s, ∀ C : Circuit n t, C.eval ≠ hard n s := by
  obtain ⟨f, hf⟩ := exists_missed_table n s hn hs
  have hex : avoids n s f = true := decide_eq_true hf
  unfold hard
  cases h : (tables n).find? (avoids n s) with
  | none => exact False.elim (List.find?_eq_none.mp h f (mem_tables n f) hex)
  | some g =>
    have hfound : avoids n s g = true := List.find?_some h
    unfold avoids at hfound
    have hg : ∀ i : Fin (s + 1), ∀ C : Circuit n i.val, C.eval ≠ g :=
      of_decide_eq_true hfound
    intro t ht C
    exact hg ⟨t, by omega⟩ C

def budget (n : ℕ) : ℕ := (2 ^ n - 1) / (2 * n + 1)

theorem budget_spec (n : ℕ) : (2 * n + 1) * budget n < 2 ^ n := by
  rw [mul_comm]
  have h : budget n * (2 * n + 1) ≤ 2 ^ n - 1 := Nat.div_mul_le_self _ _
  have : 0 < 2 ^ n := by positivity
  omega

/-- A single decision procedure on words. Its search is extremely expensive. -/
def hardBit (w : Word) : Bool := hard w.length (budget w.length) w.get

def hardLanguage : Lang := {w | hardBit w = true}

instance : DecidablePred (· ∈ hardLanguage) := fun w => inferInstanceAs (Decidable (hardBit w = true))

private theorem hard_congr {n m : ℕ} (h : n = m) (x : Fin n → Bool) (y : Fin m → Bool)
    (hxy : ∀ i, x i = y (i.cast h)) : hard n (budget n) x = hard m (budget m) y := by
  subst m
  rw [show x = y from funext hxy]

@[simp] theorem hardBit_ofFn {n : ℕ} (x : Fin n → Bool) :
    hardBit (List.ofFn x) = hard n (budget n) x :=
  hard_congr List.length_ofFn _ _ (List.get_ofFn x)

theorem finite_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∀ t ≤ budget n, ∀ C : Circuit n t,
      ¬ ∀ x, (List.ofFn x ∈ hardLanguage ↔ C.eval x = true) := by
  intro t ht C hC
  apply hard_spec n (budget n) hn (budget_spec n) t ht C
  funext x
  have hx := hC x
  change (hardBit (List.ofFn x) = true ↔ _) at hx
  rw [hardBit_ofFn] at hx
  exact Bool.eq_iff_iff.mpr hx.symm

theorem polynomial_div_pow_tendsto_zero (p : Polynomial ℕ) :
    Tendsto (fun n : ℕ => (↑(p.eval n) : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Nat.cast_add, add_div, zero_add] using hp.add hq
  | monomial n a =>
    have h := (tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1 : ℝ) < 2)).const_mul
      (a : ℝ)
    simpa only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow, mul_div_assoc, mul_zero]
      using h

theorem polynomial_lt_pow (p : Polynomial ℕ) : ∀ᶠ n in atTop, p.eval n < 2 ^ n := by
  have h := (polynomial_div_pow_tendsto_zero p).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h] with n hn
  have hn' := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
  exact_mod_cast hn'

theorem eventually_le_budget (p : Polynomial ℕ) : ∀ᶠ n in atTop, p.eval n ≤ budget n := by
  filter_upwards [polynomial_lt_pow (p * (2 * Polynomial.X + 1))] with n hn
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one] at hn
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * n + 1)).mpr (by omega)

theorem eventually_no_poly_circuits (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, ∀ s ≤ p.eval n, ∀ C : Circuit n s,
      ¬ ∀ x, (List.ofFn x ∈ hardLanguage ↔ C.eval x = true) := by
  filter_upwards [eventually_ge_atTop 1, eventually_le_budget p] with n hn hp
  exact fun s hs => finite_lower_bound n hn s (hs.trans hp)

theorem no_poly_circuits (p : Polynomial ℕ) :
    ∃ n, ∀ s ≤ p.eval n, ∀ C : Circuit n s,
      ¬ ∀ x, (List.ofFn x ∈ hardLanguage ↔ C.eval x = true) :=
  (eventually_no_poly_circuits p).exists

/-!
## The tradeoff when only some inputs are used

Restrict to m = (2n+1)s+1 fixed inputs and specify a
word of m output bits missed by every circuit. When s is a fixed polynomial,
m is polynomial too. Expressing the chosen word via a three-block formula
eliminates the need to describe an exponentially long truth table. The
formula still has a universal block, and the resulting language depends
on the polynomial.
-/
namespace Sample

def count (n s : ℕ) : ℕ := (2 * n + 1) * s + 1

abbrev Code (n s : ℕ) := Fin (2 ^ count n s)

def bits {m : ℕ} (i : Fin (2 ^ m)) : Fin m → Bool :=
  fun j => i.val.testBit j.val

theorem bits_injective (m : ℕ) : Function.Injective (bits (m := m)) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun hab ⟨i, hi⟩
  · have h := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le h),
      Nat.testBit_eq_false_of_lt (b.isLt.trans_le h)]

def point (n : ℕ) {m : ℕ} (i : Fin m) : Fin n → Bool :=
  fun j => i.val.testBit j.val

theorem point_injective (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Function.Injective (point n (m := m)) := by
  intro a b hab
  have hh := bits_injective n (a₁ := ⟨a.val, a.isLt.trans_le hm⟩)
    (a₂ := ⟨b.val, b.isLt.trans_le hm⟩) hab
  exact Fin.ext (congrArg (@Fin.val (2 ^ n)) hh)

variable {n s : ℕ}

/-- A circuit realizes this labeling on the sample. -/
def Matches (c : Small n s) (f : Code n s) : Prop :=
  ∀ i : Fin (count n s), c.2.eval (point n i) = bits f i

instance (c : Small n s) (f : Code n s) : Decidable (Matches c f) := by
  unfold Matches
  infer_instance

def Missed (f : Code n s) : Prop := ∀ c : Small n s, ¬ Matches c f

instance (f : Code n s) : Decidable (Missed f) := by
  unfold Missed
  infer_instance

theorem exists_missed (hn : 1 ≤ n) (hs : count n s ≤ 2 ^ n) :
    ∃ f : Code n s, Missed f := by
  by_contra h
  simp only [Missed, not_exists, not_forall, not_not] at h
  choose c hc using h
  have hinj : Function.Injective c := by
    intro f g he
    apply bits_injective
    funext i
    rw [← hc f i, ← hc g i, he]
  have hle := (Fintype.card_le_of_injective c hinj).trans (small_card_le n s hn hs)
  rw [Fintype.card_fin] at hle
  exact (Nat.pow_lt_pow_right (by decide : (1 : ℕ) < 2)
    (Nat.lt_succ_self ((2 * n + 1) * s))).not_ge hle

/-- Select the numerically first omitted bit string. -/
def first (n s : ℕ) : Code n s :=
  if h : ∃ f : Code n s, Missed f then Fin.find Missed h else ⟨0, by positivity⟩

theorem first_missed (hn : 1 ≤ n) (hs : count n s ≤ 2 ^ n) : Missed (first n s) := by
  rw [first, dite_eq_left (exists_missed hn hs)]
  exact Fin.find_spec _

def trivial (n s : ℕ) : Small n s := ⟨⟨0, by omega⟩, Fin.elim0⟩

/-- This formula tests the choice without calling the search procedure.
The universal player challenges either that f is missed or that some
earlier code is realized. In the second case d supplies the circuit. -/
theorem first_iff (hn : 1 ≤ n) (hs : count n s ≤ 2 ^ n) (f : Code n s) :
    f = first n s ↔ ∀ (c : Small n s) (g : Code n s), ∃ d : Small n s,
      ¬ Matches c f ∧ (g < f → Matches d g) := by
  rw [first, dite_eq_left (exists_missed hn hs)]
  let h := exists_missed hn hs
  constructor
  · rintro rfl c g
    by_cases hg : g < Fin.find Missed h
    · have hreal := Fin.find_min h hg
      simp only [Missed, not_forall, not_not] at hreal
      obtain ⟨d, hd⟩ := hreal
      exact ⟨d, Fin.find_spec h c, fun _ => hd⟩
    · exact ⟨c, Fin.find_spec h c, fun hlt => False.elim (hg hlt)⟩
  · intro H
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨d, _, hd⟩ := H (trivial n s) (Fin.find Missed h)
      exact Fin.find_spec h d (hd hlt)
    · by_contra! hlt
      exact Fin.find_min h hlt (fun c => (H c f).choose_spec.1)

def answer (f : Code n s) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin (count n s), point n i = x ∧ bits f i = true)

theorem answer_point (hs : count n s ≤ 2 ^ n) (f : Code n s) (j : Fin (count n s)) :
    answer f (point n j) = bits f j := by
  apply Bool.eq_iff_iff.mpr
  rw [answer, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [point_injective n _ hs hi] at h
  · exact fun h => ⟨j, rfl, h⟩

/-- Both possible answers admit the same three quantifier blocks. The
matrix checks a list of sample points and evaluations of two circuits. -/
theorem answer_iff (hn : 1 ≤ n) (hs : count n s ≤ 2 ^ n) (x : Fin n → Bool) (b : Bool) :
    answer (first n s) x = b ↔
      ∃ f : Code n s, ∀ (c : Small n s) (g : Code n s), ∃ d : Small n s,
        answer f x = b ∧ ¬ Matches c f ∧ (g < f → Matches d g) := by
  constructor
  · intro h
    refine ⟨first n s, fun c g => ?_⟩
    obtain ⟨d, hd⟩ := (first_iff hn hs _).mp rfl c g
    exact ⟨d, h, hd⟩
  · rintro ⟨f, hf⟩
    have h : f = first n s := (first_iff hn hs f).mpr fun c g =>
      ⟨_, (hf c g).choose_spec.2⟩
    rw [← h]
    exact (hf (trivial n s) f).choose_spec.1

def language (u : ℕ → ℕ) : Lang :=
  {w | answer (first w.length (u w.length)) w.get = true}

private theorem answer_congr (u : ℕ → ℕ) {n m : ℕ} (h : n = m)
    (x : Fin n → Bool) (y : Fin m → Bool) (hxy : ∀ i, x i = y (i.cast h)) :
    answer (first n (u n)) x = answer (first m (u m)) y := by
  subst m
  rw [show x = y from funext hxy]

theorem mem_language (u : ℕ → ℕ) (x : Fin n → Bool) :
    List.ofFn x ∈ language u ↔ answer (first n (u n)) x = true := by
  exact iff_of_eq (congrArg (· = true) (answer_congr u List.length_ofFn _ _ (List.get_ofFn x)))

theorem lower (u : ℕ → ℕ) (hn : 1 ≤ n) (hu : count n (u n) ≤ 2 ^ n) :
    ∀ t ≤ u n, ∀ C : Circuit n t, ¬ ∀ x, (List.ofFn x ∈ language u ↔ C.eval x = true) := by
  intro t ht C h
  apply first_missed hn hu ⟨⟨t, by omega⟩, C⟩
  intro i
  have he := (mem_language u (point n i)).symm.trans (h _)
  rw [answer_point hu] at he
  exact Bool.eq_iff_iff.mpr he.symm

theorem fixed_polynomial_lower (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, ∀ t ≤ p.eval n, ∀ C : Circuit n t,
      ¬ ∀ x, (List.ofFn x ∈ language (fun i => p.eval i) ↔ C.eval x = true) := by
  filter_upwards [eventually_ge_atTop 1, eventually_le_budget p] with n hn hp
  apply lower _ hn
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) (budget_spec n)

open Simulation

private theorem cost_eq (C : Circuit n s) (y : Bits n) :
    Cost C (n * 5 + 1) (fun x => decide (x = y)) := by
  suffices ∀ S : Finset (Fin n), Cost C (S.card * 5 + 1)
      (fun x => decide (∀ i ∈ S, x i = y i)) by
    simpa [funext_iff] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using cost_const C true
  | @insert i S hi ih =>
    have H := (avail_input C i).free
    rw [Finset.card_insert_of_notMem hi]
    cases e : y i
    · have h := H.mux (cost_const C false) ih
      convert h.weaken (b := (S.card + 1) * 5 + 1) (by omega) using 1
      funext x
      cases ex : x i <;> simp [ex, e]
    · have h := H.mux ih (cost_const C false)
      convert h.weaken (b := (S.card + 1) * 5 + 1) (by omega) using 1
      funext x
      cases ex : x i <;> simp [ex, e]

/-- Repair a signal on any prescribed set of exceptions by hardwiring
the desired outputs at those inputs. -/
theorem patch {C : Circuit n s} {b : ℕ} {f : Signal n} (hf : Cost C b f)
    (S : Finset (Bits n)) (g : Signal n) :
    Cost C (S.card * (15 * n + 8) + b) (fun x => if x ∈ S then g x else f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert y S hy ih =>
    have h := (cost_eq C y).mux (cost_const C (g y)) ih
    rw [Finset.card_insert_of_notMem hy, Nat.add_mul, one_mul]
    convert h.weaken (b := S.card * (15 * n + 8) + (15 * n + 8) + b) (by omega) using 1
    funext x
    by_cases he : x = y <;> simp [he]

/-- A direct upper bound for any finite set of accepting inputs. -/
theorem sparse_upper (S : Finset (Bits n)) :
    ∃ t ≤ S.card * (15 * n + 8) + 2, ∃ C : Circuit n t,
      ∀ x, (x ∈ S ↔ C.eval x = true) := by
  let C : Circuit n 0 := Fin.elim0
  have hc : Cost C (S.card * (15 * n + 8)) (fun x => decide (x ∈ S)) := by
    simpa using patch (avail_false C).free S (fun _ => true)
  obtain ⟨k, hk, D, _, hd⟩ := hc C (Extends.refl C)
  obtain ⟨E, hE⟩ := finish hd
  exact ⟨_, by omega, E, by simp [hE]⟩

/-- The labeling itself is advice. Hardwire a comparison against each
input where the chosen label is true. -/
theorem upper (u : ℕ → ℕ) (n : ℕ) :
    ∃ t ≤ count n (u n) * (15 * n + 8) + 2, ∃ C : Circuit n t,
      ∀ x, (List.ofFn x ∈ language u ↔ C.eval x = true) := by
  let f := first n (u n)
  let A := Finset.univ.filter (fun i : Fin (count n (u n)) => bits f i = true)
  let S := A.image (point n)
  have hcard : S.card ≤ count n (u n) := by
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  obtain ⟨t, ht, C, hC⟩ := sparse_upper S
  refine ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _),
    C, fun x => ?_⟩
  rw [mem_language, ← hC]
  simp [S, A, f, answer, and_comm]

theorem poly_of_count (u : ℕ → ℕ) (p : Polynomial ℕ) (hp : ∀ n, count n (u n) ≤ p.eval n) :
    HasPolyCircuits (language u) := by
  refine ⟨p * (15 * Polynomial.X + 8) + 2, fun n => ?_⟩
  obtain ⟨t, ht, C, hC⟩ := upper u n
  refine ⟨t, ht.trans ?_, C, hC⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp n)) _

/-- Exactly when this construction uses polynomially many sample bits,
the resulting language has polynomial circuits. The hypothesis ensures
the sample points are distinct at positive input lengths. -/
theorem poly_iff_count (u : ℕ → ℕ) (hu : ∀ n ≥ 1, count n (u n) ≤ 2 ^ n) :
    HasPolyCircuits (language u) ↔ ∃ p : Polynomial ℕ, ∀ n, count n (u n) ≤ p.eval n := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(2 * Polynomial.X + 1) * q + 1 + Polynomial.C (count 0 (u 0)), fun n => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_C]
    by_cases hn : 1 ≤ n
    · obtain ⟨t, ht, C, hC⟩ := hq n
      have hlt : u n < t := lt_of_not_ge (fun h => lower u hn (hu n hn) t h C hC)
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hlt.le.trans ht)) 1).trans
        (Nat.le_add_right _ _)
    · rw [show n = 0 by omega]
      exact Nat.le_add_left _ _
  · rintro ⟨p, hp⟩
    exact poly_of_count u p hp

/-- The same language lower bounded against the fixed polynomial p above
actually has circuits of size ((2n+1)p(n)+1)(15n+8)+2. Thus the hard
languages for different p cannot be combined by swapping quantifiers. -/
theorem fixed_polynomial_upper (p : Polynomial ℕ) :
    HasPolyCircuits (language (fun i => p.eval i)) := by
  apply poly_of_count _ ((2 * Polynomial.X + 1) * p + 1)
  intro n
  simp [count]

/-- Using the full budget defeats all polynomial circuits. -/
theorem no_poly_at_budget : ¬ HasPolyCircuits (language budget) := by
  rintro ⟨p, hp⟩
  obtain ⟨n, hn, hb⟩ := ((eventually_ge_atTop 1).and (eventually_le_budget p)).exists
  obtain ⟨t, ht, C, hC⟩ := hp n
  exact lower budget hn (budget_spec n) t (ht.trans hb) C hC

/-- At this budget the first existential block in `answer_iff` is too
long for a polynomial witness bound. This does not rule out other verifiers. -/
theorem no_poly_width : ¬ ∃ p : Polynomial ℕ, ∀ n, count n (budget n) ≤ p.eval n :=
  fun h => no_poly_at_budget ((poly_iff_count budget (fun n _ => budget_spec n)).mpr h)

end Sample

end PvsNP.CountingGap
