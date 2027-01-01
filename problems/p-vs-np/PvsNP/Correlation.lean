import PvsNP.CountingGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Small correlation against *all* circuits within a size bound

The exponential moment argument sums exactly over finite truth tables.
Every polynomial-size circuit agrees with the resulting decidable language
on a fraction within 1/(2q(n)) of one half for all large n, for each
polynomial q with positive values. The exhaustive search has no polynomial
runtime bound, and no NP verifier for this language is obtained.
-/

namespace PvsNP.Correlation
open CountingGap Filter

section Moments

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- Agreements minus disagreements, without normalization. -/
def score (f g : α → Bool) : ℤ := ∑ x, if f x = g x then 1 else -1

theorem score_eq (f g : α → Bool) :
    score f g = 2 * ((Finset.univ.filter fun x => f x = g x).card : ℤ) - Fintype.card α := by
  calc
    _ = ∑ x, (2 * (if f x = g x then 1 else 0 : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split <;> norm_num
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp

variable [DecidableEq α]

/-- Truth-table entries are independent signs when summing over all tables. -/
theorem moment (g : α → Bool) (t : ℝ) :
    ∑ f : α → Bool, Real.exp (t * score f g) = (2 * Real.cosh t) ^ Fintype.card α := by
  let w := fun x b => Real.exp (t * ((if b = g x then 1 else -1 : ℤ) : ℝ))
  calc
    _ = ∑ f : α → Bool, ∏ x, w x (f x) := by
      simp only [score, Int.cast_sum, Finset.mul_sum, Real.exp_sum, w]
    _ = ∏ x, ∑ b, w x b := (Fintype.prod_sum (κ := fun _ : α => Bool) w).symm
    _ = ∏ _ : α, 2 * Real.cosh t := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool, Real.cosh_eq]
      cases h : g x <;> simp [w, h] <;> ring
    _ = _ := by simp

private noncomputable def weight (t : ℝ) (f g : α → Bool) :=
  Real.exp (t * score f g) + Real.exp (-t * score f g)

private theorem weight_upper (g : α → Bool) (t : ℝ) :
    ∑ f : α → Bool, weight t f g ≤
      2 * ((2 : ℝ) ^ Fintype.card α * Real.exp (Fintype.card α * (t^2 / 2))) := by
  unfold weight
  rw [Finset.sum_add_distrib, moment, moment, Real.cosh_neg, ← two_mul, Real.exp_natCast_mul,
    ← mul_pow]
  gcongr
  exact Real.cosh_le_exp_half_sq _

omit [DecidableEq α] in
private theorem weight_lower {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {f g : α → Bool}
    (h : d ≤ (score f g).natAbs) : Real.exp (t * d) ≤ weight t f g := by
  have h' : (d : ℝ) ≤ |(score f g : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  unfold weight
  rw [abs_eq_max_neg, le_max_iff] at h'
  rcases h' with h' | h'
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' ht)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [neg_mul, ← mul_neg]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' ht)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem threshold {N L d : ℕ} (hn : 0 < N)
    (hd : 2 * N * (L + 1) < d ^ 2) :
    let t := (d : ℝ) / N
    (2 : ℝ) ^ L * 2 * Real.exp (N * (t^2 / 2)) < Real.exp (t * d) := by
  intro t
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  have hd' : (2 : ℝ) * N * (L + 1) < d ^ 2 := by exact_mod_cast hd
  have htwo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 ^ L * Real.exp 1 * Real.exp (N * (t^2 / 2)) := by gcongr
    _ = Real.exp (L + 1 + N * (t^2 / 2)) := by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add, ← Real.exp_add]
    _ < _ := by
      rw [Real.exp_lt_exp]
      dsimp [t]
      field_simp
      nlinarith

/-- A two-sided union bound for any family indexed by at most 2^L elements.
All scores are unnormalized integers and the search criterion is decidable. -/
theorem exists_low [Nonempty α] (G : ι → α → Bool) {L d : ℕ}
    (hcard : Fintype.card ι ≤ 2 ^ L)
    (hd : 2 * Fintype.card α * (L + 1) < d ^ 2) :
    ∃ f : α → Bool, ∀ i, (score f (G i)).natAbs < d := by
  let N := Fintype.card α
  let t := (d : ℝ) / N
  let M := Real.exp (N * (t^2 / 2))
  have ht : 0 ≤ t := by unfold t; positivity
  have hm : 0 < M := Real.exp_pos _
  by_contra! h
  have hin : ∀ f : α → Bool, Real.exp (t * d) ≤ ∑ i, weight t f (G i) := by
    intro f
    obtain ⟨i, hi⟩ := h f
    exact (weight_lower ht hi).trans (Finset.single_le_sum
      (f := fun j => weight t f (G j)) (fun _ _ => by unfold weight; positivity)
      (Finset.mem_univ i))
  have hc : (Fintype.card ι : ℝ) ≤ 2 ^ L := by exact_mod_cast hcard
  have hth : (2 : ℝ) ^ L * 2 * M < Real.exp (t * d) :=
    threshold Fintype.card_pos hd
  refine (lt_irrefl ((2 : ℝ) ^ N * Real.exp (t * d))) ?_
  calc
    _ = ∑ _f : α → Bool, Real.exp (t * d) := by
      simp [N]
    _ ≤ ∑ f : α → Bool, ∑ i, weight t f (G i) :=
      Finset.sum_le_sum fun f _ => hin f
    _ = ∑ i, ∑ f : α → Bool, weight t f (G i) := Finset.sum_comm
    _ ≤ ∑ _i : ι, 2 * ((2 : ℝ) ^ N * M) :=
      Finset.sum_le_sum fun i _ => weight_upper (G i) t
    _ = (2 : ℝ) ^ N * (Fintype.card ι * 2 * M) := by simp; ring
    _ ≤ (2 : ℝ) ^ N * (2 ^ L * 2 * M) := by gcongr
    _ < _ := mul_lt_mul_of_pos_left hth (by positivity)

end Moments

/-- The same table defeats every circuit, including every smaller gate count. -/
theorem exists_low_circuit (n s d : ℕ) (hn : 1 ≤ n) (hs : (2 * n + 1) * s < 2^n)
    (hd : 2 * 2^n * ((2*n + 1) * s + 1) < d^2) :
    ∃ f : Table n, ∀ c : Small n s, (score f c.2.eval).natAbs < d := by
  apply exists_low (fun c : Small n s => c.2.eval) (small_card_le n s hn hs)
  simpa using hd

/-- Gate count and allowed absolute score for the explicit family. -/
def size (n : ℕ) := (2 ^ n.sqrt - 1) / (2 * n + 1)
def tolerance (n : ℕ) := 2 ^ ((n + n.sqrt + 3) / 2)

private theorem size_lt (n : ℕ) : (2 * n + 1) * size n < 2 ^ n.sqrt := by
  have hm : size n * (2 * n + 1) ≤ 2 ^ n.sqrt - 1 := Nat.div_mul_le_self _ _
  have hp : 0 < 2 ^ n.sqrt := by positivity
  rw [mul_comm]
  omega

theorem tolerance_bound (n : ℕ) :
    2 * 2^n * ((2*n + 1) * size n + 1) < tolerance n ^ 2 := by
  calc
    _ ≤ 2 * 2^n * 2^n.sqrt := Nat.mul_le_mul_left _ (size_lt n)
    _ = 2 ^ (n + 1 + n.sqrt) := by rw [pow_add, pow_succ]; ring
    _ < tolerance n ^ 2 := by
      rw [tolerance, ← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

def passes (n : ℕ) (f : Table n) : Bool :=
  decide (∀ c : Small n (size n), (score f c.2.eval).natAbs < tolerance n)

/-- First acceptable truth table in the explicit enumeration. -/
def chosen (n : ℕ) : Table n :=
  ((tables n).find? (passes n)).getD (fun _ => false)

theorem chosen_spec (n : ℕ) (hn : 1 ≤ n) :
    ∀ t ≤ size n, ∀ C : Circuit n t, (score (chosen n) C.eval).natAbs < tolerance n := by
  have hs := (size_lt n).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_self n))
  obtain ⟨f, hf⟩ := exists_low_circuit n (size n) (tolerance n) hn hs (tolerance_bound n)
  unfold chosen
  cases h : (tables n).find? (passes n) with
  | none =>
    have hex : passes n f = true := decide_eq_true hf
    exact False.elim (List.find?_eq_none.mp h f (mem_tables n f) hex)
  | some g =>
    have hg : passes n g = true := List.find?_some h
    unfold passes at hg
    intro t ht C
    exact of_decide_eq_true hg ⟨⟨t, by omega⟩, C⟩

def bit (x : Word) : Bool := chosen x.length x.get
def language : Lang := {x | bit x = true}

instance : DecidablePred (· ∈ language) := fun x => inferInstanceAs (Decidable (bit x = true))

private theorem chosen_congr {n m : ℕ} (h : n = m) (x : Fin n → Bool) (y : Fin m → Bool)
    (hxy : ∀ i, x i = y (i.cast h)) : chosen n x = chosen m y := by
  subst m
  rw [show x = y from funext hxy]

@[simp] theorem bit_ofFn {n : ℕ} (x : Fin n → Bool) : bit (List.ofFn x) = chosen n x :=
  chosen_congr List.length_ofFn _ _ (List.get_ofFn x)

private theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial i c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem eventually_lt_sqrt_pow (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, p.eval n < 2 ^ n.sqrt := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (polynomial_lt_pow (p.comp ((Polynomial.X + 1)^2)))
  filter_upwards [eventually_ge_atTop (a * a)] with n hn
  have h := ha n.sqrt (Nat.le_sqrt.mpr hn)
  simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at h
  exact lt_of_le_of_lt (eval_mono p (Nat.lt_succ_sqrt' n).le) h

theorem eventually_le_size (p : Polynomial ℕ) : ∀ᶠ n in atTop, p.eval n ≤ size n := by
  filter_upwards [eventually_lt_sqrt_pow (p * (2 * Polynomial.X + 1))] with n hn
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one] at hn
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * n + 1)).mpr (by omega)

theorem tolerance_small {n : ℕ} (hn : 16 ≤ n) :
    2 ^ n.sqrt * tolerance n ≤ 2 ^ n := by
  have h4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have h : 3 * n.sqrt + 3 ≤ n := by nlinarith [Nat.sqrt_le n]
  rw [tolerance, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For any polynomial circuit size p and any polynomial q, the absolute
correlation is eventually smaller than 1/q(n) whenever q(n) > 0. This
integer formulation also covers q(n) = 0. -/
theorem negligible (p q : Polynomial ℕ) :
    ∀ᶠ n in atTop, ∀ t ≤ p.eval n, ∀ C : Circuit n t,
      q.eval n * (score (chosen n) C.eval).natAbs < 2 ^ n := by
  filter_upwards [eventually_ge_atTop 16, eventually_le_size p, eventually_lt_sqrt_pow q]
    with n hn hp hq
  intro t ht C
  have h := chosen_spec n (by omega) t (ht.trans hp) C
  exact (Nat.mul_lt_mul_of_le_of_lt hq.le h (by positivity)).trans_le (tolerance_small hn)

/-- Number of agreements with the binary language on all n-bit inputs. -/
def agreements {n t : ℕ} (C : Circuit n t) : ℕ :=
  (Finset.univ.filter fun x => bit (List.ofFn x) = C.eval x).card

theorem negligible_agreement (p q : Polynomial ℕ) :
    ∀ᶠ n in atTop, ∀ t ≤ p.eval n, ∀ C : Circuit n t,
      q.eval n * (2 * (agreements C : ℤ) - (2 : ℤ)^n).natAbs < 2 ^ n := by
  filter_upwards [negligible p q] with n hn
  intro t ht C
  simpa [score_eq, agreements] using hn t ht C

/-- In particular every fixed language with polynomial circuits, including
every P language, has negligible correlation with this language. -/
theorem agreement_with_language {L : Lang} [DecidablePred (· ∈ L)] (h : HasPolyCircuits L)
    (q : Polynomial ℕ) :
    ∀ᶠ n in atTop, q.eval n *
      (score (chosen n) (fun x => decide (List.ofFn x ∈ L))).natAbs < 2 ^ n := by
  obtain ⟨p, hp⟩ := h
  filter_upwards [negligible p q] with n hn
  obtain ⟨t, ht, C, hC⟩ := hp n
  have he : (fun x => decide (List.ofFn x ∈ L)) = C.eval := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hC x
  rw [he]
  exact hn t ht C

theorem no_poly_circuits : ¬ HasPolyCircuits language := by
  rintro ⟨p, hp⟩
  obtain ⟨n, hn⟩ := (negligible p 1).exists
  obtain ⟨t, ht, C, hC⟩ := hp n
  have he : C.eval = chosen n := by
    funext x
    have hx := hC x
    change (bit (List.ofFn x) = true ↔ _) at hx
    rw [bit_ofFn] at hx
    exact Bool.eq_iff_iff.mpr hx.symm
  have bad := hn t ht C
  simp [he, score] at bad

theorem not_inP : ¬ InP language := fun h => no_poly_circuits (InP.hasPolyCircuits h)

end PvsNP.Correlation
