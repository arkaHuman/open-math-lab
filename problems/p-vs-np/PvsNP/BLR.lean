import Mathlib

/-!
# The Blum–Luby–Rubinfeld linearity test

Let `V = Fin n → ZMod 2` and let `f : V → ZMod 2` be an arbitrary function. The linear
functions on `V` are `lin a x = ∑ i, a i * x i` for `a : V`. The BLR test picks `x y : V`
uniformly at random and accepts iff `f x + f y = f (x + y)`.

Main results (all counting statements, so no division is needed):

* `blr_completeness`: every linear function `lin a` passes the test for all `x, y`.
* `blr_soundness`: for every `f` there is `a` with
  `#{x | f x ≠ lin a x} * 2 ^ n ≤ #{(x, y) | f x + f y ≠ f (x + y)}`.
  Dividing by `4 ^ n`: the relative distance of `f` to the nearest linear function is at most
  the rejection probability of the test (`blr_soundness_prob` states it with fractions).
* `blr_accepts_all_iff`: `f` passes the test for all pairs iff `f` is some `lin a`.
* `blr_reject_le`: the easy converse, by a union bound: for every `a`,
  `#{(x, y) | f x + f y ≠ f (x + y)} ≤ 3 * (#{x | f x ≠ lin a x} * 2 ^ n)`.
* `blr_self_correct`: if `f` disagrees with `lin a` on at most `D` points then for every `x`
  the "self-corrected" value `f (x + y) + f y` differs from `lin a x` for at most `2 * D`
  choices of `y` (local decoding of the Hadamard code).
* `blr_local_decode`: the two combined: there is `a` such that for every `x`,
  `#{y | f (x + y) + f y ≠ lin a x} * 2 ^ n ≤ 2 * #{(x, y) | f x + f y ≠ f (x + y)}`.
* `card_lin_ne_lin` and `lin_unique_of_close`: two different linear functions disagree on
  exactly half of the points, so a linear function at relative distance `< 1/4` from `f` is
  unique. Hence `blr_soundness_unique`: if fewer than a quarter of all pairs are rejected, the
  `a` of `blr_soundness` is unique.

Proof of soundness. Fourier analysis over `(ZMod 2)^n` with unnormalised integer sums.
Put `sgn 0 = 1`, `sgn 1 = -1`, `chi a x = sgn (lin a x)` and `hat f a = ∑ x, sgn (f x) * chi a x`.
Then `hat f a = 2 ^ n - 2 * #{x | f x ≠ lin a x}` (`hat_eq`). Orthogonality of the characters
(`sum_chi`) gives the inversion formula `∑ a, hat f a * chi a x = 2 ^ n * sgn (f x)`
(`inversion`), hence Parseval `∑ a, hat f a ^ 2 = 2 ^ n * 2 ^ n` (`parseval`) and the identity
`∑ a, hat f a ^ 3 = 2 ^ n * ∑ x, ∑ y, sgn (f x) * sgn (f y) * sgn (f (x + y))`
(`sum_hat_cube`).
Bounding one factor of the cube by the largest coefficient `hat f a₀` and using Parseval gives
`∑ x, ∑ y, sgn (f x) * sgn (f y) * sgn (f (x + y)) ≤ 2 ^ n * hat f a₀`. The left side equals
`4 ^ n - 2 * #rejecting pairs`, the right side `2 ^ n * (2 ^ n - 2 * distance)`.

Context and scope. Linearity testing is one ingredient of the proof of the PCP theorem (it is
used to check that a purported proof is close to a Hadamard codeword). The PCP theorem itself
is NOT formalised here, and neither is any other part of its proof. These statements are pure
finite combinatorics; by themselves they say nothing about P versus NP.
-/

namespace PvsNP.BLR

open Finset

variable {n : ℕ}

/-! ## Linear functions -/

/-- The linear function `x ↦ ∑ i, a i * x i` on `(ZMod 2)^n` with coefficient vector `a`. -/
def lin (a x : Fin n → ZMod 2) : ZMod 2 := ∑ i, a i * x i

theorem lin_add_right (a x y : Fin n → ZMod 2) : lin a (x + y) = lin a x + lin a y := by
  simp only [lin, Pi.add_apply, mul_add, sum_add_distrib]

theorem lin_add_left (a b x : Fin n → ZMod 2) : lin (a + b) x = lin a x + lin b x := by
  simp only [lin, Pi.add_apply, add_mul, sum_add_distrib]

theorem lin_comm (a x : Fin n → ZMod 2) : lin a x = lin x a := by
  simp only [lin, mul_comm]

theorem lin_zero_left (x : Fin n → ZMod 2) : lin 0 x = 0 := by
  simp [lin]

theorem lin_single (a : Fin n → ZMod 2) (j : Fin n) : lin a (Pi.single j 1) = a j := by
  simp [lin, Pi.single_apply]

/-- In characteristic two, `x + y = 0` iff `x = y`. -/
theorem add_eq_zero_iff_eq (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    exact CharTwo.add_eq_zero.mp (congrFun h i)
  · rintro rfl
    funext i
    exact CharTwo.add_self_eq_zero _

/-- **Completeness of the BLR test**: a linear function is accepted for every pair `x, y`. -/
theorem blr_completeness (a x y : Fin n → ZMod 2) : lin a x + lin a y = lin a (x + y) :=
  (lin_add_right a x y).symm

/-! ## Signs and characters -/

/-- The sign `(-1) ^ u` of a bit `u`, as an integer. -/
def sgn (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

theorem sgn_add (u v : ZMod 2) : sgn (u + v) = sgn u * sgn v := by
  revert u v; decide

theorem sgn_mul_eq (u v : ZMod 2) : sgn u * sgn v = if u = v then 1 else -1 := by
  revert u v; decide

theorem sgn_mul_self (u : ZMod 2) : sgn u * sgn u = 1 := by
  revert u; decide

/-- The character `chi a x = (-1) ^ (a · x)` of `(ZMod 2)^n`. -/
def chi (a x : Fin n → ZMod 2) : ℤ := sgn (lin a x)

theorem chi_add_right (a x y : Fin n → ZMod 2) : chi a (x + y) = chi a x * chi a y := by
  rw [chi, lin_add_right, sgn_add, chi, chi]

theorem chi_add_left (a b x : Fin n → ZMod 2) : chi (a + b) x = chi a x * chi b x := by
  rw [chi, lin_add_left, sgn_add, chi, chi]

theorem chi_comm (a x : Fin n → ZMod 2) : chi a x = chi x a := by
  rw [chi, lin_comm, chi]

/-- There are `2 ^ n` vectors in `(ZMod 2)^n`. -/
theorem card_vec : (Fintype.card (Fin n → ZMod 2) : ℤ) = 2 ^ n := by
  simp [ZMod.card]

/-- Orthogonality of characters: `∑ x, chi a x` is `2 ^ n` for `a = 0` and `0` otherwise. -/
theorem sum_chi (a : Fin n → ZMod 2) : ∑ x, chi a x = if a = 0 then (2 : ℤ) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [chi, lin_zero_left, sgn, ZMod.card]
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hc
      exact h (funext fun j => by_contra fun hj => hc ⟨j, hj⟩)
    have hj1 : a j = 1 := by
      revert hj
      generalize a j = u
      revert u
      decide
    have key : ∑ x, chi a x = -∑ x, chi a x := by
      calc ∑ x, chi a x = ∑ x, chi a (x + Pi.single j 1) :=
            (Equiv.sum_comp (Equiv.addRight (Pi.single j 1)) (chi a)).symm
        _ = ∑ x, -chi a x := by
            refine sum_congr rfl fun x _ => ?_
            rw [chi_add_right]
            have : chi a (Pi.single j 1) = -1 := by
              rw [chi, lin_single, hj1]; decide
            rw [this]; ring
        _ = -∑ x, chi a x := sum_neg_distrib _
    linarith

/-- Orthogonality in the other variable. -/
theorem sum_chi_mul_chi (x y : Fin n → ZMod 2) :
    ∑ a, chi a x * chi a y = if x = y then (2 : ℤ) ^ n else 0 := by
  have h : ∀ a, chi a x * chi a y = chi (x + y) a := by
    intro a
    rw [← chi_add_right, chi_comm]
  simp only [h, sum_chi, add_eq_zero_iff_eq]

/-! ## Fourier coefficients -/

/-- A sum of signs `±1` equals the number of points minus twice the number of `-1`s. -/
theorem sum_ite_one_neg_one {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∑ x, (if p x then (1 : ℤ) else -1) = Fintype.card α - 2 * (#{x | ¬p x} : ℤ) := by
  have h : ∀ x, (if p x then (1 : ℤ) else -1) = 1 - 2 * (if ¬p x then 1 else 0) := by
    intro x
    by_cases hp : p x <;> simp [hp]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- The unnormalised Fourier coefficient `hat f a = ∑ x, (-1) ^ (f x) * chi a x`. -/
def hat (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) : ℤ :=
  ∑ x, sgn (f x) * chi a x

/-- The Fourier coefficient at `a` measures the distance from `f` to `lin a`. -/
theorem hat_eq (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    hat f a = 2 ^ n - 2 * (#{x | f x ≠ lin a x} : ℤ) := by
  have h := sum_ite_one_neg_one (fun x : Fin n → ZMod 2 => f x = lin a x)
  rw [card_vec] at h
  simp only [hat, chi, sgn_mul_eq]
  exact h

/-- Fourier inversion: `∑ a, hat f a * chi a x = 2 ^ n * (-1) ^ (f x)`. -/
theorem inversion (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    ∑ a, hat f a * chi a x = 2 ^ n * sgn (f x) := by
  simp only [hat, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi]
  simp [mul_comm]

/-- Parseval: `∑ a, hat f a ^ 2 = 2 ^ n * 2 ^ n`. -/
theorem parseval (f : (Fin n → ZMod 2) → ZMod 2) : ∑ a, hat f a ^ 2 = 2 ^ n * 2 ^ n := by
  calc ∑ a, hat f a ^ 2 = ∑ a, ∑ x, sgn (f x) * (hat f a * chi a x) := by
        refine sum_congr rfl fun a _ => ?_
        have : hat f a ^ 2 = hat f a * ∑ x, sgn (f x) * chi a x := by rw [sq]; rfl
        rw [this, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, sgn (f x) * ∑ a, hat f a * chi a x := by
        rw [sum_comm]
        simp only [mul_sum]
    _ = ∑ _x : Fin n → ZMod 2, (2 : ℤ) ^ n := by
        refine sum_congr rfl fun x _ => ?_
        rw [inversion, mul_left_comm, sgn_mul_self, mul_one]
    _ = 2 ^ n * 2 ^ n := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_vec]

/-- The sum of cubes of the Fourier coefficients counts accepted minus rejected pairs. -/
theorem sum_hat_cube (f : (Fin n → ZMod 2) → ZMod 2) :
    ∑ a, hat f a ^ 3 = 2 ^ n * ∑ x, ∑ y, sgn (f x) * sgn (f y) * sgn (f (x + y)) := by
  calc ∑ a, hat f a ^ 3
      = ∑ a, ∑ x, ∑ y, sgn (f x) * sgn (f y) * (hat f a * chi a (x + y)) := by
        refine sum_congr rfl fun a _ => ?_
        have : hat f a ^ 3
            = hat f a * ((∑ x, sgn (f x) * chi a x) * ∑ y, sgn (f y) * chi a y) := by
          rw [pow_succ, sq, mul_comm]; rfl
        rw [this, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [chi_add_right]; ring
    _ = ∑ x, ∑ y, sgn (f x) * sgn (f y) * ∑ a, hat f a * chi a (x + y) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        simp only [mul_sum]
    _ = 2 ^ n * ∑ x, ∑ y, sgn (f x) * sgn (f y) * sgn (f (x + y)) := by
        simp only [inversion, mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        ring

/-- The sign sum over all pairs equals `4 ^ n` minus twice the number of rejecting pairs. -/
theorem sum_sgn_triple (f : (Fin n → ZMod 2) → ZMod 2) :
    ∑ x, ∑ y, sgn (f x) * sgn (f y) * sgn (f (x + y))
      = 2 ^ n * 2 ^ n - 2 * (#{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
          f p.1 + f p.2 ≠ f (p.1 + p.2)} : ℤ) := by
  have h := sum_ite_one_neg_one
    (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => f p.1 + f p.2 = f (p.1 + p.2))
  rw [Fintype.card_prod, Nat.cast_mul, card_vec, Fintype.sum_prod_type] at h
  have h' : ∀ x y, sgn (f x) * sgn (f y) * sgn (f (x + y))
      = if f x + f y = f (x + y) then 1 else -1 := by
    intro x y
    rw [← sgn_add, sgn_mul_eq]
  simp only [h']
  exact h

/-! ## Soundness -/

/-- **Soundness of the BLR test**, counting form: some linear function `lin a` disagrees with
`f` on at most a `(number of rejecting pairs) / 4 ^ n` fraction of the `2 ^ n` points. -/
theorem blr_soundness (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ a : Fin n → ZMod 2,
      #{x | f x ≠ lin a x} * 2 ^ n
        ≤ #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.1 + f p.2 ≠ f (p.1 + p.2)} := by
  obtain ⟨a₀, -, hmax⟩ := exists_max_image (univ : Finset (Fin n → ZMod 2)) (hat f)
    ⟨0, mem_univ _⟩
  refine ⟨a₀, ?_⟩
  have hcube : ∑ a, hat f a ^ 3 ≤ hat f a₀ * (2 ^ n * 2 ^ n) := by
    rw [← parseval f, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h1 : hat f a ≤ hat f a₀ := hmax a (mem_univ _)
    have h2 : 0 ≤ hat f a ^ 2 := sq_nonneg _
    calc hat f a ^ 3 = hat f a * hat f a ^ 2 := by ring
      _ ≤ hat f a₀ * hat f a ^ 2 := mul_le_mul_of_nonneg_right h1 h2
  rw [sum_hat_cube, sum_sgn_triple, hat_eq] at hcube
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = 2 ^ n := ⟨_, rfl⟩
  have key : (2 : ℤ) ^ n * ((#{x | f x ≠ lin a₀ x} : ℤ) * 2 ^ n)
      ≤ 2 ^ n * (#{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
          f p.1 + f p.2 ≠ f (p.1 + p.2)} : ℤ) := by
    rw [← hNdef] at hcube ⊢
    nlinarith [hcube]
  have := le_of_mul_le_mul_left key hN
  exact_mod_cast this

/-- **Soundness of the BLR test**, probability form: the relative distance from `f` to the
nearest linear function is at most the rejection probability. -/
theorem blr_soundness_prob (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ a : Fin n → ZMod 2,
      (#{x | f x ≠ lin a x} : ℚ) / 2 ^ n
        ≤ (#{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
            f p.1 + f p.2 ≠ f (p.1 + p.2)} : ℚ) / (2 ^ n * 2 ^ n) := by
  obtain ⟨a, ha⟩ := blr_soundness f
  refine ⟨a, ?_⟩
  have h2 : (0 : ℚ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ h2 (mul_pos h2 h2)]
  have ha' : ((#{x | f x ≠ lin a x} : ℕ) : ℚ) * 2 ^ n
      ≤ (#{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
          f p.1 + f p.2 ≠ f (p.1 + p.2)} : ℕ) := by
    exact_mod_cast ha
  calc (#{x | f x ≠ lin a x} : ℚ) * (2 ^ n * 2 ^ n)
      = ((#{x | f x ≠ lin a x} : ℚ) * 2 ^ n) * 2 ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha' h2.le

/-- A function passes the BLR test on every pair iff it is one of the linear functions. -/
theorem blr_accepts_all_iff (f : (Fin n → ZMod 2) → ZMod 2) :
    (∀ x y, f x + f y = f (x + y)) ↔ ∃ a, f = lin a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := blr_soundness f
    refine ⟨a, ?_⟩
    have h0 : #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
        f p.1 + f p.2 ≠ f (p.1 + p.2)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p _
      exact not_not.mpr (h p.1 p.2)
    rw [h0, Nat.le_zero, Nat.mul_eq_zero] at ha
    have hd : #{x | f x ≠ lin a x} = 0 := by
      rcases ha with ha | ha
      · exact ha
      · exact absurd ha (by positivity)
    rw [card_eq_zero, filter_eq_empty_iff] at hd
    funext x
    exact not_not.mp (hd (mem_univ x))
  · rintro ⟨a, rfl⟩ x y
    exact blr_completeness a x y

/-! ## The converse bound: a function close to linear is rarely rejected -/

/-- Counting pairs whose image under an injective map has first coordinate in a given set. -/
theorem card_filter_pair_le (P : (Fin n → ZMod 2) → Prop) [DecidablePred P]
    (g : (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hg : Function.Injective g) :
    #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | P (g p).1} ≤ #{x | P x} * 2 ^ n := by
  have hcard : #(({x | P x} : Finset (Fin n → ZMod 2)) ×ˢ (univ : Finset (Fin n → ZMod 2)))
      = #{x | P x} * 2 ^ n := by
    rw [card_product, card_univ]
    simp [ZMod.card]
  rw [← hcard]
  refine card_le_card_of_injOn g ?_ hg.injOn
  intro p hp
  rw [mem_coe, mem_filter] at hp
  rw [mem_coe, mem_product, mem_filter]
  exact ⟨⟨mem_univ _, hp.2⟩, mem_univ _⟩

/-- **Converse of soundness** (union bound): for every `a`, the number of rejecting pairs is
at most `3 * 2 ^ n` times the number of points where `f` differs from `lin a`. So the rejection
probability is at most three times the relative distance to any linear function. -/
theorem blr_reject_le (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.1 + f p.2 ≠ f (p.1 + p.2)}
      ≤ 3 * (#{x | f x ≠ lin a x} * 2 ^ n) := by
  have h1 : #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.1 ≠ lin a p.1}
      ≤ #{x | f x ≠ lin a x} * 2 ^ n :=
    card_filter_pair_le (fun x => f x ≠ lin a x) (fun p => p) (fun _ _ h => h)
  have h2 : #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.2 ≠ lin a p.2}
      ≤ #{x | f x ≠ lin a x} * 2 ^ n :=
    card_filter_pair_le (fun x => f x ≠ lin a x) (fun p => (p.2, p.1))
      (fun p q (h : (p.2, p.1) = (q.2, q.1)) =>
        Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have h3 : #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f (p.1 + p.2) ≠ lin a (p.1 + p.2)}
      ≤ #{x | f x ≠ lin a x} * 2 ^ n := by
    refine card_filter_pair_le (fun x => f x ≠ lin a x) (fun p => (p.1 + p.2, p.2)) ?_
    intro p q h
    have h' : (p.1 + p.2, p.2) = (q.1 + q.2, q.2) := h
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj h'
    rw [hsnd] at hfst
    exact Prod.ext (add_right_cancel hfst) hsnd
  have hsub : ({p | f p.1 + f p.2 ≠ f (p.1 + p.2)} :
        Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
      ⊆ (({p | f p.1 ≠ lin a p.1} : Finset _) ∪ ({p | f p.2 ≠ lin a p.2} : Finset _))
        ∪ ({p | f (p.1 + p.2) ≠ lin a (p.1 + p.2)} : Finset _) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter]
    by_contra hc
    rw [not_or, not_or] at hc
    have e1 : f p.1 = lin a p.1 := by simpa using hc.1.1
    have e2 : f p.2 = lin a p.2 := by simpa using hc.1.2
    have e3 : f (p.1 + p.2) = lin a (p.1 + p.2) := by simpa using hc.2
    exact hp.2 (by rw [e1, e2, e3, lin_add_right])
  have hu := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  omega

/-! ## Self-correction (local decoding of the Hadamard code) -/

/-- **Self-correction.** If `f` disagrees with `lin a` on at most `D` points, then for every
`x` the value `f (x + y) + f y` differs from `lin a x` for at most `2 * D` choices of `y`. -/
theorem blr_self_correct (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) (D : ℕ)
    (hD : #{x | f x ≠ lin a x} ≤ D) (x : Fin n → ZMod 2) :
    #{y | f (x + y) + f y ≠ lin a x} ≤ 2 * D := by
  have hsub : ({y | f (x + y) + f y ≠ lin a x} : Finset (Fin n → ZMod 2))
      ⊆ ({y | f y ≠ lin a y} : Finset _)
        ∪ ({y | f (x + y) ≠ lin a (x + y)} : Finset _) := by
    intro y hy
    rw [mem_filter] at hy
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    rw [not_or] at hc
    have h1 : f y = lin a y := by simpa using hc.1
    have h2 : f (x + y) = lin a (x + y) := by simpa using hc.2
    apply hy.2
    rw [h1, h2, lin_add_right, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hshift : #{y | f (x + y) ≠ lin a (x + y)} ≤ #{z | f z ≠ lin a z} := by
    refine card_le_card_of_injOn (fun y => x + y) ?_ ?_
    · intro y hy
      rw [mem_coe, mem_filter] at hy ⊢
      exact ⟨mem_univ _, hy.2⟩
    · intro y _ y' _ h
      exact add_left_cancel h
  calc #{y | f (x + y) + f y ≠ lin a x}
      ≤ #(({y | f y ≠ lin a y} : Finset _)
          ∪ ({y | f (x + y) ≠ lin a (x + y)} : Finset _)) := card_le_card hsub
    _ ≤ #{y | f y ≠ lin a y} + #{y | f (x + y) ≠ lin a (x + y)} := card_union_le _ _
    _ ≤ D + D := Nat.add_le_add hD (hshift.trans hD)
    _ = 2 * D := by ring

/-- **Soundness and self-correction combined.** For every `f` there is a linear function
`lin a` such that, for every `x`, the self-corrected value `f (x + y) + f y` is wrong for at
most a `2 * (rejection probability)` fraction of the `y`. -/
theorem blr_local_decode (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ a : Fin n → ZMod 2, ∀ x : Fin n → ZMod 2,
      #{y | f (x + y) + f y ≠ lin a x} * 2 ^ n
        ≤ 2 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
            f p.1 + f p.2 ≠ f (p.1 + p.2)} := by
  obtain ⟨a, ha⟩ := blr_soundness f
  refine ⟨a, fun x => ?_⟩
  have h := blr_self_correct f a _ le_rfl x
  calc #{y | f (x + y) + f y ≠ lin a x} * 2 ^ n
      ≤ (2 * #{x | f x ≠ lin a x}) * 2 ^ n := Nat.mul_le_mul_right _ h
    _ = 2 * (#{x | f x ≠ lin a x} * 2 ^ n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ha

/-! ## Distance between linear functions and uniqueness of the nearest one -/

/-- Two different linear functions disagree on exactly half of the points. -/
theorem card_lin_ne_lin (a b : Fin n → ZMod 2) (hab : a ≠ b) :
    2 * #{x | lin a x ≠ lin b x} = 2 ^ n := by
  have h1 : hat (lin a) b = ∑ x, chi (a + b) x := by
    simp only [hat, chi_add_left]
    rfl
  have h2 : hat (lin a) b = 0 := by
    rw [h1, sum_chi]
    simp only [add_eq_zero_iff_eq, hab, ↓reduceIte]
  rw [hat_eq] at h2
  have h3 : (2 : ℤ) * (#{x | lin a x ≠ lin b x} : ℤ) = 2 ^ n := by linarith
  exact_mod_cast h3

/-- A linear function at relative distance less than `1/4` from `f` is unique. -/
theorem lin_unique_of_close (f : (Fin n → ZMod 2) → ZMod 2) (a b : Fin n → ZMod 2)
    (ha : 4 * #{x | f x ≠ lin a x} < 2 ^ n) (hb : 4 * #{x | f x ≠ lin b x} < 2 ^ n) :
    a = b := by
  by_contra hab
  have hsub : ({x | lin a x ≠ lin b x} : Finset (Fin n → ZMod 2))
      ⊆ ({x | f x ≠ lin a x} : Finset _) ∪ ({x | f x ≠ lin b x} : Finset _) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    rw [not_or] at hc
    have h1 : f x = lin a x := by simpa using hc.1
    have h2 : f x = lin b x := by simpa using hc.2
    exact hx.2 (h1.symm.trans h2)
  have hle : #{x | lin a x ≠ lin b x} ≤ #{x | f x ≠ lin a x} + #{x | f x ≠ lin b x} :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hhalf := card_lin_ne_lin a b hab
  omega

/-- The hypothesis of `lin_unique_of_close` is satisfiable: a linear function is at distance
`0` from itself. -/
example (a : Fin n → ZMod 2) : 4 * #{x | lin a x ≠ lin a x} < 2 ^ n := by
  simp

/-- **Unique decoding.** If the test rejects fewer than a quarter of all pairs, then the linear
function promised by `blr_soundness` is unique. -/
theorem blr_soundness_unique (f : (Fin n → ZMod 2) → ZMod 2)
    (hR : 4 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.1 + f p.2 ≠ f (p.1 + p.2)}
      < 2 ^ n * 2 ^ n) :
    ∃! a : Fin n → ZMod 2,
      #{x | f x ≠ lin a x} * 2 ^ n
        ≤ #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.1 + f p.2 ≠ f (p.1 + p.2)} := by
  obtain ⟨a, ha⟩ := blr_soundness f
  have close : ∀ b : Fin n → ZMod 2,
      #{x | f x ≠ lin b x} * 2 ^ n
        ≤ #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | f p.1 + f p.2 ≠ f (p.1 + p.2)} →
      4 * #{x | f x ≠ lin b x} < 2 ^ n := by
    intro b hb
    have h : (4 * #{x | f x ≠ lin b x}) * 2 ^ n < 2 ^ n * 2 ^ n := by
      calc (4 * #{x | f x ≠ lin b x}) * 2 ^ n
          = 4 * (#{x | f x ≠ lin b x} * 2 ^ n) := by ring
        _ ≤ 4 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
              f p.1 + f p.2 ≠ f (p.1 + p.2)} := Nat.mul_le_mul_left _ hb
        _ < 2 ^ n * 2 ^ n := hR
    exact lt_of_mul_lt_mul_right h (Nat.zero_le _)
  exact ⟨a, ha, fun b hb => lin_unique_of_close f b a (close b hb) (close a ha)⟩

/-- The hypothesis of `blr_soundness_unique` is satisfiable: a linear function has no
rejecting pair. -/
example (a : Fin n → ZMod 2) :
    4 * #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
        lin a p.1 + lin a p.2 ≠ lin a (p.1 + p.2)} < 2 ^ n * 2 ^ n := by
  have h0 : #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
      lin a p.1 + lin a p.2 ≠ lin a (p.1 + p.2)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _
    exact not_not.mpr (blr_completeness a p.1 p.2)
  rw [h0]
  positivity

end PvsNP.BLR
