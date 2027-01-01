import PvsNP.PPoly

/-!
# The circuit route to P ≠ NP, stated for one-tape machines

A language is given as a family `g` of Boolean functions, `g n` on inputs of length `n`.

* `InP g`: some one-tape machine with finitely many states and symbols decides `g` in
  polynomial time.
* `InNP g`: some such machine verifies `g` in polynomial time, with witnesses of polynomial
  length written after the input.
* `PolySize g`: the functions `g n` have NAND circuits of polynomial size.

Proved here:

* `inP_inNP`: `InP g → InNP g`.
* `inP_polySize`: `InP g → PolySize g` (P ⊆ P/poly).
* `separation_of_circuit_lower_bound`: if some `g` in NP has no circuits of polynomial
  size, then some language is in NP and not in P.

So for these classes, P ≠ NP would follow from one statement about finite objects:
a family in NP without polynomial-size circuits. Nobody knows how to prove that for any
family in NP; the best circuit lower bound proved in this project for an explicit function
is `Gates.parity_size`, which is linear.

These classes are defined with one-tape machines. That they coincide with the classes `P`
and `NP` of `Basic.lean`, which use Mathlib's multi-stack machines, is not proved here.
-/

namespace PvsNP.OneTape

open PvsNP.Gates

/-- A language: for every input length a Boolean function. -/
abbrev Family := ∀ n : ℕ, BFun (Fin n)

/-- Decided by a one-tape machine in polynomial time. -/
def InP (g : Family) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : Machine Q Γ) (k c : ℕ),
    ∀ (n : ℕ) (x : Fin n → Bool),
      g n x = true ↔ Accepts M (tapeOf M (List.ofFn x)) (c * n ^ k + c)

/-- Verified by a one-tape machine in polynomial time, with a witness of polynomial length
written after the input. -/
def InNP (g : Family) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : Machine Q Γ) (k c j d : ℕ),
    ∀ (n : ℕ) (x : Fin n → Bool),
      g n x = true ↔ ∃ w : List Bool, w.length = d * n ^ j + d ∧
        Accepts M (tapeOf M (List.ofFn x ++ w)) (c * n ^ k + c)

/-- Has NAND circuits of polynomial size. -/
def PolySize (g : Family) : Prop := ∃ k c : ℕ, ∀ n, Size (g n) (c * n ^ k + c)

theorem Size.mono {ι : Type} {f : BFun ι} {s s' : ℕ} (h : Size f s) (hs : s ≤ s') :
    Size f s' := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  exact ⟨L, hL, hlen.trans hs, hav⟩

/-- P ⊆ NP: use the empty witness. -/
theorem inP_inNP {g : Family} (h : InP g) : InNP g := by
  obtain ⟨Q, Γ, hQ, hΓ, M, k, c, hM⟩ := h
  refine ⟨Q, Γ, hQ, hΓ, M, k, c, 0, 0, fun n x => ?_⟩
  rw [hM n x]
  constructor
  · intro h
    exact ⟨[], by simp, by simpa using h⟩
  · rintro ⟨w, hw, h⟩
    have hw' : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw'
    simpa using h

/-- **P ⊆ P/poly.** -/
theorem inP_polySize {g : Family} (h : InP g) : PolySize g := by
  obtain ⟨Q, Γ, hQ, hΓ, M, k, c, hM⟩ := h
  obtain ⟨K, hK⟩ := machine_to_circuit M
  refine ⟨2 * k + 1, 1 + 4 * K * (2 * c + 3) ^ 2, fun n => ?_⟩
  obtain ⟨f, hf, hfx⟩ := hK n (c * n ^ k + c)
  have hfg : f = g n := funext fun x => by rw [Bool.eq_iff_iff, hfx x, hM n x]
  rw [← hfg]
  refine Size.mono hf ?_
  have hP : n ≤ n ^ (2 * k + 1) := Nat.le_self_pow (by omega) n
  have hNN : n ^ k * n ^ k ≤ n ^ (2 * k + 1) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases k <;> simp
    · calc n ^ k * n ^ k = n ^ (k + k) := (pow_add n k k).symm
        _ ≤ n ^ (2 * k + 1) := Nat.pow_le_pow_right hn (by omega)
        _ ≤ n ^ (2 * k + 1) + 1 := Nat.le_succ _
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ k := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = n ^ (2 * k + 1) := ⟨_, rfl⟩
  rw [← hN] at hNN ⊢
  rw [← hPdef] at hNN hP ⊢
  have h1 : (c * N + c + 1) * (2 * (c * N + c) + 3) ≤
      ((2 * c + 3) * (N + 1)) * ((2 * c + 3) * (N + 1)) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have h2 : (N + 1) * (N + 1) ≤ 2 * P + 4 := by
    nlinarith [hNN, sq_nonneg ((N : ℤ) - 1)]
  calc n + K * ((c * N + c + 1) * (2 * (c * N + c) + 3))
      ≤ P + K * (((2 * c + 3) * (N + 1)) * ((2 * c + 3) * (N + 1))) :=
        Nat.add_le_add hP (Nat.mul_le_mul_left _ h1)
    _ = P + K * (2 * c + 3) ^ 2 * ((N + 1) * (N + 1)) := by ring
    _ ≤ P + K * (2 * c + 3) ^ 2 * (2 * P + 4) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
    _ ≤ (1 + 4 * K * (2 * c + 3) ^ 2) * P + (1 + 4 * K * (2 * c + 3) ^ 2) := by
        nlinarith [Nat.zero_le (K * (2 * c + 3) ^ 2 * P)]

/-- A family without polynomial-size circuits is not in P. -/
theorem not_inP_of_not_polySize {g : Family} (h : ¬ PolySize g) : ¬ InP g :=
  fun hP => h (inP_polySize hP)

/-- **The circuit route.** A family in NP without polynomial-size circuits separates P from
NP. -/
theorem separation_of_circuit_lower_bound {g : Family} (hNP : InNP g) (hard : ¬ PolySize g) :
    ∃ g : Family, InNP g ∧ ¬ InP g :=
  ⟨g, hNP, not_inP_of_not_polySize hard⟩

end PvsNP.OneTape
