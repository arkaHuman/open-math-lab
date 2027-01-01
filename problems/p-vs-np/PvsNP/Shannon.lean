import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Shannon's counting lower bound

Most Boolean functions need large circuits: there are `2 ^ 2 ^ n` functions on `n` bits but
at most `(n + s) ^ (2 * s)` circuits with `s` NAND gates, so if the second number is smaller
some function has no circuit of size `s`.

This is a real lower bound, but it is not explicit: it says a hard function exists without
naming one. `P ≠ NP` would follow from a superpolynomial bound of this kind for one specific
function in NP, and no such bound is known.
-/

namespace PvsNP

/-- A circuit with `n` inputs and `s` NAND gates. Wires `0, …, n - 1` are the inputs and wire
`n + i` is the output of gate `i`; each gate names the two wires it reads. -/
abbrev Circuit (n s : ℕ) := Fin s → Fin (n + s) × Fin (n + s)

/-- Wire values after the first `t` gates have fired. A wire that has not been computed yet
reads `false`, so every element of `Circuit n s` gets a value; the type therefore contains
all ordinary (acyclic) circuits and a lower bound against it is a lower bound against them. -/
def wires {n s : ℕ} (C : Circuit n s) (x : Fin n → Bool) : ℕ → ℕ → Bool
  | 0 => fun j => if h : j < n then x ⟨j, h⟩ else false
  | t + 1 => fun j =>
      if h : t < s ∧ j = n + t then
        !(wires C x t (C ⟨t, h.1⟩).1 && wires C x t (C ⟨t, h.1⟩).2)
      else wires C x t j

/-- The function computed by a circuit: the value of its last wire. -/
def Circuit.eval {n s : ℕ} (C : Circuit n s) (x : Fin n → Bool) : Bool :=
  wires C x s (n + s - 1)

/-- Counting: if there are fewer circuits of size `s` than Boolean functions on `n` bits,
some function is computed by no circuit of size `s`. -/
theorem exists_function_without_circuit (n s : ℕ) (h : (n + s) ^ (2 * s) < 2 ^ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ C : Circuit n s, C.eval ≠ f := by
  by_contra hcon
  push Not at hcon
  have hsurj : Function.Surjective (Circuit.eval : Circuit n s → (Fin n → Bool) → Bool) :=
    fun f => hcon f
  have hcard := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ] at hcard
  have : ((n + s) * (n + s)) ^ s = (n + s) ^ (2 * s) := by
    rw [pow_mul, sq]
  omega

/-- Some function on `n ≥ 1` bits has no circuit with `s` gates whenever `2 * n * s < 2 ^ n`,
that is, some function needs more than about `2 ^ n / (2 * n)` gates. -/
theorem exists_hard_function (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * s < 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ C : Circuit n s, C.eval ≠ f := by
  apply exists_function_without_circuit
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hs : s ≤ (m + 1) * s := Nat.le_mul_of_pos_left s (by omega)
  have hle : m + 1 + s ≤ 2 ^ (m + 1) := by
    have : 2 * ((m + 1) * s) < 2 * 2 ^ m := by
      rw [← hpow, ← mul_assoc]
      exact h
    omega
  calc (m + 1 + s) ^ (2 * s) ≤ (2 ^ (m + 1)) ^ (2 * s) := Nat.pow_le_pow_left hle _
    _ = 2 ^ (2 * (m + 1) * s) := by rw [← pow_mul]; ring_nf
    _ < 2 ^ 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) h

end PvsNP
