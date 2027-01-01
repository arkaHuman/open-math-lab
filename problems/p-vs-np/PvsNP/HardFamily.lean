import PvsNP.CircuitRoute
import PvsNP.GateCount

/-!
# Families without small circuits exist

`exists_not_polySize`: some family of Boolean functions has no circuits of polynomial size.

So the hypothesis of `separation_of_circuit_lower_bound` is not empty in itself: hard
families exist, by counting. What is missing for `P ≠ NP` along this route is a hard family
*in NP*. The family produced here is not explicit, and nothing is known about its
complexity beyond the lower bound.
-/

namespace PvsNP.OneTape

open PvsNP.Gates

/-- The counting condition of `Gates.exists_hard` holds once `n` is large against the number
of bits `e` needed to write `s + n + 2`. -/
theorem counting_arith (n s e : ℕ) (hX : s + n + 2 ≤ 2 ^ e) (hn : 2 * e + 2 < n) :
    n + 2 + s * (s + n + 2) ^ (2 * s) < 2 ^ 2 ^ n := by
  have hs : s ≤ 2 ^ e := by omega
  have h4 : n + 2 ≤ 2 ^ e := by omega
  have h1 : (s + n + 2) ^ (2 * s) ≤ (2 ^ e) ^ (2 * s) := Nat.pow_le_pow_left hX _
  have h2 : s * (s + n + 2) ^ (2 * s) ≤ 2 ^ e * (2 ^ e) ^ (2 * s) := Nat.mul_le_mul hs h1
  have h3 : 2 ^ e * (2 ^ e) ^ (2 * s) = 2 ^ (e + e * (2 * s)) := by
    rw [← pow_mul, ← pow_add]
  have h5 : 2 ^ e ≤ 2 ^ (e + e * (2 * s)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h6 : n + 2 + s * (s + n + 2) ^ (2 * s) ≤ 2 ^ (e + e * (2 * s) + 1) := by
    rw [h3] at h2
    rw [pow_succ]
    omega
  have h7 : e + e * (2 * s) + 1 < 2 ^ n := by
    have he : e < 2 ^ e := Nat.lt_two_pow_self
    have hEE : 2 ^ e ≤ 2 ^ e * 2 ^ e := Nat.le_mul_self _
    have h8 : e * (2 * s) ≤ 2 * (2 ^ e * 2 ^ e) := by
      calc e * (2 * s) ≤ 2 ^ e * (2 * 2 ^ e) :=
            Nat.mul_le_mul he.le (Nat.mul_le_mul_left 2 hs)
        _ = 2 * (2 ^ e * 2 ^ e) := by ring
    have h9 : 2 ^ (2 * e + 2) = 4 * (2 ^ e * 2 ^ e) := by
      rw [show 2 * e + 2 = e + e + 2 by ring, pow_add, pow_add]
      ring
    have h10 : 2 ^ (2 * e + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn.le
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega
  exact lt_of_le_of_lt h6 (Nat.pow_lt_pow_right (by norm_num) h7)

/-- Polynomials lose against the counting bound: for every polynomial size bound there is an
input length at which some function is too hard. -/
theorem exists_counting (k c : ℕ) :
    ∃ n, n + 2 + (c * n ^ k + c) * (c * n ^ k + c + n + 2) ^ (2 * (c * n ^ k + c)) <
      2 ^ 2 ^ n := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * k + c + 8 := ⟨_, rfl⟩
  refine ⟨2 ^ t, counting_arith (2 ^ t) (c * (2 ^ t) ^ k + c) (t * k + c + t + 2) ?_ ?_⟩
  · have hA : 1 ≤ 2 ^ (t * k) := Nat.one_le_two_pow
    have hC : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    have hC1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    have hT : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : (2 ^ t) ^ k = 2 ^ (t * k) := (pow_mul 2 t k).symm
    have e2 : 2 ^ (t * k + c + t + 2) = 4 * (2 ^ (t * k) * 2 ^ c * 2 ^ t) := by
      rw [pow_add, pow_add, pow_add]
      ring
    rw [e1, e2]
    have h1 : c * 2 ^ (t * k) ≤ 2 ^ (t * k) * 2 ^ c * 2 ^ t := by
      calc c * 2 ^ (t * k) ≤ 2 ^ c * 2 ^ (t * k) := Nat.mul_le_mul_right _ hC
        _ = 2 ^ (t * k) * 2 ^ c * 1 := by ring
        _ ≤ 2 ^ (t * k) * 2 ^ c * 2 ^ t := Nat.mul_le_mul_left _ (by omega)
    have h2 : c ≤ 2 ^ (t * k) * 2 ^ c * 2 ^ t := by
      calc c ≤ 2 ^ c := hC
        _ = 1 * 2 ^ c * 1 := by ring
        _ ≤ 2 ^ (t * k) * 2 ^ c * 2 ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hA) (by omega)
    have h3 : 2 ^ t ≤ 2 ^ (t * k) * 2 ^ c * 2 ^ t := by
      calc 2 ^ t = 1 * 1 * 2 ^ t := by ring
        _ ≤ 2 ^ (t * k) * 2 ^ c * 2 ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hC1)
    omega
  · have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have hc : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have e3 : 2 ^ t = 256 * (2 ^ k * 2 ^ k * 2 ^ c) := by
      rw [ht, show 2 * k + c + 8 = k + k + c + 8 by ring, pow_add, pow_add, pow_add]
      ring
    have h4 : (k + 1) * (k + 1) * (c + 1) ≤ 2 ^ k * 2 ^ k * 2 ^ c :=
      Nat.mul_le_mul (Nat.mul_le_mul hk hk) hc
    have h5 : 2 * (t * k + c + t + 2) + 2 < 256 * ((k + 1) * (k + 1) * (c + 1)) := by
      rw [ht]
      nlinarith [Nat.zero_le (k * k * c), Nat.zero_le (k * c), Nat.zero_le (k * k)]
    rw [e3]
    omega

/-- For every input length there is a function that is as hard as any function of that
length. -/
theorem exists_hardest (n : ℕ) :
    ∃ f : BFun (Fin n), ∀ s, (∃ f' : BFun (Fin n), ¬ Size f' s) → ¬ Size f s := by
  classical
  obtain ⟨f, -, hf⟩ := Finset.exists_max_image (Finset.univ : Finset (BFun (Fin n)))
    (fun f => Nat.find (exists_size f)) ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨f, fun s ⟨f', hf'⟩ hfs => hf' ?_⟩
  have h1 : Nat.find (exists_size f) ≤ s := Nat.find_min' _ hfs
  have h2 : Nat.find (exists_size f') ≤ Nat.find (exists_size f) := hf f' (Finset.mem_univ _)
  exact Size.mono (Nat.find_spec (exists_size f')) (h2.trans h1)

/-- **A family without polynomial-size circuits exists.** -/
theorem exists_not_polySize : ∃ g : Family, ¬ PolySize g := by
  choose g hg using exists_hardest
  refine ⟨g, ?_⟩
  rintro ⟨k, c, hkc⟩
  obtain ⟨n, hn⟩ := exists_counting k c
  exact hg n _ (exists_hard n (c * n ^ k + c) hn) (hkc n)

/-- So some language is not decided by any one-tape machine in polynomial time. This is far
weaker than `P ≠ NP`: the language is not known to be in NP. -/
theorem exists_not_inP : ∃ g : Family, ¬ InP g := by
  obtain ⟨g, hg⟩ := exists_not_polySize
  exact ⟨g, not_inP_of_not_polySize hg⟩

end PvsNP.OneTape
