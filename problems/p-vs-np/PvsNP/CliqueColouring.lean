import PvsNP.CliqueSeparator
import PvsNP.Interpolation

/-!
# Resolution needs superpolynomially many lines for the clique-colouring formulas

The clique-colouring formula says that a graph on `n` vertices has a clique with `k` vertices
and a proper colouring with `k - 1` colours. It is unsatisfiable, and it has resolution
refutations (`Clique.clique_colouring_refutable`). This file proves that every resolution
refutation is long: for `n = k ^ 2` and every `d`, once `k` is large enough a refutation has at
least `(k ^ 2) ^ d / 2` lines (`clique_colouring_resolution_superpolynomial`), while the formula
has at most `5 * k ^ 6` clauses (`length_clique_colouring_le`).

The proof joins two machine-checked parts of this project.

* Feasible interpolation (`Interpolation.monotone_interpolation`): a refutation with `s` lines
  gives a monotone circuit with at most `2 s` gates that separates the graphs containing a
  `k`-clique from the graphs with a proper `(k - 1)`-colouring.
* The monotone circuit lower bound for such separators (`Clique.separator_lower_bound`).

This is a lower bound for one proof system, resolution, obtained from a lower bound for
monotone circuits. The bound is quasi-polynomial (`n ^ (c * log n / log log n)`), not
exponential. It says nothing about stronger proof systems, about circuits with negations, or
about P versus NP.
-/

namespace PvsNP.Clique

open PvsNP.Monotone

/-- The clique-colouring formulas have the interpolation property: this is the general theorem
of `Interpolation.lean` applied to the clique formula and the colouring formula. -/
theorem interpolationProperty (n k : ℕ) : InterpolationProperty n k :=
  interpolationProperty_of_general Interpolation.monotone_interpolation n k

/-- **Resolution lower bound for clique-colouring.** If `k > (8 m²) ^ (8 m)` and `n ≥ k²`, every
resolution refutation of the clique-colouring formula for `n` vertices and `k` has at least
`(k - 1) ^ m / 2` lines. -/
theorem clique_colouring_resolution_lower_bound {n k m : ℕ} (hm : 1 ≤ m)
    (hk : (8 * m ^ 2) ^ (8 * m) < k) (hn : k ^ 2 ≤ n) {L : List (SAT.Clause (CCVar n k))}
    (hL : Haken.ResLines (cliqueCNF n k ++ colourCNF n k) L) (h0 : [] ∈ L) :
    (k - 1) ^ m ≤ 2 * L.length :=
  clique_colouring_lower_bound (interpolationProperty n k) hm hk hn hL h0

/-- **Superpolynomial form.** On `k ^ 2` vertices, for every exponent `d`, once `k` is large
every resolution refutation of the clique-colouring formula has at least `(k ^ 2) ^ d / 2`
lines. -/
theorem clique_colouring_resolution_superpolynomial {d k : ℕ} (hd : 1 ≤ d)
    (hk : (128 * d ^ 2) ^ (32 * d) < k) {L : List (SAT.Clause (CCVar (k ^ 2) k))}
    (hL : Haken.ResLines (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k) L) (h0 : [] ∈ L) :
    (k ^ 2) ^ d ≤ 2 * L.length :=
  clique_colouring_superpolynomial (interpolationProperty (k ^ 2) k) hd hk hL h0

/-! ## The formulas are small -/

private theorem length_flatMap_le' {α β : Type} (l : List α) (f : α → List β) (N : ℕ)
    (h : ∀ a, (f a).length ≤ N) : (l.flatMap f).length ≤ l.length * N :=
  SAT.length_flatMap_le l f N fun a _ => h a

/-- The clique formula has at most `k + k² n + k² n²` clauses. -/
theorem length_cliqueCNF_le (n k : ℕ) :
    (cliqueCNF n k).length ≤ k + k * (k * n) + k * (k * (n * n)) := by
  unfold cliqueCNF
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h2 : ((List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
      if i = j then [] else (List.finRange n).map fun u => distinctVertex i j u).length
      ≤ k * (k * n) := by
    refine (length_flatMap_le' _ _ (k * n) fun i => ?_).trans (by simp)
    refine (length_flatMap_le' _ _ n fun j => ?_).trans (by simp)
    split_ifs <;> simp
  have h3 : ((List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
      if i = j then [] else (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
        if u = v then [] else [cliqueEdge i j u v]).length ≤ k * (k * (n * n)) := by
    refine (length_flatMap_le' _ _ (k * (n * n)) fun i => ?_).trans (by simp)
    refine (length_flatMap_le' _ _ (n * n) fun j => ?_).trans (by simp)
    split_ifs
    · simp
    · refine (length_flatMap_le' _ _ n fun u => ?_).trans (by simp)
      refine (length_flatMap_le' _ _ 1 fun v => ?_).trans (by simp)
      split_ifs <;> simp
  omega

/-- The colouring formula has at most `n + n² (k - 1)` clauses. -/
theorem length_colourCNF_le (n k : ℕ) :
    (colourCNF n k).length ≤ n + n * (n * (k - 1)) := by
  unfold colourCNF
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h2 : ((List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
      if u = v then [] else (List.finRange (k - 1)).map fun c => properEdge u v c).length
      ≤ n * (n * (k - 1)) := by
    refine (length_flatMap_le' _ _ (n * (k - 1)) fun u => ?_).trans (by simp)
    refine (length_flatMap_le' _ _ (k - 1) fun v => ?_).trans (by simp)
    split_ifs <;> simp
  omega

/-- On `k ^ 2` vertices the clique-colouring formula has at most `5 k⁶` clauses. -/
theorem length_clique_colouring_le (k : ℕ) :
    (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k).length ≤ 5 * k ^ 6 := by
  have h1 := length_cliqueCNF_le (k ^ 2) k
  have h2 := length_colourCNF_le (k ^ 2) k
  rw [List.length_append]
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  have e5 : k ^ 2 * (k ^ 2 * (k - 1)) ≤ k ^ 2 * (k ^ 2 * k) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk1)
  have p1 : k ≤ k ^ 6 := Nat.le_self_pow (by norm_num) k
  have pw : ∀ a : ℕ, a ≤ 6 → a ≠ 0 → k ^ a ≤ k ^ 6 := by
    intro a ha ha0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ha0]
    · exact Nat.pow_le_pow_right hk ha
  have p2 := pw 2 (by norm_num) (by norm_num)
  have p4 := pw 4 (by norm_num) (by norm_num)
  have p5 := pw 5 (by norm_num) (by norm_num)
  nlinarith [h1, h2, e5, p1, p2, p4, p5]

/-- **Summary.** For every exponent `d ≥ 1` and every `k > (128 d²) ^ (32 d)`: the
clique-colouring formula on `k²` vertices is unsatisfiable, has at most `5 k⁶` clauses, has a
resolution refutation, and every resolution refutation has at least `(k²) ^ d / 2` lines. -/
theorem clique_colouring_summary {d k : ℕ} (hd : 1 ≤ d) (hk : (128 * d ^ 2) ^ (32 * d) < k) :
    ¬ SAT.Satisfiable (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k) ∧
      (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k).length ≤ 5 * k ^ 6 ∧
      (∃ L, Haken.ResLines (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k) L ∧ [] ∈ L) ∧
      ∀ L, Haken.ResLines (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k) L → [] ∈ L →
        (k ^ 2) ^ d ≤ 2 * L.length := by
  have hk1 : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  exact ⟨clique_colouring_unsat _ hk1, length_clique_colouring_le k,
    clique_colouring_refutable _ hk1,
    fun L hL h0 => clique_colouring_resolution_superpolynomial hd hk hL h0⟩

end PvsNP.Clique
