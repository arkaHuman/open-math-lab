import PvsNP.CliqueExp
import PvsNP.CliqueColouring

/-!
# Resolution needs exponentially many lines for the clique-colouring formulas

`PvsNP/CliqueColouring.lean` proves a quasi-polynomial lower bound for resolution refutations
of the clique-colouring formulas. This file upgrades it to an exponential bound, with no
unproved hypothesis, by joining two machine-checked parts of this project:

* monotone feasible interpolation for resolution (`Clique.interpolationProperty`, from
  `PvsNP/Interpolation.lean` through `PvsNP/CliqueColouring.lean`): a refutation with `s` lines
  gives a monotone circuit with at most `2 s` gates separating the graphs with a `k`-clique from
  the `(k - 1)`-colourable graphs;
* the exponential lower bound for monotone circuits computing such a separator
  (`Clique.separator_exp_lower_bound`, Razborov's method of approximations with sunflowers, in
  `PvsNP/CliqueExp.lean`).

The result (`clique_colouring_exp_summary`): for `a ≥ 2 ^ 14`, the clique-colouring formula for
`n = a ^ 8` vertices and `k = a ^ 2` is unsatisfiable, has at most `5 * a ^ 20` clauses, has a
resolution refutation, and every resolution refutation has at least `2 ^ a` lines. In terms of
the number `N ≤ 5 a ^ 20` of clauses this is `2 ^ ((N / 5) ^ (1 / 20))` lines.

This is a lower bound for one proof system, resolution, in the line-counting format
`Haken.ResLines`. It says nothing about stronger proof systems (for which no such bounds are
known in general), about circuits with negations, or about P versus NP. A proof of NP ≠ coNP
would need superpolynomial lower bounds for every proof system.
-/

namespace PvsNP.Clique

/-- **Exponential resolution lower bound for clique-colouring, unconditional.** If
`a ≥ 2 ^ 14` and `n ≥ a ^ 8`, every resolution refutation `L` of the clique-colouring formula
for `n` vertices and `k = a ^ 2` has `a ^ a ≤ 2 * |L|`. -/
theorem clique_colouring_resolution_exp {n a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {L : List (SAT.Clause (CCVar n (a ^ 2)))}
    (hL : Haken.ResLines (cliqueCNF n (a ^ 2) ++ colourCNF n (a ^ 2)) L) (h0 : [] ∈ L) :
    a ^ a ≤ 2 * L.length :=
  clique_colouring_exp_lower_bound (interpolationProperty n (a ^ 2)) ha hn hL h0

/-- The same bound in the form `2 ^ a ≤ |L|`. -/
theorem clique_colouring_resolution_two_pow {n a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {L : List (SAT.Clause (CCVar n (a ^ 2)))}
    (hL : Haken.ResLines (cliqueCNF n (a ^ 2) ++ colourCNF n (a ^ 2)) L) (h0 : [] ∈ L) :
    2 ^ a ≤ L.length := by
  have h := clique_colouring_resolution_exp ha hn hL h0
  have ha4 : 4 ≤ a := le_trans (by norm_num) ha
  have ha0 : a ≠ 0 := by omega
  have h1 : 4 ^ a ≤ a ^ a := Nat.pow_le_pow_left ha4 a
  have h2 : (4 : ℕ) ^ a = 2 ^ a * 2 ^ a := by
    rw [← mul_pow]; norm_num
  have h3 : 2 ≤ 2 ^ a := Nat.le_self_pow ha0 2
  have h4 : 2 * 2 ^ a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) h3
  omega

/-- The clique-colouring formula for `a ^ 8` vertices and `k = a ^ 2` has at most `5 * a ^ 20`
clauses. -/
theorem length_clique_colouring_exp_le (a : ℕ) :
    (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)).length ≤ 5 * a ^ 20 := by
  have h1 := length_cliqueCNF_le (a ^ 8) (a ^ 2)
  have h2 := length_colourCNF_le (a ^ 8) (a ^ 2)
  have pw : ∀ e : ℕ, e ≤ 20 → e ≠ 0 → a ^ e ≤ a ^ 20 := by
    intro e he he0
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simp [he0]
    · exact Nat.pow_le_pow_right hpos he
  have e2 : a ^ 2 * (a ^ 2 * a ^ 8) = a ^ 12 := by ring
  have e3 : a ^ 2 * (a ^ 2 * (a ^ 8 * a ^ 8)) = a ^ 20 := by ring
  have e5 : a ^ 8 * (a ^ 8 * (a ^ 2 - 1)) ≤ a ^ 18 := by
    calc a ^ 8 * (a ^ 8 * (a ^ 2 - 1)) ≤ a ^ 8 * (a ^ 8 * a ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = a ^ 18 := by ring
  have p2 := pw 2 (by norm_num) (by norm_num)
  have p12 := pw 12 (by norm_num) (by norm_num)
  have p8 := pw 8 (by norm_num) (by norm_num)
  have p18 := pw 18 (by norm_num) (by norm_num)
  rw [e2, e3] at h1
  rw [List.length_append]
  omega

/-- **Summary.** For `a ≥ 2 ^ 14` the clique-colouring formula for `a ^ 8` vertices and
`k = a ^ 2` is unsatisfiable, has at most `5 * a ^ 20` clauses, has a resolution refutation,
and every resolution refutation of it has at least `2 ^ a` lines. -/
theorem clique_colouring_exp_summary {a : ℕ} (ha : 2 ^ 14 ≤ a) :
    ¬ SAT.Satisfiable (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) ∧
      (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)).length ≤ 5 * a ^ 20 ∧
      (∃ L, Haken.ResLines (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L ∧
        [] ∈ L) ∧
      ∀ L, Haken.ResLines (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L →
        [] ∈ L → 2 ^ a ≤ L.length := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hk1 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha0
  exact ⟨clique_colouring_unsat _ hk1, length_clique_colouring_exp_le a,
    clique_colouring_refutable _ hk1,
    fun L hL h0 => clique_colouring_resolution_two_pow ha le_rfl hL h0⟩

end PvsNP.Clique
