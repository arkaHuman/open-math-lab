import PvsNP.CPInterpolation
import PvsNP.CliqueReal
import PvsNP.CliqueColouringExp

/-!
# Cutting planes needs exponentially many lines for the clique-colouring formulas

This file joins two machine-checked parts of this project into Pudlák's theorem (1997), with
no unproved hypothesis:

* feasible interpolation for cutting planes into monotone real circuits
  (`CP.cp_lower_bound_of_real`, in `PvsNP/CPInterpolation.lean`): a cutting planes refutation
  of the clique-colouring formulas with `s` lines gives a monotone real circuit with at most
  `s` gates separating the graphs with a `k`-clique from the complete `(k - 1)`-partite
  graphs;
* the exponential lower bound for monotone real circuits computing such a separator
  (`MonoReal.real_separator_exp_lower_bound`, weighted sunflower approximators, in
  `PvsNP/CliqueReal.lean`).

The result (`clique_colouring_cp_exp_summary`): for `a ≥ 2 ^ 14`, the clique-colouring formula
for `n = a ^ 8` vertices and `k = a ^ 2` is unsatisfiable, has at most `5 * a ^ 20` clauses,
has a cutting planes refutation, and every cutting planes refutation of it has at least
`a ^ a ≥ 2 ^ a` lines. In terms of the number `N ≤ 5 a ^ 20` of clauses this is
`2 ^ ((N / 5) ^ (1 / 20))` lines.

Cutting planes here is the system `CP.Deriv` of `PvsNP/CuttingPlanes.lean`: lines are integer
linear inequalities, the rules are axioms (the inequalities of the clauses), the bounds
`0 ≤ x ≤ 1`, addition, multiplication by a natural number, and division with rounding. Size is
the number of lines; the size of the coefficients is not restricted, so the bound holds for
refutations with arbitrarily large coefficients. The same system refutes the pigeonhole
principle in polynomially many lines (`CP.php_refutation_cubic`), where resolution needs
exponentially many, so this is a lower bound for a proof system strictly stronger than
resolution on that family.

This is a lower bound for one proof system. It says nothing about Frege or extended Frege
systems (for which no superpolynomial lower bounds are known), about circuits with negations,
or about P versus NP. A proof of NP ≠ coNP would need superpolynomial lower bounds for every
proof system.
-/

namespace PvsNP.CP

open PvsNP.SAT PvsNP.Clique PvsNP.MonoReal

/-- **Exponential cutting planes lower bound for clique-colouring, unconditional.** If
`a ≥ 2 ^ 14` and `n ≥ a ^ 8`, every cutting planes refutation `L` of the clique-colouring
formula for `n` vertices and `k = a ^ 2` has at least `a ^ a` lines. -/
theorem clique_colouring_cp_exp {n a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {L : List (Ineq (CCVar n (a ^ 2)))}
    (hL : Refutes (cliqueCNF n (a ^ 2) ++ colourCNF n (a ^ 2)) L) :
    a ^ a ≤ L.length :=
  cp_lower_bound_of_real (real_separator_exp_lower_bound ha hn) hL

/-- The same bound in the form `2 ^ a ≤ |L|`. -/
theorem clique_colouring_cp_two_pow {n a : ℕ} (ha : 2 ^ 14 ≤ a) (hn : a ^ 8 ≤ n)
    {L : List (Ineq (CCVar n (a ^ 2)))}
    (hL : Refutes (cliqueCNF n (a ^ 2) ++ colourCNF n (a ^ 2)) L) :
    2 ^ a ≤ L.length :=
  (Nat.pow_le_pow_left (le_trans (by norm_num) ha) a).trans (clique_colouring_cp_exp ha hn hL)

/-- On `n = a ^ 8` vertices the number of lines is also at least `n ^ ⌊a / 8⌋`: it exceeds
every fixed power of the number of vertices once `a` is large. -/
theorem clique_colouring_cp_superpoly {a : ℕ} (ha : 2 ^ 14 ≤ a)
    {L : List (Ineq (CCVar (a ^ 8) (a ^ 2)))}
    (hL : Refutes (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L) :
    (a ^ 8) ^ (a / 8) ≤ L.length := by
  refine le_trans ?_ (clique_colouring_cp_exp ha le_rfl hL)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le a 8)

/-- **Summary.** For `a ≥ 2 ^ 14` the clique-colouring formula for `a ^ 8` vertices and
`k = a ^ 2` is unsatisfiable, has at most `5 * a ^ 20` clauses, has a cutting planes
refutation, and every cutting planes refutation of it has at least `2 ^ a` lines. -/
theorem clique_colouring_cp_exp_summary {a : ℕ} (ha : 2 ^ 14 ≤ a) :
    ¬ Satisfiable (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) ∧
      (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)).length ≤ 5 * a ^ 20 ∧
      (∃ L, Refutes (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L) ∧
      ∀ L, Refutes (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L →
        2 ^ a ≤ L.length := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hk1 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha0
  exact ⟨clique_colouring_unsat _ hk1, length_clique_colouring_exp_le a,
    clique_colouring_cp_refutable _ hk1,
    fun L hL => clique_colouring_cp_two_pow ha le_rfl hL⟩

/-- **Both proof systems at once.** For `a ≥ 2 ^ 14`, on the same clause set, every resolution
refutation and every cutting planes refutation has at least `2 ^ a` lines. -/
theorem clique_colouring_hard_for_resolution_and_cp {a : ℕ} (ha : 2 ^ 14 ≤ a) :
    (∀ L, Haken.ResLines (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L →
        [] ∈ L → 2 ^ a ≤ L.length) ∧
      ∀ L, Refutes (cliqueCNF (a ^ 8) (a ^ 2) ++ colourCNF (a ^ 8) (a ^ 2)) L →
        2 ^ a ≤ L.length :=
  ⟨fun _ hL h0 => clique_colouring_resolution_two_pow ha le_rfl hL h0,
    fun _ hL => clique_colouring_cp_two_pow ha le_rfl hL⟩

end PvsNP.CP
