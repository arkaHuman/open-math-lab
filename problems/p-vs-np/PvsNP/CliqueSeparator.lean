import Mathlib
import PvsNP.CliqueMonotone
import PvsNP.Haken

/-!
# Monotone separators of cliques from colourings, and the clique-colouring formulas

`CliqueMonotone.lean` proves that the clique function needs many monotone gates. Its proof
looks at the function only on two families of test graphs: the complete graphs `complete S`
on `k` vertices, and the complete `(k - 1)`-partite graphs `multi h` (with all loops). This
file states the result in that generality and prepares its use for resolution.

**Part 1, separators.** `IsSeparator k f` says that `f` is true on every `complete S` with
`|S| = k` and false on every `multi h` with `h : Fin n → Fin (k - 1)`.

* `separator_no_cover`, `separator_no_cnf`: the two counting lemmas for separators.
* `separator_criterion`: the parametric bound for a monotone circuit that computes a
  `k`-separator.
* `separator_lower_bound`: if `k > (8 * m ^ 2) ^ (8 * m)` and `n ≥ k ^ 2`, every monotone
  circuit that computes a `k`-separator on `n` vertices has at least `(k - 1) ^ m` gates.
* `separator_superpolynomial`: on `n = k ^ 2` vertices at least `n ^ d` gates, as soon as
  `k > (128 * d ^ 2) ^ (32 * d)`.
* `isSeparator_clique`, `isSeparator_notColourable`, `isSeparator_of_between`: the clique
  function, the function "no proper colouring with `k - 1` colours", and every function
  between the two are separators. So the theorems of `CliqueMonotone.lean` are special cases.

**Part 2, the clique-colouring formulas.** The variables are `CCVar n k`: edge variables
`p e`, clique variables `q (i, u)` ("the `i`-th clique vertex is `u`") and colour variables
`r (u, c)` ("the vertex `u` has colour `c`"). `cliqueCNF n k` says that the `q` variables
name a `k`-clique of the graph `p`, and `colourCNF n k` says that the `r` variables are a
proper colouring of `p` with `k - 1` colours.

* `cliqueCNF_lits`, `colourCNF_lits`: the edge variables occur only positively in the first
  formula, which has no `r` variables; the second formula has no `q` variables.
* `cliqueCNF_sat`, `colourCNF_sat`: the first formula has a solution on every `complete S`
  with `|S| = k`, the second one on every `multi h`.
* `clique_colouring_unsat`, `clique_colouring_refutable`: for `k ≥ 1` the two formulas
  together are unsatisfiable (pigeonhole), so they have resolution refutations.

**Part 3, resolution (conditional).** `InterpolationProperty n k` is the statement of
monotone feasible interpolation for these formulas: a refutation with `|L|` lines gives a
monotone circuit with at most `2 * |L|` gates for an interpolant. It is NOT proved in this
file. It is an explicit hypothesis of `clique_colouring_lower_bound` and
`clique_colouring_superpolynomial`, which say that under this hypothesis every resolution
refutation `L` of the clique-colouring formulas has `(k - 1) ^ m ≤ 2 * |L|`, respectively
`n ^ d ≤ 2 * |L|` for `n = k ^ 2`. The reason is that an interpolant is a `k`-separator
(`isSeparator_of_interpolant`). `interpolationProperty_of_general` derives the hypothesis
from the general interpolation statement for split formulas, again taken as a hypothesis.

These are lower bounds for monotone circuits and, conditionally, for the resolution proof
system. As in `CliqueMonotone.lean` the bounds have the form `n ^ (c * log n / log log n)`
and the constants are not optimised. Nothing here bounds circuits with negations or stronger
proof systems, and nothing here says anything about `P` versus `NP`.
-/

namespace PvsNP.Clique

open Finset PvsNP.Monotone

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Separators -/

/-- `f` is a `k`-separator: it is true on every complete graph on `k` vertices and false on
every complete `(k - 1)`-partite graph `multi h` (which has all loops). Nothing is asked on
other inputs. -/
def IsSeparator (k : ℕ) (f : Finset (Sym2 (Fin n)) → Prop) : Prop :=
  (∀ S : Finset (Fin n), S.card = k → f (complete S)) ∧
    ∀ h : Fin n → Fin (k - 1), ¬ f (multi h)

/-- The clique function is a separator. -/
theorem isSeparator_clique {k : ℕ} (hk : 1 ≤ k) :
    IsSeparator k (clique k : Finset (Sym2 (Fin n)) → Prop) :=
  ⟨fun S hS => clique_complete S hS, fun h => not_clique_multi (by omega) h⟩

/-- Every function between "has a `k`-clique" and "has no proper colouring with `k - 1`
colours" is a separator. -/
theorem isSeparator_of_between {k : ℕ} {f : Finset (Sym2 (Fin n)) → Prop}
    (h1 : ∀ x, clique k x → f x)
    (h2 : ∀ x, f x → ¬ ∃ h : Fin n → Fin (k - 1), x ⊆ multi h) : IsSeparator k f :=
  ⟨fun S hS => h1 _ (clique_complete S hS), fun h hf => h2 _ hf ⟨h, subset_rfl⟩⟩

/-- The graph `x` has no proper colouring with `k - 1` colours. Loops are ignored. -/
def notColourable (k : ℕ) (x : Finset (Sym2 (Fin n))) : Prop :=
  ¬ ∃ h : Fin n → Fin (k - 1), x ⊆ multi h

/-- "No proper colouring with `k - 1` colours" is a separator. -/
theorem isSeparator_notColourable {k : ℕ} (hk : 1 ≤ k) :
    IsSeparator k (notColourable k : Finset (Sym2 (Fin n)) → Prop) :=
  isSeparator_of_between
    (fun _ hx ⟨h, hsub⟩ => not_clique_multi (by omega) h (clique_mono hsub hx))
    (fun _ hx => hx)

/-- **Counting lemma (B) for separators.** Only the values of `f` on the complete graphs on
`k` vertices are used. -/
theorem separator_no_cover {r v k : ℕ} {f : Finset (Sym2 (Fin n)) → Prop}
    (hf : ∀ S : Finset (Fin n), S.card = k → f (complete S)) (hv : v.choose 2 ≤ r)
    (D : Finset (Finset (Sym2 (Fin n)))) (hD : ∀ A ∈ D, A.card = r + 1)
    (I : Finset (Sym2 (Fin n)))
    (h : ∀ x : Finset (Sym2 (Fin n)), f x → dnf D x ∨ ¬ Disjoint I x) :
    n.choose k ≤ D.card * (n - (v + 1)).choose (k - (v + 1)) +
      I.card * (n - 2).choose (k - 2) := by
  refine no_cover hv D hD I fun x hx => ?_
  obtain ⟨S, hS, hall⟩ := hx
  have hsub : complete S ⊆ x := by
    intro e he
    induction e using Sym2.inductionOn with
    | mk a b =>
      obtain ⟨hab, ha, hb⟩ := (mk_mem_complete S a b).mp he
      exact hall a ha b hb hab
  rcases h (complete S) (hf S hS) with ⟨A, hA, hAS⟩ | hI
  · exact Or.inl ⟨A, hA, hAS.trans hsub⟩
  · exact Or.inr fun hdis => hI (hdis.mono_right hsub)

/-- **Counting lemma (A) for separators.** Only the values of `f` on the graphs `multi h`
with `c` colours are used. -/
theorem separator_no_cnf {c w s : ℕ} {f : Finset (Sym2 (Fin n)) → Prop}
    (hf : ∀ h : Fin n → Fin c, ¬ f (multi h)) (hw : (2 * w).choose 2 ≤ s)
    (C : Finset (Finset (Sym2 (Fin n)))) (hC : ∀ A ∈ C, A.card = s + 1)
    (h : ∀ x : Finset (Sym2 (Fin n)), cnf C x → f x) :
    c ^ n * c ^ (w + 1) ≤ C.card * c ^ n := by
  have hsub : (univ : Finset (Fin n → Fin c)) ⊆
      C.biUnion fun q => univ.filter fun g : Fin n → Fin c => Disjoint q (multi g) := by
    intro g _
    have hg : ¬ cnf C (multi g) := fun hcnf => hf g (h _ hcnf)
    unfold cnf at hg
    push Not at hg
    obtain ⟨q, hq, hdisj⟩ := hg
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨mem_univ _, hdisj⟩⟩
  calc c ^ n * c ^ (w + 1) = (univ : Finset (Fin n → Fin c)).card * c ^ (w + 1) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ (∑ q ∈ C, (univ.filter fun g : Fin n → Fin c => Disjoint q (multi g)).card) *
          c ^ (w + 1) := Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ q ∈ C, (univ.filter fun g : Fin n → Fin c => Disjoint q (multi g)).card *
          c ^ (w + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _q ∈ C, c ^ n := sum_le_sum fun q hq => card_mono_le hw q (hC q hq)
    _ = C.card * c ^ n := by rw [sum_const, smul_eq_mul]

/-- **The parametric lower bound for separators.** A monotone circuit with `t` gates that
computes any `k`-separator satisfies one of two inequalities, for all `r, s ≥ 1` and all `v`,
`w` with `v.choose 2 ≤ r` and `(2 * w).choose 2 ≤ s`. -/
theorem separator_criterion {k r s v w t : ℕ} {f : Finset (Sym2 (Fin n)) → Prop}
    (hf : IsSeparator k f) (hk : 2 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (hv : v.choose 2 ≤ r)
    (hw : (2 * w).choose 2 ≤ s) {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L)
    (hfL : f ∈ L) :
    (k - 1) ^ (w + 1) ≤ t * r ^ (s + 1) ∨
      n.choose k ≤ t * s ^ (r + 1) * (n - (v + 1)).choose (k - (v + 1)) +
        s * (n - 2).choose (k - 2) := by
  rcases criterion r s hr hs hL hfL with ⟨C, hC, hCc, hCf⟩ | ⟨D, hD, hDc, I, hI, hDf⟩
  · left
    have h0 := separator_no_cnf hf.2 hw C hC hCf
    rw [Nat.mul_comm C.card] at h0
    exact (Nat.le_of_mul_le_mul_left h0 (pow_pos (by omega) n)).trans hCc
  · exact Or.inr ((separator_no_cover hf.1 hv D hD I hDf).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hDc) (Nat.mul_le_mul_right _ hI)))

/-! ### Arithmetic -/

/-- The arithmetic behind the explicit bound: the two alternatives of the criterion with
`r = s = 8 * m ^ 2`, `w = 2 * m`, `v = 4 * m` both give `(k - 1) ^ m ≤ t`. -/
theorem lower_bound_arith {m k t : ℕ} (hm : 1 ≤ m) (hk : (8 * m ^ 2) ^ (8 * m) < k)
    (hn : k ^ 2 ≤ n)
    (h : (k - 1) ^ (2 * m + 1) ≤ t * (8 * m ^ 2) ^ (8 * m ^ 2 + 1) ∨
      n.choose k ≤ t * (8 * m ^ 2) ^ (8 * m ^ 2 + 1) *
        (n - (4 * m + 1)).choose (k - (4 * m + 1)) + 8 * m ^ 2 * (n - 2).choose (k - 2)) :
    (k - 1) ^ m ≤ t := by
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  have hexp' : 8 * m ^ 2 + 2 ≤ 8 * m * (m + 1) := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = 8 * m ^ 2 := ⟨_, rfl⟩
  rw [← ha] at hk hexp' h
  have ha8 : 8 ≤ a := by omega
  have ham : 4 * m + 1 ≤ a := by omega
  have haB : a ≤ a ^ (8 * m) := Nat.le_self_pow (by omega) a
  have hR : a ^ (a + 2) ≤ (a ^ (8 * m)) ^ (m + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hexp'
  rcases h with hA | hB
  · -- a small CNF below the separator
    obtain ⟨K, hK⟩ : ∃ K, K = k - 1 := ⟨_, rfl⟩
    rw [← hK] at hA ⊢
    have hBK : a ^ (8 * m) ≤ K := by omega
    have hKpos : 0 < K := by omega
    have h1 : a ^ (a + 1) ≤ K ^ (m + 1) :=
      calc a ^ (a + 1) ≤ a ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (a ^ (8 * m)) ^ (m + 1) := hR
        _ ≤ K ^ (m + 1) := Nat.pow_le_pow_left hBK _
    have h2 : K ^ m * K ^ (m + 1) ≤ t * K ^ (m + 1) :=
      calc K ^ m * K ^ (m + 1) = K ^ (2 * m + 1) := by
            rw [← pow_add]
            congr 1
            omega
        _ ≤ t * a ^ (a + 1) := hA
        _ ≤ t * K ^ (m + 1) := Nat.mul_le_mul_left _ h1
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos hKpos _)
  · -- a small DNF above the separator
    have hkk : k * k ≤ n := by
      rw [← sq]
      exact hn
    have hkn : k ≤ n := le_trans (Nat.le_mul_self k) hkk
    have hP1 := choose_sub_mul_pow_le (j := 4 * m + 1) (by omega) hkn hkk
    have hP2 := choose_sub_mul_pow_le (j := 2) (by omega) hkn hkk
    have hNpos : 0 < n.choose k := Nat.choose_pos hkn
    obtain ⟨N, hN⟩ : ∃ N, N = n.choose k := ⟨_, rfl⟩
    obtain ⟨P₁, hP₁⟩ : ∃ P, P = (n - (4 * m + 1)).choose (k - (4 * m + 1)) := ⟨_, rfl⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P, P = (n - 2).choose (k - 2) := ⟨_, rfl⟩
    obtain ⟨R, hR'⟩ : ∃ R, R = a ^ (a + 1) := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = k ^ (4 * m - 1) := ⟨_, rfl⟩
    rw [← hN, ← hP₁, ← hP₂, ← hR'] at hB
    rw [← hN, ← hP₁] at hP1
    rw [← hN, ← hP₂] at hP2
    rw [← hN] at hNpos
    have e1 : k ^ (4 * m + 1) = k ^ 2 * X := by
      rw [hX, ← pow_add]
      congr 1
      omega
    rw [e1] at hP1
    have h1 : N * (k ^ 2 * X) ≤ N * (t * R + a * X) := by
      calc N * (k ^ 2 * X) ≤ (t * R * P₁ + a * P₂) * (k ^ 2 * X) := Nat.mul_le_mul_right _ hB
        _ = t * R * (P₁ * (k ^ 2 * X)) + a * X * (P₂ * k ^ 2) := by ring
        _ ≤ t * R * N + a * X * N :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hP1) (Nat.mul_le_mul_left _ hP2)
        _ = N * (t * R + a * X) := by ring
    have h2 : k ^ 2 * X ≤ t * R + a * X := Nat.le_of_mul_le_mul_left h1 hNpos
    have h3 : 2 * a ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : 2 * (a * X) ≤ k ^ 2 * X := by
      calc 2 * (a * X) = 2 * a * X := by ring
        _ ≤ k ^ 2 * X := Nat.mul_le_mul_right _ h3
    have h5 : k ^ 2 * X ≤ t * (2 * R) := by linarith
    have h6 : 2 * R ≤ k ^ (m + 1) := by
      calc 2 * R ≤ a * a ^ (a + 1) := by
            rw [hR']
            exact Nat.mul_le_mul_right _ (by omega)
        _ = a ^ (a + 2) := by ring
        _ ≤ (a ^ (8 * m)) ^ (m + 1) := hR
        _ ≤ k ^ (m + 1) := Nat.pow_le_pow_left hk.le _
    have h7 : k ^ (3 * m) * k ^ (m + 1) ≤ t * k ^ (m + 1) := by
      calc k ^ (3 * m) * k ^ (m + 1) = k ^ 2 * X := by
            rw [hX, ← pow_add, ← pow_add]
            congr 1
            omega
        _ ≤ t * (2 * R) := h5
        _ ≤ t * k ^ (m + 1) := Nat.mul_le_mul_left _ h6
    have h8 : k ^ (3 * m) ≤ t := Nat.le_of_mul_le_mul_right h7 (pow_pos (by omega) _)
    calc (k - 1) ^ m ≤ k ^ m := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ ≤ k ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ t := h8

/-- If `k > (128 * d ^ 2) ^ (32 * d)`, then `(k ^ 2) ^ d ≤ (k - 1) ^ (4 * d)`. -/
theorem sq_pow_le_pred_pow {d k : ℕ} (hd : 1 ≤ d) (hk : (128 * d ^ 2) ^ (32 * d) < k) :
    (k ^ 2) ^ d ≤ (k - 1) ^ (4 * d) := by
  obtain ⟨K, hK⟩ : ∃ K, K = k - 1 := ⟨_, rfl⟩
  rw [← hK]
  have hK1 : k = K + 1 := by omega
  have hK2 : 128 ≤ K := by
    have h0 : 128 * d ^ 2 ≤ (128 * d ^ 2) ^ (32 * d) := Nat.le_self_pow (by omega) _
    have h1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
    omega
  have h2 : K + 1 ≤ K ^ 2 := by nlinarith
  calc (k ^ 2) ^ d = ((K + 1) ^ 2) ^ d := by rw [hK1]
    _ ≤ ((K ^ 2) ^ 2) ^ d := Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 2) d
    _ = K ^ (4 * d) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring

/-! ### The lower bound for separators -/

/-- **Monotone separators of `k`-cliques from `(k - 1)`-colourable graphs are large.** If
`k > (8 * m ^ 2) ^ (8 * m)` and `n ≥ k ^ 2`, every monotone circuit that computes a
`k`-separator on `n` vertices has at least `(k - 1) ^ m` gates. -/
theorem separator_lower_bound {m k t : ℕ} {f : Finset (Sym2 (Fin n)) → Prop}
    (hf : IsSeparator k f) (hm : 1 ≤ m) (hk : (8 * m ^ 2) ^ (8 * m) < k) (hn : k ^ 2 ≤ n)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hfL : f ∈ L) :
    (k - 1) ^ m ≤ t := by
  have hmm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hk2 : 2 ≤ k := by
    have h0 : 1 ≤ (8 * m ^ 2) ^ (8 * m) := Nat.one_le_pow _ _ (by omega)
    omega
  have hw : (2 * (2 * m)).choose 2 ≤ 8 * m ^ 2 := by
    have e : 2 * (2 * m) = 4 * m := by ring
    rw [e]
    exact choose_two_le m
  exact lower_bound_arith hm hk hn
    (separator_criterion (v := 4 * m) (w := 2 * m) hf hk2 (by omega) (by omega)
      (choose_two_le m) hw hL hfL)

/-- The clique bound of `CliqueMonotone.lean` is the special case `f = clique k`. -/
example {m k t : ℕ} (hm : 1 ≤ m) (hk : (8 * m ^ 2) ^ (8 * m) < k) (hn : k ^ 2 ≤ n)
    {L : List (Finset (Sym2 (Fin n)) → Prop)} (hL : MProg t L) (hf : clique k ∈ L) :
    (k - 1) ^ m ≤ t :=
  separator_lower_bound (isSeparator_clique ((Nat.zero_le _).trans_lt hk)) hm hk hn hL hf

/-- **The separator bound is superpolynomial.** On `n = k ^ 2` vertices, every monotone
circuit that computes a `k`-separator has at least `n ^ d` gates as soon as
`k > (128 * d ^ 2) ^ (32 * d)`. -/
theorem separator_superpolynomial {d k t : ℕ} {f : Finset (Sym2 (Fin (k ^ 2))) → Prop}
    (hf : IsSeparator k f) (hd : 1 ≤ d) (hk : (128 * d ^ 2) ^ (32 * d) < k)
    {L : List (Finset (Sym2 (Fin (k ^ 2))) → Prop)} (hL : MProg t L) (hfL : f ∈ L) :
    (k ^ 2) ^ d ≤ t := by
  have e1 : 8 * (4 * d) ^ 2 = 128 * d ^ 2 := by ring
  have e2 : 8 * (4 * d) = 32 * d := by ring
  have h := separator_lower_bound (m := 4 * d) hf (by omega)
    (by
      rw [e1, e2]
      exact hk) le_rfl hL hfL
  exact (sq_pow_le_pred_pow hd hk).trans h

/-! ### The clique-colouring formulas -/

/-- The variables of the clique-colouring formulas: an edge variable `p e` for every pair
`e`, a variable `q (i, u)` saying that the `i`-th clique vertex is `u`, and a variable
`r (u, c)` saying that the vertex `u` has colour `c`. -/
abbrev CCVar (n k : ℕ) : Type := Sym2 (Fin n) ⊕ ((Fin k × Fin n) ⊕ (Fin n × Fin (k - 1)))

variable {k : ℕ}

/-- The `i`-th clique vertex is some vertex. -/
def someVertex (n : ℕ) {k : ℕ} (i : Fin k) : SAT.Clause (CCVar n k) :=
  (List.finRange n).map fun u => (Sum.inr (Sum.inl (i, u)), true)

/-- The `i`-th and the `j`-th clique vertex are not both `u`. -/
def distinctVertex (i j : Fin k) (u : Fin n) : SAT.Clause (CCVar n k) :=
  [(Sum.inr (Sum.inl (i, u)), false), (Sum.inr (Sum.inl (j, u)), false)]

/-- If the `i`-th clique vertex is `u` and the `j`-th is `v`, then `s(u, v)` is an edge. -/
def cliqueEdge (i j : Fin k) (u v : Fin n) : SAT.Clause (CCVar n k) :=
  [(Sum.inr (Sum.inl (i, u)), false), (Sum.inr (Sum.inl (j, v)), false),
    (Sum.inl s(u, v), true)]

/-- The vertex `u` has some colour. -/
def someColour (k : ℕ) {n : ℕ} (u : Fin n) : SAT.Clause (CCVar n k) :=
  (List.finRange (k - 1)).map fun c => (Sum.inr (Sum.inr (u, c)), true)

/-- If `s(u, v)` is an edge, then `u` and `v` do not both have colour `c`. -/
def properEdge (u v : Fin n) (c : Fin (k - 1)) : SAT.Clause (CCVar n k) :=
  [(Sum.inl s(u, v), false), (Sum.inr (Sum.inr (u, c)), false),
    (Sum.inr (Sum.inr (v, c)), false)]

/-- **The clique formula** `A(p, q)`: the `q` variables name `k` different vertices, and any
two of them are joined by an edge. The edge variables occur only positively. -/
def cliqueCNF (n k : ℕ) : SAT.CNF (CCVar n k) :=
  (List.finRange k).map (someVertex n) ++
    ((List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
      if i = j then [] else (List.finRange n).map fun u => distinctVertex i j u) ++
    ((List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
      if i = j then [] else (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
        if u = v then [] else [cliqueEdge i j u v])

/-- **The colouring formula** `B(p, r)`: the `r` variables give every vertex a colour out of
`k - 1`, and the two ends of an edge never share a colour. The edge variables occur only
negatively. -/
def colourCNF (n k : ℕ) : SAT.CNF (CCVar n k) :=
  (List.finRange n).map (someColour k) ++
    ((List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
      if u = v then [] else (List.finRange (k - 1)).map fun c => properEdge u v c)

/-- Membership in a list of the form `for i ≠ j, F i j`. -/
theorem mem_flatMap_ne {m : ℕ} {β : Type} (F : Fin m → Fin m → List β) (x : β) :
    (x ∈ (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j =>
      if i = j then [] else F i j) ↔ ∃ i j, i ≠ j ∧ x ∈ F i j := by
  constructor
  · intro h
    obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    by_cases hij : i = j
    · simp [hij] at h
    · simp only [hij, ↓reduceIte] at h
      exact ⟨i, j, hij, h⟩
  · rintro ⟨i, j, hij, h⟩
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
    simp only [hij, ↓reduceIte]
    exact h

/-- The clauses of the clique formula. -/
theorem mem_cliqueCNF {C : SAT.Clause (CCVar n k)} : C ∈ cliqueCNF n k ↔
    (∃ i, C = someVertex n i) ∨ (∃ i j u, i ≠ j ∧ C = distinctVertex i j u) ∨
      ∃ i j u v, i ≠ j ∧ u ≠ v ∧ C = cliqueEdge i j u v := by
  unfold cliqueCNF
  rw [List.mem_append, List.mem_append, mem_flatMap_ne, mem_flatMap_ne, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · constructor
    · rintro ⟨i, j, hij, h⟩
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp h
      exact ⟨i, j, u, hij, rfl⟩
    · rintro ⟨i, j, u, hij, rfl⟩
      exact ⟨i, j, hij, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩
  · constructor
    · rintro ⟨i, j, hij, h⟩
      obtain ⟨u, v, huv, h⟩ := (mem_flatMap_ne _ _).mp h
      exact ⟨i, j, u, v, hij, huv, List.mem_singleton.mp h⟩
    · rintro ⟨i, j, u, v, hij, huv, rfl⟩
      exact ⟨i, j, hij, (mem_flatMap_ne _ _).mpr ⟨u, v, huv, List.mem_singleton.mpr rfl⟩⟩

/-- The clauses of the colouring formula. -/
theorem mem_colourCNF {C : SAT.Clause (CCVar n k)} : C ∈ colourCNF n k ↔
    (∃ u, C = someColour k u) ∨ ∃ u v c, u ≠ v ∧ C = properEdge u v c := by
  unfold colourCNF
  rw [List.mem_append, mem_flatMap_ne]
  refine or_congr ?_ ?_
  · constructor
    · intro h
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp h
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  · constructor
    · rintro ⟨u, v, huv, h⟩
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
      exact ⟨u, v, c, huv, rfl⟩
    · rintro ⟨u, v, c, huv, rfl⟩
      exact ⟨u, v, huv, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩

/-- **(i)** In the clique formula the edge variables occur only positively, and there are
no colour variables. -/
theorem cliqueCNF_lits (n k : ℕ) : ∀ c ∈ cliqueCNF n k, ∀ l ∈ c,
    (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b) := by
  intro c hc l hl
  rcases mem_cliqueCNF.mp hc with ⟨i, rfl⟩ | ⟨i, j, u, -, rfl⟩ | ⟨i, j, u, v, -, -, rfl⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl
    exact Or.inr ⟨(i, u), true, rfl⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inr ⟨(i, u), false, rfl⟩
    · rw [List.mem_singleton.mp hl]
      exact Or.inr ⟨(j, u), false, rfl⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inr ⟨(i, u), false, rfl⟩
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr ⟨(j, v), false, rfl⟩
      · rw [List.mem_singleton.mp hl]
        exact Or.inl ⟨s(u, v), rfl⟩

/-- **(ii)** The colouring formula has no clique variables. -/
theorem colourCNF_lits (n k : ℕ) : ∀ c ∈ colourCNF n k, ∀ l ∈ c,
    (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b) := by
  intro c hc l hl
  rcases mem_colourCNF.mp hc with ⟨u, rfl⟩ | ⟨u, v, c, -, rfl⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
    exact Or.inr ⟨(u, c), true, rfl⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inl ⟨s(u, v), false, rfl⟩
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr ⟨(u, c), false, rfl⟩
      · rw [List.mem_singleton.mp hl]
        exact Or.inr ⟨(v, c), false, rfl⟩

/-- The assignment that describes the complete graph on `S` and the enumeration `e` of its
vertices. -/
def cliqueAsg (S : Finset (Fin n)) (e : Fin k → Fin n) : CCVar n k → Bool
  | Sum.inl p => decide (p ∈ complete S)
  | Sum.inr (Sum.inl (i, u)) => decide (e i = u)
  | Sum.inr (Sum.inr _) => false

/-- The assignment that describes the graph `multi h` and its colouring `h`. -/
def colourAsg (h : Fin n → Fin (k - 1)) : CCVar n k → Bool
  | Sum.inl p => decide (p ∈ multi h)
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (u, c)) => decide (h u = c)

/-- **(iii)** The clique formula is satisfiable on every complete graph on `k` vertices. -/
theorem cliqueCNF_sat {S : Finset (Fin n)} (hS : S.card = k) :
    ∃ a : CCVar n k → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ complete S)) ∧
      SAT.satCNF a (cliqueCNF n k) := by
  have hinj : Function.Injective (S.orderEmbOfFin hS) := (S.orderEmbOfFin hS).injective
  have hmem : ∀ i, S.orderEmbOfFin hS i ∈ S := fun i => S.orderEmbOfFin_mem hS i
  obtain ⟨e, he⟩ : ∃ e : Fin k → Fin n, e = S.orderEmbOfFin hS := ⟨_, rfl⟩
  rw [← he] at hinj hmem
  refine ⟨cliqueAsg S e, fun p => rfl, fun C hC => ?_⟩
  rcases mem_cliqueCNF.mp hC with ⟨i, rfl⟩ | ⟨i, j, u, hij, rfl⟩ | ⟨i, j, u, v, hij, huv, rfl⟩
  · exact ⟨(Sum.inr (Sum.inl (i, e i)), true),
      List.mem_map.mpr ⟨e i, List.mem_finRange _, rfl⟩, decide_eq_true rfl⟩
  · by_cases hi : e i = u
    · have hj : e j ≠ u := fun hj => hij (hinj (hi.trans hj.symm))
      exact ⟨(Sum.inr (Sum.inl (j, u)), false), by simp [distinctVertex], decide_eq_false hj⟩
    · exact ⟨(Sum.inr (Sum.inl (i, u)), false), by simp [distinctVertex], decide_eq_false hi⟩
  · by_cases hi : e i = u
    · by_cases hj : e j = v
      · refine ⟨(Sum.inl s(u, v), true), by simp [cliqueEdge], decide_eq_true ?_⟩
        refine (mk_mem_complete S u v).mpr ⟨huv, ?_, ?_⟩
        · rw [← hi]
          exact hmem i
        · rw [← hj]
          exact hmem j
      · exact ⟨(Sum.inr (Sum.inl (j, v)), false), by simp [cliqueEdge], decide_eq_false hj⟩
    · exact ⟨(Sum.inr (Sum.inl (i, u)), false), by simp [cliqueEdge], decide_eq_false hi⟩

/-- **(iv)** The colouring formula is satisfiable on every graph `multi h`. -/
theorem colourCNF_sat (h : Fin n → Fin (k - 1)) :
    ∃ a : CCVar n k → Bool, (∀ p, a (Sum.inl p) = decide (p ∈ multi h)) ∧
      SAT.satCNF a (colourCNF n k) := by
  refine ⟨colourAsg h, fun p => rfl, fun C hC => ?_⟩
  rcases mem_colourCNF.mp hC with ⟨u, rfl⟩ | ⟨u, v, c, huv, rfl⟩
  · exact ⟨(Sum.inr (Sum.inr (u, h u)), true),
      List.mem_map.mpr ⟨h u, List.mem_finRange _, rfl⟩, decide_eq_true rfl⟩
  · by_cases hu : h u = c
    · by_cases hv : h v = c
      · refine ⟨(Sum.inl s(u, v), false), by simp [properEdge], decide_eq_false ?_⟩
        intro hmem
        rcases (mk_mem_multi h u v).mp hmem with h1 | h1
        · exact huv h1
        · exact h1 (hu.trans hv.symm)
      · exact ⟨(Sum.inr (Sum.inr (v, c)), false), by simp [properEdge], decide_eq_false hv⟩
    · exact ⟨(Sum.inr (Sum.inr (u, c)), false), by simp [properEdge], decide_eq_false hu⟩

/-- **(v)** A graph with a `k`-clique has no proper colouring with `k - 1` colours, so the
two formulas together are unsatisfiable. -/
theorem clique_colouring_unsat (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ SAT.Satisfiable (cliqueCNF n k ++ colourCNF n k) := by
  rintro ⟨a, ha⟩
  obtain ⟨hA, hB⟩ := (SAT.satCNF_append a _ _).mp ha
  have hq : ∀ i : Fin k, ∃ u : Fin n, a (Sum.inr (Sum.inl (i, u))) = true := by
    intro i
    obtain ⟨l, hl, hal⟩ := hA _ (mem_cliqueCNF.mpr (Or.inl ⟨i, rfl⟩))
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl
    exact ⟨u, hal⟩
  have hr : ∀ u : Fin n, ∃ c : Fin (k - 1), a (Sum.inr (Sum.inr (u, c))) = true := by
    intro u
    obtain ⟨l, hl, hal⟩ := hB _ (mem_colourCNF.mpr (Or.inl ⟨u, rfl⟩))
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
    exact ⟨c, hal⟩
  choose U hU using hq
  choose col hcol using hr
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => col (U i))
    (by
      rw [Fintype.card_fin, Fintype.card_fin]
      omega)
  have heq' : col (U i) = col (U j) := heq
  -- the two clique vertices are different
  have hne : U i ≠ U j := by
    intro hUU
    obtain ⟨l, hl, hal⟩ := hA _ (mem_cliqueCNF.mpr (Or.inr (Or.inl ⟨i, j, U i, hij, rfl⟩)))
    rcases List.mem_cons.mp hl with rfl | hl
    · have h1 : a (Sum.inr (Sum.inl (i, U i))) = false := hal
      rw [hU i] at h1
      exact Bool.noConfusion h1
    · rw [List.mem_singleton.mp hl] at hal
      have h1 : a (Sum.inr (Sum.inl (j, U i))) = false := hal
      rw [hUU, hU j] at h1
      exact Bool.noConfusion h1
  -- so they are joined by an edge
  have hedge : a (Sum.inl s(U i, U j)) = true := by
    obtain ⟨l, hl, hal⟩ := hA _
      (mem_cliqueCNF.mpr (Or.inr (Or.inr ⟨i, j, U i, U j, hij, hne, rfl⟩)))
    rcases List.mem_cons.mp hl with rfl | hl
    · have h1 : a (Sum.inr (Sum.inl (i, U i))) = false := hal
      rw [hU i] at h1
      exact Bool.noConfusion h1
    · rcases List.mem_cons.mp hl with rfl | hl
      · have h1 : a (Sum.inr (Sum.inl (j, U j))) = false := hal
        rw [hU j] at h1
        exact Bool.noConfusion h1
      · rw [List.mem_singleton.mp hl] at hal
        exact hal
  -- but they have the same colour
  obtain ⟨l, hl, hal⟩ := hB _
    (mem_colourCNF.mpr (Or.inr ⟨U i, U j, col (U i), hne, rfl⟩))
  rcases List.mem_cons.mp hl with rfl | hl
  · have h1 : a (Sum.inl s(U i, U j)) = false := hal
    rw [hedge] at h1
    exact Bool.noConfusion h1
  · rcases List.mem_cons.mp hl with rfl | hl
    · have h1 : a (Sum.inr (Sum.inr (U i, col (U i)))) = false := hal
      rw [hcol (U i)] at h1
      exact Bool.noConfusion h1
    · rw [List.mem_singleton.mp hl] at hal
      have h1 : a (Sum.inr (Sum.inr (U j, col (U i)))) = false := hal
      rw [heq', hcol (U j)] at h1
      exact Bool.noConfusion h1

/-- **(v), continued.** So the clique-colouring formulas have resolution refutations. -/
theorem clique_colouring_refutable (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ L, Haken.ResLines (cliqueCNF n k ++ colourCNF n k) L ∧ [] ∈ L :=
  Haken.exists_lines_of_res ((SAT.unsat_iff_res _).mp (clique_colouring_unsat n hk))

/-! ### Resolution refutations of the clique-colouring formulas (conditional)

The theorems of this section have the hypothesis `InterpolationProperty n k`. It is an
explicit argument, not an axiom, and it is not proved in this file. -/

/-- **Monotone feasible interpolation for the clique-colouring formulas** (a statement, not
a theorem of this file). Every resolution refutation `L` of `cliqueCNF n k ++ colourCNF n k`
yields a monotone circuit with at most `2 * L.length` gates for a function `g` of the edge
variables such that the clique formula has no solution on `x` when `g x` is false, and the
colouring formula has no solution on `x` when `g x` is true. -/
def InterpolationProperty (n k : ℕ) : Prop :=
  ∀ {L : List (SAT.Clause (CCVar n k))},
    Haken.ResLines (cliqueCNF n k ++ colourCNF n k) L → [] ∈ L →
    ∃ (t : ℕ) (M : List (Finset (Sym2 (Fin n)) → Prop)) (g : Finset (Sym2 (Fin n)) → Prop),
      MProg t M ∧ g ∈ M ∧ t ≤ 2 * L.length ∧
      (∀ x : Finset (Sym2 (Fin n)), ¬ g x → ¬ ∃ a : CCVar n k → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a (cliqueCNF n k)) ∧
      (∀ x : Finset (Sym2 (Fin n)), g x → ¬ ∃ a : CCVar n k → Bool,
        (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a (colourCNF n k))

/-- The general monotone interpolation statement for split formulas `A(p, q) ∧ B(p, r)`, with
`p` only positive in `A`, gives `InterpolationProperty`: its two syntactic hypotheses are
`cliqueCNF_lits` and `colourCNF_lits`. The general statement is a hypothesis here. -/
theorem interpolationProperty_of_general
    (H : ∀ {P Q R : Type} [Fintype P] [DecidableEq P] (A B : SAT.CNF (P ⊕ (Q ⊕ R))),
      (∀ c ∈ A, ∀ l ∈ c, (∃ p, l = (Sum.inl p, true)) ∨ ∃ q b, l = (Sum.inr (Sum.inl q), b)) →
      (∀ c ∈ B, ∀ l ∈ c, (∃ p b, l = (Sum.inl p, b)) ∨ ∃ r b, l = (Sum.inr (Sum.inr r), b)) →
      ∀ {L : List (SAT.Clause (P ⊕ (Q ⊕ R)))}, Haken.ResLines (A ++ B) L → [] ∈ L →
      ∃ (t : ℕ) (M : List (Finset P → Prop)) (g : Finset P → Prop),
        MProg t M ∧ g ∈ M ∧ t ≤ 2 * L.length ∧
        (∀ x : Finset P, ¬ g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
          (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a A) ∧
        (∀ x : Finset P, g x → ¬ ∃ a : P ⊕ (Q ⊕ R) → Bool,
          (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a B))
    (n k : ℕ) : InterpolationProperty n k :=
  fun hL h0 => H (cliqueCNF n k) (colourCNF n k) (cliqueCNF_lits n k) (colourCNF_lits n k) hL h0

/-- An interpolant of the clique-colouring formulas is a `k`-separator. -/
theorem isSeparator_of_interpolant {g : Finset (Sym2 (Fin n)) → Prop}
    (h1 : ∀ x : Finset (Sym2 (Fin n)), ¬ g x → ¬ ∃ a : CCVar n k → Bool,
      (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a (cliqueCNF n k))
    (h2 : ∀ x : Finset (Sym2 (Fin n)), g x → ¬ ∃ a : CCVar n k → Bool,
      (∀ p, a (Sum.inl p) = decide (p ∈ x)) ∧ SAT.satCNF a (colourCNF n k)) :
    IsSeparator k g := by
  refine ⟨fun S hS => ?_, fun h hg => h2 _ hg (colourCNF_sat h)⟩
  by_contra hg
  exact h1 _ hg (cliqueCNF_sat hS)

/-- **Conditional: resolution refutations of the clique-colouring formulas are long.**
Assume `InterpolationProperty n k`. If `k > (8 * m ^ 2) ^ (8 * m)` and `n ≥ k ^ 2`, every
resolution refutation `L` of `cliqueCNF n k ++ colourCNF n k` has `(k - 1) ^ m ≤ 2 * |L|`. -/
theorem clique_colouring_lower_bound (hI : InterpolationProperty n k) {m : ℕ} (hm : 1 ≤ m)
    (hk : (8 * m ^ 2) ^ (8 * m) < k) (hn : k ^ 2 ≤ n) {L : List (SAT.Clause (CCVar n k))}
    (hL : Haken.ResLines (cliqueCNF n k ++ colourCNF n k) L) (h0 : [] ∈ L) :
    (k - 1) ^ m ≤ 2 * L.length := by
  obtain ⟨t, M, g, hM, hg, ht, h1, h2⟩ := hI hL h0
  exact (separator_lower_bound (isSeparator_of_interpolant h1 h2) hm hk hn hM hg).trans ht

/-- **Conditional: the bound is superpolynomial.** Assume `InterpolationProperty (k ^ 2) k`.
If `k > (128 * d ^ 2) ^ (32 * d)`, every resolution refutation `L` of the clique-colouring
formulas on `n = k ^ 2` vertices has `n ^ d ≤ 2 * |L|`. -/
theorem clique_colouring_superpolynomial {d k : ℕ} (hI : InterpolationProperty (k ^ 2) k)
    (hd : 1 ≤ d) (hk : (128 * d ^ 2) ^ (32 * d) < k) {L : List (SAT.Clause (CCVar (k ^ 2) k))}
    (hL : Haken.ResLines (cliqueCNF (k ^ 2) k ++ colourCNF (k ^ 2) k) L) (h0 : [] ∈ L) :
    (k ^ 2) ^ d ≤ 2 * L.length := by
  obtain ⟨t, M, g, hM, hg, ht, h1, h2⟩ := hI hL h0
  exact (separator_superpolynomial (isSeparator_of_interpolant h1 h2) hd hk hM hg).trans ht

end PvsNP.Clique
