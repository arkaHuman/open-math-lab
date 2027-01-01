import PvsNP.SumCheck
import PvsNP.CSP

/-!
# Counting satisfying assignments with the sum-check protocol

A CNF `φ` in `n` variables is turned into a polynomial `cnfPoly φ` that takes the value `1`
at the satisfying assignments and `0` at the other points of the Boolean cube
(`eval_cnfPoly`). Its degree in each variable is at most the number of literals of `φ`
(`degreeOf_cnfPoly`), and its sum over the cube is the number of satisfying assignments
(`cubeSum_satFun`).

* `lowDeg_eval`: the sum-check protocol applies to every polynomial of bounded degree in
  each variable.
* `count_protocol`: over any finite field, the honest prover convinces the verifier of the
  number of satisfying assignments, and a claim that is wrong in the field survives with
  probability at most `n * litCount φ / |F|`.
* `unsat_protocol`: over `ZMod p` with `2 ^ n < p`, an unsatisfiable formula is always
  accepted, and a satisfiable one is accepted with probability at most
  `n * litCount φ / p`, whatever the prover does.

This is the combinatorial core of `coNP ⊆ IP`. The verifier's work (arithmetic in `ZMod p`
and one evaluation of `cnfPoly φ`) is not measured here on a Turing machine.
-/

namespace PvsNP.SumCheck

open MvPolynomial Finset Classical PvsNP.SAT

variable {F : Type} [Field F]

/-- Give the first variable of a polynomial a fixed value. -/
noncomputable def fixFirst {n : ℕ} (r : F) (g : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin n) F :=
  Polynomial.eval (C r) (finSuccEquiv F n g)

theorem eval_fixFirst {n : ℕ} (r : F) (g : MvPolynomial (Fin (n + 1)) F) (y : Fin n → F) :
    eval y (fixFirst r g) = eval (Fin.cons r y) g := by
  rw [eval_eq_eval_mv_eval', Polynomial.eval_map]
  unfold fixFirst
  have h := Polynomial.eval₂_hom (p := finSuccEquiv F n g) (eval y) (C r)
  rw [eval_C] at h
  exact h.symm

theorem degreeOf_fixFirst {n : ℕ} (r : F) (g : MvPolynomial (Fin (n + 1)) F) (j : Fin n) :
    degreeOf j (fixFirst r g) ≤ degreeOf j.succ g := by
  unfold fixFirst
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun e _ => ?_)
  show degreeOf j ((finSuccEquiv F n g).coeff e * C r ^ e) ≤ degreeOf j.succ g
  rw [← C_pow]
  exact (degreeOf_mul_C_le _ j _).trans (degreeOf_coeff_finSuccEquiv g j e)

/-- The protocol applies to polynomials of degree at most `d` in each variable. -/
theorem lowDeg_eval (d : ℕ) : ∀ {n : ℕ} (g : MvPolynomial (Fin n) F),
    (∀ i, degreeOf i g ≤ d) → LowDeg d fun x => eval x g := by
  intro n
  induction n with
  | zero =>
    intro g _
    exact trivial
  | succ n ih =>
    intro g hd
    refine (lowDeg_succ d _).mpr ⟨⟨∑ b : Fin n → Bool,
      Polynomial.map (eval (bits b)) (finSuccEquiv F n g), ?_, fun X => ?_⟩, fun r => ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      refine Polynomial.natDegree_map_le.trans ?_
      rw [natDegree_finSuccEquiv]
      exact hd 0
    · rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun b _ => (eval_eq_eval_mv_eval' (bits b) X g).symm
    · have h := ih (fixFirst r g) fun j => (degreeOf_fixFirst r g j).trans (hd j.succ)
      have he : (fun y => eval y (fixFirst r g)) = fun y => eval (Fin.cons r y) g :=
        funext fun y => eval_fixFirst r g y
      rwa [he] at h

/-! ### Arithmetization -/

/-- The polynomial of a literal. -/
noncomputable def litPoly (F : Type) [Field F] {n : ℕ} (l : Lit (Fin n)) :
    MvPolynomial (Fin n) F :=
  if l.2 then X l.1 else 1 - X l.1

/-- The polynomial that is `1` exactly where all literals of the clause fail. -/
noncomputable def missPoly (F : Type) [Field F] {n : ℕ} (cl : Clause (Fin n)) :
    MvPolynomial (Fin n) F :=
  (cl.map fun l => 1 - litPoly F l).prod

/-- The polynomial of a clause. -/
noncomputable def clausePoly (F : Type) [Field F] {n : ℕ} (cl : Clause (Fin n)) :
    MvPolynomial (Fin n) F :=
  1 - missPoly F cl

/-- The polynomial of a CNF. -/
noncomputable def cnfPoly (F : Type) [Field F] {n : ℕ} (φ : CNF (Fin n)) :
    MvPolynomial (Fin n) F :=
  (φ.map (clausePoly F)).prod

theorem eval_litPoly {n : ℕ} (a : Fin n → Bool) (l : Lit (Fin n)) :
    eval (bits a) (litPoly F l) = if a l.1 = l.2 then 1 else 0 := by
  obtain ⟨v, b⟩ := l
  unfold litPoly
  cases b <;> cases h : a v <;> simp [bits, h]

theorem missPoly_cons {n : ℕ} (l : Lit (Fin n)) (cl : Clause (Fin n)) :
    missPoly F (l :: cl) = (1 - litPoly F l) * missPoly F cl := by
  simp [missPoly]

theorem eval_missPoly {n : ℕ} (a : Fin n → Bool) (cl : Clause (Fin n)) :
    eval (bits a) (missPoly F cl) = if satClause a cl then 0 else 1 := by
  induction cl with
  | nil => simp [missPoly, satClause]
  | cons l cl ih =>
    have hc : satClause a (l :: cl) ↔ a l.1 = l.2 ∨ satClause a cl := by simp [satClause]
    rw [missPoly_cons, map_mul, map_sub, map_one, eval_litPoly, ih]
    by_cases h1 : a l.1 = l.2 <;> by_cases h2 : satClause a cl <;> simp [hc, h1, h2]

theorem eval_clausePoly {n : ℕ} (a : Fin n → Bool) (cl : Clause (Fin n)) :
    eval (bits a) (clausePoly F cl) = if satClause a cl then 1 else 0 := by
  unfold clausePoly
  rw [map_sub, map_one, eval_missPoly]
  split_ifs <;> simp

theorem cnfPoly_cons {n : ℕ} (cl : Clause (Fin n)) (φ : CNF (Fin n)) :
    cnfPoly F (cl :: φ) = clausePoly F cl * cnfPoly F φ := by
  simp [cnfPoly]

/-- On the Boolean cube the polynomial of `φ` is the indicator of the satisfying
assignments. -/
theorem eval_cnfPoly {n : ℕ} (a : Fin n → Bool) (φ : CNF (Fin n)) :
    eval (bits a) (cnfPoly F φ) = if satCNF a φ then 1 else 0 := by
  induction φ with
  | nil => simp [cnfPoly, satCNF]
  | cons cl φ ih =>
    have hc : satCNF a (cl :: φ) ↔ satClause a cl ∧ satCNF a φ := by simp [satCNF]
    rw [cnfPoly_cons, map_mul, eval_clausePoly, ih]
    by_cases h1 : satClause a cl <;> by_cases h2 : satCNF a φ <;> simp [hc, h1, h2]

theorem degreeOf_litPoly {n : ℕ} (i : Fin n) (l : Lit (Fin n)) :
    degreeOf i (litPoly F l) ≤ 1 := by
  have hX : degreeOf i (X l.1 : MvPolynomial (Fin n) F) ≤ 1 := by
    rw [degreeOf_X]
    split_ifs <;> simp
  unfold litPoly
  split_ifs
  · exact hX
  · exact (degreeOf_sub_le i _ _).trans (max_le (by simp) hX)

theorem degreeOf_missPoly {n : ℕ} (i : Fin n) (cl : Clause (Fin n)) :
    degreeOf i (missPoly F cl) ≤ cl.length := by
  induction cl with
  | nil => simp [missPoly]
  | cons l cl ih =>
    rw [missPoly_cons, List.length_cons]
    have h1 : degreeOf i (1 - litPoly F l) ≤ 1 :=
      (degreeOf_sub_le i _ _).trans (max_le (by simp) (degreeOf_litPoly i l))
    exact (degreeOf_mul_le i _ _).trans (by omega)

theorem degreeOf_clausePoly {n : ℕ} (i : Fin n) (cl : Clause (Fin n)) :
    degreeOf i (clausePoly F cl) ≤ cl.length :=
  (degreeOf_sub_le i _ _).trans (max_le (by simp) (degreeOf_missPoly i cl))

/-- The number of literals of a CNF. -/
def litCount {n : ℕ} (φ : CNF (Fin n)) : ℕ := (φ.map List.length).sum

theorem degreeOf_cnfPoly {n : ℕ} (i : Fin n) (φ : CNF (Fin n)) :
    degreeOf i (cnfPoly F φ) ≤ litCount φ := by
  induction φ with
  | nil => simp [cnfPoly]
  | cons cl φ ih =>
    have hl : litCount (cl :: φ) = cl.length + litCount φ := by simp [litCount]
    rw [cnfPoly_cons, hl]
    exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add (degreeOf_clausePoly i cl) ih)

/-- The function the protocol is run on. -/
noncomputable def satFun (F : Type) [Field F] {n : ℕ} (φ : CNF (Fin n)) : (Fin n → F) → F :=
  fun x => eval x (cnfPoly F φ)

theorem lowDeg_satFun {n : ℕ} (φ : CNF (Fin n)) : LowDeg (litCount φ) (satFun F φ) :=
  lowDeg_eval _ _ fun i => degreeOf_cnfPoly i φ

/-- The number of satisfying assignments. -/
noncomputable def numSat {n : ℕ} (φ : CNF (Fin n)) : ℕ :=
  (univ.filter fun a : Fin n → Bool => satCNF a φ).card

theorem cubeSum_satFun {n : ℕ} (φ : CNF (Fin n)) : cubeSum (satFun F φ) = (numSat φ : F) := by
  unfold cubeSum satFun numSat
  simp_rw [eval_cnfPoly]
  rw [Finset.sum_boole]

theorem numSat_eq_zero {n : ℕ} (φ : CNF (Fin n)) : numSat φ = 0 ↔ ¬ Satisfiable φ := by
  unfold numSat Satisfiable
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem numSat_le {n : ℕ} (φ : CNF (Fin n)) : numSat φ ≤ 2 ^ n := by
  unfold numSat
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Counting satisfying assignments interactively.** The honest prover is always accepted
for the true count, and a count that is wrong in `F` is accepted for at most
`n * litCount φ * |F| ^ (n - 1)` of the `|F| ^ n` challenge vectors. -/
theorem count_protocol [Fintype F] {n : ℕ} (φ : CNF (Fin n)) :
    (∀ r, accepts (litCount φ) (honest (litCount φ) (satFun F φ) (lowDeg_satFun φ))
        (satFun F φ) (numSat φ : F) r) ∧
    ∀ K : F, K ≠ (numSat φ : F) → ∀ P : Prover F n,
      count (litCount φ) P (satFun F φ) K * Fintype.card F ≤
        n * litCount φ * Fintype.card F ^ n := by
  refine ⟨fun r => ?_, fun K hK P => ?_⟩
  · have h := completeness (litCount φ) (satFun F φ) (lowDeg_satFun φ) r
    rwa [cubeSum_satFun] at h
  · exact soundness (litCount φ) P (satFun F φ) K (lowDeg_satFun φ) (by rwa [cubeSum_satFun])

/-- **An interactive proof of unsatisfiability.** Over `ZMod p` with `2 ^ n < p`: if `φ` is
unsatisfiable, the honest prover is always accepted for the claim `0`; if `φ` is
satisfiable, no prover is accepted for more than `n * litCount φ * p ^ (n - 1)` of the
`p ^ n` challenge vectors. -/
theorem unsat_protocol (p : ℕ) [Fact p.Prime] {n : ℕ} (φ : CNF (Fin n)) (hp : 2 ^ n < p) :
    (¬ Satisfiable φ → ∀ r, accepts (litCount φ)
        (honest (litCount φ) (satFun (ZMod p) φ) (lowDeg_satFun φ)) (satFun (ZMod p) φ) 0 r) ∧
    (Satisfiable φ → ∀ P : Prover (ZMod p) n,
      count (litCount φ) P (satFun (ZMod p) φ) 0 * p ≤ n * litCount φ * p ^ n) := by
  have hz : ((numSat φ : ℕ) : ZMod p) = 0 ↔ ¬ Satisfiable φ := by
    rw [CharP.cast_eq_zero_iff (ZMod p) p, ← numSat_eq_zero]
    constructor
    · intro h
      exact Nat.eq_zero_of_dvd_of_lt h ((numSat_le φ).trans_lt hp)
    · intro h
      rw [h]
      exact dvd_zero p
  obtain ⟨hc, hs⟩ := count_protocol (F := ZMod p) φ
  refine ⟨fun hun r => ?_, fun hsat P => ?_⟩
  · have h := hc r
    rwa [hz.mpr hun] at h
  · have h := hs 0 (fun h0 => hz.mp h0.symm hsat) P
    rwa [ZMod.card] at h

end PvsNP.SumCheck
