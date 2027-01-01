import Mathlib

/-!
# The sum-check protocol

A prover wants to convince a verifier that the sum of a function `g` of `n` field variables
over the Boolean cube `{0, 1} ^ n` equals `K`. In round `i` the prover sends a polynomial in
one variable, said to be the sum over the remaining variables with variable `i` left free;
the verifier checks that its values at `0` and `1` add up to the current claim, picks a
random field element `r`, and the claim for the next round is the value of the polynomial at
`r`. At the end the verifier evaluates `g` once.

* `completeness`: the honest prover is accepted for every choice of challenges.
* `soundness`: if `K` is not the true sum, then whatever the prover does, the verifier
  accepts for at most `n * d * |F| ^ (n - 1)` of the `|F| ^ n` challenge vectors, where `d`
  bounds the degree in each variable. So a false claim survives with probability at most
  `n * d / |F|`.

Arithmetization of this kind does not relativize, unlike the diagonal arguments that the
oracle constructions in `Oracle/` rule out as proofs of `P ≠ NP`.
-/

namespace PvsNP.SumCheck

open Polynomial Finset Classical

variable {F : Type} [Field F]

/-- A vector of length `n + 1` is a first entry and a vector of length `n`. -/
def consEquiv (n : ℕ) (α : Type) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by simp
  right_inv f := by simp

/-- A point of the Boolean cube, as field elements. -/
def bits {n : ℕ} (b : Fin n → Bool) : Fin n → F := fun i => if b i then 1 else 0

/-- The sum of `g` over the Boolean cube. -/
def cubeSum {n : ℕ} (g : (Fin n → F) → F) : F := ∑ b : Fin n → Bool, g (bits b)

theorem bits_cons {n : ℕ} (b0 : Bool) (b : Fin n → Bool) :
    (bits (Fin.cons b0 b : Fin (n + 1) → Bool) : Fin (n + 1) → F) =
      Fin.cons (if b0 then 1 else 0) (bits b) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [bits]
  · simp [bits]

theorem cubeSum_zero (g : (Fin 0 → F) → F) : cubeSum g = g Fin.elim0 := by
  unfold cubeSum
  rw [Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

theorem cubeSum_succ {n : ℕ} (g : (Fin (n + 1) → F) → F) :
    cubeSum g = cubeSum (fun y => g (Fin.cons 0 y)) + cubeSum (fun y => g (Fin.cons 1 y)) := by
  unfold cubeSum
  calc ∑ b : Fin (n + 1) → Bool, g (bits b)
      = ∑ p : Bool × (Fin n → Bool), g (bits (Fin.cons p.1 p.2 : Fin (n + 1) → Bool)) :=
        ((consEquiv n Bool).sum_comp fun b => g (bits b)).symm
    _ = ∑ b0 : Bool, ∑ b : Fin n → Bool, g (bits (Fin.cons b0 b : Fin (n + 1) → Bool)) :=
        Fintype.sum_prod_type _
    _ = _ := by
        rw [Fintype.sum_bool]
        simp only [bits_cons]
        simp [add_comm]

/-- A prover: in each round a polynomial, which may depend on the earlier challenges. -/
inductive Prover (F : Type) [Field F] : ℕ → Type
  | done : Prover F 0
  | round {n : ℕ} (p : F[X]) (next : F → Prover F n) : Prover F (n + 1)

/-- The verifier's decision for the challenges `r`: all polynomials have degree at most `d`,
all consistency checks pass, and the last claim is the value of `g`. -/
def accepts (d : ℕ) : ∀ {n : ℕ}, Prover F n → ((Fin n → F) → F) → F → (Fin n → F) → Prop
  | 0, .done, g, K, _ => K = g Fin.elim0
  | _ + 1, .round p next, g, K, r =>
      p.natDegree ≤ d ∧ p.eval 0 + p.eval 1 = K ∧
        accepts d (next (r 0)) (fun y => g (Fin.cons (r 0) y)) (p.eval (r 0)) (Fin.tail r)

theorem accepts_round (d : ℕ) {n : ℕ} (p : F[X]) (next : F → Prover F n)
    (g : (Fin (n + 1) → F) → F) (K : F) (r : Fin (n + 1) → F) :
    accepts d (Prover.round p next) g K r ↔ p.natDegree ≤ d ∧ p.eval 0 + p.eval 1 = K ∧
      accepts d (next (r 0)) (fun y => g (Fin.cons (r 0) y)) (p.eval (r 0)) (Fin.tail r) :=
  Iff.rfl

/-- `g` has degree at most `d` in each variable, in the form the protocol needs: the partial
sums are polynomials of degree at most `d` in the free variable. -/
def LowDeg (d : ℕ) : ∀ {n : ℕ}, ((Fin n → F) → F) → Prop
  | 0, _ => True
  | _ + 1, g =>
      (∃ q : F[X], q.natDegree ≤ d ∧ ∀ X, q.eval X = cubeSum fun y => g (Fin.cons X y)) ∧
        ∀ r, LowDeg d fun y => g (Fin.cons r y)

theorem lowDeg_succ (d : ℕ) {n : ℕ} (g : (Fin (n + 1) → F) → F) :
    LowDeg d g ↔
      (∃ q : F[X], q.natDegree ≤ d ∧ ∀ X, q.eval X = cubeSum fun y => g (Fin.cons X y)) ∧
        ∀ r, LowDeg d fun y => g (Fin.cons r y) :=
  Iff.rfl

/-- The honest prover sends the true partial sums. -/
noncomputable def honest (d : ℕ) : ∀ {n : ℕ} (g : (Fin n → F) → F), LowDeg d g → Prover F n
  | 0, _, _ => .done
  | _ + 1, g, h =>
      .round ((lowDeg_succ d g).mp h).1.choose fun r =>
        honest d (fun y => g (Fin.cons r y)) (((lowDeg_succ d g).mp h).2 r)

/-- **Completeness.** A true claim made by the honest prover is always accepted. -/
theorem completeness (d : ℕ) : ∀ {n : ℕ} (g : (Fin n → F) → F) (h : LowDeg d g)
    (r : Fin n → F), accepts d (honest d g h) g (cubeSum g) r := by
  intro n
  induction n with
  | zero =>
    intro g h r
    exact cubeSum_zero g
  | succ n ih =>
    intro g h r
    have hspec := ((lowDeg_succ d g).mp h).1.choose_spec
    refine (accepts_round d _ _ g _ r).mpr ⟨hspec.1, ?_, ?_⟩
    · rw [hspec.2, hspec.2]
      exact (cubeSum_succ g).symm
    · rw [hspec.2]
      exact ih _ (((lowDeg_succ d g).mp h).2 (r 0)) (Fin.tail r)

/-- The number of challenge vectors for which the verifier accepts. -/
noncomputable def count [Fintype F] (d : ℕ) {n : ℕ} (P : Prover F n) (g : (Fin n → F) → F) (K : F) : ℕ :=
  (univ.filter fun r : Fin n → F => accepts d P g K r).card

theorem card_cons_le {α : Type} [Fintype α] {n : ℕ} (A : (Fin (n + 1) → α) → Prop)
    (B : α → (Fin n → α) → Prop) (hAB : ∀ r, A r → B (r 0) (Fin.tail r)) :
    (univ.filter A).card ≤ ∑ x : α, (univ.filter (B x)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin (n + 1) → α => r 0) (t := univ)
    (fun r _ => mem_univ _)]
  refine Finset.sum_le_sum fun x _ => ?_
  refine Finset.card_le_card_of_injOn Fin.tail ?_ ?_
  · intro r hr
    obtain ⟨hA, h0⟩ := mem_filter.mp hr
    have hB := hAB r (mem_filter.mp hA).2
    rw [h0] at hB
    exact mem_filter.mpr ⟨mem_univ _, hB⟩
  · intro r hr r' hr' ht
    have h0 : r 0 = x := (mem_filter.mp (mem_coe.mp hr)).2
    have h0' : r' 0 = x := (mem_filter.mp (mem_coe.mp hr')).2
    calc r = Fin.cons (r 0) (Fin.tail r) := (Fin.cons_self_tail r).symm
      _ = Fin.cons (r' 0) (Fin.tail r') := by rw [h0, h0', ht]
      _ = r' := Fin.cons_self_tail r'

/-- **Soundness.** A false claim is accepted for at most an `n * d / |F|` fraction of the
challenge vectors, whatever the prover does. -/
theorem soundness [Fintype F] (d : ℕ) : ∀ {n : ℕ} (P : Prover F n) (g : (Fin n → F) → F) (K : F),
    LowDeg d g → K ≠ cubeSum g →
    count d P g K * Fintype.card F ≤ n * d * Fintype.card F ^ n := by
  intro n
  induction n with
  | zero =>
    intro P g K _ hK
    cases P
    have hno : ∀ r : Fin 0 → F, ¬ accepts d Prover.done g K r := fun r h =>
      hK (h.trans (cubeSum_zero g).symm)
    unfold count
    rw [Finset.filter_false_of_mem fun r _ => hno r]
    simp
  | succ n ih =>
    intro P g K hg hK
    cases P with
    | round p next =>
      obtain ⟨⟨q, hq1, hq2⟩, hrec⟩ := (lowDeg_succ d g).mp hg
      by_cases hp : p.natDegree ≤ d ∧ p.eval 0 + p.eval 1 = K
      · have hsum : q.eval 0 + q.eval 1 = cubeSum g := by
          rw [hq2, hq2]
          exact (cubeSum_succ g).symm
        have hne : p - q ≠ 0 := by
          intro h
          have hpq : p = q := sub_eq_zero.mp h
          rw [hpq] at hp
          exact hK (hp.2.symm.trans hsum)
        have hbad : (univ.filter fun x : F => p.eval x = q.eval x).card ≤ d := by
          calc (univ.filter fun x : F => p.eval x = q.eval x).card
              ≤ (p - q).roots.toFinset.card := Finset.card_le_card (by
                intro x hx
                rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, sub_eq_zero]
                exact (mem_filter.mp hx).2)
            _ ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
            _ ≤ (p - q).natDegree := card_roots' _
            _ ≤ max p.natDegree q.natDegree := natDegree_sub_le p q
            _ ≤ d := max_le hp.1 hq1
        have hcount : count d (Prover.round p next) g K ≤
            ∑ x : F, count d (next x) (fun y => g (Fin.cons x y)) (p.eval x) :=
          card_cons_le _ (fun x r' => accepts d (next x) (fun y => g (Fin.cons x y)) (p.eval x) r')
            fun r hr => ((accepts_round d p next g K r).mp hr).2.2
        have hgood : ∀ x : F, ¬ p.eval x = q.eval x →
            count d (next x) (fun y => g (Fin.cons x y)) (p.eval x) * Fintype.card F ≤
              n * d * Fintype.card F ^ n :=
          fun x hx => ih (next x) _ _ (hrec x) (by rw [← hq2 x]; exact hx)
        have hall : ∀ x : F,
            count d (next x) (fun y => g (Fin.cons x y)) (p.eval x) * Fintype.card F ≤
              Fintype.card F ^ (n + 1) := by
          intro x
          rw [pow_succ]
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        calc count d (Prover.round p next) g K * Fintype.card F
            ≤ (∑ x : F, count d (next x) (fun y => g (Fin.cons x y)) (p.eval x)) *
                Fintype.card F := Nat.mul_le_mul_right _ hcount
          _ = ∑ x : F, count d (next x) (fun y => g (Fin.cons x y)) (p.eval x) *
                Fintype.card F := Finset.sum_mul _ _ _
          _ = (∑ x ∈ univ.filter (fun x : F => p.eval x = q.eval x),
                count d (next x) (fun y => g (Fin.cons x y)) (p.eval x) * Fintype.card F) +
              ∑ x ∈ univ.filter (fun x : F => ¬ p.eval x = q.eval x),
                count d (next x) (fun y => g (Fin.cons x y)) (p.eval x) * Fintype.card F :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          _ ≤ (univ.filter fun x : F => p.eval x = q.eval x).card • Fintype.card F ^ (n + 1) +
              (univ.filter fun x : F => ¬ p.eval x = q.eval x).card •
                (n * d * Fintype.card F ^ n) :=
              Nat.add_le_add (Finset.sum_le_card_nsmul _ _ _ fun x _ => hall x)
                (Finset.sum_le_card_nsmul _ _ _ fun x hx => hgood x (mem_filter.mp hx).2)
          _ ≤ d * Fintype.card F ^ (n + 1) + Fintype.card F * (n * d * Fintype.card F ^ n) := by
              rw [smul_eq_mul, smul_eq_mul]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ hbad)
                (Nat.mul_le_mul_right _
                  ((Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)))
          _ = (n + 1) * d * Fintype.card F ^ (n + 1) := by ring
      · have hno : ∀ r : Fin (n + 1) → F, ¬ accepts d (Prover.round p next) g K r := fun r h =>
          hp ⟨((accepts_round d p next g K r).mp h).1, ((accepts_round d p next g K r).mp h).2.1⟩
        unfold count
        rw [Finset.filter_false_of_mem fun r _ => hno r]
        simp

end PvsNP.SumCheck
