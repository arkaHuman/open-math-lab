import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Exact Boolean degree and collisions on the cube

A first difference along one coordinate lowers positive degree by one.
Thus a Boolean function of degree below the dimension has an even
number of true points. Applying this to the indicator of an observer
fiber gives another point with all the same answers.
-/

namespace PvsNP.Cube

abbrev Point (n : ℕ) := Fin n → Bool

/-- Algebraic degree bounded by d. XOR takes the larger bound and
AND adds the bounds, as for multilinear polynomials over the two-element field. -/
inductive Degree {n : ℕ} : (Point n → Bool) → ℕ → Prop
  | const (b : Bool) : Degree (fun _ => b) 0
  | bit (j : Fin n) : Degree (fun x => x j) 1
  | xor {f g : Point n → Bool} {d e : ℕ} :
      Degree f d → Degree g e → Degree (fun x => f x ^^ g x) (max d e)
  | and {f g : Point n → Bool} {d e : ℕ} :
      Degree f d → Degree g e → Degree (fun x => f x && g x) (d + e)
  | mono {f : Point n → Bool} {d e : ℕ} : Degree f d → d ≤ e → Degree f e

variable {m n k d : ℕ}

theorem Degree.not {f : Point n → Bool} (h : Degree f d) :
    Degree (fun x => !f x) d := by
  simpa only [Bool.xor_true, Nat.max_zero] using h.xor (.const true)

theorem Degree.one {u : Point m → Bool} (h : ∃ b : Bool, ∀ x, u x = b) :
    Degree u 1 := by
  obtain ⟨b,hb⟩ := h
  rw [show u = fun _ => b from funext hb]
  exact (Degree.const _).mono (Nat.zero_le _)

theorem Degree.unary {u : Point m → Bool}
    (h : ∃ j : Fin m, ∃ b : Bool → Bool, ∀ x : Point m, u x = b (x j)) :
    Degree u 1 := by
  obtain ⟨j,b,he⟩ := h
  cases hf : b false <;> cases ht : b true
  · apply Degree.one
    exact ⟨false, fun x => by rw [he]; cases x j <;> assumption⟩
  · have h : u = fun x => x j := by funext x; rw [he]; cases x j <;> assumption
    rw [h]
    exact .bit _
  · have h : u = fun x => !x j := by funext x; rw [he]; cases x j <;> assumption
    rw [h]
    exact (Degree.bit _).not
  · apply Degree.one
    exact ⟨true, fun x => by rw [he]; cases x j <;> assumption⟩

/-- Simultaneous substitution of affine Boolean functions for the inputs. -/
theorem Degree.subst {f : Point n → Bool} (hf : Degree f d) (g : Point m → Point n)
    (hg : ∀ i, Degree (fun x => g x i) 1) : Degree (fun x => f (g x)) d := by
  induction hf with
  | const b => exact .const b
  | bit j => exact hg j
  | xor _ _ ih ik => exact ih.xor ik
  | and _ _ ih ik => exact ih.and ik
  | mono _ h ih => exact ih.mono h

theorem Degree.zero {f : Point n → Bool} (h : Degree f d) (hd : d = 0) (x y : Point n) :
    f x = f y := by
  induction h with
  | const => rfl
  | bit => contradiction
  | xor _ _ ih ik | and _ _ ih ik =>
    simp only [ih (by omega), ik (by omega)]
  | mono _ _ ih => exact ih (by omega)

private def front (b : Bool) (x : Point n) : Point (n+1) :=
  Fin.cons (α := fun _ => Bool) b x

private theorem Degree.fix {f : Point (n+1) → Bool} (h : Degree f d) (b : Bool) :
    Degree (fun x => f (front b x)) d := by
  apply h.subst
  intro i
  cases i using Fin.cases with
  | zero => exact Degree.one ⟨b, fun x => Fin.cons_zero _ _⟩
  | succ i =>
    simp only [front, Fin.cons_succ]
    exact .bit _

/-- Difference over the two-element field in the first coordinate. -/
def diff (f : Point (n+1) → Bool) (x : Point n) :=
  f (front false x) ^^ f (front true x)

private theorem diff_zero {f : Point (n+1) → Bool} (h : Degree f d) (hd : d = 0) :
    diff f = fun _ => false := by
  funext x
  rw [diff, h.zero hd _ (front true x), Bool.xor_self]

private theorem diff_xor (f g : Point (n+1) → Bool) :
    diff (fun x => f x ^^ g x) = fun x => diff f x ^^ diff g x := by
  funext x
  have e : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  exact e _ _ _ _

private theorem diff_and (f g : Point (n+1) → Bool) :
    diff (fun x => f x && g x) = fun x =>
      (diff f x && g (front false x)) ^^ (f (front true x) && diff g x) := by
  funext x
  have e : ∀ a b c d : Bool,
      ((a && b) ^^ (c && d)) = (((a ^^ c) && b) ^^ (c && (b ^^ d))) := by decide
  exact e _ _ _ _

theorem Degree.diff {f : Point (n+1) → Bool} (h : Degree f d) :
    Degree (Cube.diff f) (d-1) := by
  induction h with
  | const b =>
    rw [diff_zero (.const b) rfl]
    exact .const _
  | bit i =>
    cases i using Fin.cases with
    | zero =>
      unfold Cube.diff
      simp only [front, Fin.cons_zero]
      exact .const _
    | succ i =>
      unfold Cube.diff
      simp only [front, Fin.cons_succ, Bool.xor_self]
      exact .const _
  | xor _ _ ih ik =>
    rw [diff_xor]
    exact (ih.xor ik).mono (by omega)
  | @and f g a b ha hb ih ik =>
    rw [diff_and]
    by_cases ea : a = 0
    · simp only [diff_zero ha ea, Bool.false_and, Bool.false_xor]
      exact ((ha.fix true).and ik).mono (by omega)
    by_cases eb : b = 0
    · simp only [diff_zero hb eb, Bool.and_false, Bool.xor_false]
      exact (ih.and (hb.fix false)).mono (by omega)
    exact ((ih.and (hb.fix false)).xor ((ha.fix true).and ik)).mono (by omega)
  | mono _ _ ih => exact ih.mono (by omega)

private def weight (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem sum_diff (f : Point (n+1) → Bool) :
    (∑ x, weight (f x)) = ∑ y, weight (diff f y) := by
  let e : Bool × Point n ≃ Point (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Fintype.sum_equiv e (fun p => weight (f (front p.1 p.2))) (fun x => weight (f x))
      (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have he : ∀ a b : Bool, weight b + weight a = weight (a ^^ b) := by decide
  exact he _ _

private theorem sum_zero {f : Point n → Bool} (h : Degree f d) (hd : d < n) :
    (∑ x, weight (f x)) = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [sum_diff]
    by_cases hz : d = 0
    · rw [diff_zero h hz]
      simp [weight]
    · exact ih h.diff (by omega)

/-- Below full degree the support of a Boolean function has even cardinality. -/
theorem Degree.parity {f : Point n → Bool} (h : Degree f d) (hd : d < n) :
    2 ∣ (Finset.univ.filter (fun x => f x = true)).card := by
  have he := sum_zero h hd
  unfold weight at he
  rw [Finset.sum_boole, ZMod.natCast_eq_zero_iff] at he
  exact he

private theorem indicator (f : Fin k → Point n → Bool) (d : Fin k → ℕ)
    (hf : ∀ i, Degree (f i) (d i)) (x : Point n) (s : Finset (Fin k)) :
    ∃ F : Point n → Bool, Degree F (∑ i ∈ s, d i) ∧
      ∀ y : Point n, F y = true ↔ ∀ i ∈ s, f i x = f i y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simpa using Degree.const (n := n) true, by simp⟩
  | @insert i s his ih =>
    obtain ⟨F,hF,h⟩ := ih
    rw [Finset.sum_insert his]
    cases hi : f i x with
    | false =>
      refine ⟨_, (hf i).not.and hF, fun y => ?_⟩
      simp [hi, h]
    | true =>
      refine ⟨_, (hf i).and hF, fun y => ?_⟩
      simp [hi, h]

/-- Every joint answer pattern has even multiplicity under the degree bound. -/
theorem fiber_parity (f : Fin k → Point n → Bool) (d : Fin k → ℕ)
    (hf : ∀ i, Degree (f i) (d i)) (hd : ∑ i, d i < n) (x : Point n) :
    2 ∣ (Finset.univ.filter (fun y => ∀ i, f i x = f i y)).card := by
  obtain ⟨F,hF,h⟩ := indicator f d hf x Finset.univ
  have he := hF.parity hd
  simpa only [h, Finset.mem_univ, forall_const] using he

/-- No point can be isolated by observers whose total degree is below
the number of coordinates. -/
theorem collision (f : Fin k → Point n → Bool) (d : Fin k → ℕ)
    (hf : ∀ i, Degree (f i) (d i)) (hd : ∑ i, d i < n) (x : Point n) :
    ∃ y : Point n, y ≠ x ∧ ∀ i, f i x = f i y := by
  have h := fiber_parity f d hf hd x
  by_contra hn
  have he : Finset.univ.filter (fun y => ∀ i, f i x = f i y) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs => by_contra fun hy => hn ⟨y, hy, hs⟩,
      fun hy => by rw [hy]; exact fun _ => rfl⟩
  rw [he, Finset.card_singleton] at h
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) h

end PvsNP.Cube
