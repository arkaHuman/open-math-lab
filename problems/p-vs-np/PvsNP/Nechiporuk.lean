import Mathlib

/-!
# Nechiporuk's lower bound for formulas over the full binary basis

This file proves Nechiporuk's subfunction-counting lower bound for Boolean *formulas* (trees)
whose gates are arbitrary functions `Bool → Bool → Bool`, and applies it to element
distinctness. Khrapchenko's method (see `PvsNP/Khrapchenko.lean`) only handles AND/OR/NOT; for
the full binary basis it gives nothing, and Nechiporuk's bound is the classical tool.

## What is proved

* `BF ι` is the type of formulas over variables `ι` with arbitrary binary gates; `BF.leaves`
  counts variable leaves and `BF.leavesIn Y` counts the leaves labelled by a variable in `Y`.
* For a function `f` and a block `Y` of variables, `subfunctions f Y` is the finite set of
  functions obtained from `f` by fixing all variables outside `Y` in all possible ways.
* `two_mul_card_subfunctions_add_one_le` (counting subfunctions): if a formula `F` has at
  least one leaf in `Y`, then `2 * #(subfunctions F.eval Y) + 1 ≤ 9 ^ F.leavesIn Y`. If it has
  no leaf in `Y` there are at most two subfunctions (`card_subfunctions_le_two`). The bound
  depends only on the leaves inside the block, not on the rest of the formula.
* `sum_leavesIn_le`: for pairwise disjoint blocks, the leaf counts of the blocks add up to at
  most `F.leaves`.
* `nechiporuk`: for pairwise disjoint blocks `Y j`, each with at least three subfunctions,
  `∏ j, #(subfunctions F.eval (Y j)) ≤ 9 ^ F.leaves`. The same statement for a function `f`
  and any formula computing it is `nechiporuk_of_eval_eq`. Without the hypothesis on the
  blocks one still has `∏ j, #(subfunctions F.eval (Y j)) ≤ 2 ^ #s * 9 ^ F.leaves`
  (`nechiporuk_unconditional`); an `example` shows that the hypothesis cannot just be dropped.
* Element distinctness `ED` on `m` blocks of `b` bits (true iff the `m` strings are pairwise
  distinct) has at least `(2 ^ b).choose (m - 1)` subfunctions on every block
  (`choose_le_card_subfunctions_ED`). Hence every formula `F` over the full binary basis
  computing `ED` satisfies `(2 ^ b).choose (m - 1) ^ m ≤ 9 ^ F.leaves`
  (`ED_choose_pow_le`), and when `m * m ≤ 2 ^ b` also `m ^ (m * (m - 1)) ≤ 9 ^ F.leaves`
  (`ED_pow_le`) and `m * (m - 1) * Nat.log 9 m ≤ F.leaves` (`ED_leaves_ge`). For `m = 2 ^ a`
  and `b = 2 * a`, so `n = 2 * a * 2 ^ a` input bits, this reads
  `a * 2 ^ a * (2 ^ a - 1) ≤ 4 * F.leaves` (`ED_leaves_ge_pow_two`), equivalently
  `n * (n - 2 * a) ≤ 16 * a * F.leaves` (`ED_leaves_ge_sq`). Since `a ≤ log₂ n` this is the
  classical `n ^ 2 / log n` order of growth.
* `exists_formula`: every Boolean function is computed by some formula in `BF`, so the
  hypothesis "`F` computes `ED`" is satisfiable and the lower bounds are not vacuous.

## Idea of the proof

Let `cl S` be `S` closed under negation together with the two constant functions. By
induction on the formula, `2 * #(cl (subfunctions F Y)) + 1 ≤ 9 ^ F.leavesIn Y` as soon as `F`
has a leaf in `Y`. A leaf in `Y` gives the four functions `x i`, `¬ x i`, `0`, `1`. At a gate
`g A B` where `B` has no leaf in `Y`, the right input is a constant once the outside is fixed,
and `g (a, const)` is `a`, `¬ a` or a constant, so nothing new appears. At a gate where both
sides have leaves in `Y`, each subfunction is `g (a, b)` for subfunctions `a`, `b` of the two
sides, which gives `M ≤ 2 * M_A * M_B + 2` and then `2 * M + 1 ≤ (2 * M_A + 1) * (2 * M_B + 1)`.
Disjoint blocks have disjoint sets of leaves, so the exponents add up to at most `F.leaves`.

For element distinctness, fix the `m - 1` other blocks to the elements of a set `T` of
`m - 1` distinct strings. The subfunction on the remaining block is "my string is not in `T`",
and different sets `T` give different subfunctions.

## What is NOT proved

This is a lower bound on *formula size* (the number of leaves of a tree, where the value of a
subformula can be used only once). It says nothing about Boolean *circuits*, where a gate may
feed many other gates: no superlinear circuit lower bound for an explicit function is known
or claimed here. In particular the file says nothing about P versus NP. It is also known that
Nechiporuk's method can never give more than about `n ^ 2 / log n`; that limitation is not
formalized here.
-/

namespace PvsNP.Nechiporuk

/-- Formulas (trees) over variables `ι` whose gates are arbitrary binary Boolean functions. -/
inductive BF (ι : Type) : Type
  /-- an input variable -/
  | var (i : ι) : BF ι
  /-- a constant -/
  | const (b : Bool) : BF ι
  /-- a gate applying an arbitrary `g : Bool → Bool → Bool` to two subformulas -/
  | op (g : Bool → Bool → Bool) (l r : BF ι) : BF ι

namespace BF

variable {ι : Type}

/-- The value of a formula on an input. -/
def eval : BF ι → (ι → Bool) → Bool
  | var i, x => x i
  | const b, _ => b
  | op g l r, x => g (l.eval x) (r.eval x)

/-- The number of variable leaves of a formula. -/
def leaves : BF ι → ℕ
  | var _ => 1
  | const _ => 0
  | op _ l r => l.leaves + r.leaves

/-- The number of leaves labelled by a variable in the block `Y`. -/
def leavesIn [DecidableEq ι] (Y : Finset ι) : BF ι → ℕ
  | var i => if i ∈ Y then 1 else 0
  | const _ => 0
  | op _ l r => l.leavesIn Y + r.leavesIn Y

end BF

section Subfunctions

variable {ι : Type} [DecidableEq ι]

/-- `merge Y x ρ` is the input that agrees with `x` on the block `Y` and with `ρ` elsewhere. -/
def merge (Y : Finset ι) (x ρ : ι → Bool) : ι → Bool := fun i => if i ∈ Y then x i else ρ i

/-- The subfunction of `f` on the block `Y` when the variables outside `Y` are fixed by `ρ`. -/
def restrict (f : (ι → Bool) → Bool) (Y : Finset ι) (ρ : ι → Bool) : (ι → Bool) → Bool :=
  fun x => f (merge Y x ρ)

/-- A formula with no leaf in `Y` does not depend on the variables in `Y`. -/
lemma eval_merge_of_leavesIn_eq_zero (Y : Finset ι) (ρ : ι → Bool) (F : BF ι)
    (hF : F.leavesIn Y = 0) (x x' : ι → Bool) :
    F.eval (merge Y x ρ) = F.eval (merge Y x' ρ) := by
  induction F with
  | var i =>
    have hi : i ∉ Y := by
      intro hi
      simp [BF.leavesIn, hi] at hF
    simp [BF.eval, merge, hi]
  | const b => rfl
  | op g l r ihl ihr =>
    have h' : l.leavesIn Y = 0 ∧ r.leavesIn Y = 0 := by
      simpa [BF.leavesIn] using hF
    simp only [BF.eval]
    rw [ihl h'.1, ihr h'.2]

/-- Pairwise disjoint blocks contain, in total, at most all the leaves of the formula. -/
theorem sum_leavesIn_le {J : Type} (s : Finset J) (Y : J → Finset ι)
    (hY : (s : Set J).PairwiseDisjoint Y) (F : BF ι) :
    ∑ j ∈ s, F.leavesIn (Y j) ≤ F.leaves := by
  induction F with
  | var i =>
    simp only [BF.leavesIn, BF.leaves]
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr fun j hj k hk => ?_
    rw [Finset.mem_filter] at hj hk
    by_contra hne
    exact Finset.disjoint_left.mp (hY hj.1 hk.1 hne) hj.2 hk.2
  | const b => simp [BF.leavesIn, BF.leaves]
  | op g l r ihl ihr =>
    simp only [BF.leavesIn, BF.leaves, Finset.sum_add_distrib]
    exact Nat.add_le_add ihl ihr

variable [Fintype ι]

/-- All subfunctions of `f` on the block `Y`, as the outside assignment varies. -/
def subfunctions (f : (ι → Bool) → Bool) (Y : Finset ι) : Finset ((ι → Bool) → Bool) :=
  Finset.univ.image (restrict f Y)

lemma mem_subfunctions {f : (ι → Bool) → Bool} {Y : Finset ι} {h : (ι → Bool) → Bool} :
    h ∈ subfunctions f Y ↔ ∃ ρ, restrict f Y ρ = h := by
  simp [subfunctions]

/-- The two constant functions. -/
def consts (ι : Type) [DecidableEq ι] [Fintype ι] : Finset ((ι → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

lemma card_consts : (consts ι).card = 2 := by
  apply Finset.card_pair
  intro h
  have := congrFun h (fun _ => false)
  simp at this

/-- `cl S` is `S` together with the negations of its members and the two constants. -/
def cl (S : Finset ((ι → Bool) → Bool)) : Finset ((ι → Bool) → Bool) :=
  S ∪ S.image (fun a x => !a x) ∪ consts ι

lemma mem_cl {S : Finset ((ι → Bool) → Bool)} {h : (ι → Bool) → Bool} :
    h ∈ cl S ↔ h ∈ S ∨ (∃ a ∈ S, (fun x => !a x) = h) ∨
      h = (fun _ => false) ∨ h = (fun _ => true) := by
  simp only [cl, consts, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  exact or_assoc

lemma subset_cl (S : Finset ((ι → Bool) → Bool)) : S ⊆ cl S :=
  fun _ h => mem_cl.mpr (Or.inl h)

lemma card_cl_le (S : Finset ((ι → Bool) → Bool)) : (cl S).card ≤ 2 * S.card + 2 := by
  have h1 := Finset.card_union_le (S ∪ S.image (fun a x => !a x)) (consts ι)
  have h2 := Finset.card_union_le S (S.image (fun a x => !a x))
  have h3 : (S.image (fun (a : (ι → Bool) → Bool) x => !a x)).card ≤ S.card :=
    Finset.card_image_le
  have h4 := card_consts (ι := ι)
  unfold cl
  omega

lemma two_le_card_cl (S : Finset ((ι → Bool) → Bool)) : 2 ≤ (cl S).card := by
  rw [← card_consts (ι := ι)]
  exact Finset.card_le_card Finset.subset_union_right

/-- `cl` is a closure operator: a set inside `cl T` has its closure inside `cl T`. -/
lemma cl_subset_cl {S T : Finset ((ι → Bool) → Bool)} (h : S ⊆ cl T) : cl S ⊆ cl T := by
  intro u hu
  rcases mem_cl.mp hu with hu | ⟨a, ha, rfl⟩ | hu | hu
  · exact h hu
  · rcases mem_cl.mp (h ha) with ha | ⟨a', ha', rfl⟩ | rfl | rfl
    · exact mem_cl.mpr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · refine mem_cl.mpr (Or.inl ?_)
      have : (fun x => !(fun x => !a' x) x) = a' := by
        funext x
        simp
      rw [this]
      exact ha'
    · exact mem_cl.mpr (Or.inr (Or.inr (Or.inr (by funext x; simp))))
    · exact mem_cl.mpr (Or.inr (Or.inr (Or.inl (by funext x; simp))))
  · exact mem_cl.mpr (Or.inr (Or.inr (Or.inl hu)))
  · exact mem_cl.mpr (Or.inr (Or.inr (Or.inr hu)))

/-- A formula with no leaf in `Y` has only constant subfunctions on `Y`. -/
lemma subfunctions_subset_consts (Y : Finset ι) (F : BF ι) (hF : F.leavesIn Y = 0) :
    subfunctions F.eval Y ⊆ consts ι := by
  intro h hh
  obtain ⟨ρ, rfl⟩ := mem_subfunctions.mp hh
  have hc : restrict F.eval Y ρ = fun _ => F.eval (merge Y (fun _ => false) ρ) := by
    funext x
    exact eval_merge_of_leavesIn_eq_zero Y ρ F hF x _
  rw [hc]
  cases F.eval (merge Y (fun _ => false) ρ) <;> simp [consts]

/-- **Counting subfunctions, no leaf in the block.** A formula with no leaf in `Y` has at most
two subfunctions on `Y`. -/
theorem card_subfunctions_le_two (Y : Finset ι) (F : BF ι) (hF : F.leavesIn Y = 0) :
    (subfunctions F.eval Y).card ≤ 2 := by
  rw [← card_consts (ι := ι)]
  exact Finset.card_le_card (subfunctions_subset_consts Y F hF)

/-- Subfunctions of a gate are obtained by applying the gate to subfunctions of its inputs. -/
lemma subfunctions_op_subset (Y : Finset ι) (g : Bool → Bool → Bool) (A B : BF ι) :
    subfunctions (BF.op g A B).eval Y ⊆
      Finset.image₂ (fun a b x => g (a x) (b x)) (subfunctions A.eval Y)
        (subfunctions B.eval Y) := by
  intro h hh
  obtain ⟨ρ, rfl⟩ := mem_subfunctions.mp hh
  exact Finset.mem_image₂.mpr
    ⟨_, mem_subfunctions.mpr ⟨ρ, rfl⟩, _, mem_subfunctions.mpr ⟨ρ, rfl⟩, rfl⟩

/-- If the right input of a gate has no leaf in `Y`, the gate creates no new subfunctions
beyond negations and constants. -/
lemma subfunctions_op_subset_cl_left (Y : Finset ι) (g : Bool → Bool → Bool) (A B : BF ι)
    (hB : B.leavesIn Y = 0) :
    subfunctions (BF.op g A B).eval Y ⊆ cl (subfunctions A.eval Y) := by
  intro h hh
  obtain ⟨ρ, rfl⟩ := mem_subfunctions.mp hh
  have ha : restrict A.eval Y ρ ∈ subfunctions A.eval Y := mem_subfunctions.mpr ⟨ρ, rfl⟩
  have hc : restrict (BF.op g A B).eval Y ρ =
      fun x => g (restrict A.eval Y ρ x) (B.eval (merge Y (fun _ => false) ρ)) := by
    funext x
    show g (A.eval (merge Y x ρ)) (B.eval (merge Y x ρ)) = _
    rw [eval_merge_of_leavesIn_eq_zero Y ρ B hB x (fun _ => false)]
    rfl
  rw [hc]
  generalize restrict A.eval Y ρ = a at ha ⊢
  generalize B.eval (merge Y (fun _ => false) ρ) = c
  rcases hf : g false c with _ | _ <;> rcases ht : g true c with _ | _
  · refine mem_cl.mpr (Or.inr (Or.inr (Or.inl ?_)))
    funext x
    cases a x <;> simp [hf, ht]
  · refine mem_cl.mpr (Or.inl ?_)
    have : (fun x => g (a x) c) = a := by
      funext x
      cases h : a x <;> simp [hf, ht]
    rw [this]
    exact ha
  · refine mem_cl.mpr (Or.inr (Or.inl ⟨a, ha, ?_⟩))
    funext x
    cases a x <;> simp [hf, ht]
  · refine mem_cl.mpr (Or.inr (Or.inr (Or.inr ?_)))
    funext x
    cases a x <;> simp [hf, ht]

/-- If the left input of a gate has no leaf in `Y`, the gate creates no new subfunctions
beyond negations and constants. -/
lemma subfunctions_op_subset_cl_right (Y : Finset ι) (g : Bool → Bool → Bool) (A B : BF ι)
    (hA : A.leavesIn Y = 0) :
    subfunctions (BF.op g A B).eval Y ⊆ cl (subfunctions B.eval Y) := by
  have h := subfunctions_op_subset_cl_left Y (fun u v => g v u) B A hA
  have he : (BF.op (fun u v => g v u) B A).eval = (BF.op g A B).eval := by
    funext x
    rfl
  rwa [he] at h

/-- The induction behind Nechiporuk's bound: with at least one leaf in `Y`, the closure of the
set of subfunctions on `Y` has at most `(9 ^ F.leavesIn Y - 1) / 2` elements. -/
theorem two_mul_card_cl_subfunctions_add_one_le (Y : Finset ι) (F : BF ι)
    (hF : 1 ≤ F.leavesIn Y) :
    2 * (cl (subfunctions F.eval Y)).card + 1 ≤ 9 ^ F.leavesIn Y := by
  induction F with
  | var i =>
    have hi : i ∈ Y := by
      by_contra hi
      simp [BF.leavesIn, hi] at hF
    have hsub : subfunctions (BF.var i).eval Y ⊆ {fun x => x i} := by
      intro h hh
      obtain ⟨ρ, rfl⟩ := mem_subfunctions.mp hh
      rw [Finset.mem_singleton]
      funext x
      simp [restrict, BF.eval, merge, hi]
    have h1 : (subfunctions (BF.var i).eval Y).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have h2 := card_cl_le (subfunctions (BF.var i).eval Y)
    simp only [BF.leavesIn, hi, ↓reduceIte, pow_one]
    omega
  | const b => simp [BF.leavesIn] at hF
  | op g A B ihA ihB =>
    simp only [BF.leavesIn] at hF ⊢
    rcases Nat.eq_zero_or_pos (B.leavesIn Y) with hB | hB
    · have hA : 1 ≤ A.leavesIn Y := by omega
      rw [hB, add_zero]
      have := Finset.card_le_card (cl_subset_cl (subfunctions_op_subset_cl_left Y g A B hB))
      have := ihA hA
      omega
    · rcases Nat.eq_zero_or_pos (A.leavesIn Y) with hA | hA
      · rw [hA, zero_add]
        have := Finset.card_le_card
          (cl_subset_cl (subfunctions_op_subset_cl_right Y g A B hA))
        have := ihB hB
        omega
      · have h1 := ihA hA
        have h2 := ihB hB
        have h3 := two_le_card_cl (subfunctions A.eval Y)
        have h4 := two_le_card_cl (subfunctions B.eval Y)
        have h5 : (subfunctions (BF.op g A B).eval Y).card ≤
            (cl (subfunctions A.eval Y)).card * (cl (subfunctions B.eval Y)).card :=
          calc (subfunctions (BF.op g A B).eval Y).card
              ≤ (Finset.image₂ (fun a b x => g (a x) (b x)) (subfunctions A.eval Y)
                  (subfunctions B.eval Y)).card :=
                Finset.card_le_card (subfunctions_op_subset Y g A B)
            _ ≤ (subfunctions A.eval Y).card * (subfunctions B.eval Y).card :=
                Finset.card_image₂_le _ _ _
            _ ≤ _ := Nat.mul_le_mul (Finset.card_le_card (subset_cl _))
                (Finset.card_le_card (subset_cl _))
        have h6 := card_cl_le (subfunctions (BF.op g A B).eval Y)
        calc 2 * (cl (subfunctions (BF.op g A B).eval Y)).card + 1
            ≤ (2 * (cl (subfunctions A.eval Y)).card + 1) *
                (2 * (cl (subfunctions B.eval Y)).card + 1) := by nlinarith
          _ ≤ 9 ^ A.leavesIn Y * 9 ^ B.leavesIn Y := Nat.mul_le_mul h1 h2
          _ = 9 ^ (A.leavesIn Y + B.leavesIn Y) := (pow_add _ _ _).symm

/-- **Counting subfunctions.** A formula over the full binary basis with `L ≥ 1` leaves in
the block `Y` has at most `(9 ^ L - 1) / 2` subfunctions on `Y`, whatever the rest of the
formula looks like. -/
theorem two_mul_card_subfunctions_add_one_le (Y : Finset ι) (F : BF ι)
    (hF : 1 ≤ F.leavesIn Y) :
    2 * (subfunctions F.eval Y).card + 1 ≤ 9 ^ F.leavesIn Y := by
  have h1 := two_mul_card_cl_subfunctions_add_one_le Y F hF
  have h2 := Finset.card_le_card (subset_cl (subfunctions F.eval Y))
  omega

/-- The bound `2 * #subfunctions + 1 ≤ 9 ^ L` is attained for `L = 1`: the formula
`((x₀ ⊕ x₁) ∧ ¬ x₂) ∨ (x₁ ∧ x₂)` has one leaf in the block `{0}` and the four subfunctions
`x₀`, `¬ x₀`, `0`, `1` on it. -/
example : ∃ F : BF (Fin 3), F.leavesIn {0} = 1 ∧ (subfunctions F.eval {0}).card = 4 :=
  ⟨.op (fun u v => u || v)
      (.op (fun u v => u && !v) (.op (fun u v => xor u v) (.var 0) (.var 1)) (.var 2))
      (.op (fun u v => u && v) (.var 1) (.var 2)),
    by decide, by decide⟩

/-- A block on which the formula has at least three subfunctions contains a leaf. -/
theorem one_le_leavesIn_of_three_le (Y : Finset ι) (F : BF ι)
    (h3 : 3 ≤ (subfunctions F.eval Y).card) : 1 ≤ F.leavesIn Y := by
  by_contra h
  have := card_subfunctions_le_two Y F (by omega)
  omega

/-- A block with at least three subfunctions has at most `9 ^ F.leavesIn Y` of them. -/
theorem card_subfunctions_le (Y : Finset ι) (F : BF ι)
    (h3 : 3 ≤ (subfunctions F.eval Y).card) :
    (subfunctions F.eval Y).card ≤ 9 ^ F.leavesIn Y := by
  have := two_mul_card_subfunctions_add_one_le Y F (one_le_leavesIn_of_three_le Y F h3)
  omega

/-- With no hypothesis at all, a block has at most `2 * 9 ^ F.leavesIn Y` subfunctions. -/
theorem card_subfunctions_le_two_mul (Y : Finset ι) (F : BF ι) :
    (subfunctions F.eval Y).card ≤ 2 * 9 ^ F.leavesIn Y := by
  rcases Nat.eq_zero_or_pos (F.leavesIn Y) with h | h
  · have := card_subfunctions_le_two Y F h
    rw [h]
    omega
  · have := two_mul_card_subfunctions_add_one_le Y F h
    omega

/-- **Nechiporuk's theorem.** For pairwise disjoint blocks of variables, each with at least
three subfunctions, the product of the numbers of subfunctions is at most `9 ^ F.leaves`.
The hypothesis on the blocks cannot simply be dropped (see the `example` after
`nechiporuk_unconditional`): a variable outside a block has two subfunctions on that block
and no leaf in it. -/
theorem nechiporuk {J : Type} (s : Finset J) (Y : J → Finset ι)
    (hY : (s : Set J).PairwiseDisjoint Y) (F : BF ι)
    (h3 : ∀ j ∈ s, 3 ≤ (subfunctions F.eval (Y j)).card) :
    ∏ j ∈ s, (subfunctions F.eval (Y j)).card ≤ 9 ^ F.leaves :=
  calc ∏ j ∈ s, (subfunctions F.eval (Y j)).card
      ≤ ∏ j ∈ s, 9 ^ F.leavesIn (Y j) :=
        Finset.prod_le_prod fun j hj => card_subfunctions_le (Y j) F (h3 j hj)
    _ = 9 ^ ∑ j ∈ s, F.leavesIn (Y j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 9 ^ F.leaves := Nat.pow_le_pow_right (by norm_num) (sum_leavesIn_le s Y hY F)

/-- Nechiporuk's theorem as a lower bound for a function: every formula `F` computing `f`
has `∏ j, #(subfunctions f (Y j)) ≤ 9 ^ F.leaves`. -/
theorem nechiporuk_of_eval_eq {J : Type} (s : Finset J) (Y : J → Finset ι)
    (hY : (s : Set J).PairwiseDisjoint Y) (F : BF ι) (f : (ι → Bool) → Bool)
    (hF : F.eval = f) (h3 : ∀ j ∈ s, 3 ≤ (subfunctions f (Y j)).card) :
    ∏ j ∈ s, (subfunctions f (Y j)).card ≤ 9 ^ F.leaves := by
  subst hF
  exact nechiporuk s Y hY F h3

/-- Nechiporuk's theorem without the hypothesis on the blocks, at the cost of a factor
`2 ^ #s`. -/
theorem nechiporuk_unconditional {J : Type} (s : Finset J) (Y : J → Finset ι)
    (hY : (s : Set J).PairwiseDisjoint Y) (F : BF ι) :
    ∏ j ∈ s, (subfunctions F.eval (Y j)).card ≤ 2 ^ s.card * 9 ^ F.leaves :=
  calc ∏ j ∈ s, (subfunctions F.eval (Y j)).card
      ≤ ∏ j ∈ s, 2 * 9 ^ F.leavesIn (Y j) :=
        Finset.prod_le_prod fun j _ => card_subfunctions_le_two_mul (Y j) F
    _ = 2 ^ s.card * 9 ^ ∑ j ∈ s, F.leavesIn (Y j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ s.card * 9 ^ F.leaves :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (sum_leavesIn_le s Y hY F))

/-- The hypothesis of `nechiporuk` is needed: for the one-leaf formula `var ()` and four
empty blocks the product of the numbers of subfunctions is `2 ^ 4 = 16 > 9 = 9 ^ leaves`. -/
example : ∃ (F : BF Unit) (Y : Fin 4 → Finset Unit),
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint Y ∧
      9 ^ F.leaves < ∏ j, (subfunctions F.eval (Y j)).card := by
  refine ⟨.var (), fun _ => ∅, ?_, ?_⟩
  · intro j _ k _ _
    exact Finset.disjoint_empty_left _
  · decide

end Subfunctions

section Universality

variable {ι : Type} [DecidableEq ι]

/-- A formula testing whether the input agrees with `a` on the set `T` of variables. -/
lemma exists_formula_point (a : ι → Bool) (T : Finset ι) :
    ∃ F : BF ι, ∀ x, F.eval x = decide (∀ i ∈ T, x i = a i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨.const true, fun x => by simp [BF.eval]⟩
  | insert i T hi ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨.op (fun u v => (u == a i) && v) (.var i) F, fun x => ?_⟩
    rw [Bool.eq_iff_iff]
    simp [BF.eval, hF]

variable [Fintype ι]

/-- A formula testing membership of the input in a finite set `S` of inputs. -/
lemma exists_formula_finset (S : Finset (ι → Bool)) :
    ∃ F : BF ι, ∀ x, F.eval x = decide (x ∈ S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.const false, fun x => by simp [BF.eval]⟩
  | insert a S ha ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨G, hG⟩ := exists_formula_point a Finset.univ
    refine ⟨.op (fun u v => u || v) G F, fun x => ?_⟩
    simp [BF.eval, hF, hG, funext_iff]

/-- Every Boolean function on finitely many variables is computed by a formula in `BF`. So
"`F` computes `f`" is always a satisfiable hypothesis. -/
theorem exists_formula (f : (ι → Bool) → Bool) : ∃ F : BF ι, F.eval = f := by
  obtain ⟨F, hF⟩ := exists_formula_finset (Finset.univ.filter fun x => f x = true)
  exact ⟨F, funext fun x => by simp [hF]⟩

end Universality

section ElementDistinctness

variable {m b : ℕ}

/-- The `j`-th block of an input, read as a `b`-bit string. -/
def row (x : Fin m × Fin b → Bool) (j : Fin m) : Fin b → Bool := fun k => x (j, k)

/-- Element distinctness on `m` blocks of `b` bits: `true` iff the `m` strings are pairwise
distinct. The variable `(j, k)` is bit `k` of block `j`. -/
def ED (x : Fin m × Fin b → Bool) : Bool := decide (Function.Injective (row x))

/-- The set of variables of block `j`. -/
def block (j : Fin m) : Finset (Fin m × Fin b) := Finset.univ.filter fun p => p.1 = j

lemma mem_block {j : Fin m} {p : Fin m × Fin b} : p ∈ block j ↔ p.1 = j := by
  simp [block]

/-- Different blocks have no variable in common. -/
lemma block_pairwiseDisjoint (s : Set (Fin m)) :
    s.PairwiseDisjoint (block : Fin m → Finset (Fin m × Fin b)) := by
  intro j _ k _ hjk
  show Disjoint (block j) (block k)
  exact Finset.disjoint_left.mpr fun p hj hk =>
    hjk ((mem_block.mp hj).symm.trans (mem_block.mp hk))

lemma row_merge_self (j₀ : Fin m) (x ρ : Fin m × Fin b → Bool) :
    row (merge (block j₀) x ρ) j₀ = row x j₀ := by
  funext k
  simp [row, merge, mem_block]

lemma row_merge_of_ne (j₀ : Fin m) (x ρ : Fin m × Fin b → Bool) {j : Fin m} (hj : j ≠ j₀) :
    row (merge (block j₀) x ρ) j = row ρ j := by
  funext k
  simp [row, merge, mem_block, hj]

/-- Fixing the other `m - 1` blocks to the elements of a set `T` of `m - 1` strings turns
element distinctness into the test "the string of block `j₀` is not in `T`". -/
lemma exists_restrict_ED (j₀ : Fin m) (T : Finset (Fin b → Bool)) (hT : T.card = m - 1) :
    ∃ ρ : Fin m × Fin b → Bool,
      restrict ED (block j₀) ρ = fun x => decide (row x j₀ ∉ T) := by
  have hcard : Fintype.card {j : Fin m // j ≠ j₀} = Fintype.card T := by
    rw [Fintype.card_coe, hT]
    simp
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard
  let ρ : Fin m × Fin b → Bool := fun p =>
    if h : p.1 ≠ j₀ then (e ⟨p.1, h⟩ : Fin b → Bool) p.2 else false
  have hρ : ∀ (j : Fin m) (h : j ≠ j₀), row ρ j = (e ⟨j, h⟩ : Fin b → Bool) := by
    intro j h
    funext k
    simp [row, ρ, h]
  refine ⟨ρ, ?_⟩
  funext x
  show decide (Function.Injective (row (merge (block j₀) x ρ))) = decide (row x j₀ ∉ T)
  have key : Function.Injective (row (merge (block j₀) x ρ)) ↔ row x j₀ ∉ T := by
    constructor
    · intro hinj hmem
      obtain ⟨j, hj⟩ : ∃ j, e j = ⟨row x j₀, hmem⟩ := e.surjective _
      have h1 : row (merge (block j₀) x ρ) j.1 = row (merge (block j₀) x ρ) j₀ := by
        rw [row_merge_of_ne j₀ x ρ j.2, row_merge_self, hρ j.1 j.2, Subtype.coe_eta, hj]
      exact j.2 (hinj h1)
    · intro hnot j j' hjj'
      by_cases hj : j = j₀ <;> by_cases hj' : j' = j₀
      · rw [hj, hj']
      · exfalso
        rw [hj, row_merge_self, row_merge_of_ne j₀ x ρ hj', hρ j' hj'] at hjj'
        exact hnot (by rw [hjj']; exact (e ⟨j', hj'⟩).2)
      · exfalso
        rw [hj', row_merge_self, row_merge_of_ne j₀ x ρ hj, hρ j hj] at hjj'
        exact hnot (by rw [← hjj']; exact (e ⟨j, hj⟩).2)
      · rw [row_merge_of_ne j₀ x ρ hj, row_merge_of_ne j₀ x ρ hj', hρ j hj, hρ j' hj'] at hjj'
        exact congrArg Subtype.val (e.injective (Subtype.ext hjj'))
  simp only [key]

/-- **Subfunctions of element distinctness.** On every block, element distinctness has at
least `(2 ^ b).choose (m - 1)` subfunctions: one for each set of `m - 1` strings. -/
theorem choose_le_card_subfunctions_ED (j₀ : Fin m) :
    (2 ^ b).choose (m - 1) ≤
      (subfunctions (ED : (Fin m × Fin b → Bool) → Bool) (block j₀)).card := by
  have hcard : (Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin b → Bool))).card =
      (2 ^ b).choose (m - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun T (x : Fin m × Fin b → Bool) => decide (row x j₀ ∉ T)) ?_ ?_
  · intro T hT
    obtain ⟨ρ, hρ⟩ := exists_restrict_ED j₀ T (Finset.mem_powersetCard.mp hT).2
    exact mem_subfunctions.mpr ⟨ρ, hρ⟩
  · intro T _ T' _ h
    ext s
    have h' := congrFun h (fun p => s p.2)
    have hs : row (fun p : Fin m × Fin b => s p.2) j₀ = s := rfl
    simp only [hs] at h'
    simpa using h'

/-- **Nechiporuk's bound for element distinctness, raw form.** Every formula over the full
binary basis computing element distinctness on `m` blocks of `b` bits has
`(2 ^ b).choose (m - 1) ^ m ≤ 9 ^ leaves`. -/
theorem ED_choose_pow_le (F : BF (Fin m × Fin b)) (hF : ∀ x, F.eval x = ED x)
    (h3 : 3 ≤ (2 ^ b).choose (m - 1)) :
    (2 ^ b).choose (m - 1) ^ m ≤ 9 ^ F.leaves := by
  have hFe : F.eval = ED := funext hF
  have hsub : ∀ j : Fin m,
      (2 ^ b).choose (m - 1) ≤ (subfunctions F.eval (block j)).card := by
    intro j
    rw [hFe]
    exact choose_le_card_subfunctions_ED j
  calc (2 ^ b).choose (m - 1) ^ m
      = (2 ^ b).choose (m - 1) ^ (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ ∏ j : Fin m, (subfunctions F.eval (block j)).card :=
        Finset.pow_card_le_prod _ _ _ fun j _ => hsub j
    _ ≤ 9 ^ F.leaves :=
        nechiporuk Finset.univ block (block_pairwiseDisjoint _) F
          fun j _ => h3.trans (hsub j)

/-- `m ^ (m - 1) ≤ N.choose (m - 1)` as soon as `m * m ≤ N`. -/
lemma pow_le_choose_of_sq_le {m N : ℕ} (h : m * m ≤ N) : m ^ (m - 1) ≤ N.choose (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (k + 1) * k ≤ N + 1 - k := by
    apply Nat.le_sub_of_add_le
    nlinarith
  have h2 : (k + 1) ^ k * k.factorial ≤ k.factorial * N.choose k :=
    calc (k + 1) ^ k * k.factorial ≤ (k + 1) ^ k * k ^ k :=
          Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
      _ = ((k + 1) * k) ^ k := (mul_pow _ _ _).symm
      _ ≤ (N + 1 - k) ^ k := Nat.pow_le_pow_left h1 k
      _ ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
      _ = k.factorial * N.choose k := Nat.descFactorial_eq_factorial_mul_choose N k
  rw [mul_comm] at h2
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos k)

/-- **Element distinctness needs large formulas.** If the strings are long enough that
`m * m ≤ 2 ^ b`, every formula over the full binary basis computing element distinctness on
`m` blocks of `b` bits has `m ^ (m * (m - 1)) ≤ 9 ^ leaves`. -/
theorem ED_pow_le (F : BF (Fin m × Fin b)) (hF : ∀ x, F.eval x = ED x)
    (hmb : m * m ≤ 2 ^ b) : m ^ (m * (m - 1)) ≤ 9 ^ F.leaves := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : m * (m - 1) = 0 := by
      interval_cases m <;> rfl
    rw [h0, pow_zero]
    exact Nat.one_le_pow _ _ (by norm_num)
  · have hch := pow_le_choose_of_sq_le hmb
    have h3 : 3 ≤ (2 ^ b).choose (m - 1) := by
      rcases Nat.eq_or_lt_of_le hm with hm2 | hm3
      · rw [← hm2, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right]
        rw [← hm2] at hmb
        linarith
      · calc 3 ≤ m := hm3
          _ = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ _ := hch
    calc m ^ (m * (m - 1)) = (m ^ (m - 1)) ^ m := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ b).choose (m - 1) ^ m := Nat.pow_le_pow_left hch m
      _ ≤ 9 ^ F.leaves := ED_choose_pow_le F hF h3

/-- **Explicit leaf bound for element distinctness.** With `m * m ≤ 2 ^ b`, every formula
over the full binary basis computing element distinctness has at least
`m * (m - 1) * ⌊log₉ m⌋` leaves. -/
theorem ED_leaves_ge (F : BF (Fin m × Fin b)) (hF : ∀ x, F.eval x = ED x)
    (hmb : m * m ≤ 2 ^ b) : m * (m - 1) * Nat.log 9 m ≤ F.leaves := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have h1 : 9 ^ (m * (m - 1) * Nat.log 9 m) ≤ 9 ^ F.leaves :=
    calc 9 ^ (m * (m - 1) * Nat.log 9 m) = (9 ^ Nat.log 9 m) ^ (m * (m - 1)) := by
          rw [← pow_mul, mul_comm]
      _ ≤ m ^ (m * (m - 1)) := Nat.pow_le_pow_left (Nat.pow_log_le_self 9 hm.ne') _
      _ ≤ 9 ^ F.leaves := ED_pow_le F hF hmb
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

/-- **The `n ^ 2 / log n` bound.** Element distinctness on `m = 2 ^ a` strings of `b = 2 * a`
bits has `n = 2 * a * 2 ^ a` input bits, and every formula over the full binary basis
computing it has at least `a * 2 ^ a * (2 ^ a - 1) / 4` leaves. -/
theorem ED_leaves_ge_pow_two (a : ℕ) (F : BF (Fin (2 ^ a) × Fin (2 * a)))
    (hF : ∀ x, F.eval x = ED x) : a * 2 ^ a * (2 ^ a - 1) ≤ 4 * F.leaves := by
  have hmb : 2 ^ a * 2 ^ a ≤ 2 ^ (2 * a) := by rw [← pow_add, two_mul]
  have h := ED_pow_le F hF hmb
  have h2 : 2 ^ (a * (2 ^ a * (2 ^ a - 1))) ≤ 2 ^ (4 * F.leaves) :=
    calc 2 ^ (a * (2 ^ a * (2 ^ a - 1))) = (2 ^ a) ^ (2 ^ a * (2 ^ a - 1)) := pow_mul _ _ _
      _ ≤ 9 ^ F.leaves := h
      _ ≤ 16 ^ F.leaves := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * F.leaves) := by rw [pow_mul]; norm_num
  have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
  calc a * 2 ^ a * (2 ^ a - 1) = a * (2 ^ a * (2 ^ a - 1)) := mul_assoc _ _ _
    _ ≤ 4 * F.leaves := h3

/-- The same bound in terms of the number of input bits `n = 2 * a * 2 ^ a`: every formula
over the full binary basis computing element distinctness has
`n * (n - 2 * a) ≤ 16 * a * leaves`, that is, at least `n * (n - 2 * a) / (16 * a)` leaves,
where `a ≤ log₂ n`. -/
theorem ED_leaves_ge_sq (a : ℕ) (F : BF (Fin (2 ^ a) × Fin (2 * a)))
    (hF : ∀ x, F.eval x = ED x) :
    2 * a * 2 ^ a * (2 * a * 2 ^ a - 2 * a) ≤ 16 * a * F.leaves := by
  have h := ED_leaves_ge_pow_two a F hF
  have e : 2 * a * 2 ^ a - 2 * a = 2 * a * (2 ^ a - 1) := by rw [Nat.mul_sub_one]
  rw [e]
  calc 2 * a * 2 ^ a * (2 * a * (2 ^ a - 1)) = 4 * a * (a * 2 ^ a * (2 ^ a - 1)) := by ring
    _ ≤ 4 * a * (4 * F.leaves) := Nat.mul_le_mul_left _ h
    _ = 16 * a * F.leaves := by ring

/-- The hypothesis "`F` computes element distinctness" is satisfiable. -/
theorem exists_formula_ED (m b : ℕ) : ∃ F : BF (Fin m × Fin b), ∀ x, F.eval x = ED x := by
  obtain ⟨F, hF⟩ := exists_formula (ED : (Fin m × Fin b → Bool) → Bool)
  exact ⟨F, fun x => congrFun hF x⟩

/-- A concrete instance: element distinctness on `256` strings of `16` bits (`4096` input
bits) needs more than `130000` leaves. -/
example (F : BF (Fin 256 × Fin 16)) (hF : ∀ x, F.eval x = ED x) : 130560 ≤ F.leaves := by
  have h := ED_leaves_ge_pow_two 8 F hF
  norm_num at h
  omega

end ElementDistinctness

end PvsNP.Nechiporuk
