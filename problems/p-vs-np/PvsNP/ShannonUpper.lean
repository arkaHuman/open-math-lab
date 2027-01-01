import Mathlib
import PvsNP.Gates
import PvsNP.Shannon

/-!
# Shannon's upper bound: every function has a circuit with `O(2 ^ n / n)` gates

Circuits are the NAND straight-line programs of `PvsNP/Gates.lean`; `Size f s` says that `f`
has a program with at most `s` gates. The simple bound there (`reach_bound`) is `8 * 2 ^ n`.

## What is proved

* `shannon_upper`: every Boolean function `f` of `n` variables has a program with `s` gates
  where `n * s ≤ 32 * 2 ^ n`, that is, at most `32 * 2 ^ n / n` gates.
  `shannon_upper_fintype` is the same for inputs indexed by any finite type.
* `size_split`, `shannon_upper_param`: the parametric form, for every `k ≤ n`:
  `Size f (8 * 2 ^ 2 ^ k + 4 * 2 ^ (n - k))`.
* `reach_depOn`: one program with at most `8 * 2 ^ 2 ^ k` gates computes all `2 ^ 2 ^ k`
  functions of `k` given variables at once.
* `reach_tree`: once those are available, any function costs fewer than `4 * 2 ^ (n - k)`
  further gates.
* `circuit_of_size`, `exists_hard_size`: a program with `s` gates is a circuit with `s + 3`
  gates in the wire-number model of `PvsNP/Shannon.lean`, so the counting lower bound proved
  there holds for `Size`: if `2 * n * (s + 3) < 2 ^ n`, some function has no program with
  `s` gates.
* `shannon_tight`: for every `n ≥ 1` some function `f` of `n` bits needs at least
  `2 ^ n / (2 * n) - 3` gates and has a program with at most `32 * 2 ^ n / n` gates. Apart
  from the `- 3` the two bounds differ by the constant factor 64, so the largest circuit size
  of a function of `n` bits is `Θ(2 ^ n / n)`.

## Idea of the proof (Shannon's construction)

Split the variables into `k` "bottom" variables and `n - k` "top" variables.
1. Build all functions of the bottom variables, by induction on `k`: a function of `k + 1`
   variables is a multiplexer `if x then g₁ else g₀` of two functions of `k` variables, and a
   multiplexer is four NAND gates. This gives `T (k + 1) ≤ T k + 4 * 2 ^ 2 ^ (k + 1)`, hence
   `T k ≤ 8 * 2 ^ 2 ^ k`.
2. Expand `f` on the top variables one at a time, `f = if x then f₁ else f₀`. This is a
   binary tree with `2 ^ (n - k) - 1` multiplexers, and its leaves are functions of the bottom
   variables, which step 1 has already computed.
3. Take `k = log₂ n - 1`. Then `2 ^ k ≤ n / 2 < 2 * 2 ^ k`, so the first term is at most
   `8 * 2 ^ (n / 2)` and the second at most `16 * 2 ^ n / n`. For `n < 2` use `reach_bound`.

## What is not proved

This is an upper bound, valid for all functions, on non-uniform circuit size: a separate
circuit is built for each function of each input length, from its whole truth table.
Together with the counting lower bound it shows that the hardest functions have circuit size
`Θ(2 ^ n / n)`; the counting argument in fact shows that most functions are that hard, but
the formal lower bound used here only states that one hard function exists. Neither bound
names an explicit hard function, and nothing here says anything about P versus NP: that would
need a superpolynomial lower bound for a specific function in NP. The constant 32 is not
optimal; Lupanov's sharper bound `(1 + o(1)) * 2 ^ n / n` is not proved here.
-/

namespace PvsNP.ShannonUpper

open PvsNP.Gates

variable {ι : Type}

/-! ## Multiplexers -/

/-- The multiplexer: `a` where `sel` is true, `b` where `sel` is false. -/
def mux (sel a b : BFun ι) : BFun ι := fun x => if sel x then a x else b x

/-- Availability is monotone in the set of computed functions. -/
theorem availS_mono {F F' : Set (BFun ι)} {f : BFun ι} (h : AvailS F f) (hF : F ⊆ F') :
    AvailS F' f :=
  Or.elim h (fun h => Or.inl (hF h)) Or.inr

/-- A multiplexer costs four NAND gates. -/
theorem reach_mux {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {sel a b : BFun ι}
    (hs : AvailS F sel) (ha : AvailS F a) (hb : AvailS F b) :
    Reach (s + 4) (insert (mux sel a b) F) := by
  have h1 := h.gate hs hs
  have h2 := h1.gate (a := sel) (b := a) (availS_mono hs (Set.subset_insert _ _))
    (availS_mono ha (Set.subset_insert _ _))
  have h3 := h2.gate (a := nand sel sel) (b := b)
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (availS_mono hb ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
  have h4 := h3.gate (a := nand sel a) (b := nand (nand sel sel) b)
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (Or.inl (Set.mem_insert _ _))
  have e : nand (nand sel a) (nand (nand sel sel) b) = mux sel a b := by
    funext x
    simp only [nand, mux]
    cases sel x <;> cases a x <;> cases b x <;> rfl
  rw [e] at h4
  exact h4.mono (le_refl _) (Set.insert_subset_insert
    (((Set.subset_insert _ _).trans (Set.subset_insert _ _)).trans (Set.subset_insert _ _)))

/-- Many multiplexers on one selector, four gates each. -/
theorem reach_mux_many {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {sel : BFun ι}
    (hs : AvailS F sel) (ps : List (BFun ι × BFun ι))
    (hav : ∀ p ∈ ps, AvailS F p.1 ∧ AvailS F p.2) :
    Reach (s + 4 * ps.length) (F ∪ {f | ∃ p ∈ ps, f = mux sel p.1 p.2}) := by
  induction ps with
  | nil =>
    refine h.mono (Nat.le_add_right _ _) ?_
    rintro f (hf | ⟨p, hp, -⟩)
    · exact hf
    · simp at hp
  | cons p ps ih =>
    have ih' := ih fun q hq => hav q (List.mem_cons_of_mem _ hq)
    have hp := hav p (by simp)
    have step := reach_mux ih' (sel := sel) (a := p.1) (b := p.2)
      (availS_mono hs Set.subset_union_left) (availS_mono hp.1 Set.subset_union_left)
      (availS_mono hp.2 Set.subset_union_left)
    refine step.mono (by rw [List.length_cons]; omega) ?_
    rintro f (hf | ⟨q, hq, rfl⟩)
    · exact Or.inr (Or.inl hf)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)

/-! ## Functions of a few variables -/

/-- `g` depends only on the inputs in `S`. -/
def DepOn (S : Finset ι) (g : BFun ι) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) → g x = g y

/-- Fixing one variable removes it from the set of variables a function depends on. -/
theorem DepOn.update [DecidableEq ι] {S : Finset ι} {i : ι} {f : BFun ι}
    (h : DepOn (insert i S) f) (c : Bool) : DepOn S fun x => f (Function.update x i c) := by
  intro x y hxy
  apply h
  intro k hk
  by_cases hki : k = i
  · subst hki
    simp
  · rw [Function.update_of_ne hki, Function.update_of_ne hki]
    exact hxy k ((Finset.mem_insert.mp hk).resolve_left hki)

/-- Shannon expansion: a function is the multiplexer of its two restrictions. -/
theorem mux_update [DecidableEq ι] (f : BFun ι) (i : ι) :
    mux (fun x => x i) (fun x => f (Function.update x i true))
      (fun x => f (Function.update x i false)) = f := by
  funext x
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  simp only [mux]
  cases hxi : x i
  · rw [hxi] at hx
    simp [hx]
  · rw [hxi] at hx
    simp [hx]

/-- There are at most `2 ^ 2 ^ k` functions of `k` given variables. -/
theorem exists_finset_depOn (S : Finset ι) :
    ∃ A : Finset (BFun ι), A.card ≤ 2 ^ 2 ^ S.card ∧ ∀ g, g ∈ A ↔ DepOn S g := by
  classical
  let φ : ((S → Bool) → Bool) → BFun ι := fun h x => h fun i => x i
  refine ⟨Finset.univ.image φ, ?_, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
  · obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hg
    intro x y hxy
    have e : (fun i : S => x i) = fun i : S => y i := funext fun i => hxy i i.2
    simp only [φ, e]
  · refine Finset.mem_image.mpr
      ⟨fun y => g fun i => if h : i ∈ S then y ⟨i, h⟩ else false, Finset.mem_univ _, ?_⟩
    funext x
    apply hg
    intro i hi
    simp [hi]

/-- **Step 1.** One program with at most `8 * 2 ^ 2 ^ k` gates computes all the functions of
`k` given variables at once. -/
theorem reach_depOn (S : Finset ι) : Reach (8 * 2 ^ 2 ^ S.card) {g : BFun ι | DepOn S g} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[], Prog.nil, Nat.zero_le _, fun g hg => Or.inr (Or.inr ⟨g fun _ => false, ?_⟩)⟩
    funext x
    exact hg x _ (by simp)
  | insert i S hi ih =>
    obtain ⟨A, hA, hmem⟩ := exists_finset_depOn S
    have hstep := reach_mux_many ih (sel := fun x => x i) (Or.inr (Or.inl ⟨i, rfl⟩))
      (A ×ˢ A).toList (fun p hp => by
        have hp' := Finset.mem_product.mp (Finset.mem_toList.mp hp)
        exact ⟨Or.inl ((hmem _).mp hp'.1), Or.inl ((hmem _).mp hp'.2)⟩)
    refine hstep.mono ?_ ?_
    · rw [Finset.card_insert_of_notMem hi, Finset.length_toList, Finset.card_product]
      have e : 2 ^ 2 ^ (S.card + 1) = 2 ^ 2 ^ S.card * 2 ^ 2 ^ S.card := by
        rw [pow_succ, pow_mul, sq]
      rw [e]
      have hX : 2 ≤ 2 ^ 2 ^ S.card :=
        le_self_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
      have h2 : 2 * 2 ^ 2 ^ S.card ≤ 2 ^ 2 ^ S.card * 2 ^ 2 ^ S.card :=
        Nat.mul_le_mul_right _ hX
      have h3 : A.card * A.card ≤ 2 ^ 2 ^ S.card * 2 ^ 2 ^ S.card := Nat.mul_le_mul hA hA
      omega
    · intro g hg
      refine Or.inr ⟨(fun x => g (Function.update x i true),
        fun x => g (Function.update x i false)), ?_, (mux_update g i).symm⟩
      exact Finset.mem_toList.mpr (Finset.mem_product.mpr
        ⟨(hmem _).mpr (DepOn.update hg true), (hmem _).mpr (DepOn.update hg false)⟩)

/-- **Step 2.** If all the functions of the variables in `S` are available, a function that
depends on `S` and on `r` further variables costs fewer than `4 * 2 ^ r` extra gates: a binary
tree of multiplexers on the further variables. -/
theorem reach_tree [DecidableEq ι] (S R : Finset ι) :
    ∀ f : BFun ι, DepOn (S ∪ R) f → ∀ (t : ℕ) (F : Set (BFun ι)), Reach t F →
      (∀ g, DepOn S g → AvailS F g) →
      ∃ (s : ℕ) (F' : Set (BFun ι)), s + 4 ≤ 4 * 2 ^ R.card ∧ Reach (t + s) F' ∧ F ⊆ F' ∧
        AvailS F' f := by
  induction R using Finset.induction_on with
  | empty =>
    intro f hf t F hF hS
    rw [Finset.union_empty] at hf
    exact ⟨0, F, by simp, hF, le_refl _, hS f hf⟩
  | insert i R hi ih =>
    intro f hf t F hF hS
    rw [Finset.union_insert] at hf
    obtain ⟨s1, F1, hs1, hR1, hsub1, hav1⟩ := ih _ (hf.update true) t F hF hS
    obtain ⟨s0, F0, hs0, hR0, hsub0, hav0⟩ := ih _ (hf.update false) (t + s1) F1 hR1
      (fun g hg => availS_mono (hS g hg) hsub1)
    have hm := reach_mux hR0 (sel := fun x => x i) (Or.inr (Or.inl ⟨i, rfl⟩))
      (availS_mono hav1 hsub0) hav0
    rw [mux_update] at hm
    refine ⟨s1 + s0 + 4, _, ?_, hm.mono (by omega) (le_refl _),
      (hsub1.trans hsub0).trans (Set.subset_insert _ _), Or.inl (Set.mem_insert _ _)⟩
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    omega

/-- **Shannon's construction, parametric form.** Split the inputs into a set `S` of `k`
variables and the other `n - k`: every function has a circuit with at most
`8 * 2 ^ 2 ^ k + 4 * 2 ^ (n - k)` gates. -/
theorem size_split [Fintype ι] (f : BFun ι) (S : Finset ι) :
    Size f (8 * 2 ^ 2 ^ S.card + 4 * 2 ^ (Fintype.card ι - S.card)) := by
  classical
  have hdep : DepOn (S ∪ Sᶜ) f := by
    intro x y h
    rw [funext fun i => h i (by simp)]
  obtain ⟨s, F', hs, hR, -, hf⟩ := reach_tree S Sᶜ f hdep _ _ (reach_depOn S)
    (fun g hg => Or.inl hg)
  rw [Finset.card_compl] at hs
  obtain ⟨L, hL, hlen, hav⟩ := hR
  exact ⟨L, hL, by omega, Or.elim hf (hav f) Or.inr⟩

/-- The parametric bound for inputs indexed by `Fin n`, with any `k ≤ n`. -/
theorem shannon_upper_param (n k : ℕ) (hk : k ≤ n) (f : BFun (Fin n)) :
    Size f (8 * 2 ^ 2 ^ k + 4 * 2 ^ (n - k)) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k) (by simpa using hk)
  have h := size_split f S
  rwa [hS, Fintype.card_fin] at h

/-- A worked instance: every function of 16 bits has a circuit with at most `34816` gates
(`k = 3`), where the simple bound `8 * 2 ^ 16` of `reach_bound` is `524288`. -/
example (f : BFun (Fin 16)) : Size f 34816 :=
  shannon_upper_param 16 3 (by norm_num) f

/-! ## The bound `O(2 ^ n / n)` -/

/-- `2 * m ≤ 2 ^ m` for `m ≥ 1`. -/
theorem two_mul_le_two_pow (m : ℕ) (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  rw [pow_succ]
  omega

/-- **Shannon's upper bound**, for any finite set of inputs: every Boolean function of `n`
inputs has a NAND circuit with at most `32 * 2 ^ n / n` gates. -/
theorem shannon_upper_fintype [Fintype ι] (f : BFun ι) :
    ∃ s, Size f s ∧ Fintype.card ι * s ≤ 32 * 2 ^ Fintype.card ι := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι := ⟨_, rfl⟩
  rw [← hn]
  rcases Nat.lt_or_ge n 2 with hsmall | hbig
  · refine ⟨8 * 2 ^ n, ?_, ?_⟩
    · rw [hn]
      exact (reach_bound f).size (Set.mem_singleton _)
    · have h1 : n * (8 * 2 ^ n) ≤ 1 * (8 * 2 ^ n) := Nat.mul_le_mul_right _ (by omega)
      omega
  · obtain ⟨k, hk⟩ : ∃ k, k + 1 = Nat.log 2 n :=
      ⟨Nat.log 2 n - 1, by have := Nat.log_pos (b := 2) (by norm_num) hbig; omega⟩
    have h1 : 2 ^ (k + 1) ≤ n := by
      rw [hk]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2 : n < 2 ^ (k + 1 + 1) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
      rwa [← hk] at this
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ k := ⟨_, rfl⟩
    rw [pow_succ, ← hm] at h1
    rw [pow_succ, pow_succ, ← hm] at h2
    have hm1 : 1 ≤ m := by
      rw [hm]
      exact Nat.one_le_two_pow
    have hkm : k < m := by
      rw [hm]
      exact Nat.lt_two_pow_self
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := k) (by rw [Finset.card_univ, ← hn]; omega)
    have hsz := size_split f S
    rw [hS, ← hn, ← hm] at hsz
    refine ⟨_, hsz, ?_⟩
    have hP : 2 * m ≤ 2 ^ m := two_mul_le_two_pow m hm1
    have hPP : 2 ^ m * 2 ^ m ≤ 2 ^ n := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hQ : m * 2 ^ (n - k) = 2 ^ n := by
      rw [hm, ← pow_add]
      congr 1
      omega
    have hmP : 2 * m * 2 ^ m ≤ 2 ^ n := (Nat.mul_le_mul_right _ hP).trans hPP
    calc n * (8 * 2 ^ m + 4 * 2 ^ (n - k))
        ≤ 4 * m * (8 * 2 ^ m + 4 * 2 ^ (n - k)) := Nat.mul_le_mul_right _ (by omega)
      _ = 16 * (2 * m * 2 ^ m) + 16 * (m * 2 ^ (n - k)) := by ring
      _ ≤ 32 * 2 ^ n := by
        rw [hQ]
        omega

/-- **Shannon's upper bound.** Every Boolean function of `n` variables has a NAND circuit
with `s` gates where `n * s ≤ 32 * 2 ^ n`, that is, with at most `32 * 2 ^ n / n` gates. This
is an upper bound for all functions in a non-uniform model; it matches the counting lower
bound up to a constant factor (`shannon_tight`) and says nothing about P versus NP. -/
theorem shannon_upper (n : ℕ) (f : BFun (Fin n)) : ∃ s, Size f s ∧ n * s ≤ 32 * 2 ^ n := by
  simpa using shannon_upper_fintype f

/-! ## Comparison with the counting lower bound

`PvsNP/Shannon.lean` counts circuits `Circuit n s` given by wire numbers. A program in the
sense of `Gates.lean` with `s` gates can be rewired as such a circuit with `s + 3` gates, so
the counting lower bound applies to `Size` as well. -/

section Bridge

variable {n s : ℕ}

/-- A wire that is not an input and has not been written after `t` steps reads `false`. -/
theorem wires_of_le (C : Circuit n s) (x : Fin n → Bool) (t j : ℕ) (hj : n + t ≤ j) :
    wires C x t j = false := by
  induction t with
  | zero => simp [wires, show ¬ j < n by omega]
  | succ t ih =>
    simp only [wires]
    rw [dite_eq_right (by omega)]
    exact ih (by omega)

/-- Input wires keep their value. -/
theorem wires_input (C : Circuit n s) (x : Fin n → Bool) (t : ℕ) (i : Fin n) :
    wires C x t i = x i := by
  induction t with
  | zero => simp [wires, i.isLt]
  | succ t ih =>
    simp only [wires]
    rw [dite_eq_right (by omega), ih]

/-- The signal `f` is on a wire of `C`. The index `n + s` is allowed: it is the first wire
that `C` does not write, and it reads `false` in the semantics of `wires`. -/
def On (C : Circuit n s) (f : BFun (Fin n)) : Prop :=
  ∃ j ≤ n + s, ∀ x, wires C x s j = f x

/-- Add one gate reading the wires `i` and `j`; the old wires keep their numbers. -/
def snoc (C : Circuit n s) (i j : Fin (n + (s + 1))) : Circuit n (s + 1) :=
  fun k => if hk : k.val < s then
    ((C ⟨k.val, hk⟩).1.castSucc, (C ⟨k.val, hk⟩).2.castSucc) else (i, j)

/-- The new gate does not change the first `s` steps. -/
theorem wires_snoc (C : Circuit n s) (i j : Fin (n + (s + 1))) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ s) : wires (snoc C i j) x t = wires C x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    have hl : t < s := ht
    simp only [wires, ih hl.le]
    by_cases hk : k = n + t
    · simp [snoc, hl, hk, show t < s + 1 by omega]
    · simp [hk]

/-- The value of the new gate. -/
theorem wires_snoc_last (C : Circuit n s) (i j : Fin (n + (s + 1))) (x : Fin n → Bool) :
    wires (snoc C i j) x (s + 1) (n + s) = !(wires C x s i && wires C x s j) := by
  simp only [wires, wires_snoc C i j x s le_rfl]
  simp [snoc]

/-- The other wires are not changed by the new gate. -/
theorem wires_snoc_of_ne (C : Circuit n s) (i j : Fin (n + (s + 1))) (x : Fin n → Bool)
    (k : ℕ) (hk : k ≠ n + s) : wires (snoc C i j) x (s + 1) k = wires C x s k := by
  simp only [wires, wires_snoc C i j x s le_rfl]
  simp [hk]

/-- Signals stay on their wires when a gate is added. -/
theorem On.snoc {C : Circuit n s} {f : BFun (Fin n)} (h : On C f)
    (i j : Fin (n + (s + 1))) : On (snoc C i j) f := by
  obtain ⟨k, hk, he⟩ := h
  rcases hk.eq_or_lt with rfl | hlt
  · refine ⟨n + (s + 1), le_rfl, fun x => ?_⟩
    rw [wires_of_le _ _ _ _ le_rfl, ← he x, wires_of_le _ _ _ _ le_rfl]
  · refine ⟨k, by omega, fun x => ?_⟩
    rw [wires_snoc_of_ne C i j x k (by omega), he]

/-- One more gate computes the NAND of two signals that are on wires. -/
theorem on_nand {C : Circuit n s} {a b : BFun (Fin n)} (ha : On C a) (hb : On C b) :
    ∃ D : Circuit n (s + 1), (∀ f, On C f → On D f) ∧
      ∀ x, wires D x (s + 1) (n + s) = !(a x && b x) := by
  obtain ⟨i, hi, ei⟩ := ha
  obtain ⟨j, hj, ej⟩ := hb
  refine ⟨snoc C ⟨i, by omega⟩ ⟨j, by omega⟩, fun f hf => hf.snoc _ _, fun x => ?_⟩
  rw [wires_snoc_last, ← ei x, ← ej x]

/-- A program with `s` gates becomes a circuit with `s + 1` gates carrying the same signals
(the extra gate makes the constant `true`). -/
theorem prog_on {L : List (BFun (Fin n))} (hL : Prog L) :
    ∀ s, L.length = s → ∃ C : Circuit n (s + 1), ∀ f, Avail L f → On C f := by
  induction hL with
  | nil =>
    rintro s rfl
    let C₀ : Circuit n 0 := fun k => k.elim0
    have hfalse : On C₀ (fun _ => false) :=
      ⟨n + 0, le_rfl, fun x => wires_of_le C₀ x 0 _ le_rfl⟩
    obtain ⟨D, hD, hlast⟩ := on_nand hfalse hfalse
    refine ⟨D, fun f hf => ?_⟩
    rcases hf with hf | ⟨i, rfl⟩ | ⟨c, rfl⟩
    · simp at hf
    · exact ⟨i, by omega, fun x => wires_input D x _ i⟩
    · cases c
      · exact hD _ hfalse
      · exact ⟨n + 0, by omega, fun x => (hlast x).trans rfl⟩
  | @snoc L a b hL ha hb ih =>
    intro s hs
    rw [List.length_append, List.length_singleton] at hs
    subst hs
    obtain ⟨C, hC⟩ := ih L.length rfl
    obtain ⟨D, hD, hlast⟩ := on_nand (hC a ha) (hC b hb)
    refine ⟨D, fun f hf => ?_⟩
    rcases hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · exact hD f (hC f (Or.inl hf))
      · rw [List.mem_singleton] at hf
        subst hf
        exact ⟨n + (L.length + 1), by omega, fun x => hlast x⟩
    · exact hD f (hC f (Or.inr hf))

/-- Two more gates copy a signal to the last wire, which is the output. -/
theorem on_eval {C : Circuit n s} {f : BFun (Fin n)} (h : On C f) :
    ∃ D : Circuit n (s + 2), D.eval = f := by
  obtain ⟨D₁, -, e₁⟩ := on_nand h h
  have hlast : On D₁ (fun x => !(f x && f x)) := ⟨n + s, by omega, e₁⟩
  obtain ⟨D₂, -, e₂⟩ := on_nand hlast hlast
  refine ⟨D₂, funext fun x => ?_⟩
  show wires D₂ x (s + 1 + 1) (n + (s + 1 + 1) - 1) = f x
  rw [show n + (s + 1 + 1) - 1 = n + (s + 1) by omega, e₂ x]
  simp

/-- **From programs to circuits.** A function with a program of at most `s` gates is computed
by a circuit of `PvsNP/Shannon.lean` with `s + 3` gates. -/
theorem circuit_of_size {f : BFun (Fin n)} (h : Size f s) :
    ∃ C : Circuit n (s + 3), C.eval = f := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  obtain ⟨L', hL', hlen', hsub⟩ := hL.pad (s - L.length)
  have hav' : Avail L' f := Or.elim hav (fun h => Or.inl (hsub f h)) Or.inr
  obtain ⟨C, hC⟩ := prog_on hL' s (by omega)
  exact on_eval (hC f hav')

end Bridge

/-- `Size` is monotone in the number of gates. -/
theorem size_mono {f : BFun ι} {s s' : ℕ} (h : Size f s) (hs : s ≤ s') : Size f s' := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  exact ⟨L, hL, hlen.trans hs, hav⟩

/-- The counting lower bound of `PvsNP/Shannon.lean`, for `Size`: some function of `n ≥ 1`
bits has no program with `s` gates whenever `2 * n * (s + 3) < 2 ^ n`. -/
theorem exists_hard_size (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * (s + 3) < 2 ^ n) :
    ∃ f : BFun (Fin n), ¬ Size f s := by
  obtain ⟨f, hf⟩ := exists_hard_function n (s + 3) hn h
  exact ⟨f, fun hs => by
    obtain ⟨C, hC⟩ := circuit_of_size hs
    exact hf C hC⟩

/-- The hypothesis of `exists_hard_size` can be met: some function of 6 bits has no program
with 2 gates. -/
example : ∃ f : BFun (Fin 6), ¬ Size f 2 := exists_hard_size 6 2 (by norm_num) (by norm_num)

/-- **The hardest functions have circuit size `Θ(2 ^ n / n)`.** For every `n ≥ 1` there is a
function `f` of `n` bits such that every program for `f` has at least `2 ^ n / (2 * n) - 3`
gates, while some program for `f` has at most `32 * 2 ^ n / n` gates. This is an existence
statement: no explicit hard function is given, and it says nothing about P versus NP. -/
theorem shannon_tight (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : BFun (Fin n), (∀ s, Size f s → 2 ^ n ≤ 2 * n * (s + 3)) ∧
      ∃ s, Size f s ∧ n * s ≤ 32 * 2 ^ n := by
  obtain ⟨q, hq⟩ : ∃ q, q = (2 ^ n - 1) / (2 * n) := ⟨_, rfl⟩
  have hpos : 0 < 2 * n := by omega
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle : ∀ s, 2 * n * (s + 3) < 2 ^ n → s + 3 ≤ q := by
    intro s hs
    rw [hq, Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
    omega
  have hqmul : 2 * n * q ≤ 2 ^ n - 1 := by
    rw [hq, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  by_cases h3 : 3 ≤ q
  · obtain ⟨f, hf⟩ := exists_hard_size n (q - 3) hn (by
      rw [Nat.sub_add_cancel h3]
      omega)
    refine ⟨f, fun s hs => ?_, shannon_upper n f⟩
    by_contra hcon
    have := hle s (not_le.mp hcon)
    exact hf (size_mono hs (by omega))
  · refine ⟨fun _ => false, fun s _ => ?_, shannon_upper n _⟩
    by_contra hcon
    have := hle s (not_le.mp hcon)
    omega

end PvsNP.ShannonUpper
