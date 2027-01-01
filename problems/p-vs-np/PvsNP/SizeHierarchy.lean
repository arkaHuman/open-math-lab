import Mathlib
import PvsNP.Gates
import PvsNP.Shannon
import PvsNP.ShannonUpper
import PvsNP.Khrapchenko

/-!
# The circuit size hierarchy, and almost all functions are hard

Circuits are the NAND programs of `PvsNP/Gates.lean`: `Size f s` says that `f` has a program
with at most `s` gates, and `minSize f` is the least such `s`. This file combines the counting
lower bound (`PvsNP/Shannon.lean`, in the form `ShannonUpper.exists_hard_size`) with Shannon's
upper bound (`ShannonUpper.shannon_upper`).

## What is proved

* `size_lift_iff`, `minSize_lift` (padding): adding unused inputs to a function does not
  change its circuit size.
* `size_hierarchy`, `size_ssubset` (hierarchy with a constant factor): if `n ≥ 1` and
  `2 * n * (s + 3) < 2 ^ n`, some function of `n` bits has no program with `s` gates but has
  one with `128 * s + 384` gates. Proof: take the least `k` for which the counting bound gives
  a function of `k` bits without a program of `s` gates; by minimality `2 ^ k ≤ 4 * k * (s + 3)`,
  so Shannon's upper bound `32 * 2 ^ k / k` is at most `128 * (s + 3)`; then pad to `n` bits.
* `size_of_differ_at`: changing one entry of a truth table changes the size by at most
  `3 * n + 4` (test the input against that entry with `3 * n` gates, then XOR with 4 gates).
* `tight_hierarchy`, `tight_ssubset`, `exists_minSize_window` (tight hierarchy): under the
  same hypothesis some function has no program with `s` gates but has one with `s + 3 * n + 4`
  gates. Proof: walk from a hard function to the constant `false` one truth-table entry at a
  time and stop at the last function that is still hard.
  `chain_ssubset` and `ncard_range_minSize_ge` restate this as a long strict chain of classes
  and as a lower bound on the number of different circuit sizes.
* `ncard_size_le`, `ncard_easy_le`, `almost_all_hard`, `ncard_hard_ge` (counting): at most
  `(n + s + 3) ^ (2 * (s + 3))` functions have a program with `s` gates; if
  `4 * n * (s + 3) ≤ 2 ^ n` this is at most `2 ^ 2 ^ (n - 1)` of the `2 ^ 2 ^ n` functions.
* `almost_all_theta`: all but `2 ^ 2 ^ (n - 1)` functions `f` of `n` bits satisfy
  `2 ^ n / (4 * n) - 3 < minSize f ≤ 32 * 2 ^ n / n`.
* Formulas (`Formula n` of `PvsNP/Khrapchenko.lean`, size = number of literal leaves):
  `ncard_formula_le` counts the functions with a formula of at most `m` leaves,
  `exists_hard_formula` and `riordan_shannon` give a function that needs more than about
  `2 ^ n / (2 * log₂ n)` leaves, and `exists_formula` gives every function a formula with at
  most `2 * 2 ^ n - 2` leaves.

## What is not proved

All of this is about non-uniform circuit size of arbitrary Boolean functions. The hard
functions are obtained by counting (or by walking through truth tables starting from a counted
one): none of them is explicit, and nothing places them in NP or in any other uniform class.
So these results say nothing about P versus NP, which would need a superpolynomial lower
bound for a specific function in NP. The constants (128, 384, `3 * n + 4`, 32) are not
optimal, and for formulas the lower and upper bounds proved here differ by a factor of about
`4 * log₂ n` (the true maximum is about `2 ^ n / log₂ n`, which is not proved here).
-/

namespace PvsNP.SizeHierarchy

open PvsNP.Gates PvsNP.ShannonUpper

variable {ι : Type}

/-! ## Circuit size as a number -/

/-- The circuit size of `f`: the least number of gates of a program computing `f`. -/
noncomputable def minSize (f : BFun ι) : ℕ := sInf {s | Size f s}

/-- The least program for `f` has `minSize f` gates. -/
theorem size_minSize [Fintype ι] (f : BFun ι) : Size f (minSize f) :=
  Nat.sInf_mem (s := {s | Size f s}) (exists_size f)

/-- `f` has a program with `s` gates exactly when `minSize f ≤ s`. -/
theorem minSize_le_iff [Fintype ι] (f : BFun ι) (s : ℕ) : minSize f ≤ s ↔ Size f s :=
  ⟨fun h => size_mono (size_minSize f) h, fun h => Nat.sInf_le h⟩

/-- `f` has no program with `s` gates exactly when `s < minSize f`. -/
theorem lt_minSize_iff [Fintype ι] (f : BFun ι) (s : ℕ) : s < minSize f ↔ ¬ Size f s := by
  rw [← minSize_le_iff, not_le]

/-- Shannon's upper bound for `minSize`. -/
theorem mul_minSize_le (n : ℕ) (f : BFun (Fin n)) : n * minSize f ≤ 32 * 2 ^ n := by
  obtain ⟨s, hs, hle⟩ := shannon_upper n f
  exact (Nat.mul_le_mul_left n ((minSize_le_iff f s).mpr hs)).trans hle

/-! ## Padding does not change the size -/

/-- `g` applied to the first `k` of `n` inputs. -/
def lift {k n : ℕ} (hkn : k ≤ n) (g : BFun (Fin k)) : BFun (Fin n) :=
  fun x => g fun j => x (Fin.castLE hkn j)

/-- **Padding invariance.** Adding unused inputs does not change which sizes are possible:
`lift g` has a program with `s` gates exactly when `g` has one. -/
theorem size_lift_iff {k n : ℕ} (hkn : k ≤ n) (g : BFun (Fin k)) (s : ℕ) :
    Size (lift hkn g) s ↔ Size g s := by
  constructor
  · intro h
    have h2 := h.comp_free
      (fun i : Fin n => if hi : (i : ℕ) < k then (fun y : Fin k → Bool => y ⟨i, hi⟩)
        else fun _ => false)
      (fun i => by
        by_cases hi : (i : ℕ) < k
        · simp only [hi, ↓reduceDIte]
          exact Or.inl ⟨_, rfl⟩
        · simp only [hi, ↓reduceDIte]
          exact Or.inr ⟨false, rfl⟩)
    have e : comp (fun i : Fin n => if hi : (i : ℕ) < k then
        (fun y : Fin k → Bool => y ⟨i, hi⟩) else fun _ => false) (lift hkn g) = g := by
      funext y
      simp [comp, lift]
    rwa [e] at h2
  · intro h
    exact h.comp_free (fun j : Fin k => fun x : Fin n → Bool => x (Fin.castLE hkn j))
      fun j => Or.inl ⟨_, rfl⟩

/-- Padding does not change the circuit size. -/
theorem minSize_lift {k n : ℕ} (hkn : k ≤ n) (g : BFun (Fin k)) :
    minSize (lift hkn g) = minSize g := by
  unfold minSize
  congr 1
  ext s
  exact size_lift_iff hkn g s

/-! ## The size hierarchy with a constant factor -/

/-- **Circuit size hierarchy.** Below the counting bound, multiplying the number of gates by
128 (and adding 384) gives new functions: some `f` of `n` bits has no program with `s` gates
but has one with `128 * s + 384` gates. -/
theorem size_hierarchy (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * (s + 3) < 2 ^ n) :
    ∃ f : BFun (Fin n), ¬ Size f s ∧ Size f (128 * s + 384) := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ 2 * k * (s + 3) < 2 ^ k := ⟨n, hn, h⟩
  obtain ⟨k, ⟨hk1, hk⟩, hmin⟩ : ∃ k, (1 ≤ k ∧ 2 * k * (s + 3) < 2 ^ k) ∧
      ∀ m < k, ¬ (1 ≤ m ∧ 2 * m * (s + 3) < 2 ^ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hkn : k ≤ n := by
    by_contra hcon
    exact hmin n (not_le.mp hcon) ⟨hn, h⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj1 : 1 ≤ j := by
    by_contra hcon
    have hj0 : j = 0 := by omega
    subst hj0
    norm_num at hk
    omega
  have hA : 2 ^ j ≤ 2 * j * (s + 3) := by
    by_contra hcon
    exact hmin j (by omega) ⟨hj1, not_le.mp hcon⟩
  obtain ⟨g, hg⟩ := exists_hard_size (j + 1) s hk1 hk
  obtain ⟨s', hs', hle⟩ := shannon_upper (j + 1) g
  have hs'le : s' ≤ 128 * s + 384 := by
    have h1 : (j + 1) * s' ≤ (j + 1) * (128 * s + 384) :=
      calc (j + 1) * s' ≤ 32 * 2 ^ (j + 1) := hle
        _ = 64 * 2 ^ j := by ring
        _ ≤ 64 * (2 * j * (s + 3)) := Nat.mul_le_mul_left _ hA
        _ = j * (128 * s + 384) := by ring
        _ ≤ (j + 1) * (128 * s + 384) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  exact ⟨lift hkn g, fun hf => hg ((size_lift_iff hkn g s).mp hf),
    (size_lift_iff hkn g _).mpr (size_mono hs' hs'le)⟩

/-- The hierarchy as a strict inclusion of classes. -/
theorem size_ssubset (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * (s + 3) < 2 ^ n) :
    {f : BFun (Fin n) | Size f s} ⊂ {f : BFun (Fin n) | Size f (128 * s + 384)} := by
  obtain ⟨f, hf, hf'⟩ := size_hierarchy n s hn h
  exact ⟨fun g hg => size_mono hg (by omega), fun hsub => hf (hsub hf')⟩

/-- A worked instance: some function of 20 bits has no program with 1000 gates but has one
with 128384 gates (Shannon's upper bound alone gives about 1.6 million). -/
example : ∃ f : BFun (Fin 20), ¬ Size f 1000 ∧ Size f 128384 :=
  size_hierarchy 20 1000 (by norm_num) (by norm_num)

/-! ## The tight hierarchy, with an additive gap `3 * n + 4` -/

/-- XOR costs four gates. -/
theorem reach_xor {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a b : BFun ι}
    (ha : AvailS F a) (hb : AvailS F b) :
    Reach (s + 4) (insert (fun x => a x ^^ b x) F) := by
  have h1 := h.gate ha hb
  have h2 := h1.gate (a := a) (b := nand a b) (availS_mono ha (Set.subset_insert _ _))
    (Or.inl (Set.mem_insert _ _))
  have h3 := h2.gate (a := b) (b := nand a b)
    (availS_mono hb ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h4 := h3.gate (a := nand a (nand a b)) (b := nand b (nand a b))
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (Or.inl (Set.mem_insert _ _))
  have e : nand (nand a (nand a b)) (nand b (nand a b)) = fun x => a x ^^ b x := by
    funext x
    simp only [nand]
    cases a x <;> cases b x <;> rfl
  rw [e] at h4
  exact h4.mono (le_refl _) (Set.insert_subset_insert
    (((Set.subset_insert _ _).trans (Set.subset_insert _ _)).trans (Set.subset_insert _ _)))

/-- A literal `x i = c` costs at most one gate. -/
theorem reach_literal {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) (i : ι) (c : Bool) :
    ∃ (l : BFun ι) (F' : Set (BFun ι)), (∀ x, l x = true ↔ x i = c) ∧ F ⊆ F' ∧
      Reach (s + 1) F' ∧ AvailS F' l := by
  cases c
  · exact ⟨fun x => !x i, _, fun x => by simp, Set.subset_insert _ _,
      h.neg (a := fun x => x i) (Or.inr (Or.inl ⟨i, rfl⟩)), Or.inl (Set.mem_insert _ _)⟩
  · exact ⟨fun x => x i, F, fun x => Iff.rfl, le_refl _, h.mono (Nat.le_succ _) (le_refl _),
      Or.inr (Or.inl ⟨i, rfl⟩)⟩

/-- The test "`x` agrees with `a` on the inputs in `S`" costs at most three gates per
input. -/
theorem exists_point_fun (a : ι → Bool) (S : Finset ι) :
    ∃ g : BFun ι, (∀ x, g x = true ↔ ∀ i ∈ S, x i = a i) ∧ Reach (3 * S.card) {g} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => true, by simp, [], Prog.nil, le_refl _,
      fun f hf => Or.inr (Or.inr ⟨true, hf⟩)⟩
  | insert i S hi ih =>
    obtain ⟨g, hg, hR⟩ := ih
    obtain ⟨l, F', hl, hsub, hR', hav⟩ := reach_literal hR i (a i)
    have hc := hR'.conj (a := l) (b := g) hav (Or.inl (hsub (Set.mem_singleton g)))
    refine ⟨fun x => l x && g x, fun x => ?_, hc.mono ?_ ?_⟩
    · rw [Finset.forall_mem_insert, Bool.and_eq_true, hl, hg]
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · intro f hf
      exact Or.inl hf

/-- **Changing one entry of the truth table** changes the size by at most `3 * n + 4`. -/
theorem size_of_differ_at [Fintype ι] {f f' : BFun ι} {s : ℕ} (a : ι → Bool)
    (hd : ∀ x, x ≠ a → f' x = f x) (h : Size f s) :
    Size f' (s + 3 * Fintype.card ι + 4) := by
  by_cases hfa : f' a = f a
  · have e : f' = f := funext fun x => by
      by_cases hx : x = a
      · rw [hx, hfa]
      · exact hd x hx
    rw [e]
    exact size_mono h (by omega)
  · obtain ⟨g, hg, hR⟩ := exists_point_fun a (Finset.univ : Finset ι)
    have hg' : ∀ x, g x = true ↔ x = a := fun x =>
      (hg x).trans ⟨fun hx => funext fun i => hx i (Finset.mem_univ i), fun hx i _ => by rw [hx]⟩
    have hf : Reach s ({f} : Set (BFun ι)) := by
      obtain ⟨L, hL, hlen, hav⟩ := h
      exact ⟨L, hL, hlen, fun f' hf' => by rwa [Set.mem_singleton_iff.mp hf']⟩
    have hx := reach_xor (hf.union hR) (a := f) (b := g) (Or.inl (Or.inl rfl))
      (Or.inl (Or.inr rfl))
    have e : f' = fun x => f x ^^ g x := funext fun x => by
      by_cases hxa : x = a
      · have hgx : g x = true := (hg' x).mpr hxa
        rw [hgx, hxa]
        revert hfa
        cases f' a <;> cases f a <;> simp
      · have hgx : g x = false := by
          rw [← Bool.not_eq_true]
          exact fun hgt => hxa ((hg' x).mp hgt)
        rw [hgx, hd x hxa]
        simp
    rw [e]
    rw [Finset.card_univ] at hx
    exact hx.size (Set.mem_insert _ _)

/-- **Discrete intermediate value.** If some function has no program with `s` gates, then
some function has none with `s` gates but one with `s + 3 * n + 4` gates. -/
theorem exists_just_above [Fintype ι] (s : ℕ) (hex : ∃ g : BFun ι, ¬ Size g s) :
    ∃ f : BFun ι, ¬ Size f s ∧ Size f (s + 3 * Fintype.card ι + 4) := by
  classical
  have key : ∀ T : Finset (ι → Bool), ∀ f : BFun ι, (∀ x, f x = true → x ∈ T) →
      ¬ Size f s → ∃ f' : BFun ι, ¬ Size f' s ∧ Size f' (s + 3 * Fintype.card ι + 4) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro f hT hf
      exfalso
      apply hf
      have e : f = fun _ => false := funext fun x => by
        cases hfx : f x
        · rfl
        · exact absurd (hT x hfx) (Finset.notMem_empty x)
      rw [e]
      exact ⟨[], Prog.nil, Nat.zero_le _, Or.inr (Or.inr ⟨false, rfl⟩)⟩
    | insert a T ha ih =>
      intro f hT hf
      obtain ⟨f₀, hf₀⟩ : ∃ f₀ : BFun ι, f₀ = fun x => if x = a then false else f x := ⟨_, rfl⟩
      by_cases h0 : Size f₀ s
      · refine ⟨f, hf, size_of_differ_at a (fun x hx => ?_) h0⟩
        rw [hf₀]
        simp [hx]
      · refine ih f₀ (fun x hx => ?_) h0
        rw [hf₀] at hx
        by_cases hxa : x = a
        · simp [hxa] at hx
        · have hfx : f x = true := by simpa [hxa] using hx
          exact (Finset.mem_insert.mp (hT x hfx)).resolve_left hxa
  obtain ⟨g, hg⟩ := hex
  exact key Finset.univ g (fun x _ => Finset.mem_univ x) hg

/-- **Tight size hierarchy.** Below the counting bound, `3 * n + 4` more gates give new
functions: some `f` of `n` bits has no program with `s` gates but has one with
`s + 3 * n + 4` gates. -/
theorem tight_hierarchy (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * (s + 3) < 2 ^ n) :
    ∃ f : BFun (Fin n), ¬ Size f s ∧ Size f (s + 3 * n + 4) := by
  simpa using exists_just_above (ι := Fin n) s (exists_hard_size n s hn h)

/-- The tight hierarchy as a strict inclusion of classes. -/
theorem tight_ssubset (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * (s + 3) < 2 ^ n) :
    {f : BFun (Fin n) | Size f s} ⊂ {f : BFun (Fin n) | Size f (s + 3 * n + 4)} := by
  obtain ⟨f, hf, hf'⟩ := tight_hierarchy n s hn h
  exact ⟨fun g hg => size_mono hg (by omega), fun hsub => hf (hsub hf')⟩

/-- The tight hierarchy in terms of `minSize`: every window `(s, s + 3 * n + 4]` below the
counting bound contains the circuit size of some function. -/
theorem exists_minSize_window (n s : ℕ) (hn : 1 ≤ n) (h : 2 * n * (s + 3) < 2 ^ n) :
    ∃ f : BFun (Fin n), s < minSize f ∧ minSize f ≤ s + 3 * n + 4 := by
  obtain ⟨f, hf, hf'⟩ := tight_hierarchy n s hn h
  exact ⟨f, (lt_minSize_iff f s).mpr hf, (minSize_le_iff f _).mpr hf'⟩

/-- Functions that differ in one entry have sizes within `3 * n + 4` of each other. -/
theorem minSize_le_of_differ_at [Fintype ι] {f f' : BFun ι} (a : ι → Bool)
    (hd : ∀ x, x ≠ a → f' x = f x) : minSize f' ≤ minSize f + 3 * Fintype.card ι + 4 :=
  (minSize_le_iff f' _).mpr (size_of_differ_at a hd (size_minSize f))

/-- **A long strict chain.** The classes of functions with programs of `i * (3 * n + 4)` gates,
for `i = 0, 1, 2, …`, strictly increase as long as the counting bound allows, that is, for
`i` up to about `2 ^ n / (6 * n ^ 2)`. -/
theorem chain_ssubset (n i : ℕ) (hn : 1 ≤ n) (h : 2 * n * (i * (3 * n + 4) + 3) < 2 ^ n) :
    {f : BFun (Fin n) | Size f (i * (3 * n + 4))} ⊂
      {f : BFun (Fin n) | Size f ((i + 1) * (3 * n + 4))} := by
  have h1 := tight_ssubset n (i * (3 * n + 4)) hn h
  rwa [show i * (3 * n + 4) + 3 * n + 4 = (i + 1) * (3 * n + 4) by ring] at h1

/-- **Many different circuit sizes.** If `2 * n * (N * (3 * n + 4) + 3) < 2 ^ n`, the functions
of `n` bits have at least `N + 1` different circuit sizes. -/
theorem ncard_range_minSize_ge (n N : ℕ) (hn : 1 ≤ n)
    (h : 2 * n * (N * (3 * n + 4) + 3) < 2 ^ n) :
    N + 1 ≤ (Set.range (minSize : BFun (Fin n) → ℕ)).ncard := by
  have hwin : ∀ i : Fin (N + 1), ∃ f : BFun (Fin n),
      (i : ℕ) * (3 * n + 4) < minSize f ∧ minSize f ≤ ((i : ℕ) + 1) * (3 * n + 4) := by
    intro i
    have hi : (i : ℕ) * (3 * n + 4) ≤ N * (3 * n + 4) :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp i.isLt)
    obtain ⟨f, h1, h2⟩ := exists_minSize_window n ((i : ℕ) * (3 * n + 4)) hn
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h)
    exact ⟨f, h1, by rw [Nat.add_one_mul]; omega⟩
  choose F hF1 hF2 using hwin
  have hlt : ∀ i j : Fin (N + 1), i < j → minSize (F i) < minSize (F j) := by
    intro i j hij
    have h1 : ((i : ℕ) + 1) * (3 * n + 4) ≤ (j : ℕ) * (3 * n + 4) :=
      Nat.mul_le_mul_right _ hij
    exact lt_of_le_of_lt ((hF2 i).trans h1) (hF1 j)
  have hinj : Function.Injective fun i : Fin (N + 1) => minSize (F i) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt' | heq | hgt
    · exact absurd hij (ne_of_lt (hlt i j hlt'))
    · exact heq
    · exact absurd hij.symm (ne_of_lt (hlt j i hgt))
  have hsub : Set.range (fun i : Fin (N + 1) => minSize (F i)) ⊆
      Set.range (minSize : BFun (Fin n) → ℕ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨F i, rfl⟩
  have hcard := Set.ncard_le_ncard hsub (Set.finite_range _)
  rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard

/-- A worked instance: some function of 20 bits has no program with 1000 gates but has one
with 1064 gates. -/
example : ∃ f : BFun (Fin 20), ¬ Size f 1000 ∧ Size f 1064 :=
  tight_hierarchy 20 1000 (by norm_num) (by norm_num)

/-! ## Almost all functions are hard -/

/-- There are `2 ^ 2 ^ n` Boolean functions of `n` bits. -/
theorem card_bfun (n : ℕ) : Nat.card (BFun (Fin n)) = 2 ^ 2 ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- **Counting.** At most `(n + s + 3) ^ (2 * (s + 3))` functions of `n` bits have a program
with `s` gates: each is computed by a circuit of `PvsNP/Shannon.lean` with `s + 3` gates. -/
theorem ncard_size_le (n s : ℕ) :
    {f : BFun (Fin n) | Size f s}.ncard ≤ (n + (s + 3)) ^ (2 * (s + 3)) := by
  have hsub : {f : BFun (Fin n) | Size f s} ⊆
      Set.range (Circuit.eval : Circuit n (s + 3) → BFun (Fin n)) := by
    intro f hf
    obtain ⟨C, hC⟩ := circuit_of_size hf
    exact ⟨C, hC⟩
  calc {f : BFun (Fin n) | Size f s}.ncard
      ≤ (Set.range (Circuit.eval : Circuit n (s + 3) → BFun (Fin n))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Nat.card (Circuit n (s + 3)) := by
        rw [← Set.image_univ, ← Set.ncard_univ]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = (n + (s + 3)) ^ (2 * (s + 3)) := by
        rw [Nat.card_eq_fintype_card]
        simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
          Finset.card_univ]
        rw [pow_mul, sq]

/-- **Almost all functions are hard.** If `4 * n * (s + 3) ≤ 2 ^ n`, at most `2 ^ 2 ^ (n - 1)`
of the `2 ^ 2 ^ n` functions of `n` bits have a program with `s` gates. -/
theorem ncard_easy_le (n s : ℕ) (hn : 1 ≤ n) (h : 4 * n * (s + 3) ≤ 2 ^ n) :
    {f : BFun (Fin n) | Size f s}.ncard ≤ 2 ^ 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : m + 1 ≤ (m + 1) * (s + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : s + 3 ≤ (m + 1) * (s + 3) := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : 4 * ((m + 1) * (s + 3)) ≤ 2 * 2 ^ m := by
    rw [← mul_assoc, ← pow_succ']
    exact h
  have hle : m + 1 + (s + 3) ≤ 2 ^ (m + 1) := by
    rw [pow_succ']
    omega
  have hexp : (m + 1) * (2 * (s + 3)) ≤ 2 ^ m := by
    have : (m + 1) * (2 * (s + 3)) = 2 * ((m + 1) * (s + 3)) := by ring
    omega
  calc {f : BFun (Fin (m + 1)) | Size f s}.ncard
      ≤ (m + 1 + (s + 3)) ^ (2 * (s + 3)) := ncard_size_le _ _
    _ ≤ (2 ^ (m + 1)) ^ (2 * (s + 3)) := Nat.pow_le_pow_left hle _
    _ = 2 ^ ((m + 1) * (2 * (s + 3))) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hexp

/-- The same as a fraction: the functions with a program with `s` gates are at most a
`2 ^ (- 2 ^ (n - 1))` fraction of all `2 ^ 2 ^ n` functions. -/
theorem almost_all_hard (n s : ℕ) (hn : 1 ≤ n) (h : 4 * n * (s + 3) ≤ 2 ^ n) :
    {f : BFun (Fin n) | Size f s}.ncard * 2 ^ 2 ^ (n - 1) ≤ 2 ^ 2 ^ n := by
  have h1 := ncard_easy_le n s hn h
  have e : 2 ^ 2 ^ n = 2 ^ 2 ^ (n - 1) * 2 ^ 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← pow_add, pow_succ]
    congr 1
    omega
  rw [e]
  exact Nat.mul_le_mul_right _ h1

/-- The number of hard functions: all but `2 ^ 2 ^ (n - 1)` functions of `n` bits have no
program with `s` gates. -/
theorem ncard_hard_ge (n s : ℕ) (hn : 1 ≤ n) (h : 4 * n * (s + 3) ≤ 2 ^ n) :
    2 ^ 2 ^ n - 2 ^ 2 ^ (n - 1) ≤ {f : BFun (Fin n) | ¬ Size f s}.ncard := by
  have h1 := ncard_easy_le n s hn h
  have h2 := Set.ncard_add_ncard_compl {f : BFun (Fin n) | Size f s}
  rw [card_bfun] at h2
  have e : {f : BFun (Fin n) | Size f s}ᶜ = {f : BFun (Fin n) | ¬ Size f s} := rfl
  rw [e] at h2
  omega

/-- A worked instance: at most `2 ^ 128` of the `2 ^ 256` functions of 8 bits have a program
with 5 gates. -/
example : {f : BFun (Fin 8) | Size f 5}.ncard ≤ 2 ^ 2 ^ 7 :=
  ncard_easy_le 8 5 (by norm_num) (by norm_num)

/-- **Almost all functions have circuit size `Θ(2 ^ n / n)`.** All but `2 ^ 2 ^ (n - 1)` of
the `2 ^ 2 ^ n` functions of `n ≥ 1` bits have circuit size more than `2 ^ n / (4 * n) - 3`
and at most `32 * 2 ^ n / n`. -/
theorem almost_all_theta (n : ℕ) (hn : 1 ≤ n) :
    2 ^ 2 ^ n - 2 ^ 2 ^ (n - 1) ≤
      {f : BFun (Fin n) | 2 ^ n < 4 * n * (minSize f + 3) ∧
        n * minSize f ≤ 32 * 2 ^ n}.ncard := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ n / (4 * n) := ⟨_, rfl⟩
  have hpos : 0 < 4 * n := by omega
  have hle : ∀ s, 4 * n * (s + 3) ≤ 2 ^ n → s + 3 ≤ q := by
    intro s hs
    rw [hq, Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
    exact hs
  have hqmul : 4 * n * q ≤ 2 ^ n := by
    rw [hq, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  by_cases h3 : 3 ≤ q
  · have hadm : 4 * n * (q - 3 + 3) ≤ 2 ^ n := by
      rw [Nat.sub_add_cancel h3]
      exact hqmul
    refine (ncard_hard_ge n (q - 3) hn hadm).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro f hf
    refine ⟨?_, mul_minSize_le n f⟩
    by_contra hcon
    have := hle (minSize f) (not_lt.mp hcon)
    exact hf (size_mono (size_minSize f) (by omega))
  · have huniv : {f : BFun (Fin n) | 2 ^ n < 4 * n * (minSize f + 3) ∧
        n * minSize f ≤ 32 * 2 ^ n} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨?_, mul_minSize_le n f⟩
      by_contra hcon
      have := hle (minSize f) (not_lt.mp hcon)
      omega
    rw [huniv, Set.ncard_univ, card_bfun]
    exact Nat.sub_le _ _

/-! ## Formulas

The same counting for the De Morgan formulas `Formula n` of `PvsNP/Khrapchenko.lean` (AND, OR,
literals, constants; size = number of literal leaves). A formula with `m` leaves is written
in prefix notation with fewer than `2 * m` symbols from an alphabet of `2 * n + 2` symbols, so
there are few formulas and some function needs about `2 ^ n / (2 * log₂ n)` leaves. -/

section Formulas

variable {n : ℕ}

/-- De Morgan formulas without constant leaves. -/
inductive CF (n : ℕ)
  /-- the literal `x i = c` -/
  | lit : Fin n → Bool → CF n
  /-- conjunction -/
  | and : CF n → CF n → CF n
  /-- disjunction -/
  | or : CF n → CF n → CF n

/-- The symbols of prefix notation: `inl true` is AND, `inl false` is OR, `inr (i, c)` is the
literal `x i = c`. -/
abbrev Tok (n : ℕ) := Bool ⊕ (Fin n × Bool)

namespace CF

/-- The function computed by a constant-free formula. -/
def eval : CF n → (Fin n → Bool) → Bool
  | lit i c, x => x i == c
  | and F G, x => F.eval x && G.eval x
  | or F G, x => F.eval x || G.eval x

/-- The number of leaves. -/
def leaves : CF n → ℕ
  | lit _ _ => 1
  | and F G => F.leaves + G.leaves
  | or F G => F.leaves + G.leaves

/-- Prefix notation. -/
def code : CF n → List (Tok n)
  | lit i c => [Sum.inr (i, c)]
  | and F G => Sum.inl true :: (F.code ++ G.code)
  | or F G => Sum.inl false :: (F.code ++ G.code)

/-- Prefix notation can be read back uniquely. -/
theorem code_append_inj : ∀ (F F' : CF n) (r r' : List (Tok n)),
    F.code ++ r = F'.code ++ r' → F = F' ∧ r = r' := by
  intro F
  induction F with
  | lit i c =>
    intro F' r r' h
    cases F' with
    | lit i' c' =>
      simp only [code, List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | and A B => simp [code] at h
    | or A B => simp [code] at h
  | and A B ihA ihB =>
    intro F' r r' h
    cases F' with
    | lit i' c' => simp [code] at h
    | and A' B' =>
      simp only [code, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h2⟩ := ihA A' _ _ h
      obtain ⟨rfl, rfl⟩ := ihB B' _ _ h2
      exact ⟨rfl, rfl⟩
    | or A' B' => simp [code] at h
  | or A B ihA ihB =>
    intro F' r r' h
    cases F' with
    | lit i' c' => simp [code] at h
    | and A' B' => simp [code] at h
    | or A' B' =>
      simp only [code, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h2⟩ := ihA A' _ _ h
      obtain ⟨rfl, rfl⟩ := ihB B' _ _ h2
      exact ⟨rfl, rfl⟩

/-- Different formulas have different prefix notations. -/
theorem code_injective : Function.Injective (code : CF n → List (Tok n)) := by
  intro F F' h
  exact (code_append_inj F F' [] [] (by rw [h])).1

/-- A formula with `m` leaves has `2 * m - 1` symbols. -/
theorem length_code (F : CF n) : F.code.length + 1 = 2 * F.leaves := by
  induction F with
  | lit i c => rfl
  | and A B ihA ihB =>
    simp only [code, leaves, List.length_cons, List.length_append]
    omega
  | or A B ihA ihB =>
    simp only [code, leaves, List.length_cons, List.length_append]
    omega

end CF

/-- Constants can be simplified away: a formula computes a constant function, or it is
equivalent to a formula without constants that has no more leaves. -/
theorem exists_constFree (F : Formula n) :
    (∃ c : Bool, F.eval = fun _ => c) ∨
      ∃ G : CF n, G.eval = F.eval ∧ G.leaves ≤ F.leaves := by
  induction F with
  | const c => exact Or.inl ⟨c, rfl⟩
  | lit i c => exact Or.inr ⟨.lit i c, rfl, le_refl _⟩
  | and F G ihF ihG =>
    have e : (Formula.and F G).eval = fun x => F.eval x && G.eval x := rfl
    have l : (Formula.and F G).leaves = F.leaves + G.leaves := rfl
    rw [e, l]
    rcases ihF with ⟨c, hc⟩ | ⟨F', eF, lF⟩
    · cases c
      · exact Or.inl ⟨false, by rw [hc]; rfl⟩
      · rcases ihG with ⟨d, hd⟩ | ⟨G', eG, lG⟩
        · exact Or.inl ⟨d, by rw [hc, hd]; rfl⟩
        · exact Or.inr ⟨G', by rw [eG, hc]; rfl, by omega⟩
    · rcases ihG with ⟨d, hd⟩ | ⟨G', eG, lG⟩
      · cases d
        · exact Or.inl ⟨false, by rw [hd]; funext x; simp⟩
        · exact Or.inr ⟨F', by rw [eF, hd]; funext x; simp, by omega⟩
      · refine Or.inr ⟨.and F' G', ?_, ?_⟩
        · rw [← eF, ← eG]
          rfl
        · show F'.leaves + G'.leaves ≤ _
          omega
  | or F G ihF ihG =>
    have e : (Formula.or F G).eval = fun x => F.eval x || G.eval x := rfl
    have l : (Formula.or F G).leaves = F.leaves + G.leaves := rfl
    rw [e, l]
    rcases ihF with ⟨c, hc⟩ | ⟨F', eF, lF⟩
    · cases c
      · rcases ihG with ⟨d, hd⟩ | ⟨G', eG, lG⟩
        · exact Or.inl ⟨d, by rw [hc, hd]; rfl⟩
        · exact Or.inr ⟨G', by rw [eG, hc]; rfl, by omega⟩
      · exact Or.inl ⟨true, by rw [hc]; rfl⟩
    · rcases ihG with ⟨d, hd⟩ | ⟨G', eG, lG⟩
      · cases d
        · exact Or.inr ⟨F', by rw [eF, hd]; funext x; simp, by omega⟩
        · exact Or.inl ⟨true, by rw [hd]; funext x; simp⟩
      · refine Or.inr ⟨.or F' G', ?_, ?_⟩
        · rw [← eF, ← eG]
          rfl
        · show F'.leaves + G'.leaves ≤ _
          omega

/-- At most `(2 * n + 3) ^ (2 * m)` functions are computed by constant-free formulas with at
most `m` leaves. -/
theorem ncard_cf_le (n m : ℕ) :
    {f : BFun (Fin n) | ∃ G : CF n, G.eval = f ∧ G.leaves ≤ m}.ncard ≤
      (2 * n + 3) ^ (2 * m) := by
  obtain ⟨A, hA⟩ : ∃ A : Set (CF n), A = {G | G.leaves ≤ m} := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : CF n → Fin (2 * m) → Option (Tok n),
      φ = fun (G : CF n) (i : Fin (2 * m)) => G.code[(i : ℕ)]? := ⟨_, rfl⟩
  have hinj : Set.InjOn φ A := by
    intro G hG G' hG' hGG'
    rw [hA] at hG hG'
    have hG1 : G.leaves ≤ m := hG
    have hG1' : G'.leaves ≤ m := hG'
    have hlen := G.length_code
    have hlen' := G'.length_code
    apply CF.code_injective
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 2 * m
    · have := congrFun hGG' ⟨i, hi⟩
      rw [hφ] at this
      exact this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hfin : A.Finite := Set.Finite.of_injOn (Set.mapsTo_univ φ A) hinj Set.finite_univ
  have himg : {f : BFun (Fin n) | ∃ G : CF n, G.eval = f ∧ G.leaves ≤ m} = CF.eval '' A := by
    ext f
    rw [hA]
    constructor
    · rintro ⟨G, rfl, hG⟩
      exact ⟨G, hG, rfl⟩
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G, rfl, hG⟩
  rw [himg]
  calc (CF.eval '' A).ncard ≤ A.ncard := Set.ncard_image_le hfin
    _ ≤ (Set.univ : Set (Fin (2 * m) → Option (Tok n))).ncard :=
        Set.ncard_le_ncard_of_injOn φ (fun _ _ => Set.mem_univ _) hinj
    _ = (2 * n + 3) ^ (2 * m) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option,
          Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_fin]
        congr 1
        omega

/-- **Counting formulas.** At most `2 + (2 * n + 3) ^ (2 * m)` functions of `n` bits are
computed by De Morgan formulas with at most `m` leaves. -/
theorem ncard_formula_le (n m : ℕ) :
    {f : BFun (Fin n) | ∃ F : Formula n, F.eval = f ∧ F.leaves ≤ m}.ncard ≤
      2 + (2 * n + 3) ^ (2 * m) := by
  have hsub : {f : BFun (Fin n) | ∃ F : Formula n, F.eval = f ∧ F.leaves ≤ m} ⊆
      {(fun _ => false : BFun (Fin n)), fun _ => true} ∪
        {f : BFun (Fin n) | ∃ G : CF n, G.eval = f ∧ G.leaves ≤ m} := by
    rintro f ⟨F, rfl, hF⟩
    rcases exists_constFree F with ⟨c, hc⟩ | ⟨G, eG, lG⟩
    · left
      rw [hc]
      cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inr ⟨G, eG, lG.trans hF⟩
  have hpair : ({(fun _ => false : BFun (Fin n)), fun _ => true} : Set (BFun (Fin n))).ncard
      ≤ 2 := by
    have := Set.ncard_insert_le (fun _ => false : BFun (Fin n)) {fun _ => true}
    rwa [Set.ncard_singleton] at this
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hpair (ncard_cf_le n m)))

/-- **A function that needs large formulas.** If `2 * n + 3 ≤ 2 ^ L` and `2 * m * L < 2 ^ n`
(and `n ≥ 2`), some function of `n` bits is computed by no De Morgan formula with at most
`m` leaves. -/
theorem exists_hard_formula (n m L : ℕ) (hn : 2 ≤ n) (hL : 2 * n + 3 ≤ 2 ^ L)
    (h : 2 * m * L < 2 ^ n) :
    ∃ f : BFun (Fin n), ∀ F : Formula n, F.eval = f → m < F.leaves := by
  by_contra hcon
  push Not at hcon
  have huniv : {f : BFun (Fin n) | ∃ F : Formula n, F.eval = f ∧ F.leaves ≤ m} = Set.univ :=
    Set.eq_univ_of_forall hcon
  have h1 := ncard_formula_le n m
  rw [huniv, Set.ncard_univ, card_bfun] at h1
  have h2 : (2 * n + 3) ^ (2 * m) ≤ 2 ^ (2 ^ n - 1) :=
    calc (2 * n + 3) ^ (2 * m) ≤ (2 ^ L) ^ (2 * m) := Nat.pow_le_pow_left hL _
      _ = 2 ^ (L * (2 * m)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ n - 1) := Nat.pow_le_pow_right (by norm_num) (by
          have : L * (2 * m) = 2 * m * L := by ring
          omega)
  have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : 2 ^ 2 ^ n = 2 * 2 ^ (2 ^ n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h5 : 2 ^ 3 ≤ 2 ^ (2 ^ n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Riordan–Shannon lower bound for formulas.** For `n ≥ 2`, some function of `n` bits needs
De Morgan formulas with more than `m` leaves whenever
`2 * m * (log₂ (2 * n + 3) + 1) < 2 ^ n`: formula size at least about `2 ^ n / (2 * log₂ n)`. -/
theorem riordan_shannon (n m : ℕ) (hn : 2 ≤ n)
    (h : 2 * m * (Nat.log 2 (2 * n + 3) + 1) < 2 ^ n) :
    ∃ f : BFun (Fin n), ∀ F : Formula n, F.eval = f → m < F.leaves :=
  exists_hard_formula n m _ hn (Nat.lt_pow_succ_log_self (by norm_num) _).le h

/-- A worked instance: some function of 13 bits needs formulas with more than 819 leaves. -/
example : ∃ f : BFun (Fin 13), ∀ F : Formula 13, F.eval = f → 819 < F.leaves :=
  exists_hard_formula 13 819 5 (by norm_num) (by norm_num) (by norm_num)

/-- **Upper bound for formulas.** Every function of `n` bits has a De Morgan formula with at
most `2 * 2 ^ n - 2` leaves (Shannon expansion on one variable at a time). -/
theorem exists_formula (n : ℕ) (f : BFun (Fin n)) :
    ∃ F : Formula n, F.eval = f ∧ F.leaves + 2 ≤ 2 * 2 ^ n := by
  have key : ∀ S : Finset (Fin n), ∀ g : BFun (Fin n), DepOn S g →
      ∃ F : Formula n, F.eval = g ∧ F.leaves + 2 ≤ 2 * 2 ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g hg
      refine ⟨.const (g fun _ => false), funext fun x => ?_, by simp [Formula.leaves]⟩
      exact (hg x _ (by simp)).symm
    | insert i S hi ih =>
      intro g hg
      obtain ⟨F1, e1, l1⟩ := ih _ (hg.update true)
      obtain ⟨F0, e0, l0⟩ := ih _ (hg.update false)
      refine ⟨.or (.and (.lit i true) F1) (.and (.lit i false) F0), ?_, ?_⟩
      · rw [← mux_update g i, ← e1, ← e0]
        funext x
        simp only [Formula.eval, mux]
        by_cases hxi : x i = true <;> simp [hxi]
      · rw [Finset.card_insert_of_notMem hi, pow_succ]
        simp only [Formula.leaves]
        omega
  obtain ⟨F, hF, hl⟩ := key Finset.univ f fun x y h => by
    rw [funext fun i => h i (Finset.mem_univ i)]
  exact ⟨F, hF, by simpa using hl⟩

end Formulas

end PvsNP.SizeHierarchy
