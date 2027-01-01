import PvsNP.Gates

/-!
# Counting circuits: hard functions and a size hierarchy

* `exists_hard`: if `n + 2 + s * (s + n + 2) ^ (2 s) < 2 ^ 2 ^ n` then some Boolean function
  on `n` bits has no NAND circuit with `s` gates (Shannon's counting argument, for the
  circuit model of `Gates.lean`).
* `size_hierarchy`: for `k ≤ n` and `s` as above (with `k` in place of `n`) there is a
  function on `n` bits that has a circuit with `8 * 2 ^ k` gates but none with `s` gates.
  So allowing more gates strictly increases what can be computed.

Like Shannon's bound, this is not explicit: no particular hard function is named.
-/

namespace PvsNP.Gates

open Finset

variable {n : ℕ}

open Classical in
/-- The wires that need no gate, as a finite set. -/
noncomputable def frees (n : ℕ) : Finset (BFun (Fin n)) :=
  (univ.image fun i : Fin n => (fun x : Fin n → Bool => x i)) ∪
    (univ.image fun c : Bool => (fun _ : Fin n → Bool => c))

theorem mem_frees {f : BFun (Fin n)} : f ∈ frees n ↔ Free f := by
  classical
  simp only [frees, mem_union, mem_image, mem_univ, true_and, Free]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨c, rfl⟩

theorem card_frees_le : (frees n).card ≤ n + 2 := by
  classical
  unfold frees
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))

open Classical in
/-- The wires available in a program, as a finite set. -/
noncomputable def avail (L : List (BFun (Fin n))) : Finset (BFun (Fin n)) :=
  L.toFinset ∪ frees n

theorem mem_avail {L : List (BFun (Fin n))} {f : BFun (Fin n)} : f ∈ avail L ↔ Avail L f := by
  classical
  simp only [avail, mem_union, List.mem_toFinset, mem_frees, Avail]

theorem card_avail_le (L : List (BFun (Fin n))) : (avail L).card ≤ L.length + (n + 2) := by
  classical
  unfold avail
  exact (card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le L) card_frees_le)

open Classical in
/-- All programs with exactly `s` gates. -/
noncomputable def progs (n : ℕ) : ℕ → Finset (List (BFun (Fin n)))
  | 0 => {[]}
  | s + 1 => (progs n s).biUnion fun L =>
      (avail L ×ˢ avail L).image fun p => L ++ [nand p.1 p.2]

theorem mem_progs_of_prog {L : List (BFun (Fin n))} (h : Prog L) : L ∈ progs n L.length := by
  classical
  induction h with
  | nil => simp [progs]
  | snoc hL ha hb ih =>
    rw [List.length_append, List.length_singleton, progs]
    exact mem_biUnion.mpr ⟨_, ih, mem_image.mpr
      ⟨(_, _), mem_product.mpr ⟨mem_avail.mpr ha, mem_avail.mpr hb⟩, rfl⟩⟩

theorem length_of_mem_progs (s : ℕ) :
    ∀ {L : List (BFun (Fin n))}, L ∈ progs n s → L.length = s := by
  classical
  induction s with
  | zero =>
    intro L hL
    simp only [progs, mem_singleton] at hL
    rw [hL]
    rfl
  | succ s ih =>
    intro L hL
    rw [progs] at hL
    obtain ⟨L0, hL0, hL⟩ := mem_biUnion.mp hL
    obtain ⟨p, -, rfl⟩ := mem_image.mp hL
    rw [List.length_append, List.length_singleton, ih hL0]

/-- There are at most `(s + n + 2) ^ (2 s)` programs with `s` gates. -/
theorem card_progs_le (s : ℕ) : (progs n s).card ≤ (s + n + 2) ^ (2 * s) := by
  classical
  induction s with
  | zero => simp [progs]
  | succ s ih =>
    rw [progs]
    calc ((progs n s).biUnion fun L =>
            (avail L ×ˢ avail L).image fun p => L ++ [nand p.1 p.2]).card
        ≤ ∑ L ∈ progs n s,
            ((avail L ×ˢ avail L).image fun p => L ++ [nand p.1 p.2]).card := card_biUnion_le
      _ ≤ ∑ _L ∈ progs n s, (s + n + 2) ^ 2 := by
          refine sum_le_sum fun L hL => ?_
          refine card_image_le.trans ?_
          rw [card_product, sq]
          have h := card_avail_le L
          rw [length_of_mem_progs s hL] at h
          exact Nat.mul_le_mul (by omega) (by omega)
      _ = (progs n s).card * (s + n + 2) ^ 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ (s + n + 2) ^ (2 * s) * (s + n + 2) ^ 2 := Nat.mul_le_mul_right _ ih
      _ ≤ (s + 1 + n + 2) ^ (2 * s) * (s + 1 + n + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = (s + 1 + n + 2) ^ (2 * (s + 1)) := by ring

theorem size_subset (s : ℕ) {f : BFun (Fin n)} (h : Size f s) :
    f ∈ frees n ∪ (progs n s).biUnion fun L => L.toFinset := by
  classical
  obtain ⟨L, hL, hlen, hav⟩ := h
  rcases hav with hmem | hfree
  · obtain ⟨L', hL', hlen', hsub⟩ := hL.pad (s - L.length)
    have hlen'' : L'.length = s := by omega
    refine mem_union_right _ (mem_biUnion.mpr ⟨L', ?_, List.mem_toFinset.mpr (hsub f hmem)⟩)
    rw [← hlen'']
    exact mem_progs_of_prog hL'
  · exact mem_union_left _ (mem_frees.mpr hfree)

/-- **Shannon's counting bound** for NAND circuits: when there are fewer circuits with `s`
gates than Boolean functions, some function has no circuit with `s` gates. -/
theorem exists_hard (n s : ℕ) (h : n + 2 + s * (s + n + 2) ^ (2 * s) < 2 ^ 2 ^ n) :
    ∃ f : BFun (Fin n), ¬ Size f s := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (univ : Finset (BFun (Fin n))) ⊆
      frees n ∪ (progs n s).biUnion fun L => L.toFinset := fun f _ => size_subset s (hcon f)
  have hcard := card_le_card hsub
  have h1 : (frees n ∪ (progs n s).biUnion fun L => L.toFinset).card ≤
      n + 2 + s * (s + n + 2) ^ (2 * s) := by
    refine (card_union_le _ _).trans (Nat.add_le_add card_frees_le ?_)
    calc ((progs n s).biUnion fun L => L.toFinset).card
        ≤ ∑ L ∈ progs n s, L.toFinset.card := card_biUnion_le
      _ ≤ ∑ _L ∈ progs n s, s := sum_le_sum fun L hL =>
          (List.toFinset_card_le L).trans (le_of_eq (length_of_mem_progs s hL))
      _ = (progs n s).card * s := by rw [sum_const, smul_eq_mul]
      _ ≤ (s + n + 2) ^ (2 * s) * s := Nat.mul_le_mul_right _ (card_progs_le s)
      _ = s * (s + n + 2) ^ (2 * s) := Nat.mul_comm _ _
  have h2 : (univ : Finset (BFun (Fin n))).card = 2 ^ 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [h2] at hcard
  exact absurd (hcard.trans h1) (not_le.mpr h)

/-- **Circuit size hierarchy.** For `k ≤ n`, some function on `n` bits has a circuit with
`8 * 2 ^ k` gates but no circuit with `s` gates, as soon as `s` is below the counting bound
for `k` inputs. -/
theorem size_hierarchy (k n s : ℕ) (hkn : k ≤ n)
    (h : k + 2 + s * (s + k + 2) ^ (2 * s) < 2 ^ 2 ^ k) :
    ∃ f : BFun (Fin n), Size f (8 * 2 ^ k) ∧ ¬ Size f s := by
  obtain ⟨g, hg⟩ := exists_hard k s h
  refine ⟨comp (fun j : Fin k => fun x : Fin n → Bool => x (Fin.castLE hkn j)) g, ?_, ?_⟩
  · have hsz : Size g (8 * 2 ^ k) := by
      have h0 := (reach_bound g).size (Set.mem_singleton _)
      simpa using h0
    exact hsz.comp_free _ fun j => Or.inl ⟨_, rfl⟩
  · intro hf
    apply hg
    have h2 := hf.comp_free
      (fun i : Fin n => if hi : (i : ℕ) < k then (fun y : Fin k → Bool => y ⟨i, hi⟩)
        else fun _ => false)
      (fun i => by
        by_cases hi : (i : ℕ) < k
        · simp only [hi, ↓reduceDIte]
          exact Or.inl ⟨_, rfl⟩
        · simp only [hi, ↓reduceDIte]
          exact Or.inr ⟨false, rfl⟩)
    have e : comp (fun i : Fin n => if hi : (i : ℕ) < k then (fun y : Fin k → Bool => y ⟨i, hi⟩)
        else fun _ => false)
        (comp (fun j : Fin k => fun x : Fin n → Bool => x (Fin.castLE hkn j)) g) = g := by
      funext y
      simp only [comp]
      congr 1
      funext j
      simp
    rw [e] at h2
    exact h2

end PvsNP.Gates
