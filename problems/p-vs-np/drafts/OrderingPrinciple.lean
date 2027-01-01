import Mathlib
import PvsNP.CSP
import PvsNP.Haken

/-!
# The ordering principle has short resolution refutations

DOCSTRING PLACEHOLDER
-/

namespace PvsNP.Ordering

open PvsNP.SAT PvsNP.Haken

/-! ## The formula -/

/-- The variable `(i, j)` stands for `i < j`. Only indices below `n` occur in `GT n`. -/
abbrev Var := ℕ × ℕ

/-- The indices below `n` other than `i`. -/
def others (n i : ℕ) : List ℕ := (List.range n).erase i

theorem mem_others {n i k : ℕ} : k ∈ others n i ↔ k ≠ i ∧ k < n := by
  unfold others
  rw [List.nodup_range.mem_erase_iff, List.mem_range]

theorem length_others {n i : ℕ} (hi : i < n) : (others n i).length = n - 1 := by
  unfold others
  rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range]

/-- Antisymmetry: `¬ (i < j) ∨ ¬ (j < i)`. -/
def antiC (i j : ℕ) : Clause Var := [((i, j), false), ((j, i), false)]

/-- Totality: `i < j ∨ j < i`. -/
def totC (i j : ℕ) : Clause Var := [((i, j), true), ((j, i), true)]

/-- Transitivity: `¬ (i < j) ∨ ¬ (j < k) ∨ i < k`. -/
def transC (i j k : ℕ) : Clause Var := [((i, j), false), ((j, k), false), ((i, k), true)]

/-- The clause `⋁_{i < m, i ≠ j} (i < j)`: some index below `m` lies below `j`. -/
def below (m j : ℕ) : Clause Var := ((List.range m).erase j).map fun i => ((i, j), true)

/-- No minimum at `j`: some other index below `n` lies below `j`. -/
def noMin (n j : ℕ) : Clause Var := below n j

/-- The ordering principle `GT n`: a strict total order on `n` elements without a minimum.
Antisymmetry and totality for all ordered pairs of distinct indices, transitivity for all
triples of distinct indices, and one no-minimum clause for each index. -/
def GT (n : ℕ) : CNF Var :=
  ((List.range n).flatMap fun i => (others n i).map (antiC i)) ++
  ((List.range n).flatMap fun i => (others n i).map (totC i)) ++
  ((List.range n).flatMap fun i => (others n i).flatMap fun j =>
      ((others n i).erase j).map (transC i j)) ++
  ((List.range n).map (noMin n))

theorem mem_below {m j : ℕ} {l : Lit Var} :
    l ∈ below m j ↔ ∃ i, i < m ∧ i ≠ j ∧ l = ((i, j), true) := by
  unfold below
  simp only [List.mem_map, List.nodup_range.mem_erase_iff, List.mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i, h2, h1, rfl⟩
  · rintro ⟨i, h2, h1, rfl⟩
    exact ⟨i, ⟨h1, h2⟩, rfl⟩

theorem antiC_mem {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : antiC i j ∈ GT n := by
  unfold GT
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨i, hi, j, mem_others.mpr ⟨hij.symm, hj⟩, rfl⟩))

theorem totC_mem {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : totC i j ∈ GT n := by
  unfold GT
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, mem_others.mpr ⟨hij.symm, hj⟩, rfl⟩))

theorem transC_mem {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : transC i j k ∈ GT n := by
  unfold GT
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, j, mem_others.mpr ⟨hij.symm, hj⟩, k, ?_, rfl⟩)
  rw [(List.nodup_range.erase i).mem_erase_iff]
  exact ⟨hjk.symm, mem_others.mpr ⟨hik.symm, hk⟩⟩

theorem noMin_mem {n j : ℕ} (hj : j < n) : noMin n j ∈ GT n := by
  unfold GT
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨j, hj, rfl⟩

/-- The clauses of `GT n`, described one by one. -/
theorem mem_GT {n : ℕ} {C : Clause Var} :
    C ∈ GT n ↔ (∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ C = antiC i j) ∨
      (∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ C = totC i j) ∨
      (∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ C = transC i j k) ∨
      (∃ j, j < n ∧ C = noMin n j) := by
  constructor
  · intro h
    unfold GT at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, k, hk, rfl⟩) |
      ⟨j, hj, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_others.mp hj
      exact Or.inl ⟨i, j, hi, h2, Ne.symm h1, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_others.mp hj
      exact Or.inr (Or.inl ⟨i, j, hi, h2, Ne.symm h1, rfl⟩)
    · obtain ⟨h1, h2⟩ := mem_others.mp hj
      rw [(List.nodup_range.erase i).mem_erase_iff, mem_others] at hk
      exact Or.inr (Or.inr (Or.inl ⟨i, j, k, hi, h2, hk.2.2, Ne.symm h1, Ne.symm hk.1,
        Ne.symm hk.2.1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  · rintro (⟨i, j, hi, hj, hij, rfl⟩ | ⟨i, j, hi, hj, hij, rfl⟩ |
      ⟨i, j, k, hi, hj, hk, hij, hjk, hik, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact antiC_mem hi hj hij
    · exact totC_mem hi hj hij
    · exact transC_mem hi hj hk hij hjk hik
    · exact noMin_mem hj

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons]
    ring

/-- **Clause count.** `GT n` has `n (n - 1)` antisymmetry clauses, `n (n - 1)` totality
clauses, `n (n - 1) (n - 2)` transitivity clauses and `n` no-minimum clauses. -/
theorem length_GT (n : ℕ) :
    (GT n).length = n * (n - 1) + n * (n - 1) + n * ((n - 1) * (n - 2)) + n := by
  unfold GT
  simp only [List.length_append, List.length_map, List.length_range]
  rw [length_flatMap_const _ _ (n - 1) fun i hi => by
      rw [List.length_map, length_others (List.mem_range.mp hi)],
    length_flatMap_const _ _ (n - 1) fun i hi => by
      rw [List.length_map, length_others (List.mem_range.mp hi)],
    length_flatMap_const _ _ ((n - 1) * (n - 2)) fun i hi => by
      rw [length_flatMap_const _ _ (n - 2) fun j hj => by
          rw [List.length_map, List.length_erase_of_mem hj, length_others
            (List.mem_range.mp hi)]
          omega,
        length_others (List.mem_range.mp hi)],
    List.length_range]

/-- The no-minimum clause of `j` has `n - 1` distinct literals. -/
theorem card_noMin {n j : ℕ} (hj : j < n) : (noMin n j).toFinset.card = n - 1 := by
  have hnd : (noMin n j).Nodup := by
    unfold noMin below
    refine (List.nodup_range.erase j).map ?_
    intro a b h
    simpa using h
  rw [List.toFinset_card_of_nodup hnd]
  unfold noMin below
  rw [List.length_map]
  exact length_others hj

end PvsNP.Ordering
