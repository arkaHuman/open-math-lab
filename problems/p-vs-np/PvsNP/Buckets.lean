import PvsNP.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Reserving one word per length for a uniformly indexed sequence of tests

At length n consider unfinished tasks with numbers at most n. Task `Nat.pair i j`
asks for a word accepted by test i, to be put into bucket j. Reserve just one
word for the first eligible task, or leave this length empty. A task can run at
most once. Eventually all earlier tasks stop running, even those that never
become eligible. This suffices for every test accepting arbitrarily long words.

The definitions search only finite lists. No polynomial bound is asserted.
-/

namespace PvsNP.Buckets

abbrev Tests := ℕ → Word → Bool

def words : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

@[simp] theorem mem_words (x : Word) (n : ℕ) : x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words, ih]

/-- The first possible witness at this length for a particular task. -/
def candidate (T : Tests) (n t : ℕ) : Option Word :=
  (words n).find? (T t.unpair.1)

def eligible (T : Tests) (n : ℕ) (past : List ℕ) (t : ℕ) : Bool :=
  !past.contains t && (candidate T n t).isSome

def pick (T : Tests) (n : ℕ) (past : List ℕ) : Option ℕ :=
  (List.range (n + 1)).find? (eligible T n past)

/-- Task numbers selected at lengths strictly below n. -/
def history (T : Tests) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := history T n
    (pick T n prev).toList ++ prev

def selected (T : Tests) (n : ℕ) : Option ℕ := pick T n (history T n)

def reservation (T : Tests) (n : ℕ) : Option (Word × ℕ) := do
  let t ← selected T n
  let x ← candidate T n t
  return (x, t.unpair.2)

/-- A word belongs to the bucket reserved at its length only if it is the
specific word chosen at that length. -/
def bucket (T : Tests) (x : Word) : Option ℕ := do
  let (y, j) ← reservation T x.length
  if x = y then some j else none

theorem bucket_iff {T : Tests} {x : Word} {j : ℕ} :
    bucket T x = some j ↔ reservation T x.length = some (x, j) := by
  unfold bucket
  cases reservation T x.length with
  | none => simp
  | some p =>
    obtain ⟨y, k⟩ := p
    by_cases h : x = y <;> simp [h, eq_comm]

/-- No two different reserved words have the same length, even across buckets. -/
theorem unique {T : Tests} {x y : Word} {i j : ℕ} (hx : bucket T x = some i)
    (hy : bucket T y = some j) (he : x.length = y.length) : x = y := by
  rw [bucket_iff, he, bucket_iff.mp hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

theorem selected_spec {T : Tests} {n t : ℕ} (h : selected T n = some t) :
    t ≤ n ∧ t ∉ history T n ∧ ∃ x, candidate T n t = some x := by
  have ht := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, Option.isSome_iff_exists] at hs
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp ht), hs⟩

theorem history_succ (T : Tests) (n : ℕ) :
    history T (n+1) = (selected T n).toList ++ history T n := rfl

theorem history_mono (T : Tests) {n m : ℕ} (h : n ≤ m) :
    history T n ⊆ history T m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    rw [history_succ]
    exact ih.trans (List.subset_append_right _ _)

theorem no_repeat {T : Tests} {n m t : ℕ} (h : selected T n = some t) (hm : n < m) :
    selected T m ≠ some t := by
  intro h'
  apply (selected_spec h').2.1
  apply history_mono T (show n+1 ≤ m from hm)
  simp [history_succ, h]

/-- Stabilization concerns actual selections. Earlier tasks need never be eligible. -/
theorem stable (T : Tests) (k : ℕ) :
    ∃ b, ∀ n ≥ b, ∀ t < k, selected T n ≠ some t := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ ht => by omega⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases h : ∃ n, selected T n = some k
    · obtain ⟨m, hm⟩ := h
      refine ⟨max b (m+1), fun n hn t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
      · exact hb n (by omega) t lt
      · exact no_repeat hm (by omega)
    · refine ⟨b, fun n hn t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
      · exact hb n hn t lt
      · exact fun eq => h ⟨n, eq⟩

theorem first_le (p : ℕ → Bool) {n t : ℕ} (ht : t ≤ n) (hp : p t = true) :
    ∃ u ≤ t, (List.range (n+1)).find? p = some u := by
  cases h : (List.range (n+1)).find? p with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h) t (List.mem_range.mpr (by omega)) hp)
  | some u =>
    obtain ⟨_, i, hi, he, earlier⟩ := List.find?_eq_some_iff_getElem.mp h
    rw [List.getElem_range] at he
    refine ⟨u, ?_, rfl⟩
    by_contra! hgt
    have := earlier t (by omega)
    simp [hp] at this

theorem history_witness {T : Tests} {n t : ℕ} (h : t ∈ history T n) :
    ∃ m < n, selected T m = some t := by
  induction n with
  | zero => simp [history] at h
  | succ n ih =>
    rw [history_succ, List.mem_append] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, by simpa using h⟩
    · obtain ⟨m, hm, hs⟩ := ih h
      exact ⟨m, by omega, hs⟩

/-- If a test accepts arbitrarily long words, every task for that test is served.
At a sufficiently late accepting length the task is already done or has priority. -/
theorem served {T : Tests} {i : ℕ}
    (h : ∀ b, ∃ x : Word, b ≤ x.length ∧ T i x = true) (j : ℕ) :
    ∃ n, selected T n = some (Nat.pair i j) := by
  let t := Nat.pair i j
  obtain ⟨b, hb⟩ := stable T t
  obtain ⟨x, hx, pos⟩ := h (max b t)
  by_cases past : t ∈ history T x.length
  · obtain ⟨m, _, hm⟩ := history_witness past
    exact ⟨m, hm⟩
  have hel : eligible T x.length (history T x.length) t = true := by
    simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem, candidate, List.find?_isSome]
    refine ⟨past, x, by simp, ?_⟩
    simpa [t] using pos
  obtain ⟨u, hu, hs⟩ := first_le _ (show t ≤ x.length by omega) hel
  rcases Nat.lt_or_eq_of_le hu with lt | rfl
  · exact False.elim (hb x.length (by omega) u lt hs)
  · exact ⟨x.length, hs⟩

theorem hits_bound {T : Tests} {i : ℕ}
    (h : ∀ b, ∃ x : Word, b ≤ x.length ∧ T i x = true) (j : ℕ) :
    ∃ x : Word, Nat.pair i j ≤ x.length ∧ T i x = true ∧ bucket T x = some j := by
  obtain ⟨n, hn⟩ := served h j
  obtain ⟨ht, _, x, hx⟩ := selected_spec hn
  have hlen : x.length = n := (mem_words _ _).mp (List.mem_of_find?_eq_some hx)
  have hy := List.find?_some hx
  refine ⟨x, by omega, by simpa using hy, ?_⟩
  rw [bucket_iff, hlen]
  simp [reservation, hn, hx]

theorem hits {T : ℕ → Word → Bool} {i : ℕ}
    (h : ∀ b, ∃ x : Word, b ≤ x.length ∧ T i x = true) (j : ℕ) :
    ∃ x : Word, T i x = true ∧ bucket T x = some j := by
  obtain ⟨x, _, hx⟩ := hits_bound h j
  exact ⟨x, hx⟩

end PvsNP.Buckets
