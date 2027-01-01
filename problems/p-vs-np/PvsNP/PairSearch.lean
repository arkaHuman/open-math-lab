import PvsNP.UniformDiagonal
import PvsNP.Sanity
import Mathlib.Tactic

/-!
# One sequence of comparisons for all candidate languages

A test comes with a check on individual inputs. Passing *all* checks
certifies the test. The search below does not use an oracle for this
universal property. A proposal includes a finite search bound for
counterexamples to the checks of tests it would contradict.

Task (k,i), with i ≤ k, looks for two words on which candidate i gives
opposite answers, but all certified tests numbered below k give the
same answer. At most one proposal is emitted for each task. Failed
stages emit the pair of empty words.
-/

namespace PvsNP.PairSearch

open Filter UniformDiagonal

abbrev Test := Word → Bool

structure Scheme where
  test : ℕ → Test
  check : ℕ → ℕ → Bool
  candidate : ℕ → Test
  /-- Optional restrictions on which two words a task can use. -/
  allowed : ℕ → ℕ → Word → Word → Bool := fun _ _ _ _ => true

def Certified (a : Scheme) (j : ℕ) : Prop := ∀ r, a.check j r = true

/-- Enumerate all pairs of words and all finite budgets for detecting
failures of certification. -/
abbrev Proposal := (Word × Word) × ℕ

def proposal (r : ℕ) : Proposal :=
  (Encodable.decode r).getD (([], []), 0)

@[simp] theorem proposal_encode (u : Proposal) : proposal (Encodable.encode u) = u := by
  simp [proposal]

def Good (a : Scheme) (k i r : ℕ) : Prop :=
  i ≤ k ∧ a.candidate i (proposal r).1.1 = true ∧ a.candidate i (proposal r).1.2 = false ∧
  a.allowed k i (proposal r).1.1 (proposal r).1.2 = true ∧
  ∀ j : Fin k, a.test j (proposal r).1.1 = a.test j (proposal r).1.2 ∨
    ∃ t : Fin (proposal r).2, a.check j t = false

instance (a : Scheme) (k i r : ℕ) : Decidable (Good a k i r) := by
  unfold Good
  infer_instance

def First (a : Scheme) (k i r : ℕ) : Prop :=
  Good a k i r ∧ ∀ t : Fin r, ¬ Good a k i t

instance (a : Scheme) (k i r : ℕ) : Decidable (First a k i r) := by
  unfold First
  infer_instance

def emit (a : Scheme) (k i r : ℕ) : Word × Word :=
  if First a k i r then (proposal r).1 else ([], [])

def pair (a : Scheme) (n : ℕ) : Word × Word :=
  emit a n.unpair.1.unpair.1 n.unpair.1.unpair.2 n.unpair.2

@[simp] theorem pair_at (a : Scheme) (k i r : ℕ) :
    pair a (Nat.pair (Nat.pair k i) r) = emit a k i r := by
  simp [pair]

variable {a : Scheme} {k i r j : ℕ}

theorem first_unique {s : ℕ} (h : First a k i r) (h' : First a k i s) : r = s := by
  rcases lt_trichotomy r s with hlt | he | hgt
  · exact False.elim (h'.2 ⟨r, hlt⟩ h.1)
  · exact he
  · exact False.elim (h.2 ⟨s, hgt⟩ h'.1)

theorem equal_of_certified (h : Certified a j) (hj : j < k) :
    a.test j (emit a k i r).1 = a.test j (emit a k i r).2 := by
  unfold emit
  split
  next hg =>
    rcases hg.1.2.2.2.2 ⟨j, hj⟩ with he | ⟨t, ht⟩
    · exact he
    · exact False.elim (Bool.false_ne_true (ht.symm.trans (h t)))
  next => rfl

/-- For each certified observer there are only finitely many stages at
which it can distinguish the pair. The exception set may depend on j. -/
theorem eventually_equal (h : Certified a j) :
    ∀ᶠ n in atTop, a.test j (pair a n).1 = a.test j (pair a n).2 := by
  classical
  let B (k i : ℕ) := if ex : ∃ r, First a k i r then
      Nat.pair (Nat.pair k i) (Classical.choose ex) else 0
  let bound := (Finset.range (j + 1)).sup fun k => (Finset.range (k + 1)).sup (B k)
  filter_upwards [eventually_gt_atTop bound] with n hn
  obtain ⟨z, r, rfl⟩ : ∃ z r, n = Nat.pair z r := ⟨_, _, (Nat.pair_unpair n).symm⟩
  obtain ⟨k, i, rfl⟩ : ∃ k i, z = Nat.pair k i := ⟨_, _, (Nat.pair_unpair z).symm⟩
  rw [pair_at]
  by_cases hj : j < k
  · exact equal_of_certified h hj
  unfold emit
  split
  next hf =>
    have hki : i ≤ k := hf.1.1
    have hb : B k i ≤ bound :=
      (Finset.le_sup (f := B k) (Finset.mem_range.mpr (by omega : i < k + 1))).trans
        (Finset.le_sup (f := fun l => (Finset.range (l + 1)).sup (B l))
          (Finset.mem_range.mpr (by omega : k < j + 1)))
    have ex : ∃ r, First a k i r := ⟨r, hf⟩
    simp only [B, dite_eq_left ex, first_unique (Classical.choose_spec ex) hf] at hb
    exact False.elim (hn.not_ge hb)
  next => rfl

/-- Compress all the individual failures for this finite batch into one
search bound. This proof uses choice. The emitted sequence uses only finite
tests of successive proposals. -/
theorem exists_first (hi : i ≤ k) {x y : Word}
    (hx : a.candidate i x = true) (hy : a.candidate i y = false)
    (hallow : a.allowed k i x y = true)
    (he : ∀ j < k, Certified a j → a.test j x = a.test j y) :
    ∃ r, First a k i r := by
  have h (j : Fin k) : ∃ t, a.test j x = a.test j y ∨ a.check j t = false := by
    by_cases hxy : a.test j x = a.test j y
    · exact ⟨0, Or.inl hxy⟩
    have hn : ¬ Certified a j := fun hc => hxy (he j j.isLt hc)
    obtain ⟨t, ht⟩ := not_forall.mp hn
    exact ⟨t, Or.inr (Bool.not_eq_true _ |>.mp ht)⟩
  choose t ht using h
  let b := Finset.univ.sup t + 1
  have ex : ∃ r, Good a k i r := by
    refine ⟨Encodable.encode ((x, y), b), ?_⟩
    unfold Good
    rw [proposal_encode]
    refine ⟨hi, hx, hy, hallow, fun j => ?_⟩
    exact (ht j).imp_right (fun e =>
      ⟨⟨t j, Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_univ j))⟩, e⟩)
  exact ⟨Nat.find ex, Nat.find_spec ex, fun s => Nat.find_min ex s.isLt⟩

/-- A single fixed candidate can hit the sequence infinitely often. It need
only separate two inputs in a common answer class for each finite batch. -/
theorem frequently_opposite
    (hh : ∀ k : ℕ, ∃ x y, a.candidate i x = true ∧ a.candidate i y = false ∧
      a.allowed k i x y = true ∧ ∀ j < k, Certified a j → a.test j x = a.test j y) :
    ∃ᶠ n in atTop, a.candidate i (pair a n).1 = true ∧ a.candidate i (pair a n).2 = false := by
  rw [frequently_atTop]
  intro N
  let k := max i N
  obtain ⟨x, y, hx, hy, hok, he⟩ := hh k
  obtain ⟨r, hr⟩ := exists_first (le_max_left i N) hx hy hok he
  refine ⟨Nat.pair (Nat.pair k i) r, (le_max_right i N).trans
    ((Nat.left_le_pair _ _).trans (Nat.left_le_pair _ _)), ?_⟩
  rw [pair_at, emit, ite_eq_left hr]
  exact ⟨hr.1.2.1, hr.1.2.2.1⟩

/-- The observers are the certified deterministic codes. A failure to
decode a code number always fails certification. -/
def checkInput (valid : DCode → Word → Bool) (j t : ℕ) : Bool :=
  match Encodable.decode (α := DCode) j with
  | none => false
  | some d => valid d ((Encodable.decode t).getD [])

/-- The first candidate keeps the sequence nontrivial even if P = NP.
All NP languages and their complements are included from index one onwards. -/
def challenges : ℕ → Test
  | 0 => flipOnLengths testD
  | i + 1 => dispatch testSigned i

def setup (valid : DCode → Word → Bool) : Scheme :=
  {test := dispatch testD, check := checkInput valid, candidate := challenges}

theorem certified_iff (valid : DCode → Word → Bool) (j : ℕ) :
    Certified (setup valid) j ↔
      ∃ d, Encodable.decode j = some d ∧ ∀ x, valid d x = true := by
  unfold Certified
  simp only [setup, checkInput]
  cases h : Encodable.decode (α := DCode) j with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun H x => by simpa using H (Encodable.encode x), fun H t => H _⟩

theorem certified_covers (valid : DCode → Word → Bool) {L : Lang}
    (h : ∃ d, codeLang d = L ∧ ∀ x, valid d x = true) :
    ∀ᶠ n in atTop, ((pair (setup valid) n).1 ∈ L ↔ (pair (setup valid) n).2 ∈ L) := by
  obtain ⟨d, rfl, hd⟩ := h
  have hc := (certified_iff valid (Encodable.encode d)).mpr ⟨d, Encodable.encodek d, hd⟩
  filter_upwards [eventually_equal hc] with n hn
  simp only [setup, dispatch_encode] at hn
  exact iff_of_eq (congrArg (· = true) hn)

theorem covers_NP (valid : DCode → Word → Bool) {L : Lang} (h : InNP L) :
    ∃ i, ∀ x, (setup valid).candidate i x = true ↔ x ∈ L := by
  obtain ⟨d, hd⟩ := coverNP h
  refine ⟨Encodable.encode (d, false) + 1, fun x => ?_⟩
  change dispatch testSigned (Encodable.encode (d, false)) x = true ↔ _
  rw [dispatch_encode]
  exact hd x

theorem covers_signed {L : Lang} (h : L ∈ NP ∪ coNP) :
    ∃ i, ∀ x, challenges i x = true ↔ x ∈ L := by
  rcases h with h | h
  · exact covers_NP (fun _ _ => false) h
  · obtain ⟨d, hd⟩ := coverNP (L := Lᶜ) h
    refine ⟨Encodable.encode (d, true) + 1, fun x => ?_⟩
    rw [challenges, dispatch_encode]
    simp only [testSigned, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true, hd,
      Set.mem_compl_iff, not_not]

end PvsNP.PairSearch
