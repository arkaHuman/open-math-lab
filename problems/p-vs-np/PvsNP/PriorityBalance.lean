import PvsNP.UniformDiagonal
import PvsNP.CircuitSimulation

/-!
# Nearly exact balance against each uniform machine

Partition a finite set of inputs into the two answer classes of the first
test, then do the same for the remaining tests recursively. Flip all the
signs in the second part when the first part has surplus one. If the tests
separate the inputs, every node of this tree has surplus zero or one.

Consequently for test i the number of agreements minus the number of
disagreements is bounded by 2^(i+1), independent of the number of inputs.
At length n use n machine tests followed by n bit tests. This gives a single
executable sequence whose excess agreement with *each* P language is bounded
by a constant depending on the language. There is no uniform bound over P.
-/

namespace PvsNP.PriorityBalance

open Simulation UniformDiagonal Filter

variable {α : Type}

/-- True has sign +1, false has sign -1. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

def split (S : Finset α) (f : α → Bool) (b : Bool) := S.filter fun x => f x = b

def tailTests (A : ℕ → α → Bool) : ℕ → α → Bool := fun i => A (i+1)

def Separates (k : ℕ) (A : ℕ → α → Bool) (S : Finset α) :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i < k, A i x = A i y) → x = y

variable {k : ℕ} {A : ℕ → α → Bool} {S : Finset α}

theorem Separates.rest (h : Separates (k + 1) A S) (b : Bool) :
    Separates k (tailTests A) (split S (A 0) b) := by
  intro x hx y hy he
  obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
  apply h x hx y hy
  rintro (_ | i) hi
  · exact hx'.trans hy'.symm
  · exact he i (by omega)

def total (S : Finset α) (f : α → Bool) : ℤ := ∑ x ∈ S, sign (f x)

def paint : ℕ → (ℕ → α → Bool) → Finset α → α → Bool
  | 0, _, _, _ => true
  | k + 1, A, S, x =>
    let L := split S (A 0) true
    let f := paint k (tailTests A) L
    let g := paint k (tailTests A) (split S (A 0) false)
    if A 0 x then f x else if total L f = 1 then !(g x) else g x

def surplus (k : ℕ) (A : ℕ → α → Bool) (S : Finset α) :=
  total S (paint k A S)

def weighted (k : ℕ) (A : ℕ → α → Bool) (S : Finset α) (w : α → ℤ) :=
  ∑ x ∈ S, sign (paint k A S x) * w x

theorem weighted_step (k : ℕ) (A : ℕ → α → Bool) (S : Finset α) (w : α → ℤ) :
    weighted (k + 1) A S w =
      weighted k (tailTests A) (split S (A 0) true) w +
      (if surplus k (tailTests A) (split S (A 0) true) = 1 then -1 else 1) *
        weighted k (tailTests A) (split S (A 0) false) w := by
  unfold weighted
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => A 0 x = true), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    simp only [paint, he, ↓reduceIte]
  · have hs : S.filter (fun x => ¬ A 0 x = true) = split S (A 0) false := by
      ext x
      simp [split]
    rw [hs]
    apply Finset.sum_congr rfl
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    rw [paint]
    simp only [he, Bool.false_eq_true, ↓reduceIte, surplus]
    cases h : paint k (tailTests A) (split S (A 0) false) x <;>
      by_cases ht : total (split S (A 0) true) (paint k (tailTests A) (split S (A 0) true)) = 1 <;>
      simp [sign, ht]

theorem balanced (h : Separates k A S) :
    0 ≤ surplus k A S ∧ surplus k A S ≤ 1 := by
  induction k generalizing A S with
  | zero =>
    have hc : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      h x hx y hy (by simp)
    simp [surplus, total, paint, sign, hc]
  | succ k ih =>
    have h1 := ih (h.rest true)
    have h0 := ih (h.rest false)
    have he := weighted_step k A S (fun _ => 1)
    have e (d : ℕ) (B : ℕ → α → Bool) (R : Finset α) :
        weighted d B R (fun _ => 1) = surplus d B R := by simp [weighted, surplus, total]
    simp only [e] at he
    rw [he]
    split_ifs <;> simp only [neg_mul, one_mul] <;> omega

theorem branch_weight (b : Bool) (k : ℕ) (A : ℕ → α → Bool) (S : Finset α) :
    weighted k (tailTests A) (split S (A 0) b) (fun x => sign (A 0 x)) =
      surplus k (tailTests A) (split S (A 0) b) * sign b := by
  unfold weighted surplus total
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [(Finset.mem_filter.mp hx).2]

theorem priority (h : Separates k A S) (i : ℕ) (hi : i < k) :
    |weighted k A S (fun x => sign (A i x))| ≤ 2 ^ (i + 1) := by
  induction k generalizing i A S with
  | zero => omega
  | succ k ih =>
    rw [weighted_step]
    cases i with
    | zero =>
      rw [branch_weight true, branch_weight false]
      have h1 := balanced (h.rest true)
      have h0 := balanced (h.rest false)
      norm_num [sign]
      rw [abs_le]
      split_ifs <;> omega
    | succ i =>
      have h1 := ih (h.rest true) i (by omega)
      have h0 := ih (h.rest false) i (by omega)
      rw [pow_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      simp only [tailTests] at h1 h0 ⊢
      split_ifs <;> simp only [abs_neg, abs_one, one_mul] <;> omega

/-! ## Apply the coloring to a list of machines -/

abbrev Family := ℕ → Word → Bool

def questions (F : Family) (n i : ℕ) (x : Bits n) : Bool :=
  if i < n then F i (List.ofFn x)
  else if h : i - n < n then x ⟨i - n, h⟩ else false

theorem questions_sep (F : Family) (n : ℕ) :
    Separates (n + n) (questions F n) Finset.univ := by
  intro x _ y _ h
  funext i
  simpa [questions] using h (n + i.val) (by omega)

def table (F : Family) (n : ℕ) : Signal n := paint (n+n) (questions F n) Finset.univ

def bit (F : Family) (w : Word) : Bool := table F w.length w.get

private theorem table_congr (F : Family) {n m : ℕ} (h : n = m)
    (x : Bits n) (y : Bits m) (hxy : ∀ i, x i = y (i.cast h)) :
    table F n x = table F m y := by
  subst m
  rw [show x = y from funext hxy]

@[simp] theorem bit_ofFn (F : Family) {n : ℕ} (x : Bits n) :
    bit F (List.ofFn x) = table F n x :=
  table_congr F List.length_ofFn _ _ (List.get_ofFn x)

def score (g f : Word → Bool) (n : ℕ) : ℤ :=
  ∑ x : Bits n, sign (g (List.ofFn x)) * sign (f (List.ofFn x))

def matchesAt (g f : Word → Bool) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Bits n => g (List.ofFn x) = f (List.ofFn x)).card

theorem score_eq (g f : Word → Bool) (n : ℕ) :
    score g f n = 2 * (matchesAt g f n : ℤ) - 2 ^ n := by
  have e (a b : Bool) : sign a * sign b = 2 * (if a = b then 1 else 0) - 1 := by
    cases a <;> cases b <;> decide
  simp only [score, e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [matchesAt, Bits, Finset.sum_boole]

theorem score_bound (F : Family) (i n : ℕ) (h : i < n) :
    |score (bit F) (F i) n| ≤ 2 ^ (i + 1) := by
  have e : questions F n i = fun x => F i (List.ofFn x) := by
    funext x
    simp [questions, h]
  have H := priority (questions_sep F n) i (by omega)
  rw [e] at H
  simpa only [score, bit_ofFn, table, weighted] using H

/-- A test only has to occur once, at an arbitrary finite index. -/
theorem bounded_of_listed {F : Family} {f : Word → Bool} (h : ∃ i, F i = f) :
    ∃ K : ℤ, ∀ᶠ n in atTop, |score (bit F) f n| ≤ K := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨2 ^ (i + 1), (eventually_gt_atTop i).mono fun n hn => score_bound F i n hn⟩

def det : Family := dispatch testD
def nondet : Family := dispatch testSigned

theorem bounded_P (f : Word → Bool) (h : InP {w | f w = true}) :
    ∃ K : ℤ, ∀ᶠ n in atTop, |score (bit det) f n| ≤ K := by
  obtain ⟨d, hd⟩ := coverP h
  apply bounded_of_listed
  refine ⟨Encodable.encode d, ?_⟩
  funext x
  rw [det, dispatch_encode]
  exact Bool.eq_iff_iff.mpr (hd x)

theorem bounded_NP (f : Word → Bool) (h : InNP {w | f w = true}) :
    ∃ K : ℤ, ∀ᶠ n in atTop, |score (bit nondet) f n| ≤ K := by
  obtain ⟨d, hd⟩ := coverNP h
  apply bounded_of_listed
  refine ⟨Encodable.encode (d, false), ?_⟩
  funext x
  rw [nondet, dispatch_encode]
  exact Bool.eq_iff_iff.mpr (hd x)

/-- Unbounded excess agreement (or disagreement) even along a subsequence
would suffice. We do not know an NP predictor satisfying the premise. -/
theorem separation_of_excess (f : Word → Bool) (h : InNP {w | f w = true})
    (he : ∀ K : ℤ, ∃ᶠ n in atTop, K < |score (bit det) f n|) : PNeNP := by
  intro heq
  obtain ⟨K, hk⟩ := bounded_P f (p_eq_np_iff.mp heq _ h)
  obtain ⟨_, hlo, hhi⟩ := ((he K).and_eventually hk).exists
  exact hlo.not_ge hhi


theorem self_score (g : Word → Bool) (n : ℕ) : score g g n = 2 ^ n := by
  have h (x : Bool) : sign x * sign x = 1 := by cases x <;> decide
  simp [score, h, Bits]

theorem unbounded_self (g : Word → Bool) (K : ℤ) :
    ∃ᶠ n in atTop, K < |score g g n| := by
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop K.toNat] with n hn
  rw [self_score, abs_of_nonneg (by positivity)]
  have h : (n : ℤ) < 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  omega

def language (F : Family) : Lang := {x | bit F x = true}

theorem outside_P : ¬ InP (language det) := by
  intro h
  obtain ⟨K, hk⟩ := bounded_P (bit det) h
  obtain ⟨_, hlo, hhi⟩ := ((unbounded_self _ K).and_eventually hk).exists
  exact hlo.not_ge hhi

theorem outside_NP : ¬ InNP (language nondet) := by
  intro h
  obtain ⟨K, hk⟩ := bounded_NP (bit nondet) h
  obtain ⟨_, hlo, hhi⟩ := ((unbounded_self _ K).and_eventually hk).exists
  exact hlo.not_ge hhi

theorem outside_coNP : language nondet ∉ coNP := by
  intro h
  obtain ⟨d, hd⟩ := coverNP (L := (language nondet)ᶜ) h
  have hh : ∃ i, nondet i = bit nondet := by
    refine ⟨Encodable.encode (d, true), ?_⟩
    funext x
    rw [nondet, dispatch_encode]
    have ht := hd x
    rw [Set.mem_compl_iff] at ht
    apply Bool.eq_iff_iff.mpr
    simp only [testSigned, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true, ht, not_not]
    rfl
  obtain ⟨K, hk⟩ := bounded_of_listed hh
  obtain ⟨_, hlo, hhi⟩ := ((unbounded_self _ K).and_eventually hk).exists
  exact hlo.not_ge hhi

end PvsNP.PriorityBalance

