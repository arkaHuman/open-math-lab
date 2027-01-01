import PvsNP.CountingGap
import PvsNP.Complement

/-!
# Necessary witness lengths for the counting language

Try any finite set of witnesses, shared by all inputs of length n. Each trial
has a small circuit when the time bound is polynomial. A short list of trials
would give a small deterministic circuit even if a few answers needed repairs.

For this particular language, a polynomial-time verifier would therefore need
exponentially many distinct witnesses across inputs of each large length.
Many yes instances would need a witness of length at least n minus a logarithmic
term. NP permits these lengths, so this is a necessary condition only.
-/

namespace PvsNP.CountingGap.Witness
open Simulation Filter
noncomputable section
open scoped Classical

variable (V : Verifier) (B n : ℕ)

/-- Try all witnesses in S. No restriction on how S was chosen. -/
def trial (S : Finset Word) : Signal n :=
  fun x => decide (∃ w ∈ S, V.AcceptsInTime (List.ofFn x) w B)

theorem trial_cost (S : Finset Word) :
    Cost (emptyCircuit n) (S.card * (3 * costBound V B + 5)) (trial V B n S) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold trial
    simpa using (avail_false (emptyCircuit n)).free
  | @insert w S hw ih =>
    have h := bit_cost (C := emptyCircuit n) (y := List.ofFn) (w := fun _ => w) V
      (fun D => presented_ofFn D id) (fun D => presented_const D w) B
    have step := h.mux (cost_const (emptyCircuit n) true) ih
    rw [Finset.card_insert_of_notMem hw, Nat.add_mul, one_mul]
    convert step.weaken (b := S.card * (3 * costBound V B + 5) +
      (3 * costBound V B + 5)) (by omega) using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    cases e : bit V (List.ofFn x) w B <;>
      simp [trial, ← bit_spec, e]

/-- Every bit of disagreement can be repaired with at most 15n+8 gates.
This applies to any circuit with a partially computed signal. -/
theorem error_gate_bound {n s b : ℕ} {C : Circuit n s} {f : Signal n}
    (hn : 1 ≤ n) (hf : Cost C b f) (E : Finset (Bits n))
    (he : ∀ x, x ∉ E → f x = hard n (budget n) x) :
    2 ^ n ≤ (s + (E.card * (15 * n + 8) + b) + 2) * (2 * n + 1) := by
  have h := Sample.patch hf E (hard n (budget n))
  have e : (fun x => if x ∈ E then hard n (budget n) x else f x) = hard n (budget n) := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx, he]
  rw [e] at h
  obtain ⟨t, ht, D, _, hd⟩ := h C (Extends.refl C)
  obtain ⟨F, hF⟩ := finish hd
  by_contra! hlt
  apply hard_spec n _ hn (budget_spec n) (t + 2) _ F hF
  exact (Nat.add_le_add_right ht 2).trans
    ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * n + 1)).mpr (by omega))

def disagreements (L : Lang) (n : ℕ) : Finset (Bits n) :=
  Finset.univ.filter (fun x => ¬(List.ofFn x ∈ L ↔ List.ofFn x ∈ hardLanguage))

/-- Polynomial circuits cannot approximate the counting language within
error fraction 1 / (2(15n+8)(2n+1)) at any sufficiently large length. -/
theorem robust_lower {L : Lang} (hl : HasPolyCircuits L) :
    ∀ᶠ n in atTop, 2 ^ n < 2 * ((disagreements L n).card * (15 * n + 8) * (2 * n + 1)) := by
  obtain ⟨p, hp⟩ := hl
  filter_upwards [eventually_ge_atTop 1,
    polynomial_lt_pow (2 * ((p + 2) * (2 * Polynomial.X + 1)))] with n hn hg
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X] at hg
  obtain ⟨s, hs, C, hC⟩ := hp n
  have h := error_gate_bound hn (avail_eval C).free (disagreements L n) (by
    intro x hx
    simp only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    change List.ofFn x ∈ L ↔ hardBit (List.ofFn x) = true at hx
    rw [hardBit_ofFn] at hx
    exact Bool.eq_iff_iff.mpr ((hC x).symm.trans hx))
  simp only [Nat.add_zero] at h
  rw [Nat.add_right_comm, Nat.add_mul] at h
  have hle := Nat.mul_le_mul_right (2 * n + 1) (Nat.add_le_add_right hs 2)
  omega

/-- The NP or coNP language could make exponentially many mistakes on
the matching lengths. Its existence is not established here. -/
theorem separation_of_almost_agreement {L : Lang} (hl : L ∈ NP ∪ coNP)
    (ha : ∃ᶠ n in atTop,
      2 * ((disagreements L n).card * (15 * n + 8) * (2 * n + 1)) ≤ 2 ^ n) : PNeNP := by
  intro heq
  have hp : InP L := by
    rcases hl with h | h
    · exact p_eq_np_iff.mp heq _ h
    · exact inP_compl_iff.mp (p_eq_np_iff.mp heq _ h)
  obtain ⟨_, hm, hg⟩ := (ha.and_eventually (robust_lower hp.hasPolyCircuits)).exists
  exact hg.not_ge hm

/-- Count both kinds of mistakes, so soundness is not needed here. -/
def errors (S : Finset Word) : Finset (Bits n) :=
  Finset.univ.filter (fun x => trial V B n S x ≠ hard n (budget n) x)

theorem tradeoff (hn : 1 ≤ n) (S : Finset Word) :
    2 ^ n ≤ ((errors V B n S).card * (15 * n + 8) +
      S.card * (3 * costBound V B + 5) + 2) * (2 * n + 1) := by
  have h := error_gate_bound hn (trial_cost V B n S) (errors V B n S) (by
    intro x hx
    simpa [errors] using hx)
  simpa only [zero_add] using h

variable (p : Polynomial ℕ)

/-- One polynomial works for *all* finite sets of witnesses, including
arbitrary nonuniform choices of S and witnesses of arbitrary lengths. -/
theorem population :
    ∃ r : Polynomial ℕ, ∀ᶠ n in atTop, ∀ S : Finset Word,
      2 ^ n ≤ (S.card + (errors V (p.eval n) n S).card) * r.eval n := by
  refine ⟨(15 * Polynomial.X + 8 + (3 * sizePoly V p + 5) + 2) *
    (2 * Polynomial.X + 1), ?_⟩
  filter_upwards [eventually_ge_atTop 1, polynomial_lt_pow (2 * (2 * Polynomial.X + 1))]
    with n hn hg
  intro S
  have h := tradeoff V (p.eval n) n hn S
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, eval_sizePoly] at hg ⊢
  let E := errors V (p.eval n) n S
  have hpos : 1 ≤ S.card + E.card := by
    by_contra! hsmall
    have hz : S.card = 0 := by omega
    have he : (errors V (p.eval n) n S).card = 0 := by change E.card = 0; omega
    simp only [hz, he, zero_mul, zero_add] at h
    omega
  refine h.trans ?_
  rw [← Nat.mul_assoc, Nat.mul_add (S.card + E.card), Nat.mul_add (S.card + E.card)]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (Nat.le_mul_of_pos_left _ hpos))

theorem exact_population :
    ∃ r : Polynomial ℕ, ∀ᶠ n in atTop, ∀ S : Finset Word,
      (∀ x : Bits n, List.ofFn x ∈ hardLanguage ↔
        ∃ w ∈ S, V.AcceptsInTime (List.ofFn x) w (p.eval n)) →
      2 ^ n ≤ S.card * r.eval n := by
  obtain ⟨r, hr⟩ := population V p
  refine ⟨r, ?_⟩
  filter_upwards [hr] with n hn
  intro S hs
  have e : errors V (p.eval n) n S = ∅ := by
    ext x
    have hx := hs x
    change hardBit (List.ofFn x) = true ↔ _ at hx
    rw [hardBit_ofFn] at hx
    have ht : trial V (p.eval n) n S x = hard n (budget n) x := by
      apply Bool.eq_iff_iff.mpr
      rw [trial, decide_eq_true_eq, hx]
    simp [errors, ht]
  simpa [e] using hn S

/-- All binary words of length at most k. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | k + 1 => insert [] (((words k).image (false :: ·)) ∪ ((words k).image (true :: ·)))

@[simp] theorem mem_words (k : ℕ) (w : Word) : w ∈ words k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem card_words (k : ℕ) : (words k).card < 2 ^ (k + 1) := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, pow_succ]
    apply lt_of_le_of_lt (Finset.card_insert_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    apply lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _)
    omega

variable (q r : Polynomial ℕ)

def Verifies : Prop :=
  ∀ x : Word, x ∈ hardLanguage ↔
    ∃ w : Word, w.length ≤ q.eval x.length ∧ V.AcceptsInTime x w (p.eval x.length)

/-- A decoder receives only the codeword. We will quantify over it
*after* the input length, allowing a completely different dictionary
at each length. It has no running time constraint. -/
def difficult (n : ℕ) (decode : Word → Word) : Finset (Bits n) :=
  Finset.univ.filter (fun x => List.ofFn x ∈ hardLanguage ∧
    ∀ z : Word, (decode z).length ≤ q.eval n →
      V.AcceptsInTime (List.ofFn x) (decode z) (p.eval n) →
      n ≤ z.length + Nat.log 2 (r.eval n) + 2)

/-- Using a witness itself as its code. -/
def demanding (n : ℕ) : Finset (Bits n) := difficult V p q r n id

private def candidates (n : ℕ) (decode : Word → Word) : Finset Word :=
  ((words (n - (Nat.log 2 (r.eval n) + 3))).image decode).filter
    (fun w => w.length ≤ q.eval n)

private theorem errors_subset (hv : Verifies V p q) (n : ℕ) (decode : Word → Word) :
    errors V (p.eval n) n (candidates q r n decode) ⊆ difficult V p q r n decode := by
  let S := candidates q r n decode
  intro x hx
  have hne : trial V (p.eval n) n S x ≠ hard n (budget n) x := (Finset.mem_filter.mp hx).2
  have hspec := hv (List.ofFn x)
  rw [List.length_ofFn] at hspec
  have hy : List.ofFn x ∈ hardLanguage ↔ hard n (budget n) x = true := by
    exact iff_of_eq (congrArg (· = true) (hardBit_ofFn x))
  have hno : ∀ w ∈ S, ¬ V.AcceptsInTime (List.ofFn x) w (p.eval n) := by
    intro w hw ha
    have hbound : w.length ≤ q.eval n := (Finset.mem_filter.mp hw).2
    have ht : trial V (p.eval n) n S x = true := by
      rw [trial, decide_eq_true_eq]
      exact ⟨w, hw, ha⟩
    exact hne (ht.trans (hy.mp (hspec.mpr ⟨w, hbound, ha⟩)).symm)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hy.mpr ?_, ?_⟩
  · have ht : trial V (p.eval n) n S x ≠ true := by
      rw [ne_eq, trial, decide_eq_true_eq]
      exact fun ⟨w, hw, ha⟩ => hno w hw ha
    rw [ne_eq, Bool.not_eq_true] at ht
    rw [ht] at hne
    cases he : hard n (budget n) x <;> simp [he] at hne ⊢
  · intro z hw ha
    by_contra! hlt
    apply hno (decode z) _ ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨z, (mem_words _ z).mpr (by omega), rfl⟩, hw⟩

private theorem short_population {a n k : ℕ} (ha : 0 < a) (h : a * 8 < 2 ^ n)
    (hk : k ≤ n - (Nat.log 2 a + 3)) : 2 * (words k).card * a ≤ 2 ^ n := by
  have hl : Nat.log 2 a + 3 < n := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add]
    apply lt_of_le_of_lt _ h
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ ha.ne')
  calc
    _ ≤ 2 * (2 ^ (k + 1)) * 2 ^ (Nat.log 2 a + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_words k).le)
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) a).le
    _ = 2 ^ (k + 1 + 1 + (Nat.log 2 a + 1)) := by
      rw [pow_add _ (k + 1 + 1), pow_succ _ (k + 1), Nat.mul_comm 2]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)

/-- Even if a different unrestricted decoder is chosen at each length,
many yes inputs require long codes for valid witnesses. The polynomial
depends only on the verifier and its time bound. -/
theorem decoder_lower :
    ∃ r : Polynomial ℕ, ∀ᶠ n in atTop, ∀ (q : Polynomial ℕ), Verifies V p q →
      ∀ decode : Word → Word, 2 ^ n ≤ 2 * (difficult V p q r n decode).card * r.eval n := by
  obtain ⟨r, hr⟩ := population V p
  refine ⟨r, ?_⟩
  filter_upwards [hr, polynomial_lt_pow (r * 8)] with n hn hg
  intro q hv decode
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat] at hg
  have hpos : 0 < r.eval n := by
    by_contra! hz
    have h := hn ∅
    rw [show r.eval n = 0 by omega, mul_zero] at h
    exact (by positivity : 0 < 2 ^ n).not_ge h
  let k := n - (Nat.log 2 (r.eval n) + 3)
  let S := candidates q r n decode
  have hcard : S.card ≤ (words k).card :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hs : 2 * S.card * r.eval n ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)).trans
      (short_population hpos hg le_rfl)
  have h := hn S
  rw [Nat.add_mul] at h
  rw [Nat.mul_assoc] at hs
  have hE : 2 ^ n ≤ 2 * (errors V (p.eval n) n S).card * r.eval n := by
    rw [Nat.mul_assoc]
    omega
  exact hE.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Finset.card_le_card (errors_subset V p q r hv n decode))))

private theorem polynomial_domination (r : Polynomial ℕ) :
    ∃ d : ℕ, ∀ᶠ n in atTop, r.eval n ≤ n ^ d := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, eventually_ge_atTop 2] with n hn hm h2
    rw [Polynomial.eval_add, pow_succ]
    have hpos : 0 < n := by omega
    calc
      _ ≤ n ^ max i j + n ^ max i j := Nat.add_le_add
        (hn.trans (Nat.pow_le_pow_right hpos (le_max_left i j)))
        (hm.trans (Nat.pow_le_pow_right hpos (le_max_right i j)))
      _ = n ^ max i j * 2 := by rw [mul_two]
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  | monomial i a =>
    refine ⟨i + 1, ?_⟩
    filter_upwards [eventually_ge_atTop a] with n hn
    rw [Polynomial.eval_monomial, pow_succ, Nat.mul_comm a]
    exact Nat.mul_le_mul_left _ hn

/-- An asymptotic form with a single constant k, uniform in the length
bound and the decoder. On at least 2^n / n^k yes inputs, every code for
a valid witness has length at least n - k log₂ n. -/
theorem many_incompressible :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ (q : Polynomial ℕ), Verifies V p q →
      ∀ decode : Word → Word, ∃ S : Finset (Bits n), 2 ^ n ≤ S.card * n ^ k ∧
        ∀ x ∈ S, List.ofFn x ∈ hardLanguage ∧ ∀ z : Word, (decode z).length ≤ q.eval n →
          V.AcceptsInTime (List.ofFn x) (decode z) (p.eval n) →
          n ≤ z.length + k * Nat.log 2 n := by
  obtain ⟨r, hr⟩ := decoder_lower V p
  obtain ⟨d, hd⟩ := polynomial_domination r
  refine ⟨2 * d + 2, ?_⟩
  filter_upwards [hr, hd, eventually_ge_atTop 2] with n hn hm h2
  intro q hv decode
  let S := difficult V p q r n decode
  refine ⟨S, (hn q hv decode).trans ?_, ?_⟩
  · rw [Nat.mul_comm 2 S.card, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ n * n ^ d := Nat.mul_le_mul h2 hm
      _ = n ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · have hl : Nat.log 2 (r.eval n) ≤ (Nat.log 2 n + 1) * d := by
      have he := Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le d
      have h := Nat.log_mono_right (b := 2) (hm.trans he)
      rw [← pow_mul, Nat.log_pow (by decide : 1 < (2 : ℕ))] at h
      exact h
    have hp := Nat.log_pos (by decide : 1 < (2 : ℕ)) h2
    have hbound : Nat.log 2 (r.eval n) + 2 ≤ (2 * d + 2) * Nat.log 2 n := by
      nlinarith [Nat.le_mul_of_pos_right d hp]
    intro x hx
    obtain ⟨hy, hlong⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨hy, fun z hz ha => ?_⟩
    have hz' := hlong z hz ha
    omega

/-- An n-bit code always suffices for arbitrary unrestricted decoding.
Use the input itself as the code and select one witness per yes instance.
No efficiency of this decoder is asserted. -/
theorem decoder_upper {L : Lang}
    (hL : ∀ x : Word, x ∈ L ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧
      V.AcceptsInTime x w (p.eval x.length)) :
    ∃ decode : Word → Word, ∀ x : Word, x ∈ L ↔
      ∃ z : Word, z.length = x.length ∧ (decode z).length ≤ q.eval x.length ∧
        V.AcceptsInTime x (decode z) (p.eval x.length) := by
  have h : ∀ x : Word, ∃ w, x ∈ L →
      w.length ≤ q.eval x.length ∧ V.AcceptsInTime x w (p.eval x.length) := by
    intro x
    by_cases hx : x ∈ L
    · obtain ⟨w, hw⟩ := (hL x).mp hx
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => False.elim (hx h)⟩
  choose decode hd using h
  exact ⟨decode, fun x => ⟨fun hx => ⟨x, rfl, hd x hx⟩,
    fun ⟨z, _, hz⟩ => (hL x).mpr ⟨decode z, hz⟩⟩⟩

/-- For any putative NP verifier, at least 2^n / (2 r(n)) inputs require
a witness of length at least n - log₂(r(n)) - 2, for some polynomial r
depending only on the machine and its time bound. -/
theorem many_long (hv : Verifies V p q) :
    ∃ r : Polynomial ℕ, ∀ᶠ n in atTop,
      2 ^ n ≤ 2 * (demanding V p q r n).card * r.eval n := by
  obtain ⟨r, hr⟩ := decoder_lower V p
  exact ⟨r, hr.mono fun _ h => h q hv id⟩

theorem length_lower (hv : Verifies V p q) :
    ∃ r : Polynomial ℕ, ∀ᶠ n in atTop, n ≤ q.eval n + Nat.log 2 (r.eval n) + 2 := by
  obtain ⟨r, hr⟩ := many_long V p q hv
  refine ⟨r, ?_⟩
  filter_upwards [hr] with n hn
  have hpos : 0 < (demanding V p q r n).card := by
    by_contra! hz
    rw [show (demanding V p q r n).card = 0 by omega, mul_zero, zero_mul] at hn
    exact (by positivity : 0 < 2 ^ n).not_ge hn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hy, hlong⟩ := (Finset.mem_filter.mp hx).2
  have h := (hv (List.ofFn x)).mp hy
  rw [List.length_ofFn] at h
  obtain ⟨w, hw, ha⟩ := h
  have hlen := hlong w hw ha
  omega

end
end PvsNP.CountingGap.Witness
