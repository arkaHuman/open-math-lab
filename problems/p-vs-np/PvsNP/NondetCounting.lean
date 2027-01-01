import PvsNP.Complement
import PvsNP.CircuitSupport
import PvsNP.CountingGap

/-!
# Counting projections of small circuits with arbitrary witness lengths

There may be arbitrarily many potential witness inputs, but at most 2s+1
different source or output wires occur in an s-gate NAND circuit. Relabel
the relevant witness inputs with a common fixed width before counting.
Positive gate counts are preserved. For a circuit with no gates we may
need two gates to place the desired input on the output wire.

For n ≥ 5 a single truth table on n bits escapes every projection with
at most ⌊(2^n−2)/(2n+1)⌋ gates, and also their complements. Searching for
these tables gives a decidable language. This is an obstruction to using
unrestricted counting to separate the two kinds of small circuits.
-/

namespace PvsNP.NondetCounting

open Simulation Projection Filter

variable {n m s t w : ℕ}

/-- Copying a nonempty circuit preserves its final gate as the output gate.
The induction also exposes all intermediate signals for reuse. -/
private theorem reindex (C : Circuit m t) (f : Bits n → Bits m)
    (hf : ∀ j : Fin m, Avail (emptyCircuit n) (fun x => f x j)) (ht : 0 < t) :
    ∃ D : Circuit n t, ∀ x, D.eval x = C.eval (f x) := by
  have stage (k : ℕ) (hk : k ≤ t) : ∃ D : Circuit n k,
      (∀ j, Avail D (fun x => wires C (f x) k j)) ∧
      (0 < k → ∀ x, D.eval x = wires C (f x) k (m+k-1)) := by
    induction k with
    | zero =>
      refine ⟨emptyCircuit n, ?_, fun h => by omega⟩
      intro j
      by_cases hj : j < m
      · simpa only [wires, dite_eq_left hj] using hf ⟨j, hj⟩
      · simpa only [wires, dite_eq_right hj] using avail_false (emptyCircuit n)
    | succ k ih =>
      have hkt : k < t := hk
      obtain ⟨D, hw, _⟩ := ih hkt.le
      obtain ⟨E, he, ho⟩ := add_gate (hw (C ⟨k, hkt⟩).1) (hw (C ⟨k, hkt⟩).2)
      refine ⟨E, ?_, ?_⟩
      · intro j
        by_cases hj : j = m+k
        · simp only [wires, dite_eq_left (And.intro hkt hj)]
          rw [← ho]
          exact avail_eval E
        · simpa only [wires, hj, and_false, dite_false] using he (hw j)
      · intro _ x
        rw [show m + (k+1) - 1 = m+k by omega]
        simp [wires, hkt, ho]
  obtain ⟨D, _, hout⟩ := stage t le_rfl
  exact ⟨D, hout ht⟩

theorem relabel (C : Circuit m t) (f : Bits n → Bits m)
    (hf : ∀ j : Fin m, Avail (emptyCircuit n) (fun x => f x j)) (ht : t ≤ s) (hs : 2 ≤ s) :
    ∃ u ≤ s, ∃ D : Circuit n u, ∀ x, D.eval x = C.eval (f x) := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst t
    have hv : Avail (emptyCircuit n) (fun x => C.eval (f x)) := by
      by_cases hm : m - 1 < m
      · simpa only [Circuit.eval, Nat.add_zero, wires, dite_eq_left hm] using hf ⟨m-1, hm⟩
      · simpa only [Circuit.eval, Nat.add_zero, wires, dite_eq_right hm] using
          avail_false (emptyCircuit n)
    obtain ⟨D, hd⟩ := finish hv
    exact ⟨2, hs, D, congrFun hd⟩
  · exact ⟨t, ht, reindex C f hf h⟩

/-- Map an input and a padded compressed witness to the original circuit inputs. -/
private noncomputable def feed (n m : ℕ) (S : Finset ℕ) (h : S.card ≤ w)
    (z : Bits (n+w)) : Bits (n+m) :=
  Fin.append (fun i => z (Fin.castAdd w i))
    (expand S n m (fun i => z (Fin.natAdd n (i.castLE h))))

private theorem feed_avail (S : Finset ℕ) (h : S.card ≤ w) (j : Fin (n+m)) :
    Avail (emptyCircuit (n+w)) (fun z => feed n m S h z j) := by
  induction j using Fin.addCases with
  | left i =>
    simp only [feed, Fin.append_left]
    exact avail_input _ _
  | right i =>
    by_cases hi : n + i.val ∈ S
    · simp only [feed, Fin.append_right, expand, dite_eq_left hi]
      exact avail_input _ _
    · simp only [feed, Fin.append_right, expand, dite_eq_right hi]
      exact avail_false _

private theorem available_witness (h : t ≤ w) (z : Bits t) :
    ∃ u : Bits w, ∀ i : Fin t, u (i.castLE h) = z i := by
  refine ⟨fun j => if hj : j.val < t then z ⟨j.val, hj⟩ else false, fun i => ?_⟩
  simp [i.isLt]

/-- One fixed witness width covers all circuits with up to s gates, even
when the original witness length m is arbitrarily large. -/
theorem normalize (C : Circuit (n+m) t) (ht : t ≤ s) (hs : 2 ≤ s) :
    ∃ u ≤ s, ∃ D : Circuit (n+(2*s+1)) u, ∀ x : Bits n, accepts C x ↔ accepts D x := by
  have h : (support C).card ≤ 2*s+1 := (support_size C).trans (by omega)
  obtain ⟨u, hu, D, he⟩ := relabel C (feed n m (support C) h)
    (feed_avail _ _) ht hs
  refine ⟨u, hu, D, fun x => ?_⟩
  simp only [accepts, he, feed, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, hz⟩ := available_witness h (compress (support C) n w)
    refine ⟨z, ?_⟩
    rw [funext hz]
    refine Eq.trans (eval_eq C ?_) hw
    intro i
    induction i using Fin.addCases with
    | left i => simp
    | right i =>
      intro hi
      rw [Fin.append_right, Fin.append_right, recover n w i hi]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz⟩

/-! ## Counting finite descriptions -/

abbrev Description (n s : ℕ) := Bool × CountingGap.Small (n+(2*s+1)) s

def project (C : Circuit (n+m) t) (x : Bits n) : Bool :=
  decide (∃ w : Bits m, C.eval (Fin.append x w) = true)

@[simp] theorem project_eq (C : Circuit (n+m) t) (x : Bits n) :
    project C x = true ↔ accepts C x := by simp [project, accepts]

/-- The extra bit chooses between an existential projection and its complement. -/
def evaluate (d : Description n s) (x : Bits n) : Bool :=
  if d.1 then !project d.2.2 x else project d.2.2 x

theorem covered (C : Circuit (n+m) t) (ht : t ≤ s) (hs : 2 ≤ s) (b : Bool) :
    ∃ d : Description n s, evaluate d = fun x => if b then !project C x else project C x := by
  obtain ⟨u, hu, D, hd⟩ := normalize C ht hs
  refine ⟨(b, ⟨⟨u, Nat.lt_succ_of_le hu⟩, D⟩), ?_⟩
  funext x
  have he : project D x = project C x := Bool.eq_iff_iff.mpr (by simp [hd])
  simp [evaluate, he]

def budget (n : ℕ) : ℕ := (2 ^ n - 2) / (2*n+1)

theorem budget_spec (n : ℕ) (hn : 5 ≤ n) :
    2 ≤ budget n ∧ (2*n+1) * budget n + 1 < 2^n := by
  have hl : 2 * (2*n+1) + 2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 2*n+1)).mpr (by omega), ?_⟩
  have he : budget n * (2*n+1) ≤ 2^n-2 := Nat.div_mul_le_self _ _
  rw [mul_comm] at he
  omega

private theorem wires_fit (hn : 5 ≤ n) (hs : (2*n+1)*s+1 < 2^n) :
    n + (2*s+1) + s ≤ 2^n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have hk : k < 2^k := Nat.lt_two_pow_self
  have hsize : 6 * s ≤ (2 * (k+1) + 1) * s := Nat.mul_le_mul_right s (by omega)
  rw [pow_succ] at hs ⊢
  omega

/-- The estimate includes all gate counts up to s and both output polarities. -/
theorem card_le (hn : 5 ≤ n) (hs : (2*n+1)*s+1 < 2^n) :
    Fintype.card (Description n s) ≤ 2 ^ ((2*n+1)*s+1) := by
  have hw := wires_fit hn hs
  rw [Fintype.card_prod, Fintype.card_bool, pow_succ, Nat.mul_comm 2]
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (s+1), (2 ^ n) ^ (2*s) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Circuit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      calc
        _ = (n + (2*s+1) + i.val) ^ (2 * i.val) := by rw [pow_mul, sq]
        _ ≤ (2 ^ n) ^ (2 * i.val) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 ^ n) ^ (2 * s) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (s+1) * (2^n)^(2*s) := by simp
    _ ≤ 2^s * (2^n)^(2*s) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ ((2*n+1)*s) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem missed (hn : 5 ≤ n) :
    ∃ f : Signal n, ∀ d : Description n (budget n), evaluate d ≠ f := by
  by_contra! h
  have surj : Function.Surjective (evaluate (n := n) (s := budget n)) := h
  have hc := (Fintype.card_le_of_surjective _ surj).trans (card_le hn (budget_spec n hn).2)
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (budget_spec n hn).2).not_ge hc

/-! ## A single executable hard language -/

def avoids (n : ℕ) (f : Signal n) : Bool :=
  decide (∀ d : Description n (budget n), evaluate d ≠ f)

def hard (n : ℕ) : Signal n :=
  ((CountingGap.tables n).find? (avoids n)).getD (fun _ => false)

theorem hard_avoids (hn : 5 ≤ n) (d : Description n (budget n)) : evaluate d ≠ hard n := by
  obtain ⟨f, hf⟩ := missed hn
  have ha : avoids n f = true := decide_eq_true hf
  unfold hard
  cases he : (CountingGap.tables n).find? (avoids n) with
  | none => exact False.elim (List.find?_eq_none.mp he f (CountingGap.mem_tables n f) ha)
  | some g =>
    have hp : avoids n g = true := List.find?_some he
    unfold avoids at hp
    exact of_decide_eq_true hp d

/-- Both polarities are excluded. There is no restriction on m. -/
theorem hard_spec (hn : 5 ≤ n) (ht : t ≤ budget n) (C : Circuit (n+m) t) (b : Bool) :
    (fun x : Bits n => if b then !project C x else project C x) ≠ hard n := by
  obtain ⟨d, hd⟩ := covered C ht (budget_spec n hn).1 b
  rw [← hd]
  exact hard_avoids hn d

theorem no_projection (hn : 5 ≤ n) (ht : t ≤ budget n) (C : Circuit (n+m) t) :
    ¬ ∀ x : Bits n, hard n x = true ↔ accepts C x := by
  intro h
  apply hard_spec hn ht C false
  exact funext fun x => Bool.eq_iff_iff.mpr ((project_eq C x).trans (h x).symm)

theorem no_complement (hn : 5 ≤ n) (ht : t ≤ budget n) (C : Circuit (n+m) t) :
    ¬ ∀ x : Bits n, hard n x = true ↔ ¬ accepts C x := by
  intro h
  apply hard_spec hn ht C true
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [h x, ← Bool.not_eq_true]

def hardBit (x : Word) : Bool := hard x.length x.get

def language : Lang := {x | hardBit x = true}

instance : DecidablePred (· ∈ language) := fun x => inferInstanceAs (Decidable (hardBit x = true))

private theorem congr_hard (h : n = m) (x : Bits n) (y : Bits m)
    (e : ∀ i, x i = y (i.cast h)) : hard n x = hard m y := by
  subst m
  rw [show x = y from funext e]

@[simp] theorem word_iff (x : Bits n) : List.ofFn x ∈ language ↔ hard n x = true :=
  iff_of_eq (congrArg (· = true) (congr_hard List.length_ofFn _ _ (List.get_ofFn x)))

theorem finite_lower_bound (hn : 5 ≤ n) (ht : t ≤ budget n) (C : Circuit (n+m) t) :
    (¬ ∀ x : Bits n, List.ofFn x ∈ language ↔ accepts C x) ∧
    (¬ ∀ x : Bits n, List.ofFn x ∉ language ↔ accepts C x) := by
  constructor
  · exact fun h => no_projection hn ht C (fun x => (word_iff x).symm.trans (h x))
  · intro h
    apply no_complement hn ht C
    intro x
    rw [← word_iff, ← h, not_not]

theorem eventually_le_budget (p : Polynomial ℕ) : ∀ᶠ n in atTop, p.eval n ≤ budget n := by
  filter_upwards [CountingGap.polynomial_lt_pow (p * (2 * Polynomial.X + 1) + 1)] with n hn
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one] at hn
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2*n+1)).mpr (by omega)

theorem eventually_no_small_projections (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, ∀ m t : ℕ, t ≤ p.eval n → ∀ C : Circuit (n+m) t,
      (¬ ∀ x : Bits n, List.ofFn x ∈ language ↔ accepts C x) ∧
      (¬ ∀ x : Bits n, List.ofFn x ∉ language ↔ accepts C x) := by
  filter_upwards [eventually_ge_atTop 5, eventually_le_budget p] with n hn hp
  exact fun _ _ ht C => finite_lower_bound hn (ht.trans hp) C

end PvsNP.NondetCounting

namespace PvsNP
open Simulation

/-- Nonuniform polynomial-size circuits with existentially quantified inputs.
The number of witness bits is arbitrary. The normalization lemma bounds their
necessary number in terms of the gate count. -/
def HasPolyProjections (L : Lang) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, ∃ m s, s ≤ p.eval n ∧ ∃ C : Circuit (n+m) s,
    ∀ x, List.ofFn x ∈ L ↔ Projection.accepts C x

namespace NondetCounting
noncomputable section
open scoped Classical

variable {n m : ℕ} (V : Verifier) (B : ℕ)

private def input (z : Bits (n+m)) : Word :=
  List.ofFn fun i : Fin n => z (Fin.castAdd m i)

private def witness (z : Bits (n+m)) (i : Fin (m+1)) : Word :=
  List.ofFn fun j : Fin i.val => z (Fin.natAdd n (j.castLE (Nat.le_of_lt_succ i.isLt)))

/-- The existential bits contain one padded word. The circuit tests all possible
lengths to preserve the machine's behavior at end of witness. -/
private def anyLength (S : Finset (Fin (m+1))) : Signal (n+m) :=
  fun z => decide (∃ i ∈ S, V.AcceptsInTime (input z) (witness z i) B)

private theorem anyLength_cost (S : Finset (Fin (m+1))) :
    Cost (emptyCircuit (n+m)) (S.card * (3 * costBound V B + 5))
      (anyLength V B S) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold anyLength
    simpa using (avail_false (emptyCircuit (n+m))).free
  | @insert i S hi ih =>
    have h := bit_cost (C := emptyCircuit (n+m)) (y := input) (w := fun z => witness z i) V
      (fun D => presented_ofFn D (Fin.castAdd m : Fin n → _))
      (fun D => presented_ofFn D (fun j : Fin i.val =>
        Fin.natAdd n (j.castLE (Nat.le_of_lt_succ i.isLt)))) B
    have next := h.mux (cost_const (emptyCircuit (n+m)) true) ih
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    convert next.weaken (b := S.card * (3 * costBound V B + 5) +
      (3 * costBound V B + 5)) (by omega) using 1
    funext z
    apply Bool.eq_iff_iff.mpr
    cases e : bit V (input z) (witness z i) B <;> simp [anyLength, ← bit_spec, e]

private theorem anyLength_iff (x : Bits n) :
    (∃ w : Word, w.length ≤ m ∧ V.AcceptsInTime (List.ofFn x) w B) ↔
    ∃ z : Bits m, anyLength V B Finset.univ (Fin.append x z) = true := by
  simp only [anyLength, decide_eq_true_eq, Finset.mem_univ, true_and, input, Fin.append_left,
    witness, Fin.append_right]
  constructor
  · rintro ⟨w, hw, ha⟩
    obtain ⟨z, hz⟩ := available_witness hw w.get
    refine ⟨z, ⟨w.length, Nat.lt_succ_of_le hw⟩, ?_⟩
    have he : List.ofFn (fun j : Fin w.length => z (j.castLE hw)) = w := by
      rw [funext hz, List.ofFn_get]
    rw [← he] at ha
    exact ha
  · rintro ⟨z, i, hi⟩
    exact ⟨_, by rw [List.length_ofFn]; exact Nat.le_of_lt_succ i.isLt, hi⟩

theorem verifier_projection (n m : ℕ) :
    ∃ s ≤ (m+1) * (3 * costBound V B + 5) + 2, ∃ C : Circuit (n+m) s,
      ∀ x : Bits n, (∃ w : Word, w.length ≤ m ∧ V.AcceptsInTime (List.ofFn x) w B) ↔
        Projection.accepts C x := by
  obtain ⟨s, hs, C, hc⟩ := (anyLength_cost (n := n) (m := m) V B Finset.univ).realize
  refine ⟨s, by simpa using hs, C, fun x => ?_⟩
  rw [anyLength_iff]
  simp only [Projection.accepts, hc]

end
end NondetCounting

theorem InNP.hasPolyProjections {L : Lang} (h : InNP L) : HasPolyProjections L := by
  obtain ⟨V, p, q, hV⟩ := h
  refine ⟨(q+1) * (3 * sizePoly V p + 5) + 2, fun n => ?_⟩
  obtain ⟨s, hs, C, hc⟩ := NondetCounting.verifier_projection V (p.eval n) n (q.eval n)
  refine ⟨q.eval n, s, ?_, C, fun x => ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat, eval_sizePoly] using hs
  · rw [hV, List.length_ofFn]
    exact hc x

namespace NondetCounting
open Filter

theorem no_poly_projections :
    ¬ HasPolyProjections language ∧ ¬ HasPolyProjections languageᶜ := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨n, hn⟩ := (eventually_no_small_projections p).exists
    obtain ⟨m, t, ht, C, hc⟩ := hp n
    exact (hn m t ht C).1 hc
  · rintro ⟨p, hp⟩
    obtain ⟨n, hn⟩ := (eventually_no_small_projections p).exists
    obtain ⟨m, t, ht, C, hc⟩ := hp n
    exact (hn m t ht C).2 hc

/-- The counting language cannot be used as an NP language outside P. Even
its complement cannot be so used. -/
theorem outside : language ∉ NP ∪ coNP := by
  rintro (h | h)
  · exact no_poly_projections.1 (InNP.hasPolyProjections h)
  · exact no_poly_projections.2 (InNP.hasPolyProjections h)

end NondetCounting
end PvsNP
