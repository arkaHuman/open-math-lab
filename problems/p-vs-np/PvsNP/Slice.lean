import PvsNP.MonotoneUpper
import PvsNP.CircuitRoute

/-!
# Slice functions: monotone lower bounds that would separate P from NP

Lower bounds for monotone circuits (`Andreev.lean`) do not bound general circuits: negations
can help. For *slice functions* they do (Berkowitz). The `k`-th slice of a function `f` is

`slice k f x = (|x| > k) ∨ (|x| = k ∧ f x)`,

which is monotone whatever `f` is (`slice_monotone`).

* `mreach_thr`: the threshold functions `|x ∩ S| ≥ j`, `j ≤ m`, have a monotone circuit with
  `2 · m · |S|` gates.
* `slice_of_size`: if `f` has a circuit with `s` NAND gates, then its `k`-th slice has a
  *monotone* circuit with at most `2·s + (n+1)·2·(k+1)·n + 2` gates. On inputs with exactly
  `k` ones, the negation of the variable `i` equals the monotone threshold function "at least
  `k` ones outside `i`", so a circuit with negations is simulated by a monotone one.
* `size_lower_of_slice_lower`: so a monotone lower bound for a slice gives a lower bound for
  general circuits, up to the factor 2 and the additive polynomial.
* `separation_of_slice_lower_bound`: **if** some family in NP has slices that need
  superpolynomially many monotone gates, **then** some family is in NP and not in P (in the
  one-tape formalization of `CircuitRoute.lean`).

No such lower bound is known, and none is proved here: this is a conditional statement. The
known monotone lower bounds (Razborov's for clique, Andreev's in `Andreev.lean`) are not for
slice functions, and the approximation method is known not to apply to them directly.
-/

namespace PvsNP.Monotone

open Finset

set_option linter.unusedSectionVars false

section Reach

variable {V : Type} [Fintype V] [DecidableEq V]

/-- All functions in `F` are computed together by one monotone circuit with at most `t`
gates. -/
def MReach (t : ℕ) (F : Set (Finset V → Prop)) : Prop :=
  ∃ t' ≤ t, ∃ L, MProg t' L ∧ ∀ f ∈ F, f ∈ L

theorem MReach.mono {t t' : ℕ} {F F' : Set (Finset V → Prop)} (h : MReach t F) (ht : t ≤ t')
    (hF : F' ⊆ F) : MReach t' F' := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  exact ⟨t₀, h0.trans ht, L, hL, fun f hf => hm f (hF hf)⟩

theorem mreach_empty : MReach 0 (∅ : Set (Finset V → Prop)) :=
  ⟨0, le_rfl, [], MProg.nil, fun f hf => absurd hf (Set.notMem_empty f)⟩

theorem MReach.tt {t : ℕ} {F : Set (Finset V → Prop)} (h : MReach t F) :
    MReach t (insert (fun _ => True) F) := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  refine ⟨t₀, h0, _, MProg.tt hL, fun f hf => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons_of_mem _ (hm f hf)

theorem MReach.ff {t : ℕ} {F : Set (Finset V → Prop)} (h : MReach t F) :
    MReach t (insert (fun _ => False) F) := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  refine ⟨t₀, h0, _, MProg.ff hL, fun f hf => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons_of_mem _ (hm f hf)

theorem MReach.var {t : ℕ} {F : Set (Finset V → Prop)} (h : MReach t F) (i : V) :
    MReach t (insert (fun x => i ∈ x) F) := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  refine ⟨t₀, h0, _, MProg.var i hL, fun f hf => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons_of_mem _ (hm f hf)

theorem MReach.and {t : ℕ} {F : Set (Finset V → Prop)} (h : MReach t F)
    {g u : Finset V → Prop} (hg : g ∈ F) (hu : u ∈ F) :
    MReach (t + 1) (insert (fun x => g x ∧ u x) F) := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  refine ⟨t₀ + 1, Nat.succ_le_succ h0, _, MProg.and hL (hm g hg) (hm u hu), fun f hf => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons_of_mem _ (hm f hf)

theorem MReach.or {t : ℕ} {F : Set (Finset V → Prop)} (h : MReach t F)
    {g u : Finset V → Prop} (hg : g ∈ F) (hu : u ∈ F) :
    MReach (t + 1) (insert (fun x => g x ∨ u x) F) := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  refine ⟨t₀ + 1, Nat.succ_le_succ h0, _, MProg.or hL (hm g hg) (hm u hu), fun f hf => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons_of_mem _ (hm f hf)

theorem MReach.union {t t' : ℕ} {F F' : Set (Finset V → Prop)} (h : MReach t F)
    (h' : MReach t' F') : MReach (t + t') (F ∪ F') := by
  obtain ⟨t₀, h0, L, hL, hm⟩ := h
  obtain ⟨t₁, h1, L', hL', hm'⟩ := h'
  refine ⟨t₀ + t₁, Nat.add_le_add h0 h1, L ++ L', hL.append hL', fun f hf => ?_⟩
  rcases hf with hf | hf
  · exact List.mem_append_left _ (hm f hf)
  · exact List.mem_append_right _ (hm' f hf)

theorem MReach.biUnion {ι : Type} [DecidableEq ι] (I : Finset ι)
    (F : ι → Set (Finset V → Prop)) (c : ℕ) (h : ∀ i ∈ I, MReach c (F i)) :
    MReach (I.card * c) {f | ∃ i ∈ I, f ∈ F i} := by
  induction I using Finset.induction_on with
  | empty =>
    refine mreach_empty.mono (Nat.zero_le _) ?_
    rintro f ⟨i, hi, -⟩
    exact absurd hi (notMem_empty i)
  | insert a I ha ih =>
    have h1 := ih fun i hi => h i (mem_insert_of_mem hi)
    have h2 := h a (mem_insert_self a I)
    refine (h1.union h2).mono ?_ ?_
    · rw [card_insert_of_notMem ha]
      exact le_of_eq (by ring)
    · rintro f ⟨i, hi, hf⟩
      rcases mem_insert.mp hi with hia | hi
      · rw [hia] at hf
        exact Or.inr hf
      · exact Or.inl ⟨i, hi, hf⟩

theorem mprog_vars (l : List V) : MProg 0 (l.map fun i => fun x : Finset V => i ∈ x) := by
  induction l with
  | nil => exact MProg.nil
  | cons a l ih => exact MProg.var a ih

theorem mreach_vars : MReach 0 {f : Finset V → Prop | ∃ i, f = fun x => i ∈ x} := by
  refine ⟨0, le_rfl, _, mprog_vars (univ : Finset V).toList, ?_⟩
  rintro f ⟨i, rfl⟩
  exact List.mem_map.mpr ⟨i, mem_toList.mpr (mem_univ i), rfl⟩

/-! ## Threshold functions -/

/-- At least `j` elements of `S` are in the input. -/
def thr (S : Finset V) (j : ℕ) : Finset V → Prop := fun x => j ≤ (x ∩ S).card

theorem thr_zero (S : Finset V) : thr S 0 = fun _ => True :=
  funext fun _ => propext ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩

theorem thr_empty_succ (j : ℕ) : thr (∅ : Finset V) (j + 1) = fun _ => False := by
  funext x
  apply propext
  show j + 1 ≤ (x ∩ ∅).card ↔ False
  rw [inter_empty, card_empty]
  exact ⟨fun h => absurd h (Nat.not_succ_le_zero j), False.elim⟩

theorem thr_insert_succ {a : V} {S : Finset V} (ha : a ∉ S) (j : ℕ) :
    thr (insert a S) (j + 1) = fun x => thr S (j + 1) x ∨ (a ∈ x ∧ thr S j x) := by
  funext x
  apply propext
  show j + 1 ≤ (x ∩ insert a S).card ↔ (j + 1 ≤ (x ∩ S).card ∨ (a ∈ x ∧ j ≤ (x ∩ S).card))
  by_cases hax : a ∈ x
  · have h2 : a ∉ x ∩ S := fun h => ha (mem_inter.mp h).2
    rw [inter_insert_of_mem hax, card_insert_of_notMem h2]
    constructor
    · intro h
      exact Or.inr ⟨hax, Nat.le_of_succ_le_succ h⟩
    · rintro (h | ⟨-, h⟩)
      · exact h.trans (Nat.le_succ _)
      · exact Nat.succ_le_succ h
  · rw [inter_insert_of_notMem hax]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hax

/-- The thresholds `thr S j` with `j ≤ m`. -/
def thrSet (S : Finset V) (m : ℕ) : Set (Finset V → Prop) := {f | ∃ j ≤ m, f = thr S j}

theorem mreach_thr_step {a : V} {S : Finset V} (ha : a ∉ S) (m : ℕ) {t : ℕ}
    {F : Set (Finset V → Prop)} (h : MReach t F) (hvar : (fun x : Finset V => a ∈ x) ∈ F)
    (hF : thrSet S m ⊆ F) :
    ∀ J ≤ m, ∃ F', F ⊆ F' ∧ MReach (t + 2 * J) F' ∧ ∀ j ≤ J, thr (insert a S) j ∈ F' := by
  intro J
  induction J with
  | zero =>
    intro _
    refine ⟨F, subset_rfl, h, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [thr_zero]
    have h0 : thr S 0 ∈ F := hF ⟨0, Nat.zero_le _, rfl⟩
    rwa [thr_zero] at h0
  | succ J ih =>
    intro hJ
    obtain ⟨F', hFF', hreach, hmem⟩ := ih (Nat.le_of_succ_le hJ)
    have h1 := hreach.and (hFF' hvar) (hFF' (hF ⟨J, Nat.le_of_succ_le hJ, rfl⟩))
    have h2 := h1.or (g := thr S (J + 1)) (u := fun x => a ∈ x ∧ thr S J x)
      (Set.mem_insert_of_mem _ (hFF' (hF ⟨J + 1, hJ, rfl⟩))) (Set.mem_insert _ _)
    refine ⟨_, fun f hf => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hFF' hf)),
      h2.mono (by omega) subset_rfl, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (J + 1) with hlt | hge
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hmem j (Nat.lt_succ_iff.mp hlt)))
    · obtain rfl : j = J + 1 := le_antisymm hj hge
      rw [thr_insert_succ ha J]
      exact Set.mem_insert _ _

/-- **Thresholds have small monotone circuits.** -/
theorem mreach_thr (m : ℕ) (S : Finset V) : MReach (2 * m * S.card) (thrSet S m) := by
  induction S using Finset.induction_on with
  | empty =>
    have h := ((mreach_empty (V := V)).tt).ff
    refine h.mono (Nat.zero_le _) ?_
    rintro f ⟨j, -, rfl⟩
    cases j with
    | zero =>
      rw [thr_zero]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    | succ j =>
      rw [thr_empty_succ]
      exact Set.mem_insert _ _
  | insert a S ha ih =>
    have h1 := ih.var a
    obtain ⟨F', -, hreach, hmem⟩ := mreach_thr_step ha m h1 (Set.mem_insert _ _)
      (fun f hf => Set.mem_insert_of_mem _ hf) m le_rfl
    refine hreach.mono ?_ ?_
    · rw [card_insert_of_notMem ha]
      exact le_of_eq (by ring)
    · rintro f ⟨j, hj, rfl⟩
      exact hmem j hj

/-! ## Slices -/

/-- The `k`-th slice of `f`: true above level `k`, false below, and equal to `f` on the
inputs with exactly `k` ones. -/
def slice (k : ℕ) (f : Finset V → Prop) : Finset V → Prop :=
  fun x => k < x.card ∨ (x.card = k ∧ f x)

/-- Every slice function is monotone. -/
theorem slice_monotone (k : ℕ) (f : Finset V → Prop) (x y : Finset V) (hxy : x ⊆ y)
    (hx : slice k f x) : slice k f y := by
  have hc := card_le_card hxy
  rcases hx with hx | ⟨hx, hfx⟩
  · exact Or.inl (lt_of_lt_of_le hx hc)
  · rcases Nat.lt_or_ge k y.card with hlt | hge
    · exact Or.inl hlt
    · have he : x = y := eq_of_subset_of_card_le hxy (by omega)
      rw [← he]
      exact Or.inr ⟨hx, hfx⟩

theorem slice_eq_of_card (k : ℕ) (f : Finset V → Prop) (x : Finset V) (hx : x.card = k) :
    slice k f x ↔ f x :=
  ⟨fun h => h.elim (fun h => absurd h (by omega)) fun h => h.2, fun h => Or.inr ⟨hx, h⟩⟩

end Reach

/-! ## From circuits with negations to monotone circuits, on a slice -/

section Dual

open PvsNP.Gates

variable {n : ℕ}

/-- A Boolean function of `n` bits, as a function of the set of ones. -/
def asSet (f : BFun (Fin n)) : Finset (Fin n) → Prop :=
  fun x => f (fun i => decide (i ∈ x)) = true

/-- The sets whose thresholds are needed: everything, and everything but one point. -/
def thrSets (n : ℕ) : Finset (Finset (Fin n)) :=
  insert univ (univ.image fun i : Fin n => univ.erase i)

theorem card_thrSets_le (n : ℕ) : (thrSets n).card ≤ n + 1 := by
  unfold thrSets
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin]))

/-- The wires available for free or built once: inputs, constants and thresholds. -/
def baseSet (n k : ℕ) : Set (Finset (Fin n) → Prop) :=
  {f | (∃ i, f = fun x => i ∈ x) ∨ f = (fun _ => True) ∨ f = (fun _ => False) ∨
    ∃ S ∈ thrSets n, ∃ j ≤ k + 1, f = thr S j}

theorem mreach_base (n k : ℕ) : MReach ((n + 1) * (2 * (k + 1) * n)) (baseSet n k) := by
  have h1 : MReach ((thrSets n).card * (2 * (k + 1) * n))
      {f | ∃ S ∈ thrSets n, f ∈ thrSet S (k + 1)} :=
    MReach.biUnion (thrSets n) (fun S => thrSet S (k + 1)) _ fun S _ =>
      (mreach_thr (k + 1) S).mono (Nat.mul_le_mul_left _ (by
        have := card_le_univ S
        rwa [Fintype.card_fin] at this)) subset_rfl
  have h2 := ((h1.union (mreach_vars (V := Fin n))).tt).ff
  refine h2.mono ?_ ?_
  · rw [Nat.add_zero]
    exact Nat.mul_le_mul_right _ (card_thrSets_le n)
  · rintro f (⟨i, rfl⟩ | rfl | rfl | ⟨S, hS, j, hj, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ⟨S, hS, j, hj, rfl⟩))

/-- Both `h` and its negation are available in `F`, as far as inputs with `k` ones go. -/
def Rail (k : ℕ) (F : Set (Finset (Fin n) → Prop)) (h : BFun (Fin n)) : Prop :=
  ∃ p ∈ F, ∃ q ∈ F, ∀ x : Finset (Fin n), x.card = k →
    (p x ↔ asSet h x) ∧ (q x ↔ ¬ asSet h x)

theorem Rail.mono {k : ℕ} {F F' : Set (Finset (Fin n) → Prop)} {h : BFun (Fin n)}
    (hr : Rail k F h) (hF : F ⊆ F') : Rail k F' h := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hr
  exact ⟨p, hF hp, q, hF hq, hpq⟩

/-- On inputs with `k` ones, "`i` is not in the input" is a threshold function. -/
theorem thr_erase_iff (k : ℕ) (i : Fin n) (x : Finset (Fin n)) (hx : x.card = k) :
    thr (univ.erase i) k x ↔ i ∉ x := by
  have he : x ∩ univ.erase i = x.erase i := by
    ext y
    simp [and_comm]
  show k ≤ (x ∩ univ.erase i).card ↔ i ∉ x
  rw [he]
  by_cases hi : i ∈ x
  · have hpos : 0 < x.card := card_pos.mpr ⟨i, hi⟩
    rw [card_erase_of_mem hi]
    constructor
    · intro h
      omega
    · intro h
      exact absurd hi h
  · rw [erase_eq_of_notMem hi]
    exact ⟨fun _ => hi, fun _ => le_of_eq hx.symm⟩

theorem rail_free (k : ℕ) {h : BFun (Fin n)} (hh : Free h) : Rail k (baseSet n k) h := by
  rcases hh with ⟨i, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨fun x => i ∈ x, Or.inl ⟨i, rfl⟩, thr (univ.erase i) k,
      Or.inr (Or.inr (Or.inr ⟨univ.erase i, ?_, k, Nat.le_succ k, rfl⟩)), fun x hx => ?_⟩
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    · have ha : asSet (fun y : Fin n → Bool => y i) x ↔ i ∈ x := by
        show decide (i ∈ x) = true ↔ i ∈ x
        exact decide_eq_true_iff
      exact ⟨ha.symm, by rw [ha]; exact thr_erase_iff k i x hx⟩
  · cases c
    · refine ⟨fun _ => False, Or.inr (Or.inr (Or.inl rfl)), fun _ => True,
        Or.inr (Or.inl rfl), fun x _ => ?_⟩
      have ha : ¬ asSet (fun _ : Fin n → Bool => false) x := by
        show ¬ (false = true)
        exact Bool.false_ne_true
      exact ⟨⟨False.elim, fun h => ha h⟩, ⟨fun _ => ha, fun _ => trivial⟩⟩
    · refine ⟨fun _ => True, Or.inr (Or.inl rfl), fun _ => False,
        Or.inr (Or.inr (Or.inl rfl)), fun x _ => ?_⟩
      have ha : asSet (fun _ : Fin n → Bool => true) x := by
        show true = true
        rfl
      exact ⟨⟨fun _ => ha, fun _ => trivial⟩, ⟨False.elim, fun h => h ha⟩⟩

theorem asSet_nand (a b : BFun (Fin n)) (x : Finset (Fin n)) :
    asSet (nand a b) x ↔ ¬ (asSet a x ∧ asSet b x) := by
  show (!(a (fun i => decide (i ∈ x)) && b (fun i => decide (i ∈ x)))) = true ↔
    ¬ (a (fun i => decide (i ∈ x)) = true ∧ b (fun i => decide (i ∈ x)) = true)
  cases a (fun i => decide (i ∈ x)) <;> cases b (fun i => decide (i ∈ x)) <;> simp

/-- **Dual-rail simulation.** Every gate of a NAND circuit, and its negation, are computed
on the `k`-th slice by a monotone circuit with two gates per NAND gate, given the base. -/
theorem rails_of_prog (k : ℕ) {L : List (BFun (Fin n))} (hL : Prog L) {t₀ : ℕ}
    (h0 : MReach t₀ (baseSet n k)) :
    ∃ F, baseSet n k ⊆ F ∧ MReach (t₀ + 2 * L.length) F ∧ ∀ h ∈ L, Rail k F h := by
  induction hL with
  | nil => exact ⟨baseSet n k, subset_rfl, h0, fun h hh => absurd hh List.not_mem_nil⟩
  | @snoc L a b _ ha hb ih =>
    obtain ⟨F, hF, hreach, hrail⟩ := ih
    have railOf : ∀ u, Avail L u → Rail k F u := fun u hu =>
      hu.elim (hrail u) fun hfree => (rail_free k hfree).mono hF
    obtain ⟨pa, hpa, qa, hqa, ha'⟩ := railOf a ha
    obtain ⟨pb, hpb, qb, hqb, hb'⟩ := railOf b hb
    have h1 := hreach.or hqa hqb
    have h2 := h1.and (Set.mem_insert_of_mem _ hpa) (Set.mem_insert_of_mem _ hpb)
    refine ⟨_, fun f hf => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hF hf)),
      h2.mono ?_ subset_rfl, ?_⟩
    · rw [List.length_append, List.length_singleton]
      omega
    · intro h hh
      rcases List.mem_append.mp hh with hh | hh
      · exact (hrail h hh).mono fun f hf => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf)
      · rw [List.mem_singleton] at hh
        subst hh
        refine ⟨fun x => qa x ∨ qb x, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          fun x => pa x ∧ pb x, Set.mem_insert _ _, fun x hx => ?_⟩
        obtain ⟨a1, a2⟩ := ha' x hx
        obtain ⟨b1, b2⟩ := hb' x hx
        constructor
        · show (qa x ∨ qb x) ↔ asSet (nand a b) x
          rw [asSet_nand, a2, b2]
          tauto
        · show (pa x ∧ pb x) ↔ ¬ asSet (nand a b) x
          rw [asSet_nand, a1, b1]
          tauto

/-- **Berkowitz's theorem.** If `f` has a circuit with `s` NAND gates, its `k`-th slice has
a monotone circuit with at most `2 * s + (n + 1) * (2 * (k + 1) * n) + 2` gates. -/
theorem slice_of_size (f : BFun (Fin n)) (s k : ℕ) (h : Size f s) :
    ∃ (t : ℕ) (L : List (Finset (Fin n) → Prop)), MProg t L ∧ slice k (asSet f) ∈ L ∧
      t ≤ 2 * s + (n + 1) * (2 * (k + 1) * n) + 2 := by
  obtain ⟨L, hL, hlen, hf⟩ := h
  obtain ⟨F, hF, hreach, hrail⟩ := rails_of_prog k hL (mreach_base n k)
  have hrf : Rail k F f := hf.elim (hrail f) fun hfree => (rail_free k hfree).mono hF
  obtain ⟨p, hp, _, _, hpq⟩ := hrf
  have hk : thr (univ : Finset (Fin n)) k ∈ F :=
    hF (Or.inr (Or.inr (Or.inr ⟨univ, mem_insert_self _ _, k, Nat.le_succ k, rfl⟩)))
  have hk1 : thr (univ : Finset (Fin n)) (k + 1) ∈ F :=
    hF (Or.inr (Or.inr (Or.inr ⟨univ, mem_insert_self _ _, k + 1, le_rfl, rfl⟩)))
  have h1 := hreach.and hp hk
  have h2 := h1.or (g := fun x => p x ∧ thr univ k x) (u := thr univ (k + 1))
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hk1)
  obtain ⟨t', ht', L', hL', hmem⟩ := h2
  refine ⟨t', L', hL', ?_, ?_⟩
  · have he : slice k (asSet f) =
        fun x => (fun x => p x ∧ thr univ k x) x ∨ thr univ (k + 1) x := by
      funext x
      apply propext
      show (k < x.card ∨ (x.card = k ∧ asSet f x)) ↔
        ((p x ∧ k ≤ (x ∩ univ).card) ∨ k + 1 ≤ (x ∩ univ).card)
      rw [inter_univ]
      constructor
      · rintro (h | ⟨h, hfx⟩)
        · exact Or.inr h
        · exact Or.inl ⟨((hpq x h).1).mpr hfx, le_of_eq h.symm⟩
      · rintro (⟨hpx, hle⟩ | h)
        · rcases Nat.lt_or_eq_of_le hle with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.symm, ((hpq x h.symm).1).mp hpx⟩
        · exact Or.inl h
    rw [he]
    exact hmem _ (Set.mem_insert _ _)
  · obtain ⟨N, hN⟩ : ∃ N, N = (n + 1) * (2 * (k + 1) * n) := ⟨_, rfl⟩
    rw [← hN] at ht' ⊢
    omega

/-- A monotone lower bound for a slice of `f` is a lower bound for circuits for `f`. -/
theorem size_lower_of_slice_lower (f : BFun (Fin n)) (k T : ℕ)
    (hT : ∀ t L, MProg t L → slice k (asSet f) ∈ L → T ≤ t) (s : ℕ) (h : Size f s) :
    T ≤ 2 * s + (n + 1) * (2 * (k + 1) * n) + 2 := by
  obtain ⟨t, L, hL, hmem, ht⟩ := slice_of_size f s k h
  exact (hT t L hL hmem).trans ht

end Dual

/-! ## The conditional separation -/

open PvsNP.OneTape in
/-- **A route to P ≠ NP through monotone circuits.** If a family in NP has slices that need
superpolynomially many monotone gates, then some family is in NP and not in P. The
hypothesis `hard` is not known to hold for any family in NP. -/
theorem separation_of_slice_lower_bound {g : Family} (hNP : InNP g)
    (hard : ∀ k c : ℕ, ∃ n, ∃ j ≤ n, ∀ t L, MProg t L → slice j (asSet (g n)) ∈ L →
      c * n ^ k + c < t) :
    ∃ g, InNP g ∧ ¬ InP g := by
  refine separation_of_circuit_lower_bound hNP ?_
  rintro ⟨k, c, hsize⟩
  obtain ⟨n, j, hj, hlow⟩ := hard (k + 3) (4 * c + 16)
  obtain ⟨t, L, hL, hmem, ht⟩ := slice_of_size (g n) (c * n ^ k + c) j (hsize n)
  have h := hlow t L hL hmem
  have hQ : n ^ k ≤ n ^ (k + 3) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · calc 0 ^ k ≤ 1 ^ k := Nat.pow_le_pow_left (Nat.zero_le 1) k
        _ = 1 := Nat.one_pow k
        _ ≤ 0 ^ (k + 3) + 1 := Nat.le_add_left _ _
    · exact (Nat.pow_le_pow_right hn (Nat.le_add_right k 3)).trans (Nat.le_succ _)
  have hB : (n + 1) * (2 * (j + 1) * n) ≤ 8 * n ^ (k + 3) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : n + 1 ≤ 2 * n := by omega
      have h2 : j + 1 ≤ 2 * n := by omega
      have h3 : n ^ 3 ≤ n ^ (k + 3) := Nat.pow_le_pow_right hn (Nat.le_add_left 3 k)
      calc (n + 1) * (2 * (j + 1) * n) ≤ (2 * n) * (2 * (2 * n) * n) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) le_rfl)
        _ = 8 * n ^ 3 := by ring
        _ ≤ 8 * n ^ (k + 3) := Nat.mul_le_mul_left 8 h3
  have hcQ : c * n ^ k ≤ c * n ^ (k + 3) + c := by
    calc c * n ^ k ≤ c * (n ^ (k + 3) + 1) := Nat.mul_le_mul_left c hQ
      _ = c * n ^ (k + 3) + c := by ring
  obtain ⟨P, hP⟩ : ∃ P, P = n ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = n ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = (n + 1) * (2 * (j + 1) * n) := ⟨_, rfl⟩
  rw [← hP, ← hQ'] at hcQ
  rw [← hP, ← hB'] at hB
  rw [← hP] at h
  rw [← hQ', ← hB'] at ht
  nlinarith [hcQ, hB, h, ht]

end PvsNP.Monotone
