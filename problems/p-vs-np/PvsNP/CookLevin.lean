import PvsNP.Tableau
import PvsNP.CSP

/-!
# The Cook–Levin formula

For a one-tape machine `M`, a time bound `T`, and for every tape cell `i` a set `Init i` of
symbols allowed there at the start (one symbol for a cell holding the input, several for a
cell holding a witness), `cookLevin M code Init T` is an explicit CNF such that

* `cook_levin`: it is satisfiable if and only if some start tape allowed by `Init` makes `M`
  halt in an accepting state within `T` steps;
* `cookLevin_width`: every clause has at most `4 * b` literals, where `b` is the number of
  bits used to write a cell (a constant of the machine);
* `cookLevin_length`: it has at most `(T + 1) * (2 T + 3) * 2 ^ (4 b)` clauses.

The formula has one group of clauses for every cell of the `(T + 1) × (2 T + 3)` tableau.
The group for a cell of the first row depends only on `Init` at that cell; all other groups
depend only on the machine. So an input enters the formula only through the first row.

What is not formalized: that a Turing machine can write this formula down in polynomial
time. That is what is still missing for "SAT is NP-complete" in the sense of `Basic.lean`.
-/

namespace PvsNP.OneTape

open PvsNP.SAT

variable {Q Γ : Type} (M : Machine Q Γ)

/-- `M`, started on the tape `τ`, halts in an accepting state within `T` steps. -/
def Accepts (τ : ℤ → Γ) (T : ℕ) : Prop :=
  ∃ t f, t ≤ T ∧ cfgAt M ⟨M.start, 0, τ⟩ t = some f ∧ step M f = none ∧ M.acc f.q = true

/-- A cell of the last row is fine: if the head is there, it is halted and accepting. -/
def Final (c : Cell Q Γ) : Prop := ∀ q, c.2 = some q → M.acc q = true ∧ M.δ q c.1 = none

/-- The rule for the cell in row `t`, column `i`, given the three cells above it. The first
row is the start configuration; the two border columns never change. -/
def cellRule (Init : ℤ → Set Γ) (T : ℕ) :
    ℕ → ℤ → Cell Q Γ → Cell Q Γ → Cell Q Γ → Cell Q Γ → Prop
  | 0, i, own, _, _, _ => own.1 ∈ Init i ∧ own.2 = (if i = 0 then some M.start else none)
  | _ + 1, i, own, l, m, r =>
    if i = -(T : ℤ) - 1 ∨ i = T + 1 then own = m else own = loc M l m r

/-- The cell in row `t`, column `i` of the table obeys its rule. -/
def CellOK (Init : ℤ → Set Γ) (T : ℕ) (tab : ℕ → ℤ → Cell Q Γ) (t : ℕ) (i : ℤ) : Prop :=
  cellRule M Init T t i (tab t i) (tab (t - 1) (i - 1)) (tab (t - 1) i) (tab (t - 1) (i + 1)) ∧
    (t = T → Final M (tab t i))

variable {M}

theorem cellOK_zero {Init : ℤ → Set Γ} {T : ℕ} {tab : ℕ → ℤ → Cell Q Γ} {i : ℤ} :
    CellOK M Init T tab 0 i ↔
      ((tab 0 i).1 ∈ Init i ∧ (tab 0 i).2 = (if i = 0 then some M.start else none)) ∧
        (0 = T → Final M (tab 0 i)) := Iff.rfl

theorem cellOK_succ {Init : ℤ → Set Γ} {T : ℕ} {tab : ℕ → ℤ → Cell Q Γ} {t : ℕ} {i : ℤ} :
    CellOK M Init T tab (t + 1) i ↔
      (if i = -(T : ℤ) - 1 ∨ i = T + 1 then tab (t + 1) i = tab t i
        else tab (t + 1) i = loc M (tab t (i - 1)) (tab t i) (tab t (i + 1))) ∧
        (t + 1 = T → Final M (tab (t + 1) i)) := Iff.rfl

variable (M)

/-- Cells further away than the number of steps made are untouched. -/
theorem enc_pad_far (τ : ℤ → Γ) (t : ℕ) (i : ℤ) (hi : i ≤ -(t : ℤ) - 1 ∨ (t : ℤ) + 1 ≤ i) :
    enc (pad M ⟨M.start, 0, τ⟩ t) i = (τ i, none) := by
  have hp := pad_pos M ⟨M.start, 0, τ⟩ t
  simp only [zero_sub, zero_add] at hp
  have htape := pad_tape M ⟨M.start, 0, τ⟩ t i (by
    simp only [zero_sub, zero_add]
    omega)
  have hne : i ≠ (pad M ⟨M.start, 0, τ⟩ t).pos := by omega
  simp [enc, htape, hne]

/-- The table of an accepting run obeys all the rules. -/
theorem cellOK_run (Init : ℤ → Set Γ) (τ : ℤ → Γ) (hτ : ∀ i, τ i ∈ Init i) (T : ℕ)
    (tab : ℕ → ℤ → Cell Q Γ) (htab : ∀ t i, tab t i = enc (pad M ⟨M.start, 0, τ⟩ t) i)
    (hhalt : step M (pad M ⟨M.start, 0, τ⟩ T) = none)
    (hacc : M.acc (pad M ⟨M.start, 0, τ⟩ T).q = true) :
    ∀ t ≤ T, ∀ i, InWin T i → CellOK M Init T tab t i := by
  intro t ht i hi
  have hfinal : t = T → Final M (tab t i) := by
    rintro rfl q hq
    rw [htab] at hq
    rw [htab]
    by_cases hpos : i = (pad M ⟨M.start, 0, τ⟩ t).pos
    · subst hpos
      have hq' : (pad M ⟨M.start, 0, τ⟩ t).q = q := by simpa [enc] using hq
      rw [← hq']
      refine ⟨hacc, ?_⟩
      simp only [enc]
      simpa [step] using hhalt
    · simp [enc, hpos] at hq
  cases t with
  | zero =>
    refine cellOK_zero.mpr ⟨⟨?_, ?_⟩, hfinal⟩
    · rw [htab]
      exact hτ i
    · rw [htab]
      rfl
  | succ t =>
    refine cellOK_succ.mpr ⟨?_, hfinal⟩
    have htT : (t : ℤ) + 1 ≤ T := by exact_mod_cast ht
    obtain ⟨hi1, hi2⟩ := hi
    split_ifs with hb
    · rw [htab, htab, enc_pad_far M τ (t + 1) i (by push_cast; omega),
        enc_pad_far M τ t i (by omega)]
    · simp only [htab]
      rw [loc_enc]
      rfl

/-- A table that obeys all the rules is the table of the run. -/
theorem rows_of_cellOK (Init : ℤ → Set Γ) (T : ℕ) (tab : ℕ → ℤ → Cell Q Γ) (τ : ℤ → Γ)
    (hτ0 : ∀ i, InWin T i → τ i = (tab 0 i).1)
    (h : ∀ t ≤ T, ∀ i, InWin T i → CellOK M Init T tab t i) :
    ∀ t ≤ T, ∀ i, InWin T i → tab t i = enc (pad M ⟨M.start, 0, τ⟩ t) i := by
  intro t
  induction t with
  | zero =>
    intro _ i hi
    obtain ⟨⟨-, h2⟩, -⟩ := cellOK_zero.mp (h 0 (Nat.zero_le _) i hi)
    refine Prod.ext ?_ ?_
    · exact (hτ0 i hi).symm
    · rw [h2]
      rfl
  | succ t ih =>
    intro ht i hi
    have hrule := (cellOK_succ.mp (h (t + 1) ht i hi)).1
    have htT : (t : ℤ) + 1 ≤ T := by exact_mod_cast ht
    obtain ⟨hi1, hi2⟩ := hi
    split_ifs at hrule with hb
    · rw [hrule, ih (by omega) i ⟨hi1, hi2⟩, enc_pad_far M τ (t + 1) i (by push_cast; omega),
        enc_pad_far M τ t i (by omega)]
    · rw [hrule, ih (by omega) (i - 1) ⟨by omega, by omega⟩, ih (by omega) i ⟨hi1, hi2⟩,
        ih (by omega) (i + 1) ⟨by omega, by omega⟩, loc_enc]
      rfl

/-- **Acceptance is a system of local rules**, one for each cell of the table. -/
theorem grid_iff (Init : ℤ → Set Γ) (hInit : ∀ i, (Init i).Nonempty) (T : ℕ) :
    (∃ τ, (∀ i, τ i ∈ Init i) ∧ Accepts M τ T) ↔
      ∃ tab : ℕ → ℤ → Cell Q Γ, ∀ t ≤ T, ∀ i, InWin T i → CellOK M Init T tab t i := by
  classical
  constructor
  · rintro ⟨τ, hτ, t, f, ht, hf, hhalt, hacc⟩
    have hpadT : pad M ⟨M.start, 0, τ⟩ T = f := by
      have h1 := pad_of_cfgAt M _ t f hf
      have h2 := pad_halted M _ f t h1 hhalt (T - t)
      rwa [show t + (T - t) = T by omega] at h2
    exact ⟨fun t i => enc (pad M ⟨M.start, 0, τ⟩ t) i,
      cellOK_run M Init τ hτ T _ (fun _ _ => rfl) (by rw [hpadT]; exact hhalt)
        (by rw [hpadT]; exact hacc)⟩
  · rintro ⟨tab, h⟩
    obtain ⟨τ, hτ0, hτ1⟩ : ∃ τ : ℤ → Γ, (∀ i, InWin T i → τ i = (tab 0 i).1) ∧
        ∀ i, τ i ∈ Init i := by
      refine ⟨fun i => if InWin T i then (tab 0 i).1 else (hInit i).some,
        fun i hi => by simp only [hi, ↓reduceIte], fun i => ?_⟩
      by_cases hi : InWin T i
      · simp only [hi, ↓reduceIte]
        exact (cellOK_zero.mp (h 0 (Nat.zero_le _) i hi)).1.1
      · simp only [hi, ↓reduceIte]
        exact (hInit i).some_mem
    have hrows := rows_of_cellOK M Init T tab τ hτ0 h
    have hp := pad_pos M ⟨M.start, 0, τ⟩ T
    simp only [zero_sub, zero_add] at hp
    have hwin : InWin T (pad M ⟨M.start, 0, τ⟩ T).pos := ⟨by omega, by omega⟩
    have hfin := (h T (le_refl _) _ hwin).2 rfl (pad M ⟨M.start, 0, τ⟩ T).q (by
      rw [hrows T (le_refl _) _ hwin]
      simp [enc])
    rw [hrows T (le_refl _) _ hwin] at hfin
    have hhalt : step M (pad M ⟨M.start, 0, τ⟩ T) = none := by
      have h2 := hfin.2
      simp only [enc] at h2
      simp [step, h2]
    obtain ⟨s, hs, hcfg, -⟩ := cfgAt_of_pad M ⟨M.start, 0, τ⟩ T
    exact ⟨τ, hτ1, s, _, hs, hcfg, hhalt, hfin.1⟩

/-! ## The constraints and the formula -/

/-- The rule of one cell, as a constraint on four cells. -/
def cellC (Init : ℤ → Set Γ) (T t : ℕ) (i : ℤ) : Constraint (ℕ × ℤ) (Cell Q Γ) where
  k := 4
  vars := ![(t, i), (t - 1, i - 1), (t - 1, i), (t - 1, i + 1)]
  rel := fun v => cellRule M Init T t i (v 0) (v 1) (v 2) (v 3) ∧ (t = T → Final M (v 0))

theorem cellC_holds (Init : ℤ → Set Γ) (T t : ℕ) (i : ℤ) (s : ℕ × ℤ → Cell Q Γ) :
    (cellC M Init T t i).Holds s ↔ CellOK M Init T (fun t i => s (t, i)) t i := Iff.rfl

/-- The columns of the table. -/
def window (T : ℕ) : List ℤ := (List.range (2 * T + 3)).map fun j : ℕ => (j : ℤ) - (T + 1)

theorem mem_window {T : ℕ} {i : ℤ} : i ∈ window T ↔ InWin T i := by
  unfold window InWin
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(i + (T + 1)).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- All the constraints: one for each cell. -/
def grid (Init : ℤ → Set Γ) (T : ℕ) : List (Constraint (ℕ × ℤ) (Cell Q Γ)) :=
  (List.range (T + 1)).flatMap fun t => (window T).map fun i => cellC M Init T t i

theorem mem_grid {Init : ℤ → Set Γ} {T : ℕ} {c : Constraint (ℕ × ℤ) (Cell Q Γ)} :
    c ∈ grid M Init T ↔ ∃ t ≤ T, ∃ i, InWin T i ∧ c = cellC M Init T t i := by
  unfold grid
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, mem_window]
  constructor
  · rintro ⟨t, ht, i, hi, rfl⟩
    exact ⟨t, by omega, i, hi, rfl⟩
  · rintro ⟨t, ht, i, hi, rfl⟩
    exact ⟨t, by omega, i, hi, rfl⟩

theorem length_grid_le (Init : ℤ → Set Γ) (T : ℕ) :
    (grid M Init T).length ≤ (T + 1) * (2 * T + 3) := by
  unfold grid
  have h := length_flatMap_le (List.range (T + 1))
    (fun t => (window T).map fun i => cellC M Init T t i) (2 * T + 3)
    (fun t _ => by simp [window])
  simpa using h

theorem grid_holds (Init : ℤ → Set Γ) (T : ℕ) (s : ℕ × ℤ → Cell Q Γ) :
    (∀ c ∈ grid M Init T, c.Holds s) ↔
      ∀ t ≤ T, ∀ i, InWin T i → CellOK M Init T (fun t i => s (t, i)) t i := by
  constructor
  · intro h t ht i hi
    exact (cellC_holds M Init T t i s).mp (h _ ((mem_grid M).mpr ⟨t, ht, i, hi, rfl⟩))
  · intro h c hc
    obtain ⟨t, ht, i, hi, rfl⟩ := (mem_grid M).mp hc
    exact (cellC_holds M Init T t i s).mpr (h t ht i hi)

/-- **The Cook–Levin formula**: the rules of all cells, with every cell written in `b` bits. -/
noncomputable def cookLevin {b : ℕ} (code : Cell Q Γ → Fin b → Bool) (Init : ℤ → Set Γ)
    (T : ℕ) : CNF ((ℕ × ℤ) × Fin b) :=
  toCNF code (grid M Init T)

/-- **Cook–Levin, combinatorial form.** The formula is satisfiable exactly when some allowed
start tape is accepted within `T` steps. -/
theorem cook_levin {b : ℕ} (code : Cell Q Γ → Fin b → Bool) (hcode : Function.Injective code)
    (Init : ℤ → Set Γ) (hInit : ∀ i, (Init i).Nonempty) (T : ℕ) :
    Satisfiable (cookLevin M code Init T) ↔ ∃ τ, (∀ i, τ i ∈ Init i) ∧ Accepts M τ T := by
  have : Nonempty (Cell Q Γ) := ⟨(M.blank, none)⟩
  unfold cookLevin
  rw [satisfiable_toCNF code hcode, grid_iff M Init hInit T]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨fun t i => s (t, i), (grid_holds M Init T s).mp hs⟩
  · rintro ⟨tab, htab⟩
    exact ⟨fun u => tab u.1 u.2, (grid_holds M Init T _).mpr htab⟩

theorem cookLevin_width {b : ℕ} (code : Cell Q Γ → Fin b → Bool) (Init : ℤ → Set Γ) (T : ℕ) :
    ∀ cl ∈ cookLevin M code Init T, cl.length ≤ 4 * b := by
  unfold cookLevin
  refine width_toCNF code _ 4 fun c hc => ?_
  obtain ⟨t, -, i, -, rfl⟩ := (mem_grid M).mp hc
  exact le_refl _

theorem cookLevin_length {b : ℕ} (code : Cell Q Γ → Fin b → Bool) (Init : ℤ → Set Γ) (T : ℕ) :
    (cookLevin M code Init T).length ≤ (T + 1) * (2 * T + 3) * 2 ^ (4 * b) := by
  unfold cookLevin
  refine (length_toCNF_le code _ 4 fun c hc => ?_).trans
    (Nat.mul_le_mul_right _ (length_grid_le M Init T))
  obtain ⟨t, -, i, -, rfl⟩ := (mem_grid M).mp hc
  exact le_refl _

/-- Only the first row of constraints depends on the allowed start symbols. -/
theorem cellC_succ_indep (Init Init' : ℤ → Set Γ) (T t : ℕ) (i : ℤ) :
    cellC M Init T (t + 1) i = cellC M Init' T (t + 1) i := rfl

/-! ## Verifiers: an input followed by a guessed witness -/

theorem tapeOf_append_left (x w : List Bool) (i : ℤ) (h : i < x.length) :
    tapeOf M (x ++ w) i = tapeOf M x i := by
  unfold tapeOf
  by_cases h0 : 0 ≤ i
  · simp only [h0, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
  · simp only [h0, ↓reduceIte]

theorem tapeOf_append_right (x w : List Bool) (i : ℤ) (h : (x.length : ℤ) ≤ i) :
    tapeOf M (x ++ w) i = ((w[(i - x.length).toNat]?).map M.enc).getD M.blank := by
  unfold tapeOf
  have h0 : 0 ≤ i := by omega
  simp only [h0, ↓reduceIte]
  rw [List.getElem?_append_right (by omega)]
  have e : i.toNat - x.length = (i - x.length).toNat := by omega
  rw [e]

/-- The start symbols allowed for the input `x` followed by `m` guessed bits. -/
def initOf (x : List Bool) (m : ℕ) (i : ℤ) : Set Γ :=
  if i < x.length then {tapeOf M x i}
  else if i < x.length + m then {M.enc false, M.enc true}
  else {M.blank}

theorem initOf_nonempty (x : List Bool) (m : ℕ) (i : ℤ) : (initOf M x m i).Nonempty := by
  unfold initOf
  split_ifs
  · exact Set.singleton_nonempty _
  · exact Set.insert_nonempty _ _
  · exact Set.singleton_nonempty _

/-- The start tapes allowed by `initOf` are exactly the input followed by a witness. -/
theorem witness_iff (x : List Bool) (m T : ℕ) :
    (∃ τ, (∀ i, τ i ∈ initOf M x m i) ∧ Accepts M τ T) ↔
      ∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (x ++ w)) T := by
  classical
  constructor
  · rintro ⟨τ, hτ, hacc⟩
    obtain ⟨w, hwlen, hwget⟩ : ∃ w : List Bool, w.length = m ∧
        ∀ k, k < m → w[k]? = some (decide (τ (x.length + k) = M.enc true)) := by
      refine ⟨(List.range m).map fun k : ℕ => decide (τ (x.length + k) = M.enc true),
        by simp, fun k hk => ?_⟩
      rw [List.getElem?_map, List.getElem?_range hk]
      rfl
    refine ⟨w, hwlen, ?_⟩
    have hτeq : τ = tapeOf M (x ++ w) := by
      funext i
      have hi := hτ i
      unfold initOf at hi
      split_ifs at hi with h1 h2
      · rw [tapeOf_append_left M x w i h1]
        exact hi
      · rw [tapeOf_append_right M x w i (by omega), hwget _ (by omega)]
        have e : (x.length : ℤ) + ((i - x.length).toNat : ℕ) = i := by omega
        rw [e]
        change τ i = M.enc (decide (τ i = M.enc true))
        by_cases ht : τ i = M.enc true
        · rw [decide_eq_true ht]
          exact ht
        · rw [decide_eq_false ht]
          rcases Set.mem_insert_iff.mp hi with hi' | hi'
          · exact hi'
          · exact absurd hi' ht
      · rw [tapeOf_append_right M x w i (by omega), List.getElem?_eq_none (by omega)]
        exact hi
    rw [← hτeq]
    exact hacc
  · rintro ⟨w, hw, hacc⟩
    refine ⟨_, fun i => ?_, hacc⟩
    unfold initOf
    split_ifs with h1 h2
    · rw [tapeOf_append_left M x w i h1]
      exact Set.mem_singleton _
    · rw [tapeOf_append_right M x w i (by omega)]
      have hlt : (i - x.length).toNat < w.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      have hb : ∀ c : Bool, M.enc c ∈ ({M.enc false, M.enc true} : Set Γ) := by
        intro c
        cases c <;> simp
      exact hb _
    · rw [tapeOf_append_right M x w i (by omega), List.getElem?_eq_none (by omega)]
      exact Set.mem_singleton _

/-- **Cook–Levin for a verifier.** For every input `x`, witness length `m` and time bound
`T` there is an explicit CNF of width at most `4 b` with at most
`(T + 1) (2 T + 3) 2 ^ (4 b)` clauses that is satisfiable exactly when some witness of
length `m` makes the machine accept `x` followed by the witness within `T` steps. -/
theorem cook_levin_verifier {b : ℕ} (code : Cell Q Γ → Fin b → Bool)
    (hcode : Function.Injective code) (x : List Bool) (m T : ℕ) :
    Satisfiable (cookLevin M code (initOf M x m) T) ↔
      ∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (x ++ w)) T := by
  rw [cook_levin M code hcode _ (initOf_nonempty M x m), witness_iff]

end PvsNP.OneTape
