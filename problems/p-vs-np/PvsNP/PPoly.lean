import PvsNP.CookLevin
import PvsNP.Gates

/-!
# Fast machines have small circuits

`machine_to_circuit`: for every one-tape machine with finitely many states and symbols there
is a constant `K` such that for all `n` and `T` the function

  `x ↦ [the machine accepts the n-bit input x within T steps]`

is computed by a circuit with at most `n + K * (T + 1) * (2 T + 3)` NAND gates.

This is "P ⊆ P/poly" for one-tape machines, and it is the reason circuit lower bounds are
a route to `P ≠ NP`: by `no_fast_machine`, a function without circuits of that size is not
decided by the machine in time `T`. A superpolynomial circuit lower bound for one problem in
NP would separate P from NP. No such bound is known; the best known lower bounds for
explicit functions are linear in `n`.

The proof builds the circuit row by row from the local rule `loc` of `Tableau.lean`: each
cell of the next row is a fixed function of three cells of the current row.
-/

namespace PvsNP.OneTape

open PvsNP.Gates

variable {Q Γ : Type} (M : Machine Q Γ) {b : ℕ} (code : Cell Q Γ → Fin b → Bool)

/-- Read a cell back from its bits. -/
noncomputable def dec : (Fin b → Bool) → Cell Q Γ :=
  @Function.invFun _ _ ⟨(M.blank, none)⟩ code

theorem dec_code (hcode : Function.Injective code) (c : Cell Q Γ) : dec M code (code c) = c :=
  @Function.leftInverse_invFun _ _ ⟨(M.blank, none)⟩ _ hcode c

/-- The cell in row `t`, column `i` of the run on the input `x`. -/
def runCell (n t : ℕ) (i : ℤ) (x : Fin n → Bool) : Cell Q Γ :=
  enc (pad M ⟨M.start, 0, tapeOf M (List.ofFn x)⟩ t) i

/-- Bit `j` of that cell, as a function of the input. -/
def rowBit (n t : ℕ) (i : ℤ) (j : Fin b) : BFun (Fin n) := fun x => code (runCell M n t i x) j

/-- Bit `j` of the local rule, as a function of the bits of the three cells above. -/
noncomputable def locBit (j : Fin b) : BFun (Fin 3 × Fin b) := fun β =>
  code (loc M (dec M code fun j' => β (0, j')) (dec M code fun j' => β (1, j'))
    (dec M code fun j' => β (2, j'))) j

theorem runCell_succ (n t : ℕ) (i : ℤ) (x : Fin n → Bool) :
    runCell M n (t + 1) i x =
      loc M (runCell M n t (i - 1) x) (runCell M n t i x) (runCell M n t (i + 1) x) :=
  (loc_enc M _ i).symm

/-- A bit of the next row is the local rule applied to bits of this row. -/
theorem rowBit_succ (hcode : Function.Injective code) (n t : ℕ) (i : ℤ) (j : Fin b) :
    rowBit M code n (t + 1) i j =
      comp (fun p : Fin 3 × Fin b => rowBit M code n t (![i - 1, i, i + 1] p.1) p.2)
        (locBit M code j) := by
  funext x
  change code (runCell M n (t + 1) i x) j =
    code (loc M (dec M code (code (runCell M n t (i - 1) x)))
      (dec M code (code (runCell M n t i x)))
      (dec M code (code (runCell M n t (i + 1) x)))) j
  rw [dec_code M code hcode, dec_code M code hcode, dec_code M code hcode, runCell_succ]

theorem runCell_far (n t : ℕ) (i : ℤ) (x : Fin n → Bool)
    (hi : i ≤ -(t : ℤ) - 1 ∨ (t : ℤ) + 1 ≤ i) :
    runCell M n t i x = (tapeOf M (List.ofFn x) i, none) :=
  enc_pad_far M _ t i hi

/-- Far from the head nothing has changed since the start. -/
theorem rowBit_far (n t : ℕ) (i : ℤ) (j : Fin b) (hi : i ≤ -(t : ℤ) - 1 ∨ (t : ℤ) + 1 ≤ i) :
    rowBit M code n t i j = rowBit M code n 0 i j := by
  funext x
  change code (runCell M n t i x) j = code (runCell M n 0 i x) j
  rw [runCell_far M n t i x hi, runCell_far M n 0 i x (by omega)]

/-! ## The first row -/

theorem bool_fun_cases (G : Bool → Bool) :
    (∃ c, G = fun _ => c) ∨ (G = fun v => v) ∨ (G = fun v => !v) := by
  cases h0 : G false <;> cases h1 : G true
  · exact Or.inl ⟨false, funext fun v => by cases v <;> simp [h0, h1]⟩
  · exact Or.inr (Or.inl (funext fun v => by cases v <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (funext fun v => by cases v <;> simp [h0, h1]))
  · exact Or.inl ⟨true, funext fun v => by cases v <;> simp [h0, h1]⟩

/-- The negated inputs. -/
def Nots (n : ℕ) : Set (BFun (Fin n)) := {f | ∃ k, f = fun x => !x k}

/-- Every bit of the first row is a constant, an input or a negated input. -/
theorem rowBit_zero_avail (n : ℕ) (i : ℤ) (j : Fin b) :
    AvailS (Nots n) (rowBit M code n 0 i j) := by
  by_cases hi : 0 ≤ i ∧ i < n
  · have hlt : i.toNat < n := by omega
    obtain ⟨G, hG⟩ : ∃ G : Bool → Bool,
        rowBit M code n 0 i j = fun x => G (x ⟨i.toNat, hlt⟩) := by
      refine ⟨fun v => code (M.enc v, if i = 0 then some M.start else none) j, ?_⟩
      funext x
      have ht : tapeOf M (List.ofFn x) i = M.enc (x ⟨i.toNat, hlt⟩) := by
        unfold tapeOf
        simp only [hi.1, ↓reduceIte]
        rw [List.getElem?_ofFn]
        simp only [hlt, ↓reduceDIte, Option.map_some, Option.getD_some]
      change code (tapeOf M (List.ofFn x) i, if i = 0 then some M.start else none) j = _
      rw [ht]
    rw [hG]
    rcases bool_fun_cases G with ⟨c, rfl⟩ | rfl | rfl
    · exact Or.inr (Or.inr ⟨c, rfl⟩)
    · exact Or.inr (Or.inl ⟨⟨i.toNat, hlt⟩, rfl⟩)
    · exact Or.inl ⟨⟨i.toNat, hlt⟩, rfl⟩
  · refine Or.inr (Or.inr ⟨code (M.blank, if i = 0 then some M.start else none) j, ?_⟩)
    funext x
    have ht : tapeOf M (List.ofFn x) i = M.blank := by
      unfold tapeOf
      by_cases h0 : 0 ≤ i
      · simp only [h0, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      · simp only [h0, ↓reduceIte]
    change code (tapeOf M (List.ofFn x) i, if i = 0 then some M.start else none) j = _
    rw [ht]

/-- All bits of the rows `0, …, t`. -/
def Rows (n t : ℕ) : Set (BFun (Fin n)) := {f | ∃ t' ≤ t, ∃ i j, f = rowBit M code n t' i j}

theorem reach_row_zero (n : ℕ) : Reach n (Rows M code n 0) := by
  obtain ⟨L, hL, hlen, hF⟩ := reach_nots (Fin n)
  refine ⟨L, hL, by simpa using hlen, ?_⟩
  rintro f ⟨t', ht', i, j, rfl⟩
  obtain rfl : t' = 0 := by omega
  exact Or.elim (rowBit_zero_avail M code n i j) (hF _) Or.inr

/-! ## The other rows -/

/-- The columns `-T, …, T`: the head never leaves them in `T` steps. -/
def near (T : ℕ) : List ℤ := (List.range (2 * T + 1)).map fun k : ℕ => (k : ℤ) - T

theorem length_near (T : ℕ) : (near T).length = 2 * T + 1 := by simp [near]

theorem mem_near {T : ℕ} {i : ℤ} : i ∈ near T ↔ -(T : ℤ) ≤ i ∧ i ≤ T := by
  unfold near
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(i + T).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Each further row costs one copy of the circuit of the local rule per column. -/
theorem reach_rows (hcode : Function.Injective code) (n T : ℕ)
    {L : List (BFun (Fin 3 × Fin b))} (hL : Prog L) (hLav : ∀ j, Avail L (locBit M code j)) :
    ∀ t ≤ T, Reach (n + t * ((2 * T + 1) * L.length)) (Rows M code n t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using reach_row_zero M code n
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have step := ih'.subst_many hL
      ((near T).map fun i => fun p : Fin 3 × Fin b =>
        rowBit M code n t (![i - 1, i, i + 1] p.1) p.2)
      (by
        intro hh hmem j
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hmem
        exact Or.inl ⟨t, le_refl _, _, _, rfl⟩)
    refine step.mono (le_of_eq ?_) ?_
    · rw [List.length_map, length_near]
      ring
    · rintro f ⟨t', ht', i, j, rfl⟩
      by_cases htt : t' ≤ t
      · exact Or.inl ⟨t', htt, i, j, rfl⟩
      · obtain rfl : t' = t + 1 := by omega
        by_cases hnear : -(T : ℤ) ≤ i ∧ i ≤ T
        · exact Or.inr ⟨_, List.mem_map.mpr ⟨i, mem_near.mpr hnear, rfl⟩, locBit M code j,
            hLav j, rowBit_succ M code hcode n t i j⟩
        · refine Or.inl ⟨0, Nat.zero_le _, i, j, rowBit_far M code n (t + 1) i j ?_⟩
          have hT : (t : ℤ) + 1 ≤ T := by exact_mod_cast ht
          push_cast
          omega

/-! ## Acceptance -/

/-- A cell showing a halted accepting head. -/
def AccCell (c : Cell Q Γ) : Prop := ∃ q, c.2 = some q ∧ M.acc q = true ∧ M.δ q c.1 = none

open Classical in
/-- "This cell shows a halted accepting head", as a function of its bits. -/
noncomputable def accBit : BFun (Fin b) := fun β => decide (AccCell M (dec M code β))

/-- The machine accepts within `T` steps exactly when row `T` shows a halted accepting head
in one of the columns `-T, …, T`. -/
theorem accepts_iff_accCell (τ : ℤ → Γ) (T : ℕ) :
    Accepts M τ T ↔
      ∃ i, (-(T : ℤ) ≤ i ∧ i ≤ T) ∧ AccCell M (enc (pad M ⟨M.start, 0, τ⟩ T) i) := by
  constructor
  · rintro ⟨t, f, ht, hf, hhalt, hacc⟩
    have hpadT : pad M ⟨M.start, 0, τ⟩ T = f := by
      have h1 := pad_of_cfgAt M _ t f hf
      have h2 := pad_halted M _ f t h1 hhalt (T - t)
      rwa [show t + (T - t) = T by omega] at h2
    have hp := pad_pos M ⟨M.start, 0, τ⟩ T
    simp only [zero_sub, zero_add] at hp
    rw [hpadT] at hp ⊢
    refine ⟨f.pos, ⟨by omega, by omega⟩, f.q, by simp [enc], hacc, ?_⟩
    simp only [enc]
    simpa [step] using hhalt
  · rintro ⟨i, -, q, hq, hacc, hδ⟩
    have hpos : i = (pad M ⟨M.start, 0, τ⟩ T).pos := by
      by_contra hne
      simp [enc, hne] at hq
    subst hpos
    have hqeq : (pad M ⟨M.start, 0, τ⟩ T).q = q := by simpa [enc] using hq
    have hhalt : step M (pad M ⟨M.start, 0, τ⟩ T) = none := by
      simp only [enc] at hδ
      simp [step, hqeq, hδ]
    obtain ⟨s, hs, hcfg, -⟩ := cfgAt_of_pad M ⟨M.start, 0, τ⟩ T
    exact ⟨s, _, hs, hcfg, hhalt, by rw [hqeq]; exact hacc⟩

/-- **Fast machines have small circuits** (with a chosen way to write cells in bits). -/
theorem machine_to_circuit_code (hcode : Function.Injective code) :
    ∃ K : ℕ, ∀ n T : ℕ, ∃ f : BFun (Fin n), Size f (n + K * ((T + 1) * (2 * T + 3))) ∧
      ∀ x, f x = true ↔ Accepts M (tapeOf M (List.ofFn x)) T := by
  classical
  obtain ⟨K1, L1, hL1, hK1, hav1⟩ := exists_reach_family (locBit M code)
  obtain ⟨K2, L2, hL2, hK2, hav2⟩ := exists_reach (accBit M code)
  refine ⟨K1 + K2 + 3, fun n T => ?_⟩
  have hrows := reach_rows M code hcode n T hL1 (fun j => hav1 _ ⟨j, rfl⟩) T (le_refl _)
  have hacc := hrows.subst_many hL2
    ((near T).map fun i => fun j : Fin b => rowBit M code n T i j)
    (by
      intro hh hmem j
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hmem
      exact Or.inl ⟨T, le_refl _, i, j, rfl⟩)
  have hor := hacc.disj_many
    ((near T).map fun i => fun x => decide (AccCell M (runCell M n T i x)))
    (by
      intro a hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      refine Or.inl (Or.inr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, accBit M code,
        hav2 _ (Set.mem_singleton _), ?_⟩)
      funext x
      change decide (AccCell M (runCell M n T i x)) =
        decide (AccCell M (dec M code (code (runCell M n T i x))))
      rw [dec_code M code hcode])
  obtain ⟨L, hL, hlen, hF⟩ := hor
  rw [List.length_map, List.length_map, length_near] at hlen
  refine ⟨_, ⟨L, hL, hlen.trans ?_, hF _ (Set.mem_insert _ _)⟩, fun x => ?_⟩
  · have hW : 2 * T + 1 ≤ (T + 1) * (2 * T + 3) := by nlinarith
    have h1 : T * ((2 * T + 1) * L1.length) ≤ (T + 1) * (2 * T + 3) * K1 := by
      calc T * ((2 * T + 1) * L1.length) ≤ (T + 1) * ((2 * T + 3) * K1) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hK1)
        _ = (T + 1) * (2 * T + 3) * K1 := by ring
    have h2 : (2 * T + 1) * L2.length ≤ (T + 1) * (2 * T + 3) * K2 := Nat.mul_le_mul hW hK2
    have h3 : 3 * (2 * T + 1) ≤ (T + 1) * (2 * T + 3) * 3 := by
      rw [Nat.mul_comm 3]
      exact Nat.mul_le_mul_right 3 hW
    calc n + T * ((2 * T + 1) * L1.length) + (2 * T + 1) * L2.length + 3 * (2 * T + 1)
        = n + (T * ((2 * T + 1) * L1.length) + (2 * T + 1) * L2.length + 3 * (2 * T + 1)) := by
          ring
      _ ≤ n + ((T + 1) * (2 * T + 3) * K1 + (T + 1) * (2 * T + 3) * K2 +
            (T + 1) * (2 * T + 3) * 3) :=
          Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add h1 h2) h3) n
      _ = n + (K1 + K2 + 3) * ((T + 1) * (2 * T + 3)) := by ring
  · rw [accepts_iff_accCell]
    change (((near T).map fun i => fun x => decide (AccCell M (runCell M n T i x))).any
      fun a => a x) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨a, hmem, ha⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      exact ⟨i, mem_near.mp hi, of_decide_eq_true ha⟩
    · rintro ⟨i, hi, hacc'⟩
      exact ⟨_, List.mem_map.mpr ⟨i, mem_near.mpr hi, rfl⟩, decide_eq_true hacc'⟩

/-- **Fast machines have small circuits.** For every one-tape machine with finitely many
states and symbols there is a constant `K` such that acceptance of `n`-bit inputs within `T`
steps is computed by a circuit with at most `n + K (T + 1) (2 T + 3)` NAND gates. -/
theorem machine_to_circuit [Fintype Q] [Fintype Γ] (M : Machine Q Γ) :
    ∃ K : ℕ, ∀ n T : ℕ, ∃ f : BFun (Fin n), Size f (n + K * ((T + 1) * (2 * T + 3))) ∧
      ∀ x, f x = true ↔ Accepts M (tapeOf M (List.ofFn x)) T := by
  obtain ⟨code, hcode⟩ := SAT.exists_code (Cell Q Γ) (Fintype.card (Cell Q Γ))
    Nat.lt_two_pow_self.le
  exact machine_to_circuit_code M code hcode

/-- **Circuit lower bounds give time lower bounds.** With the constant `K` of the machine: a
function on `n` bits that has no circuit with `n + K (T + 1) (2 T + 3)` gates is not decided
by the machine in time `T`. -/
theorem no_fast_machine [Fintype Q] [Fintype Γ] (M : Machine Q Γ) :
    ∃ K : ℕ, ∀ (n T : ℕ) (g : BFun (Fin n)), ¬ Size g (n + K * ((T + 1) * (2 * T + 3))) →
      ¬ ∀ x, g x = true ↔ Accepts M (tapeOf M (List.ofFn x)) T := by
  obtain ⟨K, hK⟩ := machine_to_circuit M
  refine ⟨K, fun n T g hg hdec => hg ?_⟩
  obtain ⟨f, hf, hfx⟩ := hK n T
  have hfg : f = g := funext fun x => by
    rw [Bool.eq_iff_iff, hfx x, hdec x]
  rw [← hfg]
  exact hf

/-- **The circuit route to lower bounds.** Let `g n` be a Boolean function on `n` bits for
every `n`, and `T` a time bound. If for every constant `K` some `g n` has no circuit with
`n + K (T n + 1) (2 T n + 3)` gates, then no one-tape machine with finitely many states and
symbols decides the family `g` in time `T`. -/
theorem no_machine_of_circuit_lower_bound (g : ∀ n, BFun (Fin n)) (T : ℕ → ℕ)
    (hard : ∀ K : ℕ, ∃ n, ¬ Size (g n) (n + K * ((T n + 1) * (2 * T n + 3))))
    [Fintype Q] [Fintype Γ] (M : Machine Q Γ) :
    ¬ ∀ n x, g n x = true ↔ Accepts M (tapeOf M (List.ofFn x)) (T n) := by
  intro hdec
  obtain ⟨K, hK⟩ := no_fast_machine M
  obtain ⟨n, hn⟩ := hard K
  exact hK n (T n) (g n) hn (hdec n)

/-- **Circuit satisfiability captures verifiers.** For a verifier `M`, input length `n`,
witness length `m` and time bound `T` there is a circuit `f` on `n + m` bits, with at most
`(n + m) + K (T + 1) (2 T + 3)` gates, such that some witness is accepted with `x` exactly
when `f (x, w)` is true for some `w`. -/
theorem verifier_to_circuit [Fintype Q] [Fintype Γ] (M : Machine Q Γ) :
    ∃ K : ℕ, ∀ n m T : ℕ, ∃ f : BFun (Fin (n + m)),
      Size f (n + m + K * ((T + 1) * (2 * T + 3))) ∧
      ∀ x : Fin n → Bool, (∃ w : Fin m → Bool, f (Fin.append x w) = true) ↔
        ∃ w : List Bool, w.length = m ∧ Accepts M (tapeOf M (List.ofFn x ++ w)) T := by
  obtain ⟨K, hK⟩ := machine_to_circuit M
  refine ⟨K, fun n m T => ?_⟩
  obtain ⟨f, hf, hfx⟩ := hK (n + m) T
  refine ⟨f, hf, fun x => ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨List.ofFn w, by simp, ?_⟩
    rw [← List.ofFn_fin_append]
    exact (hfx _).mp hw
  · rintro ⟨w, hwlen, hacc⟩
    subst hwlen
    refine ⟨fun j => w[j], (hfx _).mpr ?_⟩
    rw [List.ofFn_fin_append]
    have hw : (List.ofFn fun j : Fin w.length => w[j]) = w := List.ofFn_getElem
    rw [hw]
    exact hacc

end PvsNP.OneTape
