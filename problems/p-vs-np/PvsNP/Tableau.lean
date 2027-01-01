import PvsNP.OneTape

/-!
# Computation is locally checkable: the tableau behind Cook–Levin

`tableau_iff`: a one-tape machine started on the tape `τ` halts in an accepting state within
`T` steps if and only if there is a *tableau*: a table of `(T + 1) × (2 T + 3)` cells, each
holding a tape symbol and possibly a state, such that

* the first row is the start configuration,
* every cell of the next row is obtained from the three cells above it by one fixed rule
  `loc` that depends only on the machine, and
* the last row contains an accepting halted head.

Every condition mentions at most four cells. So "this machine accepts within `T` steps" is a
conjunction of about `2 T ^ 2` constraints of bounded size over a finite alphabet. If part of
the tape is not fixed but guessed (a witness), the question "is there a witness?" becomes "is
this constraint system satisfiable?". This is the core of the Cook–Levin theorem.

What is not formalized: writing each cell in binary and each constraint as clauses to get an
instance of SAT, and computing that instance by a polynomial-time machine.
-/

namespace PvsNP.OneTape

variable {Q Γ : Type} (M : Machine Q Γ)

/-- A cell of a tableau: a tape symbol, and the state if the head is on this cell. -/
abbrev Cell (Q Γ : Type) := Γ × Option Q

/-- The row describing a configuration. -/
def enc (c : Cfg Q Γ) : ℤ → Cell Q Γ := fun i =>
  (c.tape i, if i = c.pos then some c.q else none)

/-- The state a head on this cell passes to its neighbour in direction `d` (`true` = right),
if it moves that way. -/
def send (d : Bool) (a : Cell Q Γ) : Option Q :=
  match a.2 with
  | some q =>
    match M.δ q a.1 with
    | some (q', _, d') => if d' = d then some q' else none
    | none => none
  | none => none

/-- The first of two optional states. -/
def pick : Option Q → Option Q → Option Q
  | some q, _ => some q
  | none, o => o

/-- **The local rule**: the new content of a cell, from the cell and its two neighbours. -/
def loc (l m r : Cell Q Γ) : Cell Q Γ :=
  match m.2 with
  | some q =>
    match M.δ q m.1 with
    | none => m
    | some (_, g, _) => (g, none)
  | none => (m.1, pick (send M true l) (send M false r))

theorem loc_of_none {l m r : Cell Q Γ} (hm : m.2 = none) :
    loc M l m r = (m.1, pick (send M true l) (send M false r)) := by
  unfold loc
  rw [hm]

/-- The next configuration; a halted machine stays where it is. -/
def next (c : Cfg Q Γ) : Cfg Q Γ := (step M c).getD c

theorem send_enc_of_ne (d : Bool) (c : Cfg Q Γ) {j : ℤ} (hj : j ≠ c.pos) :
    send M d (enc c j) = none := by
  simp [send, enc, hj]

theorem send_enc_pos (d : Bool) (c : Cfg Q Γ) :
    send M d (enc c c.pos) =
      match M.δ c.q (c.tape c.pos) with
      | some (q', _, d') => if d' = d then some q' else none
      | none => none := by
  simp [send, enc]

/-- The local rule computes one step of the machine. -/
theorem loc_enc (c : Cfg Q Γ) (i : ℤ) :
    loc M (enc c (i - 1)) (enc c i) (enc c (i + 1)) = enc (next M c) i := by
  cases hδ : M.δ c.q (c.tape c.pos) with
  | none =>
    have hnext : next M c = c := by simp [next, step, hδ]
    rw [hnext]
    by_cases h0 : i = c.pos
    · subst h0
      simp [loc, enc, hδ]
    · have hm : (enc c i).2 = none := by simp [enc, h0]
      have hl : send M true (enc c (i - 1)) = none := by
        by_cases h : i - 1 = c.pos
        · rw [h, send_enc_pos, hδ]
        · exact send_enc_of_ne M true c h
      have hr : send M false (enc c (i + 1)) = none := by
        by_cases h : i + 1 = c.pos
        · rw [h, send_enc_pos, hδ]
        · exact send_enc_of_ne M false c h
      rw [loc_of_none M hm, hl, hr]
      exact Prod.ext rfl hm.symm
  | some r =>
    obtain ⟨q', g, d⟩ := r
    have hnext : next M c =
        ⟨q', if d then c.pos + 1 else c.pos - 1, Function.update c.tape c.pos g⟩ := by
      simp [next, step, hδ]
    rw [hnext]
    by_cases h0 : i = c.pos
    · rw [h0]
      have hne : ¬ (c.pos = if d = true then c.pos + 1 else c.pos - 1) := by
        cases d
        · change ¬ (c.pos = c.pos - 1)
          omega
        · change ¬ (c.pos = c.pos + 1)
          omega
      simp [loc, enc, hδ, hne]
    · have hm : (enc c i).2 = none := by simp [enc, h0]
      have htape : Function.update c.tape c.pos g i = c.tape i := Function.update_of_ne h0 _ _
      rw [loc_of_none M hm]
      refine Prod.ext htape.symm ?_
      change pick (send M true (enc c (i - 1))) (send M false (enc c (i + 1))) =
        if i = (if d = true then c.pos + 1 else c.pos - 1) then some q' else none
      by_cases h1 : i - 1 = c.pos
      · -- the head was just to the left
        have hr : send M false (enc c (i + 1)) = none :=
          send_enc_of_ne M false c (by omega)
        rw [hr, h1, send_enc_pos, hδ]
        cases d
        · have hne : ¬ (i = c.pos - 1) := by omega
          simp [pick, hne]
        · have he : i = c.pos + 1 := by omega
          simp [pick, he]
      · have hl : send M true (enc c (i - 1)) = none := send_enc_of_ne M true c h1
        by_cases h2 : i + 1 = c.pos
        · -- the head was just to the right
          rw [hl, h2, send_enc_pos, hδ]
          cases d
          · have he : i = c.pos - 1 := by omega
            simp [pick, he]
          · have hne : ¬ (i = c.pos + 1) := by omega
            simp [pick, hne]
        · have hr : send M false (enc c (i + 1)) = none := send_enc_of_ne M false c h2
          have hne : ¬ (i = if d = true then c.pos + 1 else c.pos - 1) := by
            cases d
            · change ¬ (i = c.pos - 1)
              omega
            · change ¬ (i = c.pos + 1)
              omega
          rw [hl, hr]
          simp [pick, hne]

/-! ## The run, continued after halting -/

/-- The configuration after `t` steps, where a halted machine idles. -/
def pad (c : Cfg Q Γ) : ℕ → Cfg Q Γ
  | 0 => c
  | t + 1 => next M (pad c t)

theorem next_pos (c : Cfg Q Γ) :
    (next M c).pos = c.pos ∨ (next M c).pos = c.pos + 1 ∨ (next M c).pos = c.pos - 1 := by
  unfold next
  cases h : step M c with
  | none => exact Or.inl rfl
  | some d =>
    rcases step_pos M h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

theorem next_tape (c : Cfg Q Γ) {i : ℤ} (hi : i ≠ c.pos) : (next M c).tape i = c.tape i := by
  unfold next
  cases h : step M c with
  | none => rfl
  | some d => exact step_tape M h hi

/-- After `t` steps the head is within distance `t` of where it started. -/
theorem pad_pos (c : Cfg Q Γ) (t : ℕ) :
    c.pos - t ≤ (pad M c t).pos ∧ (pad M c t).pos ≤ c.pos + t := by
  induction t with
  | zero => simp [pad]
  | succ t ih =>
    have h := next_pos M (pad M c t)
    simp only [pad, Nat.cast_add, Nat.cast_one]
    omega

/-- Cells at distance at least `t` have not been written in the first `t` steps. -/
theorem pad_tape (c : Cfg Q Γ) (t : ℕ) (i : ℤ) (hi : i ≤ c.pos - t ∨ c.pos + t ≤ i) :
    (pad M c t).tape i = c.tape i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp := pad_pos M c t
    simp only [Nat.cast_add, Nat.cast_one] at hi
    change (next M (pad M c t)).tape i = c.tape i
    rw [next_tape M _ (by omega)]
    exact ih (by omega)

theorem pad_of_cfgAt (c : Cfg Q Γ) : ∀ (t : ℕ) (f : Cfg Q Γ), cfgAt M c t = some f →
    pad M c t = f := by
  intro t
  induction t with
  | zero =>
    intro f h
    exact Option.some.inj h
  | succ t ih =>
    intro f h
    obtain ⟨d, hd⟩ := cfgAt_some_of_le M h t (by omega)
    have hstep := cfgAt_step M hd h
    change next M (pad M c t) = f
    rw [ih d hd, next, hstep]
    rfl

theorem pad_halted (c f : Cfg Q Γ) (t : ℕ) (h : pad M c t = f) (hf : step M f = none) (k : ℕ) :
    pad M c (t + k) = f := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change next M (pad M c (t + k)) = f
    rw [ih, next, hf]
    rfl

/-- The padded run is the real run up to the moment of halting. -/
theorem cfgAt_of_pad (c : Cfg Q Γ) (t : ℕ) :
    ∃ s ≤ t, cfgAt M c s = some (pad M c t) ∧ (s < t → step M (pad M c t) = none) := by
  induction t with
  | zero => exact ⟨0, le_refl _, rfl, fun h => absurd h (lt_irrefl _)⟩
  | succ t ih =>
    obtain ⟨s, hs, hcfg, hhalt⟩ := ih
    cases hst : step M (pad M c t) with
    | none =>
      have e : pad M c (t + 1) = pad M c t := by
        change next M (pad M c t) = _
        rw [next, hst]
        rfl
      rw [e]
      exact ⟨s, by omega, hcfg, fun _ => hst⟩
    | some d =>
      have hst' : s = t := by
        by_contra hne
        have := hhalt (by omega)
        rw [this] at hst
        cases hst
      subst hst'
      have e : pad M c (s + 1) = d := by
        change next M (pad M c s) = _
        rw [next, hst]
        rfl
      rw [e]
      exact ⟨s + 1, le_refl _, cfgAt_succ_of_step M hcfg hst, fun h => absurd h (lt_irrefl _)⟩

/-! ## Tableaux -/

/-- The columns of the tableau: `-T - 1, …, T + 1`. -/
def InWin (T : ℕ) (i : ℤ) : Prop := -(T : ℤ) - 1 ≤ i ∧ i ≤ T + 1

/-- A row of the tableau, continued outside the window by the untouched tape. -/
def ext (τ : ℤ → Γ) (T : ℕ) (tab : ℕ → ℤ → Cell Q Γ) (t : ℕ) (i : ℤ) : Cell Q Γ :=
  if -(T : ℤ) - 1 ≤ i ∧ i ≤ T + 1 then tab t i else (τ i, none)

/-- `tab` is an accepting tableau for the start tape `τ` and time `T`. Only the cells
`tab t i` with `t ≤ T` and `i` in the window are constrained. -/
structure Tableau (τ : ℤ → Γ) (T : ℕ) (tab : ℕ → ℤ → Cell Q Γ) : Prop where
  /-- the first row is the start configuration -/
  row0 : ∀ i, InWin T i → tab 0 i = (τ i, if i = 0 then some M.start else none)
  /-- every row follows from the one above by the local rule -/
  legal : ∀ t < T, ∀ i, InWin T i →
    tab (t + 1) i = loc M (ext τ T tab t (i - 1)) (ext τ T tab t i) (ext τ T tab t (i + 1))
  /-- the last row has an accepting halted head -/
  acc : ∃ i, InWin T i ∧ ∃ q, (tab T i).2 = some q ∧ M.acc q = true ∧ M.δ q (tab T i).1 = none

/-- If a row of the tableau is the row of the run inside the window, the continued row is the
row of the run everywhere. -/
theorem ext_eq_enc (τ : ℤ → Γ) (T : ℕ) (tab : ℕ → ℤ → Cell Q Γ) (t : ℕ) (ht : t ≤ T)
    (h : ∀ i, InWin T i → tab t i = enc (pad M ⟨M.start, 0, τ⟩ t) i) (j : ℤ) :
    ext τ T tab t j = enc (pad M ⟨M.start, 0, τ⟩ t) j := by
  unfold ext
  by_cases hj : -(T : ℤ) - 1 ≤ j ∧ j ≤ T + 1
  · simp only [hj, and_self, ↓reduceIte]
    exact h j hj
  · simp only [hj, ↓reduceIte]
    have hp := pad_pos M ⟨M.start, 0, τ⟩ t
    simp only [zero_sub, zero_add] at hp
    have htape := pad_tape M ⟨M.start, 0, τ⟩ t j (by
      simp only [zero_sub, zero_add]
      have : (t : ℤ) ≤ T := by exact_mod_cast ht
      omega)
    have hne : j ≠ (pad M ⟨M.start, 0, τ⟩ t).pos := by
      have : (t : ℤ) ≤ T := by exact_mod_cast ht
      omega
    simp [enc, htape, hne]

/-- **The tableau theorem.** Accepting within `T` steps is the same as having an accepting
tableau. -/
theorem tableau_iff (τ : ℤ → Γ) (T : ℕ) :
    (∃ t f, t ≤ T ∧ cfgAt M ⟨M.start, 0, τ⟩ t = some f ∧ step M f = none ∧ M.acc f.q = true) ↔
      ∃ tab, Tableau M τ T tab := by
  constructor
  · rintro ⟨t, f, ht, hf, hhalt, hacc⟩
    have hpadT : pad M ⟨M.start, 0, τ⟩ T = f := by
      have h1 := pad_of_cfgAt M _ t f hf
      have h2 := pad_halted M _ f t h1 hhalt (T - t)
      rwa [show t + (T - t) = T by omega] at h2
    refine ⟨fun t i => enc (pad M ⟨M.start, 0, τ⟩ t) i, ⟨fun i _ => rfl, fun t ht i _ => ?_, ?_⟩⟩
    · have hext : ∀ j, ext τ T (fun t i => enc (pad M ⟨M.start, 0, τ⟩ t) i) t j =
          enc (pad M ⟨M.start, 0, τ⟩ t) j :=
        ext_eq_enc M τ T _ t (by omega) fun _ _ => rfl
      rw [hext, hext, hext, loc_enc]
      rfl
    · have hp := pad_pos M ⟨M.start, 0, τ⟩ T
      simp only [zero_sub, zero_add] at hp
      rw [hpadT] at hp
      refine ⟨f.pos, ⟨by omega, by omega⟩, f.q, ?_, hacc, ?_⟩
      · simp [hpadT, enc]
      · simp only [hpadT, enc]
        simpa [step] using hhalt
  · rintro ⟨tab, htab⟩
    -- every row of the tableau is the row of the run
    have hrows : ∀ t, t ≤ T → ∀ i, InWin T i → tab t i = enc (pad M ⟨M.start, 0, τ⟩ t) i := by
      intro t
      induction t with
      | zero =>
        intro _ i hi
        rw [htab.row0 i hi]
        rfl
      | succ t ih =>
        intro ht i hi
        have hext := ext_eq_enc M τ T tab t (by omega) (ih (by omega))
        rw [htab.legal t (by omega) i hi, hext, hext, hext, loc_enc]
        rfl
    obtain ⟨i, hi, q, hq, hacc, hδ⟩ := htab.acc
    rw [hrows T (le_refl _) i hi] at hq hδ
    have hpos : i = (pad M ⟨M.start, 0, τ⟩ T).pos := by
      by_contra hne
      simp [enc, hne] at hq
    subst hpos
    have hqeq : (pad M ⟨M.start, 0, τ⟩ T).q = q := by
      simpa [enc] using hq
    have hhalt : step M (pad M ⟨M.start, 0, τ⟩ T) = none := by
      simp only [enc] at hδ
      simp [step, hqeq, hδ]
    obtain ⟨s, hs, hcfg, -⟩ := cfgAt_of_pad M ⟨M.start, 0, τ⟩ T
    exact ⟨s, _, hs, hcfg, hhalt, by rw [hqeq]; exact hacc⟩

end PvsNP.OneTape
