import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Palindromes need quadratic time on a one-tape Turing machine

A superlinear *time* lower bound for an explicit language in a uniform machine model.

The machine has one two-way infinite tape, a finite set `Q` of states, and moves its head left
or right at every step. `palindrome_lower_bound`: if such a machine decides the palindromes
within `T m` steps on inputs of length `m`, then for every `n`

  `2 ^ n ≤ (n + 1) * (|Q| + 1) ^ (T (3 n) / (n + 1))`,

so `T (3 n) ≥ (n + 1) * (n - log₂ (n + 1)) / log₂ (|Q| + 1)`: quadratic time
(`palindrome_time`).

The proof is the crossing sequence argument (Hennie 1965). Run the machine on `x 0ⁿ xᴿ`. At a
boundary between two cells inside the block of zeros, record the states in which the head
crosses. If two different `x`, `y` gave the same sequence at the same boundary, the machine
would behave on `x 0ⁿ yᴿ` like the run of `x` to the left of the boundary and like the run of
`y` to the right of it (`cut_paste`), and accept a non-palindrome. So the `2 ^ n` strings have
different (boundary, sequence) pairs, and since each step crosses one boundary, some boundary
has a sequence of length at most `T / (n + 1)`.

The crossing sequence is a communication protocol between the two halves of the tape, and the
counting is the fooling set bound of `Comm.lean` for equality. The method stops at `n ^ 2`,
and it says nothing about machines with two tapes, which decide palindromes in linear time.
-/

namespace PvsNP.OneTape

variable {Q Γ : Type}

/-- A one-tape machine. `δ q a = none` means halt; otherwise it gives the new state, the
symbol written, and the direction (`true` = right). -/
structure Machine (Q Γ : Type) where
  /-- the transition function -/
  δ : Q → Γ → Option (Q × Γ × Bool)
  /-- the start state -/
  start : Q
  /-- the accepting states -/
  acc : Q → Bool
  /-- the blank symbol -/
  blank : Γ
  /-- how input bits are written on the tape -/
  enc : Bool → Γ

/-- A configuration: state, head position, tape contents. -/
structure Cfg (Q Γ : Type) where
  /-- the state -/
  q : Q
  /-- the head position -/
  pos : ℤ
  /-- the tape -/
  tape : ℤ → Γ

variable (M : Machine Q Γ)

/-- One step; `none` if the machine has halted. -/
def step (c : Cfg Q Γ) : Option (Cfg Q Γ) :=
  (M.δ c.q (c.tape c.pos)).map fun r =>
    ⟨r.1, if r.2.2 then c.pos + 1 else c.pos - 1, Function.update c.tape c.pos r.2.1⟩

/-- The configuration after `t` steps; `none` if the machine halted earlier. -/
def cfgAt (c : Cfg Q Γ) : ℕ → Option (Cfg Q Γ)
  | 0 => some c
  | t + 1 => (cfgAt c t).bind (step M)

theorem step_eq_some {c d : Cfg Q Γ} (h : step M c = some d) :
    ∃ q' g dir, M.δ c.q (c.tape c.pos) = some (q', g, dir) ∧
      d = ⟨q', if dir then c.pos + 1 else c.pos - 1, Function.update c.tape c.pos g⟩ := by
  unfold step at h
  cases hδ : M.δ c.q (c.tape c.pos) with
  | none =>
    rw [hδ] at h
    simp at h
  | some r =>
    obtain ⟨q', g, dir⟩ := r
    rw [hδ] at h
    exact ⟨q', g, dir, rfl, (Option.some.inj h).symm⟩

theorem step_pos {c d : Cfg Q Γ} (h : step M c = some d) :
    d.pos = c.pos + 1 ∨ d.pos = c.pos - 1 := by
  obtain ⟨q', g, dir, -, rfl⟩ := step_eq_some M h
  cases dir
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)

/-- A step changes the tape only under the head. -/
theorem step_tape {c d : Cfg Q Γ} (h : step M c = some d) {i : ℤ} (hi : i ≠ c.pos) :
    d.tape i = c.tape i := by
  obtain ⟨q', g, dir, -, rfl⟩ := step_eq_some M h
  exact Function.update_of_ne hi _ _

/-- Two configurations with the same state, position and scanned symbol move together, and
their tapes keep agreeing wherever they agreed. -/
theorem step_lock {c c' : Cfg Q Γ} (hq : c.q = c'.q) (hp : c.pos = c'.pos)
    (hs : c.tape c.pos = c'.tape c'.pos) :
    (step M c = none ↔ step M c' = none) ∧
      ∀ d d', step M c = some d → step M c' = some d' →
        d.q = d'.q ∧ d.pos = d'.pos ∧
          ∀ i, (c.tape i = c'.tape i ∨ i = c.pos) → d.tape i = d'.tape i := by
  have hδ : M.δ c.q (c.tape c.pos) = M.δ c'.q (c'.tape c'.pos) := by rw [hq, hs]
  refine ⟨by simp [step, hδ], fun d d' h h' => ?_⟩
  obtain ⟨q₁, g₁, dir₁, e₁, rfl⟩ := step_eq_some M h
  obtain ⟨q₂, g₂, dir₂, e₂, rfl⟩ := step_eq_some M h'
  rw [hδ, e₂] at e₁
  obtain ⟨rfl, rfl, rfl⟩ : q₂ = q₁ ∧ g₂ = g₁ ∧ dir₂ = dir₁ := by simpa using e₁
  refine ⟨rfl, by simp [hp], fun i hi => ?_⟩
  by_cases hic : i = c.pos
  · subst hic
    simp [hp]
  · rcases hi with hi | hi
    · have hic' : i ≠ c'.pos := by rw [← hp]; exact hic
      simp only [Function.update_of_ne hic, Function.update_of_ne hic']
      exact hi
    · exact absurd hi hic

theorem cfgAt_succ (c : Cfg Q Γ) (t : ℕ) : cfgAt M c (t + 1) = (cfgAt M c t).bind (step M) :=
  rfl

theorem cfgAt_some_of_le {c f : Cfg Q Γ} {t : ℕ} (h : cfgAt M c t = some f) :
    ∀ s ≤ t, ∃ d, cfgAt M c s = some d := by
  induction t generalizing f with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := by omega
    exact ⟨f, h⟩
  | succ t ih =>
    intro s hs
    rcases Nat.lt_or_ge s (t + 1) with hlt | hge
    · rw [cfgAt_succ] at h
      cases hd : cfgAt M c t with
      | none =>
        rw [hd] at h
        simp at h
      | some d => exact ih hd s (by omega)
    · obtain rfl : s = t + 1 := by omega
      exact ⟨f, h⟩

theorem cfgAt_step {c d d' : Cfg Q Γ} {t : ℕ} (h : cfgAt M c t = some d)
    (h' : cfgAt M c (t + 1) = some d') : step M d = some d' := by
  rw [cfgAt_succ, h] at h'
  exact h'

theorem cfgAt_succ_of_step {c d d' : Cfg Q Γ} {t : ℕ} (h : cfgAt M c t = some d)
    (h' : step M d = some d') : cfgAt M c (t + 1) = some d' := by
  rw [cfgAt_succ, h]
  exact h'

/-- The halting configuration is unique. -/
theorem halt_unique {c f f' : Cfg Q Γ} {t t' : ℕ} (h : cfgAt M c t = some f)
    (hf : step M f = none) (h' : cfgAt M c t' = some f') (hf' : step M f' = none) : f = f' := by
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · obtain ⟨e, he⟩ := cfgAt_some_of_le M h' (t + 1) (by omega)
    have := cfgAt_step M h he
    rw [hf] at this
    cases this
  · rw [h] at h'
    exact Option.some.inj h'
  · obtain ⟨e, he⟩ := cfgAt_some_of_le M h (t' + 1) (by omega)
    have := cfgAt_step M h' he
    rw [hf'] at this
    cases this

/-! ## Crossing sequences -/

/-- The crossing sequence at the boundary `b` (between cells `b - 1` and `b`) during the
first `t` steps: the states entered by the steps that cross it. -/
def crossSeq (b : ℤ) (c : Cfg Q Γ) : ℕ → List Q
  | 0 => []
  | t + 1 =>
    match cfgAt M c t, cfgAt M c (t + 1) with
    | some d, some d' =>
      if (d.pos < b ↔ d'.pos < b) then crossSeq b c t else crossSeq b c t ++ [d'.q]
    | _, _ => crossSeq b c t

theorem crossSeq_succ {b : ℤ} {c d d' : Cfg Q Γ} {t : ℕ} (h : cfgAt M c t = some d)
    (h' : cfgAt M c (t + 1) = some d') :
    crossSeq M b c (t + 1) =
      if (d.pos < b ↔ d'.pos < b) then crossSeq M b c t else crossSeq M b c t ++ [d'.q] := by
  rw [crossSeq]
  simp only [h, h']

theorem crossSeq_succ_of_none {b : ℤ} {c : Cfg Q Γ} {t : ℕ}
    (h : cfgAt M c t = none ∨ cfgAt M c (t + 1) = none) :
    crossSeq M b c (t + 1) = crossSeq M b c t := by
  rw [crossSeq]
  rcases h with h | h
  · simp only [h]
  · rw [h]
    cases cfgAt M c t <;> rfl

theorem crossSeq_prefix_succ (b : ℤ) (c : Cfg Q Γ) (t : ℕ) :
    crossSeq M b c t <+: crossSeq M b c (t + 1) := by
  cases h : cfgAt M c t with
  | none =>
    rw [crossSeq_succ_of_none M (Or.inl h)]
  | some d =>
    cases h' : cfgAt M c (t + 1) with
    | none =>
      rw [crossSeq_succ_of_none M (Or.inr h')]
    | some d' =>
      rw [crossSeq_succ M h h']
      split
      · exact List.prefix_refl _
      · exact List.prefix_append _ _

theorem crossSeq_prefix (b : ℤ) (c : Cfg Q Γ) {s t : ℕ} (h : s ≤ t) :
    crossSeq M b c s <+: crossSeq M b c t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => exact ih.trans (crossSeq_prefix_succ M b c t)

/-- From a moment with the head left of `b`, if the run still has crossings to come, go to
the moment just after the next one: the head is at `b`, and the tape from `b` on is
untouched. -/
theorem advance_right {b : ℤ} {c f : Cfg Q Γ} {T : ℕ} (hT : cfgAt M c T = some f) :
    ∀ (k s : ℕ) (d : Cfg Q Γ), s + k = T → cfgAt M c s = some d → d.pos < b →
      (crossSeq M b c s).length < (crossSeq M b c T).length →
      ∃ s' d', s < s' ∧ s' ≤ T ∧ cfgAt M c s' = some d' ∧
        crossSeq M b c s' = crossSeq M b c s ++ [d'.q] ∧ d'.pos = b ∧
          ∀ i, b ≤ i → d'.tape i = d.tape i := by
  intro k
  induction k with
  | zero =>
    intro s d hs hd hpos hlen
    obtain rfl : s = T := by omega
    exact absurd hlen (lt_irrefl _)
  | succ k ih =>
    intro s d hs hd hpos hlen
    obtain ⟨d₁, hd₁⟩ := cfgAt_some_of_le M hT (s + 1) (by omega)
    have hstep := cfgAt_step M hd hd₁
    by_cases hcr : d₁.pos < b
    · have hiff : (d.pos < b ↔ d₁.pos < b) := by omega
      have hS : crossSeq M b c (s + 1) = crossSeq M b c s := by
        rw [crossSeq_succ M hd hd₁]
        simp only [hiff, ↓reduceIte]
      obtain ⟨s', d', h1, h2, h3, h4, h5, h6⟩ :=
        ih (s + 1) d₁ (by omega) hd₁ hcr (by rw [hS]; exact hlen)
      refine ⟨s', d', by omega, h2, h3, by rw [h4, hS], h5, fun i hi => ?_⟩
      rw [h6 i hi]
      exact step_tape M hstep (by omega)
    · have hiff : ¬ (d.pos < b ↔ d₁.pos < b) := by omega
      have hS : crossSeq M b c (s + 1) = crossSeq M b c s ++ [d₁.q] := by
        rw [crossSeq_succ M hd hd₁]
        simp only [hiff, ↓reduceIte]
      refine ⟨s + 1, d₁, by omega, by omega, hd₁, hS, ?_,
        fun i hi => step_tape M hstep (by omega)⟩
      rcases step_pos M hstep with h | h <;> omega

/-- The mirror image of `advance_right`. -/
theorem advance_left {b : ℤ} {c f : Cfg Q Γ} {T : ℕ} (hT : cfgAt M c T = some f) :
    ∀ (k s : ℕ) (d : Cfg Q Γ), s + k = T → cfgAt M c s = some d → b ≤ d.pos →
      (crossSeq M b c s).length < (crossSeq M b c T).length →
      ∃ s' d', s < s' ∧ s' ≤ T ∧ cfgAt M c s' = some d' ∧
        crossSeq M b c s' = crossSeq M b c s ++ [d'.q] ∧ d'.pos = b - 1 ∧
          ∀ i, i < b → d'.tape i = d.tape i := by
  intro k
  induction k with
  | zero =>
    intro s d hs hd hpos hlen
    obtain rfl : s = T := by omega
    exact absurd hlen (lt_irrefl _)
  | succ k ih =>
    intro s d hs hd hpos hlen
    obtain ⟨d₁, hd₁⟩ := cfgAt_some_of_le M hT (s + 1) (by omega)
    have hstep := cfgAt_step M hd hd₁
    by_cases hcr : b ≤ d₁.pos
    · have hiff : (d.pos < b ↔ d₁.pos < b) := by omega
      have hS : crossSeq M b c (s + 1) = crossSeq M b c s := by
        rw [crossSeq_succ M hd hd₁]
        simp only [hiff, ↓reduceIte]
      obtain ⟨s', d', h1, h2, h3, h4, h5, h6⟩ :=
        ih (s + 1) d₁ (by omega) hd₁ hcr (by rw [hS]; exact hlen)
      refine ⟨s', d', by omega, h2, h3, by rw [h4, hS], h5, fun i hi => ?_⟩
      rw [h6 i hi]
      exact step_tape M hstep (by omega)
    · have hiff : ¬ (d.pos < b ↔ d₁.pos < b) := by omega
      have hS : crossSeq M b c (s + 1) = crossSeq M b c s ++ [d₁.q] := by
        rw [crossSeq_succ M hd hd₁]
        simp only [hiff, ↓reduceIte]
      refine ⟨s + 1, d₁, by omega, by omega, hd₁, hS, ?_,
        fun i hi => step_tape M hstep (by omega)⟩
      rcases step_pos M hstep with h | h <;> omega

/-! ## Cut and paste -/

/-- **Cut and paste.** Two halting runs with the same crossing sequence at `b` can be spliced:
on the tape made of the left part of the first and the right part of the second, the machine
halts, in the final state of one of the two runs. -/
theorem cut_paste {b : ℤ} {c₁ c₂ c₃ f₁ f₂ : Cfg Q Γ} {t₁ t₂ : ℕ}
    (hq₁ : c₁.q = c₃.q) (hp₁ : c₁.pos = c₃.pos) (hp₂ : c₂.pos < b) (hp₃ : c₃.pos < b)
    (hL : ∀ i, i < b → c₃.tape i = c₁.tape i) (hR : ∀ i, b ≤ i → c₃.tape i = c₂.tape i)
    (h₁ : cfgAt M c₁ t₁ = some f₁) (hf₁ : step M f₁ = none)
    (h₂ : cfgAt M c₂ t₂ = some f₂) (hf₂ : step M f₂ = none)
    (hC : crossSeq M b c₁ t₁ = crossSeq M b c₂ t₂) :
    ∃ t₃ f₃, cfgAt M c₃ t₃ = some f₃ ∧ step M f₃ = none ∧ (f₃.q = f₁.q ∨ f₃.q = f₂.q) := by
  -- at every moment the spliced run looks like run 1 on the left and like run 2 on the right
  have key : ∀ (s : ℕ) (d₃ : Cfg Q Γ), cfgAt M c₃ s = some d₃ →
      ∃ s₁ s₂ d₁ d₂, s₁ ≤ t₁ ∧ s₂ ≤ t₂ ∧ s ≤ s₁ + s₂ ∧ cfgAt M c₁ s₁ = some d₁ ∧
        cfgAt M c₂ s₂ = some d₂ ∧ crossSeq M b c₁ s₁ = crossSeq M b c₂ s₂ ∧
        (∀ i, i < b → d₃.tape i = d₁.tape i) ∧ (∀ i, b ≤ i → d₃.tape i = d₂.tape i) ∧
        ((d₃.pos < b ∧ d₁.q = d₃.q ∧ d₁.pos = d₃.pos ∧ d₂.pos < b) ∨
          (b ≤ d₃.pos ∧ d₂.q = d₃.q ∧ d₂.pos = d₃.pos ∧ b ≤ d₁.pos)) := by
    intro s
    induction s with
    | zero =>
      intro d₃ hd₃
      obtain rfl : c₃ = d₃ := Option.some.inj hd₃
      exact ⟨0, 0, c₁, c₂, Nat.zero_le _, Nat.zero_le _, le_refl _, rfl, rfl, rfl, hL, hR,
        Or.inl ⟨hp₃, hq₁, hp₁, hp₂⟩⟩
    | succ s ih =>
      intro d₃' hd₃'
      obtain ⟨d₃, hd₃⟩ := cfgAt_some_of_le M hd₃' s (by omega)
      have hst₃ := cfgAt_step M hd₃ hd₃'
      obtain ⟨s₁, s₂, d₁, d₂, hs₁, hs₂, hsum, hd₁, hd₂, hS, hTL, hTR, hcase⟩ := ih d₃ hd₃
      rcases hcase with ⟨hpos, hq, hp, hp2⟩ | ⟨hpos, hq, hp, hp1⟩
      · -- the head is on the left: run 1 moves with the spliced run
        have hlock := step_lock M (c := d₃) (c' := d₁) hq.symm hp.symm
          (by rw [hp]; exact hTL _ hpos)
        have hne : step M d₁ ≠ none := fun h => by
          rw [hlock.1.mpr h] at hst₃
          cases hst₃
        obtain ⟨d₁', hst₁⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨hq', hp', hT'⟩ := hlock.2 d₃' d₁' hst₃ hst₁
        have hs₁' : s₁ + 1 ≤ t₁ := by
          by_contra hcon
          obtain rfl : s₁ = t₁ := by omega
          rw [h₁] at hd₁
          obtain rfl := Option.some.inj hd₁
          exact hne hf₁
        have hd₁' := cfgAt_succ_of_step M hd₁ hst₁
        have hTL' : ∀ i, i < b → d₃'.tape i = d₁'.tape i := fun i hi =>
          hT' i (Or.inl (hTL i hi))
        have hTR' : ∀ i, b ≤ i → d₃'.tape i = d₂.tape i := fun i hi => by
          rw [step_tape M hst₃ (by omega)]
          exact hTR i hi
        by_cases hcr : d₃'.pos < b
        · have hiff : (d₁.pos < b ↔ d₁'.pos < b) := by omega
          refine ⟨s₁ + 1, s₂, d₁', d₂, hs₁', hs₂, by omega, hd₁', hd₂, ?_, hTL', hTR',
            Or.inl ⟨hcr, hq'.symm, hp'.symm, hp2⟩⟩
          rw [crossSeq_succ M hd₁ hd₁', ← hS]
          simp only [hiff, ↓reduceIte]
        · have hiff : ¬ (d₁.pos < b ↔ d₁'.pos < b) := by omega
          have hS₁ : crossSeq M b c₁ (s₁ + 1) = crossSeq M b c₁ s₁ ++ [d₁'.q] := by
            rw [crossSeq_succ M hd₁ hd₁']
            simp only [hiff, ↓reduceIte]
          have hpre₁ : crossSeq M b c₁ (s₁ + 1) <+: crossSeq M b c₂ t₂ :=
            hC ▸ crossSeq_prefix M b c₁ hs₁'
          have hlen : (crossSeq M b c₂ s₂).length < (crossSeq M b c₂ t₂).length := by
            have := hpre₁.length_le
            rw [hS₁, List.length_append, hS] at this
            simp only [List.length_cons, List.length_nil] at this
            omega
          obtain ⟨s₂', d₂', hlt, hle, hd₂', hS₂, hpos₂, hT₂⟩ :=
            advance_right M h₂ (t₂ - s₂) s₂ d₂ (by omega) hd₂ hp2 hlen
          have hpre₂ : crossSeq M b c₂ s₂' <+: crossSeq M b c₂ t₂ := crossSeq_prefix M b c₂ hle
          have heq : crossSeq M b c₁ (s₁ + 1) = crossSeq M b c₂ s₂' := by
            refine (List.prefix_of_prefix_length_le hpre₁ hpre₂ ?_).eq_of_length ?_
            · rw [hS₁, hS₂, hS]
              simp
            · rw [hS₁, hS₂, hS]
              simp
          have hqq : d₁'.q = d₂'.q := by
            rw [hS₁, hS₂, hS] at heq
            simpa using heq
          have hposb : d₃'.pos = b := by
            rcases step_pos M hst₃ with h | h <;> omega
          refine ⟨s₁ + 1, s₂', d₁', d₂', hs₁', hle, by omega, hd₁', hd₂', heq, hTL',
            fun i hi => ?_, Or.inr ⟨by omega, ?_, by omega, by omega⟩⟩
          · rw [hTR' i hi, hT₂ i hi]
          · rw [← hqq]
            exact hq'.symm
      · -- the head is on the right: run 2 moves with the spliced run
        have hlock := step_lock M (c := d₃) (c' := d₂) hq.symm hp.symm
          (by rw [hp]; exact hTR _ hpos)
        have hne : step M d₂ ≠ none := fun h => by
          rw [hlock.1.mpr h] at hst₃
          cases hst₃
        obtain ⟨d₂', hst₂⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨hq', hp', hT'⟩ := hlock.2 d₃' d₂' hst₃ hst₂
        have hs₂' : s₂ + 1 ≤ t₂ := by
          by_contra hcon
          obtain rfl : s₂ = t₂ := by omega
          rw [h₂] at hd₂
          obtain rfl := Option.some.inj hd₂
          exact hne hf₂
        have hd₂' := cfgAt_succ_of_step M hd₂ hst₂
        have hTR' : ∀ i, b ≤ i → d₃'.tape i = d₂'.tape i := fun i hi =>
          hT' i (Or.inl (hTR i hi))
        have hTL' : ∀ i, i < b → d₃'.tape i = d₁.tape i := fun i hi => by
          rw [step_tape M hst₃ (by omega)]
          exact hTL i hi
        by_cases hcr : b ≤ d₃'.pos
        · have hiff : (d₂.pos < b ↔ d₂'.pos < b) := by omega
          refine ⟨s₁, s₂ + 1, d₁, d₂', hs₁, hs₂', by omega, hd₁, hd₂', ?_, hTL', hTR',
            Or.inr ⟨hcr, hq'.symm, hp'.symm, hp1⟩⟩
          rw [crossSeq_succ M hd₂ hd₂', hS]
          simp only [hiff, ↓reduceIte]
        · have hiff : ¬ (d₂.pos < b ↔ d₂'.pos < b) := by omega
          have hS₂ : crossSeq M b c₂ (s₂ + 1) = crossSeq M b c₂ s₂ ++ [d₂'.q] := by
            rw [crossSeq_succ M hd₂ hd₂']
            simp only [hiff, ↓reduceIte]
          have hpre₂ : crossSeq M b c₂ (s₂ + 1) <+: crossSeq M b c₁ t₁ :=
            hC ▸ crossSeq_prefix M b c₂ hs₂'
          have hlen : (crossSeq M b c₁ s₁).length < (crossSeq M b c₁ t₁).length := by
            have := hpre₂.length_le
            rw [hS₂, List.length_append, ← hS] at this
            simp only [List.length_cons, List.length_nil] at this
            omega
          obtain ⟨s₁', d₁', hlt, hle, hd₁', hS₁, hpos₁, hT₁⟩ :=
            advance_left M h₁ (t₁ - s₁) s₁ d₁ (by omega) hd₁ hp1 hlen
          have hpre₁ : crossSeq M b c₁ s₁' <+: crossSeq M b c₁ t₁ := crossSeq_prefix M b c₁ hle
          have heq : crossSeq M b c₁ s₁' = crossSeq M b c₂ (s₂ + 1) := by
            refine (List.prefix_of_prefix_length_le hpre₁ hpre₂ ?_).eq_of_length ?_
            · rw [hS₁, hS₂, hS]
              simp
            · rw [hS₁, hS₂, hS]
              simp
          have hqq : d₁'.q = d₂'.q := by
            rw [hS₁, hS₂, hS] at heq
            simpa using heq
          have hposb : d₃'.pos = b - 1 := by
            rcases step_pos M hst₃ with h | h <;> omega
          refine ⟨s₁', s₂ + 1, d₁', d₂', hle, hs₂', by omega, hd₁', hd₂', heq,
            fun i hi => ?_, hTR', Or.inl ⟨by omega, ?_, by omega, by omega⟩⟩
          · rw [hTL' i hi, hT₁ i hi]
          · rw [hqq]
            exact hq'.symm
  -- so the spliced run cannot last longer than the two runs together
  have hnone : cfgAt M c₃ (t₁ + t₂ + 1) = none := by
    by_contra hne
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨s₁, s₂, -, -, hs₁, hs₂, hsum, -⟩ := key _ d hd
    omega
  classical
  have hex : ∃ s, cfgAt M c₃ (s + 1) = none := ⟨_, hnone⟩
  obtain ⟨s, hs, hmin⟩ : ∃ s, cfgAt M c₃ (s + 1) = none ∧
      ∀ m < s, cfgAt M c₃ (m + 1) ≠ none :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d, cfgAt M c₃ s = some d := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0]
      exact ⟨c₃, rfl⟩
    · have := hmin (s - 1) (by omega)
      have e : s - 1 + 1 = s := by omega
      rw [e] at this
      exact Option.ne_none_iff_exists'.mp this
  have hhalt : step M d₃ = none := by
    rw [cfgAt_succ, hd₃] at hs
    exact hs
  obtain ⟨s₁, s₂, d₁, d₂, hs₁, hs₂, -, hd₁, hd₂, -, hTL, hTR, hcase⟩ := key s d₃ hd₃
  refine ⟨s, d₃, hd₃, hhalt, ?_⟩
  rcases hcase with ⟨hpos, hq, hp, -⟩ | ⟨hpos, hq, hp, -⟩
  · left
    have hlock := step_lock M (c := d₃) (c' := d₁) hq.symm hp.symm
      (by rw [hp]; exact hTL _ hpos)
    have hh₁ : step M d₁ = none := hlock.1.mp hhalt
    rw [← halt_unique M hd₁ hh₁ h₁ hf₁]
    exact hq.symm
  · right
    have hlock := step_lock M (c := d₃) (c' := d₂) hq.symm hp.symm
      (by rw [hp]; exact hTR _ hpos)
    have hh₂ : step M d₂ = none := hlock.1.mp hhalt
    rw [← halt_unique M hd₂ hh₂ h₂ hf₂]
    exact hq.symm

/-! ## Each step crosses one boundary -/

/-- The crossing sequences at different boundaries have total length at most the number of
steps. -/
theorem sum_crossSeq_le (B : Finset ℤ) (c : Cfg Q Γ) (t : ℕ) :
    ∑ b ∈ B, (crossSeq M b c t).length ≤ t := by
  induction t with
  | zero => simp [crossSeq]
  | succ t ih =>
    cases h : cfgAt M c t with
    | none =>
      have e : ∀ b, crossSeq M b c (t + 1) = crossSeq M b c t := fun b =>
        crossSeq_succ_of_none M (Or.inl h)
      simp only [e]
      omega
    | some d =>
      cases h' : cfgAt M c (t + 1) with
      | none =>
        have e : ∀ b, crossSeq M b c (t + 1) = crossSeq M b c t := fun b =>
          crossSeq_succ_of_none M (Or.inr h')
        simp only [e]
        omega
      | some d' =>
        have hstep := cfgAt_step M h h'
        obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℤ, ∀ b, ¬ (d.pos < b ↔ d'.pos < b) → b₀ = b := by
          rcases step_pos M hstep with hp | hp
          · exact ⟨d.pos + 1, fun b hb => by omega⟩
          · exact ⟨d.pos, fun b hb => by omega⟩
        have hle : ∀ b, (crossSeq M b c (t + 1)).length ≤
            (crossSeq M b c t).length + if b₀ = b then 1 else 0 := by
          intro b
          rw [crossSeq_succ M h h']
          by_cases hc : (d.pos < b ↔ d'.pos < b)
          · simp only [hc, ↓reduceIte]
            omega
          · have hb := hb₀ b hc
            simp only [hc, ↓reduceIte, hb, List.length_append, List.length_cons,
              List.length_nil]
            omega
        have hone : ∑ b ∈ B, (if b₀ = b then 1 else 0) ≤ 1 := by
          rw [Finset.sum_ite_eq]
          split <;> simp
        calc ∑ b ∈ B, (crossSeq M b c (t + 1)).length
            ≤ ∑ b ∈ B, ((crossSeq M b c t).length + if b₀ = b then 1 else 0) :=
              Finset.sum_le_sum fun b _ => hle b
          _ = ∑ b ∈ B, (crossSeq M b c t).length + ∑ b ∈ B, (if b₀ = b then 1 else 0) :=
              Finset.sum_add_distrib
          _ ≤ t + 1 := by omega

/-! ## Palindromes -/

/-- The tape holding the word `w` in cells `0, …, |w| - 1` and blanks elsewhere. -/
def tapeOf (w : List Bool) : ℤ → Γ := fun i =>
  if 0 ≤ i then ((w[i.toNat]?).map M.enc).getD M.blank else M.blank

/-- The start configuration on input `w`: head on cell `0`. -/
def init (w : List Bool) : Cfg Q Γ := ⟨M.start, 0, tapeOf M w⟩

/-- A word is a palindrome. -/
def IsPal (w : List Bool) : Prop := w.reverse = w

/-- `M` decides the palindromes within `T m` steps on inputs of length `m`. -/
def DecidesPal (T : ℕ → ℕ) : Prop :=
  ∀ w : List Bool, ∃ t f, t ≤ T w.length ∧ cfgAt M (init M w) t = some f ∧
    step M f = none ∧ (M.acc f.q = true ↔ IsPal w)

/-- The word `x 0ⁿ yᴿ`. -/
def word (n : ℕ) (x y : Fin n → Bool) : List Bool :=
  List.ofFn x ++ (List.replicate n false ++ (List.ofFn y).reverse)

theorem word_length (n : ℕ) (x y : Fin n → Bool) : (word n x y).length = 3 * n := by
  simp [word]
  omega

theorem isPal_word (n : ℕ) (x y : Fin n → Bool) : IsPal (word n x y) ↔ x = y := by
  unfold IsPal word
  constructor
  · intro h
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate,
      List.append_assoc] at h
    have := List.append_inj_left h (by simp)
    exact (List.ofFn_injective this).symm
  · rintro rfl
    simp

theorem word_getElem?_left (n : ℕ) (x y y' : Fin n → Bool) (k : ℕ) (hk : k < 2 * n) :
    (word n x y)[k]? = (word n x y')[k]? := by
  have h : ∀ z : Fin n → Bool,
      (word n x z)[k]? = (List.ofFn x ++ List.replicate n false)[k]? := by
    intro z
    unfold word
    rw [← List.append_assoc]
    exact List.getElem?_append_left (by simp; omega)
  rw [h y, h y']

theorem word_getElem?_right (n : ℕ) (x x' y : Fin n → Bool) (k : ℕ) (hk : n ≤ k) :
    (word n x y)[k]? = (word n x' y)[k]? := by
  have h : ∀ z : Fin n → Bool,
      (word n z y)[k]? = (List.replicate n false ++ (List.ofFn y).reverse)[k - n]? := by
    intro z
    unfold word
    rw [List.getElem?_append_right (by simpa using hk)]
    simp
  rw [h x, h x']

theorem tapeOf_left (n : ℕ) (x y y' : Fin n → Bool) (i : ℤ) (hi : i < 2 * n) :
    tapeOf M (word n x y) i = tapeOf M (word n x y') i := by
  unfold tapeOf
  by_cases h0 : 0 ≤ i
  · simp only [h0, ↓reduceIte]
    rw [word_getElem?_left n x y y' i.toNat (by omega)]
  · simp only [h0, ↓reduceIte]

theorem tapeOf_right (n : ℕ) (x x' y : Fin n → Bool) (i : ℤ) (hi : (n : ℤ) ≤ i) :
    tapeOf M (word n x y) i = tapeOf M (word n x' y) i := by
  unfold tapeOf
  have h0 : 0 ≤ i := by omega
  simp only [h0, ↓reduceIte]
  rw [word_getElem?_right n x x' y i.toNat (by omega)]

/-- **Palindromes on one tape.** If a one-tape machine with state set `Q` decides the
palindromes in time `T`, then `2 ^ n ≤ (n + 1) * (|Q| + 1) ^ (T (3 n) / (n + 1))`. -/
theorem palindrome_lower_bound [Fintype Q] (T : ℕ → ℕ) (hM : DecidesPal M T) (n : ℕ) :
    2 ^ n ≤ (n + 1) * (Fintype.card Q + 1) ^ (T (3 * n) / (n + 1)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Nat.one_le_pow _ _ (Nat.succ_pos _)
  -- the boundaries inside the block of zeros
  obtain ⟨B, hBcard, hBmem⟩ : ∃ B : Finset ℤ, B.card = n + 1 ∧
      ∀ b ∈ B, (n : ℤ) ≤ b ∧ b ≤ 2 * n := by
    refine ⟨(Finset.range (n + 1)).image fun j : ℕ => (n : ℤ) + j, ?_, fun b hb => ?_⟩
    · rw [Finset.card_image_of_injective _ fun a b h => by simpa using h]
      simp
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have := Finset.mem_range.mp hj
      omega
  -- the accepting runs on the palindromes `x 0ⁿ xᴿ`
  have hrun : ∀ x : Fin n → Bool, ∃ t f, t ≤ T (3 * n) ∧
      cfgAt M (init M (word n x x)) t = some f ∧ step M f = none ∧ M.acc f.q = true := by
    intro x
    obtain ⟨t, f, ht, hf, hh, hacc⟩ := hM (word n x x)
    rw [word_length] at ht
    exact ⟨t, f, ht, hf, hh, hacc.mpr ((isPal_word n x x).mpr rfl)⟩
  choose t f ht hf hh hacc using hrun
  -- some boundary has a short crossing sequence
  have hshort : ∀ x, ∃ b ∈ B,
      (crossSeq M b (init M (word n x x)) (t x)).length ≤ T (3 * n) / (n + 1) := by
    intro x
    by_contra hcon
    push Not at hcon
    have h1 : B.card • (T (3 * n) / (n + 1) + 1) ≤
        ∑ b ∈ B, (crossSeq M b (init M (word n x x)) (t x)).length :=
      Finset.card_nsmul_le_sum _ _ _ fun b hb => hcon b hb
    have h2 := sum_crossSeq_le M B (init M (word n x x)) (t x)
    have h3 : T (3 * n) < (n + 1) * (T (3 * n) / (n + 1) + 1) :=
      Nat.lt_mul_div_succ _ (Nat.succ_pos n)
    rw [hBcard, smul_eq_mul] at h1
    exact absurd (h1.trans (h2.trans (ht x))) (not_le.mpr h3)
  choose bx hbx hlen using hshort
  -- the boundary and the sequence determine `x`
  have hinj : Function.Injective fun x : Fin n → Bool =>
      ((⟨bx x, hbx x⟩ : B), fun i : Fin (T (3 * n) / (n + 1)) =>
        (crossSeq M (bx x) (init M (word n x x)) (t x))[i.val]?) := by
    intro x y hxy
    have hb : bx x = bx y := congrArg (fun p => p.1.1) hxy
    have hfun : ∀ i : Fin (T (3 * n) / (n + 1)),
        (crossSeq M (bx x) (init M (word n x x)) (t x))[i.val]? =
          (crossSeq M (bx y) (init M (word n y y)) (t y))[i.val]? :=
      fun i => congrFun (congrArg Prod.snd hxy) i
    have hC : crossSeq M (bx x) (init M (word n x x)) (t x) =
        crossSeq M (bx x) (init M (word n y y)) (t y) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < T (3 * n) / (n + 1)
      · have := hfun ⟨i, hi⟩
        rw [← hb] at this
        exact this
      · have hx := hlen x
        have hy := hlen y
        rw [← hb] at hy
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    obtain ⟨hnb, hb2⟩ := hBmem _ (hbx x)
    have hpos0 : (0 : ℤ) < bx x := by omega
    obtain ⟨t₃, f₃, hf₃, hh₃, hq₃⟩ := cut_paste M (b := bx x)
      (c₁ := init M (word n x x)) (c₂ := init M (word n y y)) (c₃ := init M (word n x y))
      rfl rfl hpos0 hpos0
      (fun i hi => tapeOf_left M n x y x i (by omega))
      (fun i hi => tapeOf_right M n x y y i (by omega))
      (hf x) (hh x) (hf y) (hh y) hC
    have hacc₃ : M.acc f₃.q = true := by
      rcases hq₃ with h | h
      · rw [h]
        exact hacc x
      · rw [h]
        exact hacc y
    obtain ⟨t', f', -, hf', hh', hiff⟩ := hM (word n x y)
    obtain rfl : f' = f₃ := halt_unique M hf' hh' hf₃ hh₃
    exact (isPal_word n x y).mp (hiff.mp hacc₃)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [hBcard] using hcard

/-- **Quadratic time.** If `(n + 1) * (|Q| + 1) ^ k < 2 ^ n`, the machine needs at least
`(n + 1) * (k + 1)` steps on some input of length `3 n`. Taking `k` about
`(n - log₂ (n + 1)) / log₂ (|Q| + 1)` gives a bound of order `n ^ 2`. -/
theorem palindrome_time [Fintype Q] (T : ℕ → ℕ) (hM : DecidesPal M T) (n k : ℕ)
    (hk : (n + 1) * (Fintype.card Q + 1) ^ k < 2 ^ n) : (n + 1) * (k + 1) ≤ T (3 * n) := by
  by_contra hcon
  have hlt : T (3 * n) / (n + 1) < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos n), Nat.mul_comm (k + 1) (n + 1)]
    exact not_le.mp hcon
  have h := palindrome_lower_bound M T hM n
  have hpow : (Fintype.card Q + 1) ^ (T (3 * n) / (n + 1)) ≤ (Fintype.card Q + 1) ^ k :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  exact absurd (h.trans (Nat.mul_le_mul_left _ hpow)) (not_le.mpr hk)

end PvsNP.OneTape
