import PvsNP.Oracle.Machine

/-!
# Building an oracle in stages

The oracle constructions that diagonalize against all machines share one skeleton. A stage
holds the oracle built so far and a bound `b`. A rule turns stage `i` into stage `i + 1` by
choosing a fresh word `X` at least as long as the bound, changing the oracle only at pairs
whose first component is `X`, and raising the bound above `|X|`.

For any such rule the stages converge to a limit oracle `lim`, and `lim` agrees with stage
`i` on every pair whose first component is shorter than that stage's bound. A run that only
asks such questions therefore cannot tell the stage from the limit.
-/

namespace PvsNP

/-- The oracle built so far, and a bound: at first components of length `≥ b` the oracle is
still the base oracle, and later stages only touch such first components. -/
structure Stage where
  /-- the oracle so far -/
  O : Oracle
  /-- the bound -/
  b : ℕ

/-- A rule for extending stages, starting from a base oracle. -/
structure StageRule where
  /-- the oracle before any stage has acted -/
  base : Oracle
  /-- the next stage -/
  next : ℕ → Stage → Stage
  /-- the fresh word the stage works on -/
  X : ℕ → Stage → Word
  /-- the fresh word is beyond the current bound -/
  le_X : ∀ i s, s.b ≤ (X i s).length
  /-- the new bound is beyond the fresh word -/
  X_lt : ∀ i s, (X i s).length < (next i s).b
  /-- the oracle changes only at the fresh word -/
  next_O : ∀ i s u v, u ≠ X i s → (next i s).O u v = s.O u v

namespace StageRule

variable (R : StageRule)

/-- The sequence of stages, starting from the base oracle. -/
def stage : ℕ → Stage
  | 0 => ⟨R.base, 0⟩
  | i + 1 => R.next i (stage i)

theorem b_lt (i : ℕ) : (R.stage i).b < (R.stage (i + 1)).b :=
  lt_of_le_of_lt (R.le_X i (R.stage i)) (R.X_lt i (R.stage i))

theorem b_mono {i j : ℕ} (h : i ≤ j) : (R.stage i).b ≤ (R.stage j).b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (le_of_lt (R.b_lt j))

theorem le_b (i : ℕ) : i ≤ (R.stage i).b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have := R.b_lt i
    omega

/-- A stage does not change the oracle below its bound. -/
theorem succ_O {i : ℕ} {u : Word} (v : Word) (h : u.length < (R.stage i).b) :
    (R.stage (i + 1)).O u v = (R.stage i).O u v := by
  refine R.next_O i (R.stage i) u v fun hu => ?_
  have h1 := R.le_X i (R.stage i)
  rw [← hu] at h1
  omega

/-- At and beyond its bound, a stage's oracle is still the base oracle. -/
theorem O_base (i : ℕ) {u : Word} (v : Word) (h : (R.stage i).b ≤ u.length) :
    (R.stage i).O u v = R.base u v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt := R.b_lt i
    have hne : u ≠ R.X i (R.stage i) := by
      intro hu
      have h2 := R.X_lt i (R.stage i)
      rw [← hu] at h2
      exact absurd h (not_le.mpr h2)
    change (R.next i (R.stage i)).O u v = R.base u v
    rw [R.next_O i (R.stage i) u v hne]
    exact ih (by omega)

theorem O_stable {i j : ℕ} (hij : i ≤ j) {u : Word} (v : Word)
    (h : u.length < (R.stage i).b) : (R.stage j).O u v = (R.stage i).O u v := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [R.succ_O v (lt_of_lt_of_le h (R.b_mono hj)), ih]

/-- The limit oracle. -/
def lim : Oracle := fun u v => (R.stage (u.length + 1)).O u v

/-- The limit agrees with stage `i` below that stage's bound. -/
theorem lim_eq {i : ℕ} {u : Word} (v : Word) (h : u.length < (R.stage i).b) :
    R.lim u v = (R.stage i).O u v := by
  unfold lim
  rcases le_total i (u.length + 1) with hi | hi
  · exact R.O_stable hi v h
  · exact (R.O_stable hi v (R.le_b (u.length + 1))).symm

/-- At a stage's own fresh word, the limit is what that stage decided. -/
theorem lim_X (i : ℕ) (v : Word) :
    R.lim (R.X i (R.stage i)) v = (R.next i (R.stage i)).O (R.X i (R.stage i)) v :=
  R.lim_eq (i := i + 1) v (R.X_lt i (R.stage i))

/-- Before a stage acts, the oracle at its fresh word is the base oracle. -/
theorem stage_O_X (i : ℕ) (v : Word) :
    (R.stage i).O (R.X i (R.stage i)) v = R.base (R.X i (R.stage i)) v :=
  R.O_base i v (R.le_X i (R.stage i))

end StageRule

end PvsNP
