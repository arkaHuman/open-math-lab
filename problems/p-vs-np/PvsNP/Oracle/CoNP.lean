import PvsNP.Oracle.Separation
import PvsNP.Oracle.Collapse

/-!
# An oracle relative to which NP ≠ coNP

`sepLang A = {x | ∃ w, |w| ≤ |x| ∧ A x w}` is in `NP^A` for every `A`. We build `A` so that
its complement is not in `NP^A`. This is the second separation of Baker, Gill and Solovay.

Stage `i` handles the `i`-th triple (verifier `V`, time polynomial `p`, witness polynomial
`q`), which is supposed to verify **non**-membership. It picks a fresh `x = 0ⁿ` with
`p(n) < 2 ^ n`.

* If `V` accepts `(x, y)` for some short `y` against the oracle so far, fix such a `y`. Its
  run asks fewer than `2 ^ n` questions, so some `w` of length `n` is not asked about. Add
  `(x, w)`. Now `x ∈ sepLang A`, but `V` still accepts `(x, y)`: it certifies a falsehood.
* Otherwise add nothing. Then `x ∉ sepLang A`, and no short witness makes `V` accept: it
  misses a truth.
-/

namespace PvsNP

/-- The class coNP relative to `O`. -/
def coNPO (O : Oracle) : Set Lang := {L | Lᶜ ∈ NPO O}

section Construction

variable (e : ℕ → OMachine × Polynomial ℕ × Polynomial ℕ)

section Next

variable (i : ℕ) (s : Stage)

/-- The input length used at this stage. -/
noncomputable def cN : ℕ := (exists_poly_lt_two_pow (e i).2.1 s.b).choose

theorem cN_ge : s.b ≤ cN e i s := (exists_poly_lt_two_pow (e i).2.1 s.b).choose_spec.1

/-- The time allowed at this stage. -/
noncomputable def cT : ℕ := (e i).2.1.eval (cN e i s)

theorem cT_lt : cT e i s < 2 ^ cN e i s :=
  (exists_poly_lt_two_pow (e i).2.1 s.b).choose_spec.2

/-- The input used at this stage. -/
noncomputable def cX : Word := List.replicate (cN e i s) false

theorem cX_length : (cX e i s).length = cN e i s := List.length_replicate

/-- Some short witness is accepted against the oracle so far. -/
def cAcc : Prop :=
  ∃ y : Word, y.length ≤ (e i).2.2.eval (cN e i s) ∧
    (e i).1.AcceptsIn s.O (cX e i s) y (cT e i s)

open Classical in
/-- An accepted witness, if there is one. -/
noncomputable def cY : Word := if h : cAcc e i s then h.choose else []

theorem cY_spec (h : cAcc e i s) :
    (cY e i s).length ≤ (e i).2.2.eval (cN e i s) ∧
      (e i).1.AcceptsIn s.O (cX e i s) (cY e i s) (cT e i s) := by
  unfold cY
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- A second component never asked about during the run on the chosen witness. -/
noncomputable def cW : Word :=
  ((e i).1.exists_unqueried s.O ((e i).1.initV (cX e i s) (cY e i s)) (cT_lt e i s)).choose

theorem cW_length : (cW e i s).length = cN e i s :=
  ((e i).1.exists_unqueried s.O ((e i).1.initV (cX e i s) (cY e i s))
    (cT_lt e i s)).choose_spec.1

theorem cW_unqueried : ∀ k < cT e i s, ∀ d,
    (e i).1.run s.O ((e i).1.initV (cX e i s) (cY e i s)) k = some d →
      (e i).1.q₂ d ≠ cW e i s :=
  ((e i).1.exists_unqueried s.O ((e i).1.initV (cX e i s) (cY e i s))
    (cT_lt e i s)).choose_spec.2

open Classical in
/-- One stage: add the pair `(cX, cW)` exactly when some witness is accepted. -/
noncomputable def cNext : Stage where
  O := fun u v => if cAcc e i s ∧ u = cX e i s ∧ v = cW e i s then true else s.O u v
  b := cN e i s + (e i).2.2.eval (cN e i s) + cT e i s * (e i).1.pushB + 1

theorem cNext_b : (cNext e i s).b =
    cN e i s + (e i).2.2.eval (cN e i s) + cT e i s * (e i).1.pushB + 1 := rfl

theorem cNext_O_of_ne {u : Word} (v : Word) (h : u ≠ cX e i s) :
    (cNext e i s).O u v = s.O u v := by
  simp [cNext, h]

theorem cNext_O_of_ne_w (u : Word) {v : Word} (h : v ≠ cW e i s) :
    (cNext e i s).O u v = s.O u v := by
  simp [cNext, h]

theorem cNext_O_of_not (h : ¬ cAcc e i s) : (cNext e i s).O = s.O := by
  funext u v
  simp [cNext, h]

theorem cNext_O_self (v : Word) (h : ∀ v, s.O (cX e i s) v = false) :
    (cNext e i s).O (cX e i s) v = true ↔ cAcc e i s ∧ v = cW e i s := by
  simp [cNext, h]

end Next

/-- The rule of the construction. -/
noncomputable def cRule : StageRule where
  base := fun _ _ => false
  next := cNext e
  X := cX e
  le_X := fun i s => by
    rw [cX_length]
    exact cN_ge e i s
  X_lt := fun i s => by
    rw [cX_length, cNext_b]
    omega
  next_O := fun i s _ v h => cNext_O_of_ne e i s v h

/-- The oracle of the construction. -/
noncomputable def cOracle : Oracle := (cRule e).lim

/-- The `i`-th triple does not verify non-membership in `sepLang`. -/
theorem c_diag (i : ℕ) :
    ¬ ∀ x : Word, x ∉ sepLang (cOracle e) ↔
      ∃ y : Word, y.length ≤ (e i).2.2.eval x.length ∧
        (e i).1.AcceptsIn (cOracle e) x y ((e i).2.1.eval x.length) := by
  intro hV
  obtain ⟨s, hs⟩ : ∃ s, s = (cRule e).stage i := ⟨_, rfl⟩
  have hb : ((cRule e).stage (i + 1)).b =
      cN e i s + (e i).2.2.eval (cN e i s) + cT e i s * (e i).1.pushB + 1 := by
    rw [hs]
    rfl
  have hnext : ∀ u v, ((cRule e).stage (i + 1)).O u v = (cNext e i s).O u v := by
    intro u v
    rw [hs]
    rfl
  have hV' : cX e i s ∉ sepLang (cOracle e) ↔
      ∃ y : Word, y.length ≤ (e i).2.2.eval (cN e i s) ∧
        (e i).1.AcceptsIn (cOracle e) (cX e i s) y (cT e i s) := by
    have h := hV (cX e i s)
    rw [cX_length] at h
    exact h
  -- on short witnesses, the limit oracle and the next stage give the same runs
  have hrun : ∀ y : Word, y.length ≤ (e i).2.2.eval (cN e i s) →
      ((e i).1.AcceptsIn (cOracle e) (cX e i s) y (cT e i s) ↔
        (e i).1.AcceptsIn (cNext e i s).O (cX e i s) y (cT e i s)) := by
    intro y hy
    symm
    refine (e i).1.accFrom_congr fun k hk d hd => ?_
    have hlen := (e i).1.q₁_length_le _ hd
    have hinit := (e i).1.initV_stk_length_le (cX e i s) y (e i).1.kq₁
    rw [cX_length] at hinit
    have hmul : k * (e i).1.pushB ≤ cT e i s * (e i).1.pushB :=
      Nat.mul_le_mul_right _ (le_of_lt hk)
    have hlt : ((e i).1.q₁ d).length < ((cRule e).stage (i + 1)).b := by
      rw [hb]
      omega
    unfold cOracle
    rw [(cRule e).lim_eq _ hlt, hnext]
  have hxlt : (cX e i s).length < ((cRule e).stage (i + 1)).b := by
    rw [hb, cX_length]
    omega
  have hfalse : ∀ v, s.O (cX e i s) v = false := by
    intro v
    rw [hs]
    exact (cRule e).stage_O_X i v
  have hlim : ∀ v, cOracle e (cX e i s) v = (cNext e i s).O (cX e i s) v := fun v => by
    unfold cOracle
    rw [(cRule e).lim_eq _ hxlt, hnext]
  by_cases hacc : cAcc e i s
  · -- the chosen witness is still accepted, but the stage put `cX` into the language
    obtain ⟨hylen, hyacc⟩ := cY_spec e i s hacc
    have h1 : (e i).1.AcceptsIn (cNext e i s).O (cX e i s) (cY e i s) (cT e i s) := by
      refine ((e i).1.accFrom_congr fun k hk d hd => ?_).mp hyacc
      exact (cNext_O_of_ne_w e i s _ (cW_unqueried e i s k hk d hd)).symm
    have h2 : cX e i s ∉ sepLang (cOracle e) :=
      hV'.mpr ⟨cY e i s, hylen, (hrun _ hylen).mpr h1⟩
    refine h2 ⟨cW e i s, by rw [cW_length, cX_length], ?_⟩
    rw [hlim]
    exact (cNext_O_self e i s _ hfalse).mpr ⟨hacc, rfl⟩
  · -- nothing was added, so `cX` is outside the language, yet no witness is accepted
    have h2 : cX e i s ∉ sepLang (cOracle e) := by
      rintro ⟨w, -, hw⟩
      rw [hlim] at hw
      exact hacc ((cNext_O_self e i s w hfalse).mp hw).1
    obtain ⟨y, hy, hyacc⟩ := hV'.mp h2
    have h3 := (hrun y hy).mp hyacc
    rw [cNext_O_of_not e i s hacc] at h3
    exact hacc ⟨y, hy, h3⟩

end Construction

/-- The oracle separating NP from coNP. -/
noncomputable def coO : Oracle := cOracle enumV

/-- The complement of `sepLang coO` is not in `NP^coO`. -/
theorem sepLang_compl_not_inNPO : ¬ InNPO coO (sepLang coO)ᶜ := by
  rintro ⟨V, p, q, hV⟩
  obtain ⟨i, hi⟩ := enumV_surjective (V, p, q)
  refine c_diag enumV i fun x => ?_
  rw [hi]
  exact hV x

/-- **Baker–Gill–Solovay.** There is an oracle `A` with `NP^A ≠ coNP^A`. -/
theorem exists_oracle_NP_ne_coNP : ∃ A : Oracle, NPO A ≠ coNPO A := by
  refine ⟨coO, fun h => sepLang_compl_not_inNPO ?_⟩
  have hmem : sepLang coO ∈ NPO coO := sepLang_inNPO coO
  rw [h] at hmem
  exact hmem

end PvsNP
