import PvsNP.Oracle.Compl

/-!
# An oracle relative to which P ≠ NP ∩ coNP

For a flag bit `f` let `flagLang f A = {x | ∃ w, |w| ≤ |x| ∧ A x (f :: w)}`. Both languages
are in `NP^A` for every `A`. We build `A` so that every row `A x ·` consists of exactly one
pair, of the form `f :: w` with `|w| ≤ |x|`. Then the two languages are complements of each
other, so `flagLang true A ∈ NP^A ∩ coNP^A`: the single pair in a row is a certificate for
membership or for non-membership, according to its flag.

The base oracle has the pair `(x, [false])` in every row. Stage `i` picks a fresh `x = 0ⁿ`
and runs the `i`-th machine on `x` against the oracle so far **with the row of `x` emptied**.
The run asks fewer than `2 ^ n` questions, so some `w` of length `n` has neither `true :: w`
nor `false :: w` asked about. The row of `x` is then replaced by the single pair
`(x, f :: w)`, with `f` the opposite of the machine's verdict. The run does not notice.
-/

open Turing

namespace PvsNP

/-! ## The two languages and their verifiers -/

/-- `x` is in the language iff the row of `x` has a pair with flag `f`. -/
def flagLang (f : Bool) (A : Oracle) : Lang :=
  {x | ∃ w : Word, w.length ≤ x.length ∧ A x (f :: w) = true}

/-- Label 0: push the flag onto the witness stack. -/
def flagS0 (f : Bool) : TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 2) (Fin 2) :=
  .push 1 (fun _ => encSym f) (.goto fun _ => 1)

/-- Label 1: write the oracle's answer on the output and halt. -/
def flagS1 : TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 2) (Fin 2) :=
  .push 2 (fun v => if v = 1 then 1 else 0) .halt

/-- The program of the verifier. -/
def flagProg (f : Bool) : Fin 2 → TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 2) (Fin 2) :=
  fun l => if l = 0 then flagS0 f else flagS1

/-- The verifier: push the flag onto the witness, then write down the oracle's answer about
(input, flagged witness). Its query stacks are the input stack and the witness stack. -/
def flagV (f : Bool) : OMachine where
  a := 1
  b := 2
  c := 2
  s := 0
  m := flagProg f
  main := 0
  init := 0
  kout := 2
  kq₁ := 0
  kq₂ := 1
  ans := fun _ b => if b then 1 else 0

/-- A configuration of `flagV f`. -/
def flagCfg (f : Bool) (l : Option (Fin 2)) (v : Fin 2) (S : Fin 3 → List (Fin 2)) :
    (flagV f).Cfg := ⟨l, v, S⟩

theorem update_nil_one_zero (s₀ s₁ : List (Fin 2)) :
    Function.update (Function.update (fun _ : Fin 3 => ([] : List (Fin 2))) 1 s₁) 0 s₀ =
      stk3 s₀ s₁ [] := by
  funext k
  fin_cases k <;> simp [stk3, Function.update]

theorem flagV_initV (f : Bool) (x w : Word) :
    (flagV f).initV x w = flagCfg f (some 0) 0 (stk3 (x.map encSym) (w.map encSym) []) := by
  change flagCfg f (some 0) 0 (Function.update (Function.update
    (fun _ : Fin 3 => ([] : List (Fin 2))) 1 (w.map encSym)) 0 (x.map encSym)) = _
  rw [update_nil_one_zero]

theorem flagV_step (f : Bool) (O : Oracle) (l : Fin 2) (v : Fin 2) (s₀ s₁ s₂ : List (Fin 2)) :
    (flagV f).step O (flagCfg f (some l) v (stk3 s₀ s₁ s₂)) =
      some (TM2.stepAux (flagProg f l)
        (if O (s₀.map decSym) (s₁.map decSym) then (1 : Fin 2) else 0) (stk3 s₀ s₁ s₂)) :=
  rfl

theorem flagS0_stepAux (f : Bool) (v : Fin 2) (s₀ s₁ : List (Fin 2)) :
    TM2.stepAux (flagS0 f) v (stk3 s₀ s₁ []) = ⟨some 1, v, stk3 s₀ (encSym f :: s₁) []⟩ := by
  change (⟨some 1, v, Function.update (stk3 s₀ s₁ []) 1 (encSym f :: s₁)⟩ :
    TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 2) (Fin 2)) = _
  rw [stk3_update_one]

theorem flagS1_stepAux (v : Fin 2) (s₀ s₁ : List (Fin 2)) :
    TM2.stepAux flagS1 v (stk3 s₀ s₁ []) =
      ⟨none, v, stk3 s₀ s₁ [if v = 1 then 1 else 0]⟩ := by
  change (⟨none, v, Function.update (stk3 s₀ s₁ []) 2 _⟩ :
    TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 2) (Fin 2)) = _
  rw [stk3_update_two]
  rfl

theorem flagV_accepts (f : Bool) (O : Oracle) (x w : Word) {T : ℕ} (hT : 2 ≤ T) :
    (flagV f).AcceptsIn O x w T ↔ O x (f :: w) = true := by
  -- first step: push the flag
  have h₁ : iter ((flagV f).step O) ((flagV f).initV x w) 1 =
      some (flagCfg f (some 1)
        (if O ((x.map (encSym (s := 0))).map decSym) ((w.map (encSym (s := 0))).map decSym)
          then 1 else 0)
        (stk3 (x.map encSym) (encSym f :: w.map encSym) [])) := by
    change (flagV f).step O ((flagV f).initV x w) = _
    rw [flagV_initV, flagV_step]
    change some (TM2.stepAux (flagS0 f) _ _) = _
    rw [flagS0_stepAux]
    rfl
  -- second step: report the answer about (x, f :: w)
  have hq₂ : (encSym (s := 0) f :: w.map encSym).map decSym = f :: w := by
    rw [List.map_cons, decSym_encSym, map_decSym_map_encSym]
  have h₂ : ∀ v : Fin 2, iter ((flagV f).step O)
      (flagCfg f (some 1) v (stk3 (x.map encSym) (encSym f :: w.map encSym) [])) 1 =
      some (flagCfg f none (if O x (f :: w) then 1 else 0)
        (stk3 (x.map encSym) (encSym f :: w.map encSym)
          [if (if O x (f :: w) then (1 : Fin 2) else 0) = 1 then 1 else 0])) := by
    intro v
    change (flagV f).step O
      (flagCfg f (some 1) v (stk3 (x.map encSym) (encSym f :: w.map encSym) [])) = _
    rw [flagV_step, map_decSym_map_encSym, hq₂]
    change some (TM2.stepAux flagS1 _ _) = _
    rw [flagS1_stepAux]
    rfl
  have hrun := iter_trans h₁ (h₂ _)
  unfold OMachine.AcceptsIn
  rw [OMachine.accFrom_iff_of_run hT hrun rfl]
  change some (if (if O x (f :: w) then (1 : Fin 2) else 0) = 1 then (1 : Fin 2) else 0) =
    some (1 : Fin 2) ↔ _
  cases O x (f :: w) <;> decide

/-- Both flag languages are in `NP^O`, for every oracle `O`. -/
theorem flagLang_inNPO (f : Bool) (O : Oracle) : InNPO O (flagLang f O) := by
  refine ⟨flagV f, 2, Polynomial.X, fun x => ?_⟩
  have h2 : (2 : Polynomial ℕ).eval x.length = 2 := by simp
  rw [h2, Polynomial.eval_X]
  constructor
  · rintro ⟨w, hw, hA⟩
    exact ⟨w, hw, (flagV_accepts f O x w le_rfl).mpr hA⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, hw, (flagV_accepts f O x w le_rfl).mp hacc⟩

/-- A row consisting of exactly one pair, flagged, with a short witness. -/
def RowOK (O : Oracle) (u : Word) : Prop :=
  ∃ (f : Bool) (w : Word), w.length ≤ u.length ∧ ∀ v, O u v = true ↔ v = f :: w

/-- If every row is such a single pair, the two flag languages are complements. -/
theorem flagLang_compl (A : Oracle) (h : ∀ u, RowOK A u) :
    (flagLang true A)ᶜ = flagLang false A := by
  ext x
  obtain ⟨f, w, hw, hrow⟩ := h x
  constructor
  · intro hnot
    cases f with
    | true => exact absurd (show x ∈ flagLang true A from ⟨w, hw, (hrow _).mpr rfl⟩) hnot
    | false => exact ⟨w, hw, (hrow _).mpr rfl⟩
  · rintro ⟨w', -, hA⟩ ⟨w'', -, hA'⟩
    have h1 := (hrow _).mp hA
    have h2 := (hrow _).mp hA'
    rw [← h2] at h1
    simp at h1

/-! ## The stage construction -/

/-- An oracle with one row emptied. -/
def emptyRow (O : Oracle) (x : Word) : Oracle := fun u v => if u = x then false else O u v

section Construction

variable (e : ℕ → OMachine × (ℕ → ℕ)) (he : ∀ i N, ∃ n, N ≤ n ∧ (e i).2 n < 2 ^ n)

section Next

variable (i : ℕ) (s : Stage)

/-- Does the machine accept the stage's input, with that input's row emptied? -/
def nAcc : Prop :=
  (e i).1.AccFrom (emptyRow s.O (stX e he i s)) ((e i).1.initD (stX e he i s)) (stT e he i s)

/-- A word `w` such that no question of the run has second component `_ :: w`. -/
noncomputable def nW : Word :=
  ((e i).1.exists_avoiding (emptyRow s.O (stX e he i s)) ((e i).1.initD (stX e he i s))
    (fun d => ((e i).1.q₂ d).tail) (stT_lt e he i s)).choose

theorem nW_length : (nW e he i s).length = stN e he i s :=
  ((e i).1.exists_avoiding (emptyRow s.O (stX e he i s)) ((e i).1.initD (stX e he i s))
    (fun d => ((e i).1.q₂ d).tail) (stT_lt e he i s)).choose_spec.1

theorem nW_avoid : ∀ k < stT e he i s, ∀ d,
    (e i).1.run (emptyRow s.O (stX e he i s)) ((e i).1.initD (stX e he i s)) k = some d →
      ((e i).1.q₂ d).tail ≠ nW e he i s :=
  ((e i).1.exists_avoiding (emptyRow s.O (stX e he i s)) ((e i).1.initD (stX e he i s))
    (fun d => ((e i).1.q₂ d).tail) (stT_lt e he i s)).choose_spec.2

open Classical in
/-- The flag of the new pair: the opposite of the machine's verdict. -/
noncomputable def nFlag : Bool := decide (¬ nAcc e he i s)

theorem nFlag_eq_true : nFlag e he i s = true ↔ ¬ nAcc e he i s := by
  simp [nFlag]

/-- One stage: replace the row of the stage's input by the single pair `(x, flag :: w)`. -/
noncomputable def nNext : Stage where
  O := fun u v =>
    if u = stX e he i s then decide (v = nFlag e he i s :: nW e he i s) else s.O u v
  b := stN e he i s + stT e he i s * (e i).1.pushB + 1

theorem nNext_b : (nNext e he i s).b = stN e he i s + stT e he i s * (e i).1.pushB + 1 := rfl

theorem nNext_O_of_ne {u : Word} (v : Word) (h : u ≠ stX e he i s) :
    (nNext e he i s).O u v = s.O u v := by
  simp [nNext, h]

theorem nNext_O_self (v : Word) :
    (nNext e he i s).O (stX e he i s) v = true ↔ v = nFlag e he i s :: nW e he i s := by
  simp [nNext]

end Next

/-- The rule of the construction. Every row of the base oracle is the pair `[false]`. -/
noncomputable def nRule : StageRule where
  base := fun _ v => decide (v = [false])
  next := nNext e he
  X := stX e he
  le_X := fun i s => by
    rw [stX_length]
    exact stN_ge e he i s
  X_lt := fun i s => by
    rw [stX_length, nNext_b]
    omega
  next_O := fun i s _ v h => nNext_O_of_ne e he i s v h

/-- The oracle of the construction. -/
noncomputable def nOracle : Oracle := (nRule e he).lim

/-- Every row of every stage is a single flagged pair. -/
theorem stage_rowOK (i : ℕ) (u : Word) : RowOK ((nRule e he).stage i).O u := by
  induction i with
  | zero =>
    refine ⟨false, [], Nat.zero_le _, fun v => ?_⟩
    change decide (v = [false]) = true ↔ _
    simp
  | succ i ih =>
    by_cases hu : u = stX e he i ((nRule e he).stage i)
    · subst hu
      refine ⟨nFlag e he i ((nRule e he).stage i), nW e he i ((nRule e he).stage i), ?_,
        fun v => nNext_O_self e he i ((nRule e he).stage i) v⟩
      rw [nW_length, stX_length]
    · obtain ⟨f, w, hw, h⟩ := ih
      refine ⟨f, w, hw, fun v => ?_⟩
      have hstep : ((nRule e he).stage (i + 1)).O u v = ((nRule e he).stage i).O u v :=
        nNext_O_of_ne e he i ((nRule e he).stage i) v hu
      rw [hstep]
      exact h v

/-- Every row of the limit oracle is a single flagged pair. -/
theorem nOracle_rowOK (u : Word) : RowOK (nOracle e he) u :=
  stage_rowOK e he (u.length + 1) u

/-- The `i`-th machine, run for its time bound with the limit oracle, gets the `i`-th
stage's input wrong. -/
theorem n_diag (i : ℕ) :
    ¬ ((e i).1.AccFrom (nOracle e he)
          ((e i).1.initD (stX e he i ((nRule e he).stage i)))
          (stT e he i ((nRule e he).stage i)) ↔
        stX e he i ((nRule e he).stage i) ∈ flagLang true (nOracle e he)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (nRule e he).stage i := ⟨_, rfl⟩
  rw [← hs]
  have hb : ((nRule e he).stage (i + 1)).b =
      stN e he i s + stT e he i s * (e i).1.pushB + 1 := by
    rw [hs]
    rfl
  have hnext : ∀ u v, ((nRule e he).stage (i + 1)).O u v = (nNext e he i s).O u v := by
    intro u v
    rw [hs]
    rfl
  -- the run against the limit oracle is the run with the row emptied
  have hacc : (e i).1.AccFrom (nOracle e he) ((e i).1.initD (stX e he i s))
      (stT e he i s) ↔ nAcc e he i s := by
    symm
    refine (e i).1.accFrom_congr fun k hk d hd => ?_
    have hlen := (e i).1.q₁_length_le _ hd
    have hinit := (e i).1.initD_stk_length_le (stX e he i s) (e i).1.kq₁
    rw [stX_length] at hinit
    have hmul : k * (e i).1.pushB ≤ stT e he i s * (e i).1.pushB :=
      Nat.mul_le_mul_right _ (le_of_lt hk)
    have hlt : ((e i).1.q₁ d).length < ((nRule e he).stage (i + 1)).b := by
      rw [hb]
      omega
    unfold nOracle
    rw [(nRule e he).lim_eq _ hlt, hnext]
    by_cases hq : (e i).1.q₁ d = stX e he i s
    · have hne : (e i).1.q₂ d ≠ nFlag e he i s :: nW e he i s := by
        intro heq
        refine nW_avoid e he i s k hk d hd ?_
        rw [heq]
        rfl
      simp [emptyRow, nNext, hq, hne]
    · simp [emptyRow, nNext, hq]
  -- membership of the stage's input is the flag
  have hmem : stX e he i s ∈ flagLang true (nOracle e he) ↔ ¬ nAcc e he i s := by
    have hxlt : (stX e he i s).length < ((nRule e he).stage (i + 1)).b := by
      rw [hb, stX_length]
      omega
    have hlim : ∀ v, nOracle e he (stX e he i s) v = (nNext e he i s).O (stX e he i s) v :=
      fun v => by
        unfold nOracle
        rw [(nRule e he).lim_eq _ hxlt, hnext]
    rw [← nFlag_eq_true]
    constructor
    · rintro ⟨w, -, hw⟩
      rw [hlim] at hw
      have h := (nNext_O_self e he i s _).mp hw
      exact (List.cons.inj h).1.symm
    · intro hflag
      refine ⟨nW e he i s, by rw [nW_length, stX_length], ?_⟩
      rw [hlim, nNext_O_self, hflag]
  rw [hacc, hmem]
  exact fun h => (not_iff_self (a := nAcc e he i s)) h.symm

/-- The `i`-th machine does not decide `flagLang true` within the `i`-th time bound. -/
theorem n_not_decided (i : ℕ) :
    ¬ (e i).1.DecidesIn (nOracle e he) (flagLang true (nOracle e he)) (e i).2 := by
  intro hM
  refine n_diag e he i ?_
  have h := hM.mem_iff (stX e he i ((nRule e he).stage i))
  rw [stX_length] at h
  exact h.symm

end Construction

/-! ## The oracle -/

/-- The oracle separating P from NP ∩ coNP. -/
noncomputable def ncO : Oracle := nOracle sepE sepE_small

theorem ncO_not_decided (M : OMachine) (t : Polynomial ℕ ⊕ Unit) :
    ¬ M.DecidesIn ncO (flagLang true ncO) (timeOf t) := by
  obtain ⟨i, hi⟩ := enumMT_surjective (M, t)
  have h := n_not_decided sepE sepE_small i
  have h1 : (sepE i).1 = M := by simp [sepE, hi]
  have h2 : (sepE i).2 = timeOf t := by simp [sepE, hi]
  rw [h1, h2] at h
  exact h

theorem flagLang_ncO_inNPO : flagLang true ncO ∈ NPO ncO := flagLang_inNPO true ncO

theorem flagLang_ncO_in_coNPO : flagLang true ncO ∈ coNPO ncO := by
  change (flagLang true ncO)ᶜ ∈ NPO ncO
  rw [flagLang_compl ncO (nOracle_rowOK sepE sepE_small)]
  exact flagLang_inNPO false ncO

theorem flagLang_ncO_not_inPO : flagLang true ncO ∉ PO ncO :=
  fun ⟨M, p, hM⟩ => ncO_not_decided M (.inl p) hM

/-- Relative to `ncO`, a language in `NP ∩ coNP` is not decided by any machine within
`2 ^ n - 1` steps. -/
theorem flagLang_ncO_exponential (M : OMachine) :
    ¬ M.DecidesIn ncO (flagLang true ncO) fun n => 2 ^ n - 1 :=
  ncO_not_decided M (.inr ())

/-- **Baker–Gill–Solovay.** There is an oracle `A` with `P^A ≠ NP^A ∩ coNP^A`. -/
theorem exists_oracle_P_ne_NP_inter_coNP : ∃ A : Oracle, PO A ≠ NPO A ∩ coNPO A := by
  refine ⟨ncO, fun h => flagLang_ncO_not_inPO ?_⟩
  rw [h]
  exact ⟨flagLang_ncO_inNPO, flagLang_ncO_in_coNPO⟩

end PvsNP
