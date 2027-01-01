import PvsNP.Oracle.Stages

/-!
# An oracle relative to which P ≠ NP

For an oracle `A` let `sepLang A = {x | ∃ w, |w| ≤ |x| ∧ A x w}`. This language is in `NP^A`
for every `A`: the verifier asks the oracle about (input, witness) and repeats the answer.

We build `A` in stages so that no oracle machine decides `sepLang A` within any of countably
many given time bounds `T`, each satisfying `T n < 2 ^ n` for infinitely many `n`. Stage `i`
handles the `i`-th pair (machine, time bound). It picks a length `n` beyond everything
earlier stages looked at, with `T n < 2 ^ n`, and runs the machine on `x = 0ⁿ` for `T n`
steps against the oracle built so far. If the machine accepts, nothing is added, so
`x ∉ sepLang A`. If not, some `w` of length `n` was never asked about together with `x`
(there are `2 ^ n` of them and fewer steps), and `(x, w)` is added, so `x ∈ sepLang A` while
the run is unchanged. Either way the machine is wrong on `x`.

Taking the time bounds to be all polynomials and `2 ^ n - 1` gives one oracle `sepO` relative
to which a language with a one-step verifier is outside P, and is in fact not decided by any
machine within `2 ^ n - 1` steps.
-/

open Turing Filter Topology

namespace PvsNP

/-! ## Polynomials are eventually below `2 ^ n` -/

theorem poly_eval_le_pow (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hi')

theorem exists_poly_lt_two_pow (p : Polynomial ℕ) (N : ℕ) :
    ∃ n, N ≤ n ∧ p.eval n < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt p.natDegree (r := (2 : ℝ)) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = p.eval 1 := ⟨_, rfl⟩
  have hc : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hpos : (0 : ℝ) < 1 / ((C : ℝ) + 1) := by positivity
  have hev := (h.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (max N 1))
  obtain ⟨n, hn, hN⟩ := hev.exists
  refine ⟨n, le_trans (le_max_left _ _) hN, ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hN
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ h2 hc] at hn
  have hreal : ((C * n ^ p.natDegree : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) p.natDegree]
  have hnat : C * n ^ p.natDegree < 2 ^ n := by exact_mod_cast hreal
  rw [hC] at hnat
  exact lt_of_le_of_lt (poly_eval_le_pow p n hn1) hnat

/-! ## The language and its verifier -/

/-- `x` is in the language iff the oracle contains a pair `(x, w)` with `|w| ≤ |x|`. -/
def sepLang (A : Oracle) : Lang := {x | ∃ w : Word, w.length ≤ x.length ∧ A x w = true}

/-- The verifier: its query stacks are the input and witness stacks; it writes down the
oracle's answer and halts. -/
def sepV : OMachine where
  a := 1
  b := 1
  c := 2
  s := 0
  m := fun _ => .push 2 (fun v => if v = 1 then 1 else 0) .halt
  main := 0
  init := 0
  kout := 2
  kq₁ := 0
  kq₂ := 1
  ans := fun _ b => if b then 1 else 0

theorem sepV_accepts (O : Oracle) (x w : Word) {T : ℕ} (hT : 1 ≤ T) :
    sepV.AcceptsIn O x w T ↔ O x w = true := by
  have hq₁ : sepV.q₁ (sepV.initV x w) = x := by
    change ((sepV.initV x w).stk sepV.kin).map decSym = x
    rw [OMachine.initV_kin]
    exact map_decSym_map_encSym x
  have hq₂ : sepV.q₂ (sepV.initV x w) = w := by
    change ((sepV.initV x w).stk sepV.kw).map decSym = w
    rw [OMachine.initV_kw]
    exact map_decSym_map_encSym w
  obtain ⟨S, hS⟩ : ∃ S : Fin 3 → List (Fin 2), (sepV.initV x w).stk = S := ⟨_, rfl⟩
  have hrun : sepV.run O (sepV.initV x w) 1 =
      some (⟨none, (if O x w then (1 : Fin 2) else 0),
        Function.update S 2
          ((if (if O x w then (1 : Fin 2) else 0) = 1 then (1 : Fin 2) else 0) :: S 2)⟩ :
        TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 1) (Fin 2)) := by
    change sepV.step O (sepV.initV x w) = _
    unfold OMachine.step
    rw [hq₁, hq₂, hS]
    rfl
  unfold OMachine.AcceptsIn
  rw [OMachine.accFrom_iff_of_run hT hrun rfl]
  have hk : ∀ l : List (Fin 2), Function.update S 2 l sepV.kout = l := fun l =>
    Function.update_self (2 : Fin 3) l S
  dsimp only
  rw [hk]
  change some (if (if O x w then (1 : Fin 2) else 0) = 1 then (1 : Fin 2) else 0) =
    some (1 : Fin 2) ↔ _
  cases O x w <;> decide

/-- `sepLang O ∈ NP^O` for every oracle `O`. -/
theorem sepLang_inNPO (O : Oracle) : InNPO O (sepLang O) := by
  refine ⟨sepV, 1, Polynomial.X, fun x => ?_⟩
  simp only [Polynomial.eval_X, Polynomial.eval_one]
  constructor
  · rintro ⟨w, hw, hA⟩
    exact ⟨w, hw, (sepV_accepts O x w le_rfl).mpr hA⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, hw, (sepV_accepts O x w le_rfl).mp hacc⟩

/-! ## The stage construction -/

section Construction

variable (e : ℕ → OMachine × (ℕ → ℕ)) (he : ∀ i N, ∃ n, N ≤ n ∧ (e i).2 n < 2 ^ n)

section Next

variable (i : ℕ) (s : Stage)

/-- The input length used at this stage. -/
noncomputable def stN : ℕ := (he i s.b).choose

theorem stN_ge : s.b ≤ stN e he i s := (he i s.b).choose_spec.1

/-- The time allowed at this stage. -/
noncomputable def stT : ℕ := (e i).2 (stN e he i s)

theorem stT_lt : stT e he i s < 2 ^ stN e he i s := (he i s.b).choose_spec.2

/-- The input used at this stage. -/
noncomputable def stX : Word := List.replicate (stN e he i s) false

theorem stX_length : (stX e he i s).length = stN e he i s := List.length_replicate

/-- Does the machine accept the stage's input against the oracle so far? -/
def stAcc : Prop :=
  (e i).1.AccFrom s.O ((e i).1.initD (stX e he i s)) (stT e he i s)

/-- A second component never asked about during the stage's run. -/
noncomputable def stW : Word :=
  ((e i).1.exists_unqueried s.O ((e i).1.initD (stX e he i s)) (stT_lt e he i s)).choose

theorem stW_length : (stW e he i s).length = stN e he i s :=
  ((e i).1.exists_unqueried s.O ((e i).1.initD (stX e he i s))
    (stT_lt e he i s)).choose_spec.1

theorem stW_unqueried : ∀ k < stT e he i s, ∀ d,
    (e i).1.run s.O ((e i).1.initD (stX e he i s)) k = some d →
      (e i).1.q₂ d ≠ stW e he i s :=
  ((e i).1.exists_unqueried s.O ((e i).1.initD (stX e he i s))
    (stT_lt e he i s)).choose_spec.2

open Classical in
/-- One stage: add the pair `(stX, stW)` exactly when the machine does not accept. -/
noncomputable def sepNext : Stage where
  O := fun u v =>
    if ¬ stAcc e he i s ∧ u = stX e he i s ∧ v = stW e he i s then true else s.O u v
  b := stN e he i s + stT e he i s * (e i).1.pushB + 1

theorem sepNext_b :
    (sepNext e he i s).b = stN e he i s + stT e he i s * (e i).1.pushB + 1 := rfl

theorem sepNext_O_of_ne {u : Word} (v : Word) (h : u ≠ stX e he i s) :
    (sepNext e he i s).O u v = s.O u v := by
  simp [sepNext, h]

theorem sepNext_O_of_ne_w (u : Word) {v : Word} (h : v ≠ stW e he i s) :
    (sepNext e he i s).O u v = s.O u v := by
  simp [sepNext, h]

theorem sepNext_O_self (v : Word) (h : ∀ v, s.O (stX e he i s) v = false) :
    (sepNext e he i s).O (stX e he i s) v = true ↔ ¬ stAcc e he i s ∧ v = stW e he i s := by
  simp [sepNext, h]

end Next

/-- The rule of the separation construction. -/
noncomputable def sepRule : StageRule where
  base := fun _ _ => false
  next := sepNext e he
  X := stX e he
  le_X := fun i s => by
    rw [stX_length]
    exact stN_ge e he i s
  X_lt := fun i s => by
    rw [stX_length, sepNext_b]
    omega
  next_O := fun i s _ v h => sepNext_O_of_ne e he i s v h

/-- The oracle of the separation construction. -/
noncomputable def sepOracle : Oracle := (sepRule e he).lim

/-- The `i`-th machine, run for its time bound with the limit oracle, gets the `i`-th
stage's input wrong. -/
theorem sep_diag (i : ℕ) :
    ¬ ((e i).1.AccFrom (sepOracle e he)
          ((e i).1.initD (stX e he i ((sepRule e he).stage i)))
          (stT e he i ((sepRule e he).stage i)) ↔
        stX e he i ((sepRule e he).stage i) ∈ sepLang (sepOracle e he)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (sepRule e he).stage i := ⟨_, rfl⟩
  rw [← hs]
  have hb : ((sepRule e he).stage (i + 1)).b =
      stN e he i s + stT e he i s * (e i).1.pushB + 1 := by
    rw [hs]
    rfl
  have hnext : ∀ u v, ((sepRule e he).stage (i + 1)).O u v = (sepNext e he i s).O u v := by
    intro u v
    rw [hs]
    rfl
  -- the run against the limit oracle is the run against the oracle so far
  have hacc : (e i).1.AccFrom (sepOracle e he) ((e i).1.initD (stX e he i s))
      (stT e he i s) ↔ stAcc e he i s := by
    symm
    refine (e i).1.accFrom_congr fun k hk d hd => ?_
    have hlen := (e i).1.q₁_length_le s.O hd
    have hinit := (e i).1.initD_stk_length_le (stX e he i s) (e i).1.kq₁
    rw [stX_length] at hinit
    have hmul : k * (e i).1.pushB ≤ stT e he i s * (e i).1.pushB :=
      Nat.mul_le_mul_right _ (le_of_lt hk)
    have hlt : ((e i).1.q₁ d).length < ((sepRule e he).stage (i + 1)).b := by
      rw [hb]
      omega
    unfold sepOracle
    rw [(sepRule e he).lim_eq _ hlt, hnext]
    exact (sepNext_O_of_ne_w e he i s _ (stW_unqueried e he i s k hk d hd)).symm
  -- membership of the stage's input is decided by this stage alone
  have hmem : stX e he i s ∈ sepLang (sepOracle e he) ↔ ¬ stAcc e he i s := by
    have hxlt : (stX e he i s).length < ((sepRule e he).stage (i + 1)).b := by
      rw [hb, stX_length]
      omega
    have hfalse : ∀ v, s.O (stX e he i s) v = false := by
      intro v
      rw [hs]
      exact (sepRule e he).stage_O_X i v
    have hlim : ∀ v, sepOracle e he (stX e he i s) v = (sepNext e he i s).O (stX e he i s) v :=
      fun v => by
        unfold sepOracle
        rw [(sepRule e he).lim_eq _ hxlt, hnext]
    constructor
    · rintro ⟨w, -, hw⟩
      rw [hlim] at hw
      exact ((sepNext_O_self e he i s w hfalse).mp hw).1
    · intro hna
      refine ⟨stW e he i s, by rw [stW_length, stX_length], ?_⟩
      rw [hlim]
      exact (sepNext_O_self e he i s _ hfalse).mpr ⟨hna, rfl⟩
  rw [hacc, hmem]
  exact fun h => (not_iff_self (a := stAcc e he i s)) h.symm

/-- The `i`-th machine does not decide `sepLang` within the `i`-th time bound. -/
theorem sep_not_decided (i : ℕ) :
    ¬ (e i).1.DecidesIn (sepOracle e he) (sepLang (sepOracle e he)) (e i).2 := by
  intro hM
  refine sep_diag e he i ?_
  have h := hM.mem_iff (stX e he i ((sepRule e he).stage i))
  rw [stX_length] at h
  exact h.symm

end Construction

/-! ## The oracle -/

/-- The time bounds we diagonalize against: every polynomial, and `2 ^ n - 1`. -/
def timeOf : Polynomial ℕ ⊕ Unit → ℕ → ℕ
  | .inl p => fun n => p.eval n
  | .inr _ => fun n => 2 ^ n - 1

/-- An enumeration of all pairs (machine, time bound). -/
noncomputable def enumMT : ℕ → OMachine × (Polynomial ℕ ⊕ Unit) :=
  (exists_surjective_nat (OMachine × (Polynomial ℕ ⊕ Unit))).choose

theorem enumMT_surjective : Function.Surjective enumMT :=
  (exists_surjective_nat (OMachine × (Polynomial ℕ ⊕ Unit))).choose_spec

/-- The pairs (machine, time bound as a function). -/
noncomputable def sepE : ℕ → OMachine × (ℕ → ℕ) :=
  fun i => ((enumMT i).1, timeOf (enumMT i).2)

theorem sepE_small : ∀ i N, ∃ n, N ≤ n ∧ (sepE i).2 n < 2 ^ n := by
  intro i N
  change ∃ n, N ≤ n ∧ timeOf (enumMT i).2 n < 2 ^ n
  cases (enumMT i).2 with
  | inl p => exact exists_poly_lt_two_pow p N
  | inr _ => exact ⟨N, le_rfl, Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos⟩

/-- The separating oracle. -/
noncomputable def sepO : Oracle := sepOracle sepE sepE_small

/-- No machine decides `sepLang sepO` with oracle `sepO` within a polynomial, or within
`2 ^ n - 1` steps. -/
theorem sepO_not_decided (M : OMachine) (t : Polynomial ℕ ⊕ Unit) :
    ¬ M.DecidesIn sepO (sepLang sepO) (timeOf t) := by
  obtain ⟨i, hi⟩ := enumMT_surjective (M, t)
  have h := sep_not_decided sepE sepE_small i
  have h1 : (sepE i).1 = M := by simp [sepE, hi]
  have h2 : (sepE i).2 = timeOf t := by simp [sepE, hi]
  rw [h1, h2] at h
  exact h

/-- No polynomial-time machine with oracle `sepO` decides `sepLang sepO`. -/
theorem sepLang_not_inPO : ¬ InPO sepO (sepLang sepO) :=
  fun ⟨M, p, hM⟩ => sepO_not_decided M (.inl p) hM

/-- **An exponential gap relative to `sepO`.** The language `sepLang sepO` has a verifier
that halts in one step, yet no deterministic machine with the same oracle decides it within
`2 ^ n - 1` steps. -/
theorem sepLang_exponential (M : OMachine) :
    ¬ M.DecidesIn sepO (sepLang sepO) fun n => 2 ^ n - 1 :=
  sepO_not_decided M (.inr ())

/-- **Baker–Gill–Solovay, separation half.** There is an oracle `A` with `P^A ≠ NP^A`. -/
theorem exists_oracle_P_ne_NP : ∃ A : Oracle, PO A ≠ NPO A := by
  refine ⟨sepO, fun h => sepLang_not_inPO ?_⟩
  have : sepLang sepO ∈ NPO sepO := sepLang_inNPO sepO
  rw [← h] at this
  exact this

end PvsNP
