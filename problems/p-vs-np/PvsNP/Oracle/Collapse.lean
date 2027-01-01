import PvsNP.Oracle.Machine

/-!
# An oracle relative to which P = NP

The usual proof takes a PSPACE-complete oracle. We use a self-referential oracle instead,
which needs no universal machine.

Fix an enumeration of all triples (verifier `V`, time polynomial `p`, witness polynomial `q`).
A query's first component is read as `mode :: 1ᵗ 0 1ⁱ`: a mode bit, a padding length `t`, and
an index `i`. Let `padBound i n` exceed the length of every stack the `i`-th verifier can
have within its time bound on an input of length `n`. The oracle `colO` answers

* in clock mode: is `padBound i |v| ≤ t`?
* in sat mode: is `padBound i |v| ≤ t`, and does the `i`-th verifier, **with oracle `colO`**,
  accept `(v, w)` within its time bound for some `w` within its length bound?

The second clause refers to `colO` itself, but only at queries whose first component is
shorter than the present one, because the padding is longer than anything the verifier can
write. So `colO` is defined by recursion on the length of the first component.

A language in `NP^colO` given by the `i`-th triple is then decided in polynomial time by
`colD i`: push `1`s onto the padding one at a time, asking the clock question after each,
until the oracle says the padding is long enough; then switch the mode bit and ask the sat
question. The machine never computes a polynomial: the oracle tells it when to stop.
-/

open Turing

namespace PvsNP

/-! ## The enumeration of verifiers -/

/-- An enumeration of all triples (machine, time polynomial, witness-length polynomial). -/
noncomputable def enumV : ℕ → OMachine × Polynomial ℕ × Polynomial ℕ :=
  (exists_surjective_nat (OMachine × Polynomial ℕ × Polynomial ℕ)).choose

theorem enumV_surjective : Function.Surjective enumV :=
  (exists_surjective_nat (OMachine × Polynomial ℕ × Polynomial ℕ)).choose_spec

/-- More than the length any stack of the `i`-th verifier can reach within its time bound, on
an input of length `n` and a witness within its length bound. -/
noncomputable def padBound (i n : ℕ) : ℕ :=
  n + (enumV i).2.2.eval n + (enumV i).2.1.eval n * (enumV i).1.pushB + 1

/-! ## The query format -/

/-- The query word `mode :: 1ᵗ 0 1ⁱ`. -/
def qWord (m : Bool) (t i : ℕ) : Word :=
  m :: (List.replicate t true ++ false :: List.replicate i true)

/-- The mode bit of a query. -/
def uMode (u : Word) : Bool := u.headD false

/-- The padding length of a query. -/
def uPad (u : Word) : ℕ := (u.tail.takeWhile id).length

/-- The index of a query. -/
def uIdx (u : Word) : ℕ := (u.tail.dropWhile id).tail.length

theorem takeWhile_replicate_true (t : ℕ) (l : Word) :
    (List.replicate t true ++ false :: l).takeWhile id = List.replicate t true := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ, ih]

theorem dropWhile_replicate_true (t : ℕ) (l : Word) :
    (List.replicate t true ++ false :: l).dropWhile id = false :: l := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ, ih]

@[simp] theorem uMode_qWord (m : Bool) (t i : ℕ) : uMode (qWord m t i) = m := rfl

@[simp] theorem uPad_qWord (m : Bool) (t i : ℕ) : uPad (qWord m t i) = t := by
  simp [uPad, qWord]

@[simp] theorem uIdx_qWord (m : Bool) (t i : ℕ) : uIdx (qWord m t i) = i := by
  simp [uIdx, qWord]

theorem qWord_length (m : Bool) (t i : ℕ) : (qWord m t i).length = t + i + 2 := by
  simp [qWord]
  omega

/-! ## The oracle -/

open Classical in
/-- The oracle's answer to `(u, v)`, given the oracle `O` to be used inside the verifier's
computation. -/
noncomputable def colStep (O : Oracle) (u v : Word) : Bool :=
  if uMode u then
    decide (padBound (uIdx u) v.length ≤ uPad u ∧
      ∃ w : Word, w.length ≤ (enumV (uIdx u)).2.2.eval v.length ∧
        (enumV (uIdx u)).1.AcceptsIn O v w ((enumV (uIdx u)).2.1.eval v.length))
  else decide (padBound (uIdx u) v.length ≤ uPad u)

/-- `lev m` is the oracle restricted to first components shorter than `m`. -/
noncomputable def lev : ℕ → Oracle
  | 0 => fun _ _ => false
  | m + 1 => fun u v =>
      if u.length < m then lev m u v
      else if u.length = m then colStep (lev m) u v else false

/-- The collapsing oracle. -/
noncomputable def colO : Oracle := fun u v => lev (u.length + 1) u v

/-- An oracle cut off at first components of length `m`. -/
def trunc (O : Oracle) (m : ℕ) : Oracle := fun u v => if u.length < m then O u v else false

theorem lev_eq (m : ℕ) : lev m = trunc colO m := by
  induction m with
  | zero =>
    funext u v
    simp [lev, trunc]
  | succ m ih =>
    funext u v
    by_cases h1 : u.length < m
    · have h1' : u.length < m + 1 := by omega
      change (if u.length < m then lev m u v
        else if u.length = m then colStep (lev m) u v else false) = _
      simp only [h1, ↓reduceIte]
      rw [ih]
      simp [trunc, h1, h1']
    · by_cases h2 : u.length = m
      · subst h2
        simp [trunc, colO]
      · have h3 : ¬ u.length < m + 1 := by omega
        change (if u.length < m then lev m u v
          else if u.length = m then colStep (lev m) u v else false) = _
        simp only [h1, h2, ↓reduceIte]
        simp [trunc, h3]

/-- The defining equation of `colO`: inside, it only sees itself at shorter queries. -/
theorem colO_eq (u v : Word) : colO u v = colStep (trunc colO u.length) u v := by
  change (if u.length < u.length then lev u.length u v
    else if u.length = u.length then colStep (lev u.length) u v else false) = _
  simp only [lt_irrefl, ↓reduceIte]
  rw [lev_eq]

/-- The clock question. -/
theorem colO_clock (t i : ℕ) (x : Word) :
    colO (qWord false t i) x = true ↔ padBound i x.length ≤ t := by
  rw [colO_eq]
  unfold colStep
  simp

/-- The sat question, once the padding is long enough: the truncation is invisible. -/
theorem colO_sat (t i : ℕ) (x : Word) (ht : padBound i x.length ≤ t) :
    colO (qWord true t i) x = true ↔
      ∃ w : Word, w.length ≤ (enumV i).2.2.eval x.length ∧
        (enumV i).1.AcceptsIn colO x w ((enumV i).2.1.eval x.length) := by
  have key : ∀ w : Word, w.length ≤ (enumV i).2.2.eval x.length →
      ((enumV i).1.AcceptsIn (trunc colO (qWord true t i).length) x w
          ((enumV i).2.1.eval x.length) ↔
        (enumV i).1.AcceptsIn colO x w ((enumV i).2.1.eval x.length)) := by
    intro w hw
    refine (enumV i).1.accFrom_congr fun k hk d hd => ?_
    have hlen := (enumV i).1.q₁_length_le _ hd
    have hinit := (enumV i).1.initV_stk_length_le x w (enumV i).1.kq₁
    have hmul : k * (enumV i).1.pushB ≤ (enumV i).2.1.eval x.length * (enumV i).1.pushB :=
      Nat.mul_le_mul_right _ (le_of_lt hk)
    have hlt : ((enumV i).1.q₁ d).length < (qWord true t i).length := by
      rw [qWord_length]
      unfold padBound at ht
      omega
    unfold trunc
    simp only [hlt, ↓reduceIte]
  rw [colO_eq]
  unfold colStep
  simp only [uMode_qWord, uIdx_qWord, uPad_qWord, ↓reduceIte, decide_eq_true_iff]
  constructor
  · rintro ⟨-, w, hw, hacc⟩
    exact ⟨w, hw, (key w hw).mp hacc⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨ht, w, hw, (key w hw).mpr hacc⟩

/-! ## The deciding machine -/

section PushList

variable {K Λ σ Γ : Type}

/-- Push the elements of a list, one after the other, then continue. -/
def pushList (k : K) : List Γ → TM2.Stmt (fun _ : K => Γ) Λ σ → TM2.Stmt (fun _ : K => Γ) Λ σ
  | [], q => q
  | x :: l, q => .push k (fun _ => x) (pushList k l q)

theorem stepAux_pushList [DecidableEq K] (k : K) (l : List Γ)
    (q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (S : K → List Γ) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushList]
  | cons x l ih =>
    change TM2.stepAux (pushList k l q) v (Function.update S k (x :: S k)) = _
    rw [ih]
    simp

end PushList

/-- Three stacks, given by their contents: input, query, output. -/
def stk3 (s₀ s₁ s₂ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  fun k => if k = 0 then s₀ else if k = 1 then s₁ else s₂

theorem stk3_update_one (s₀ s₁ s₂ s₁' : List (Fin 2)) :
    Function.update (stk3 s₀ s₁ s₂) 1 s₁' = stk3 s₀ s₁' s₂ := by
  funext k
  fin_cases k <;> simp [stk3, Function.update]

theorem stk3_update_two (s₀ s₁ s₂ s₂' : List (Fin 2)) :
    Function.update (stk3 s₀ s₁ s₂) 2 s₂' = stk3 s₀ s₁ s₂' := by
  funext k
  fin_cases k <;> simp [stk3, Function.update]

theorem update_nil_zero (s₀ : List (Fin 2)) :
    Function.update (fun _ : Fin 3 => ([] : List (Fin 2))) 0 s₀ = stk3 s₀ [] [] := by
  funext k
  fin_cases k <;> simp [stk3, Function.update]

/-- Label 0: write the initial query `0 0 1ⁱ` (clock mode, no padding), go to the loop. -/
def colS0 (i : ℕ) : TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2) :=
  pushList 1 ((qWord false 0 i).map encSym).reverse (.goto fun _ => 1)

/-- Label 1, the loop: if the oracle said the padding is long enough, switch the mode bit and
go to label 2; otherwise add one `1` to the padding and stay. -/
def colS1 : TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2) :=
  .branch (fun v => decide (v = 1))
    (.pop 1 (fun v _ => v) (.push 1 (fun _ => 1) (.goto fun _ => 2)))
    (.pop 1 (fun v _ => v) (.push 1 (fun _ => 1) (.push 1 (fun _ => 0) (.goto fun _ => 1))))

/-- Label 2: write the oracle's answer on the output and halt. -/
def colS2 : TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2) :=
  .push 2 (fun v => if v = 1 then 1 else 0) .halt

/-- The program. -/
def colProg (i : ℕ) : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2) :=
  fun l => if l = 0 then colS0 i else if l = 1 then colS1 else colS2

/-- The machine deciding the language of the `i`-th verifier triple. Stack 0 is the input and
the second query stack; stack 1 is the first query stack; stack 2 is the output. -/
def colD (i : ℕ) : OMachine where
  a := 1
  b := 3
  c := 2
  s := 0
  m := colProg i
  main := 0
  init := 0
  kout := 2
  kq₁ := 1
  kq₂ := 0
  ans := fun _ b => if b then 1 else 0

/-- A configuration of `colD i`. -/
def colCfg (i : ℕ) (l : Option (Fin 3)) (v : Fin 2) (S : Fin 3 → List (Fin 2)) :
    (colD i).Cfg := ⟨l, v, S⟩

theorem colD_initD (i : ℕ) (x : Word) :
    (colD i).initD x = colCfg i (some 0) 0 (stk3 (x.map encSym) [] []) := by
  change colCfg i (some 0) 0 (Function.update (fun _ : Fin 3 => ([] : List (Fin 2))) 0
    (x.map encSym)) = _
  rw [update_nil_zero]

theorem colD_step (i : ℕ) (O : Oracle) (l : Fin 3) (v : Fin 2) (s₀ s₁ s₂ : List (Fin 2)) :
    (colD i).step O (colCfg i (some l) v (stk3 s₀ s₁ s₂)) =
      some (TM2.stepAux (colProg i l)
        (if O (s₁.map decSym) (s₀.map decSym) then (1 : Fin 2) else 0) (stk3 s₀ s₁ s₂)) :=
  rfl

theorem colS0_stepAux (i : ℕ) (v : Fin 2) (s₀ : List (Fin 2)) :
    TM2.stepAux (colS0 i) v (stk3 s₀ [] []) =
      ⟨some 1, v, stk3 s₀ ((qWord false 0 i).map encSym) []⟩ := by
  unfold colS0
  rw [stepAux_pushList]
  change (⟨some 1, v, Function.update (stk3 s₀ [] []) 1 _⟩ :
    TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2)) = _
  rw [stk3_update_one, List.reverse_reverse]
  simp [stk3]

theorem colS1_stepAux_true (s₀ r : List (Fin 2)) (a : Fin 2) :
    TM2.stepAux colS1 1 (stk3 s₀ (a :: r) []) = ⟨some 2, 1, stk3 s₀ (1 :: r) []⟩ := by
  change (⟨some 2, 1, Function.update (Function.update (stk3 s₀ (a :: r) []) 1 r) 1
    (1 :: Function.update (stk3 s₀ (a :: r) []) 1 r 1)⟩ :
    TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2)) = _
  rw [Function.update_self, Function.update_idem, stk3_update_one]

theorem colS1_stepAux_false (s₀ r : List (Fin 2)) (a : Fin 2) :
    TM2.stepAux colS1 0 (stk3 s₀ (a :: r) []) = ⟨some 1, 0, stk3 s₀ (0 :: 1 :: r) []⟩ := by
  change (⟨some 1, 0, Function.update (Function.update (Function.update
      (stk3 s₀ (a :: r) []) 1 r) 1 (1 :: Function.update (stk3 s₀ (a :: r) []) 1 r 1)) 1
    (0 :: Function.update (Function.update (stk3 s₀ (a :: r) []) 1 r) 1
      (1 :: Function.update (stk3 s₀ (a :: r) []) 1 r 1) 1)⟩ :
    TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2)) = _
  rw [Function.update_self, Function.update_self, Function.update_idem, Function.update_idem,
    stk3_update_one]

theorem colS2_stepAux (v : Fin 2) (s₀ s₁ : List (Fin 2)) :
    TM2.stepAux colS2 v (stk3 s₀ s₁ []) =
      ⟨none, v, stk3 s₀ s₁ [if v = 1 then 1 else 0]⟩ := by
  change (⟨none, v, Function.update (stk3 s₀ s₁ []) 2 _⟩ :
    TM2.Cfg (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 2)) = _
  rw [stk3_update_two]
  rfl

/-! ## The run of the deciding machine -/

section Run

variable (i : ℕ) (x : Word)

/-- The loop configuration with padding `t`. -/
def loopCfg (v : Fin 2) (t : ℕ) : (colD i).Cfg :=
  colCfg i (some 1) v (stk3 (x.map encSym) ((qWord false t i).map encSym) [])

/-- First step: write the initial query. -/
theorem colD_run_start :
    ∃ v, (colD i).run colO ((colD i).initD x) 1 = some (loopCfg i x v 0) := by
  have h : (colD i).step colO ((colD i).initD x) =
      some (loopCfg i x (if colO (([] : List (Fin 2)).map decSym)
        ((x.map (encSym (s := 0))).map decSym) then 1 else 0) 0) := by
    rw [colD_initD, colD_step]
    change some (TM2.stepAux (colS0 i) _ _) = _
    rw [colS0_stepAux]
    rfl
  exact ⟨_, h⟩

/-- One turn of the loop while the padding is too short. -/
theorem colD_loop_step (v : Fin 2) (t : ℕ) (ht : t < padBound i x.length) :
    (colD i).step colO (loopCfg i x v t) = some (loopCfg i x 0 (t + 1)) := by
  unfold loopCfg
  rw [colD_step, map_decSym_map_encSym, map_decSym_map_encSym]
  have hc : colO (qWord false t i) x = false := by
    rw [Bool.eq_false_iff, Ne, colO_clock]
    omega
  rw [hc]
  change some (TM2.stepAux colS1 0 (stk3 (x.map encSym)
    (encSym false :: (List.replicate t true ++ false :: List.replicate i true).map encSym) [])) = _
  rw [colS1_stepAux_false]
  rfl

/-- The loop runs until the padding reaches `padBound`. -/
theorem colD_loop (v : Fin 2) (t : ℕ) (ht : t ≤ padBound i x.length) :
    ∃ v', (colD i).run colO (loopCfg i x v 0) t = some (loopCfg i x v' t) := by
  induction t with
  | zero => exact ⟨v, rfl⟩
  | succ t ih =>
    obtain ⟨v', hv'⟩ := ih (by omega)
    refine ⟨0, ?_⟩
    change (iter ((colD i).step colO) (loopCfg i x v 0) t).bind _ = _
    change (colD i).run colO (loopCfg i x v 0) t = _ at hv'
    unfold OMachine.run at hv'
    rw [hv']
    exact colD_loop_step i x v' t (by omega)

/-- Leaving the loop: the padding is long enough, switch to sat mode. -/
theorem colD_exit_step (v : Fin 2) :
    (colD i).step colO (loopCfg i x v (padBound i x.length)) =
      some (colCfg i (some 2) 1 (stk3 (x.map encSym)
        ((qWord true (padBound i x.length) i).map encSym) [])) := by
  unfold loopCfg
  rw [colD_step, map_decSym_map_encSym, map_decSym_map_encSym]
  have hc : colO (qWord false (padBound i x.length) i) x = true :=
    (colO_clock _ i x).mpr le_rfl
  rw [hc]
  change some (TM2.stepAux colS1 1 (stk3 (x.map encSym)
    (encSym false :: (List.replicate (padBound i x.length) true ++
      false :: List.replicate i true).map encSym) [])) = _
  rw [colS1_stepAux_true]
  rfl

/-- The last step: ask the sat question and write the answer. -/
theorem colD_final_step (v : Fin 2) :
    (colD i).step colO (colCfg i (some 2) v (stk3 (x.map encSym)
        ((qWord true (padBound i x.length) i).map encSym) [])) =
      some (colCfg i none (if colO (qWord true (padBound i x.length) i) x then 1 else 0)
        (stk3 (x.map encSym) ((qWord true (padBound i x.length) i).map encSym)
          [if (if colO (qWord true (padBound i x.length) i) x then (1 : Fin 2) else 0) = 1
            then 1 else 0])) := by
  rw [colD_step, map_decSym_map_encSym, map_decSym_map_encSym]
  change some (TM2.stepAux colS2 _ _) = _
  rw [colS2_stepAux]
  rfl

/-- The whole run: `padBound + 3` steps, ending with the oracle's sat answer on the output. -/
theorem colD_run :
    ∃ c : (colD i).Cfg, (colD i).run colO ((colD i).initD x) (padBound i x.length + 3) = some c ∧
      c.l = none ∧
      ((c.stk (colD i).kout).head? = some 1 ↔
        colO (qWord true (padBound i x.length) i) x = true) := by
  obtain ⟨v₀, h₀⟩ := colD_run_start i x
  obtain ⟨v₁, h₁⟩ := colD_loop i x v₀ (padBound i x.length) le_rfl
  have h₂ := colD_exit_step i x v₁
  have h₃ := colD_final_step i x 1
  have h₀₁ := iter_trans h₀ h₁
  have h₀₂ := iter_trans h₀₁ (show iter ((colD i).step colO) _ 1 = _ from h₂)
  have h₀₃ := iter_trans h₀₂ (show iter ((colD i).step colO) _ 1 = _ from h₃)
  have e : padBound i x.length + 3 = 1 + padBound i x.length + 1 + 1 := by omega
  rw [e]
  refine ⟨_, h₀₃, rfl, ?_⟩
  · change some (if (if colO (qWord true (padBound i x.length) i) x then (1 : Fin 2) else 0) = 1
      then (1 : Fin 2) else 0) = some (1 : Fin 2) ↔ _
    cases colO (qWord true (padBound i x.length) i) x <;> decide

end Run

/-! ## The collapse -/

/-- Every language in `NP^colO` is in `P^colO`. -/
theorem inPO_of_inNPO_colO {L : Lang} (h : InNPO colO L) : InPO colO L := by
  obtain ⟨V, p, q, hV⟩ := h
  obtain ⟨i, hi⟩ := enumV_surjective (V, p, q)
  have hV' : V = (enumV i).1 := by rw [hi]
  have hp' : p = (enumV i).2.1 := by rw [hi]
  have hq' : q = (enumV i).2.2 := by rw [hi]
  subst hV'
  subst hp'
  subst hq'
  refine ⟨colD i, Polynomial.X + (enumV i).2.2 +
    (enumV i).2.1 * Polynomial.C (enumV i).1.pushB + 1 + 3, fun x => ?_⟩
  obtain ⟨c, hrun, hl, hhead⟩ := colD_run i x
  refine ⟨padBound i x.length + 3, ?_, c, hrun, hl, ?_⟩
  · simp [padBound]
  · rw [hhead, colO_sat _ i x le_rfl]
    exact hV x

/-- **Baker–Gill–Solovay, collapse half.** There is an oracle `B` with `P^B = NP^B`. -/
theorem exists_oracle_P_eq_NP : ∃ B : Oracle, PO B = NPO B :=
  ⟨colO, Set.Subset.antisymm (PO_subset_NPO colO) fun _ h => inPO_of_inNPO_colO h⟩

end PvsNP
