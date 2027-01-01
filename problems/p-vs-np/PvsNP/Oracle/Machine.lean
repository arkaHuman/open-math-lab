import Mathlib
import PvsNP.Reduction

/-!
# Oracle machines and the relativized classes

To state the Baker–Gill–Solovay theorem we need machines that can consult an oracle, and we
need to be able to enumerate them. So in this part of the project machines are Mathlib `TM2`
programs whose stacks, labels and states are indexed by `Fin a`, `Fin b`, `Fin c`, and whose
stack alphabet is `Fin (s + 2)` (symbol `0` is `false`, symbol `1` is `true`). This is the
`TM2` model with its finite index sets written as initial segments of `ℕ`.

A machine has `a + 2` stacks. Stack `0` is the input stack and stack `1` is the witness stack
(empty at the start when the machine is run as a decider).

**Oracle access.** An oracle is a function `Word → Word → Bool`, i.e. a set of pairs of words.
A machine has two designated query stacks. Before every step the machine's state is updated
with the oracle's answer about the current contents of the two query stacks
(`OMachine.step`); a machine that does not care ignores it. So a machine makes at most one
query per step, and its queries are no longer than its stacks.

* `InPO O L`  : `L` is decided in polynomial time with oracle `O`.
* `InNPO O L` : `L` has a polynomial-time verifier with oracle `O` and polynomially bounded
  witnesses.
-/

open Turing

namespace PvsNP

/-! ## Iterating a partial step function -/

section Iter

variable {α : Type}

/-- Apply `f` exactly `n` times; `none` if `f` gets stuck earlier. -/
def iter (f : α → Option α) (c : α) : ℕ → Option α
  | 0 => some c
  | n + 1 => (iter f c n).bind f

theorem iter_succ' (f : α → Option α) (c : α) (n : ℕ) :
    iter f c (n + 1) = (f c).bind (fun c' => iter f c' n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    change (iter f c (n + 1)).bind _ = _
    rw [ih, Option.bind_assoc]
    rfl

theorem iter_add (f : α → Option α) (c : α) (a b : ℕ) :
    iter f c (a + b) = (iter f c a).bind (fun d => iter f d b) := by
  induction b with
  | zero => simp [iter]
  | succ b ih =>
    change (iter f c (a + b)).bind _ = _
    rw [ih, Option.bind_assoc]
    rfl

theorem iter_trans {f : α → Option α} {c d e : α} {a b : ℕ}
    (h₁ : iter f c a = some d) (h₂ : iter f d b = some e) : iter f c (a + b) = some e := by
  rw [iter_add, h₁]
  exact h₂

theorem iter_eq_none_of_stuck {f : α → Option α} {c d : α} {n : ℕ}
    (h : iter f c n = some d) (hd : f d = none) (k : ℕ) : iter f c (n + k + 1) = none := by
  induction k with
  | zero =>
    change (iter f c n).bind f = none
    rw [h]
    exact hd
  | succ k ih =>
    change (iter f c (n + k + 1)).bind f = none
    rw [ih]
    rfl

/-- The time and place at which an iteration gets stuck are unique. -/
theorem iter_unique {f : α → Option α} {c d d' : α} {n n' : ℕ}
    (h : iter f c n = some d) (hd : f d = none)
    (h' : iter f c n' = some d') (hd' : f d' = none) : n = n' ∧ d = d' := by
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [iter_eq_none_of_stuck h hd k] at h'
    cases h'
  · rw [h] at h'
    exact ⟨rfl, Option.some.inj h'⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [iter_eq_none_of_stuck h' hd' k] at h
    cases h

/-- Two step functions that agree on every point visited give the same iteration. -/
theorem iter_congr {f g : α → Option α} {c : α} {n : ℕ}
    (h : ∀ k < n, ∀ d, iter f c k = some d → f d = g d) : iter f c n = iter g c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun k hk d hd => h k (Nat.lt_succ_of_lt hk) d hd
    change (iter f c n).bind f = (iter g c n).bind g
    rw [← ih']
    cases hfn : iter f c n with
    | none => rfl
    | some d => exact h n (Nat.lt_succ_self n) d hfn

end Iter

/-! ## Programs over finite index sets are countable -/

/-- An injection of a countable type into `ℕ`. -/
noncomputable def cnat (α : Type) [Countable α] : α → ℕ := (exists_injective_nat α).choose

theorem cnat_injective (α : Type) [Countable α] : Function.Injective (cnat α) :=
  (exists_injective_nat α).choose_spec

section StmtCountable

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
  [Countable K] [∀ k, Finite (Γ k)] [Countable Λ] [Finite σ]

/-- A numbering of statements. -/
noncomputable def stmtToNat : TM2.Stmt Γ Λ σ → ℕ
  | .push k f q => Nat.pair 0 (Nat.pair (cnat (Σ k, σ → Γ k) ⟨k, f⟩) (stmtToNat q))
  | .peek k f q =>
      Nat.pair 1 (Nat.pair (cnat (Σ k, σ → Option (Γ k) → σ) ⟨k, f⟩) (stmtToNat q))
  | .pop k f q =>
      Nat.pair 2 (Nat.pair (cnat (Σ k, σ → Option (Γ k) → σ) ⟨k, f⟩) (stmtToNat q))
  | .load f q => Nat.pair 3 (Nat.pair (cnat (σ → σ) f) (stmtToNat q))
  | .branch f q₁ q₂ =>
      Nat.pair 4 (Nat.pair (cnat (σ → Bool) f) (Nat.pair (stmtToNat q₁) (stmtToNat q₂)))
  | .goto f => Nat.pair 5 (cnat (σ → Λ) f)
  | .halt => Nat.pair 6 0

theorem stmtToNat_injective :
    Function.Injective (stmtToNat (Γ := Γ) (Λ := Λ) (σ := σ)) := by
  intro q
  induction q with
  | push k f q ih =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    obtain ⟨-, h1, h2⟩ := h
    have := cnat_injective _ h1
    cases this
    rw [ih h2]
  | peek k f q ih =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    obtain ⟨-, h1, h2⟩ := h
    have := cnat_injective _ h1
    cases this
    rw [ih h2]
  | pop k f q ih =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    obtain ⟨-, h1, h2⟩ := h
    have := cnat_injective _ h1
    cases this
    rw [ih h2]
  | load f q ih =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    obtain ⟨-, h1, h2⟩ := h
    have := cnat_injective _ h1
    cases this
    rw [ih h2]
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    obtain ⟨-, h1, h2, h3⟩ := h
    have := cnat_injective _ h1
    cases this
    rw [ih₁ h2, ih₂ h3]
  | goto f =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    obtain ⟨-, h1⟩ := h
    have := cnat_injective _ h1
    cases this
    rfl
  | halt =>
    intro q' h
    cases q' <;> simp only [stmtToNat, Nat.pair_eq_pair] at h <;> try omega
    rfl

instance : Countable (TM2.Stmt Γ Λ σ) := stmtToNat_injective.countable

end StmtCountable

/-! ## Oracle machines -/

/-- An oracle answers questions about pairs of binary words. -/
abbrev Oracle := Word → Word → Bool

/-- An oracle machine: a `TM2` program over `Fin`-indexed stacks, labels and states, with
alphabet `Fin (s + 2)`, an output stack, two query stacks, and a rule for absorbing the
oracle's answer into the state. Stack `0` is the input stack, stack `1` the witness stack. -/
structure OMachine where
  /-- there are `a + 2` stacks -/
  a : ℕ
  /-- number of labels -/
  b : ℕ
  /-- number of states -/
  c : ℕ
  /-- the alphabet has `s + 2` symbols -/
  s : ℕ
  /-- the program -/
  m : Fin b → TM2.Stmt (fun _ : Fin (a + 2) => Fin (s + 2)) (Fin b) (Fin c)
  /-- the start label -/
  main : Fin b
  /-- the start state -/
  init : Fin c
  /-- the output stack -/
  kout : Fin (a + 2)
  /-- the first query stack -/
  kq₁ : Fin (a + 2)
  /-- the second query stack -/
  kq₂ : Fin (a + 2)
  /-- how the state absorbs an oracle answer -/
  ans : Fin c → Bool → Fin c
  deriving Countable

/-- The symbol for a bit. -/
def encSym {s : ℕ} (b : Bool) : Fin (s + 2) := if b then 1 else 0

/-- The bit a symbol stands for; symbols other than `1` read as `false`. -/
def decSym {s : ℕ} (x : Fin (s + 2)) : Bool := decide (x = 1)

@[simp] theorem decSym_encSym {s : ℕ} (b : Bool) : decSym (encSym b : Fin (s + 2)) = b := by
  cases b <;> simp [encSym, decSym]

@[simp] theorem map_decSym_map_encSym {s : ℕ} (w : Word) :
    (w.map (encSym (s := s))).map decSym = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

theorem encSym_eq_one {s : ℕ} (b : Bool) : (encSym b : Fin (s + 2)) = 1 ↔ b = true := by
  cases b <;> simp [encSym]

namespace OMachine

variable (M : OMachine)

/-- The input stack. -/
def kin : Fin (M.a + 2) := 0

/-- The witness stack. -/
def kw : Fin (M.a + 2) := 1

theorem kw_ne_kin : M.kw ≠ M.kin := by
  intro h
  have := congrArg Fin.val h
  simp [kw, kin] at this

/-- Configurations. -/
abbrev Cfg := TM2.Cfg (fun _ : Fin (M.a + 2) => Fin (M.s + 2)) (Fin M.b) (Fin M.c)

/-- First component of the query posed by a configuration. -/
def q₁ (c : M.Cfg) : Word := (c.stk M.kq₁).map decSym

/-- Second component of the query posed by a configuration. -/
def q₂ (c : M.Cfg) : Word := (c.stk M.kq₂).map decSym

/-- One step with oracle `O`: absorb the answer to the current query, then run the statement
at the current label. -/
def step (O : Oracle) (c : M.Cfg) : Option M.Cfg :=
  TM2.step M.m ⟨c.l, M.ans c.var (O (M.q₁ c) (M.q₂ c)), c.stk⟩

/-- The configuration after exactly `n` steps. -/
def run (O : Oracle) (c : M.Cfg) (n : ℕ) : Option M.Cfg := iter (M.step O) c n

theorem step_of_halted (O : Oracle) {c : M.Cfg} (h : c.l = none) : M.step O c = none := by
  obtain ⟨l, v, S⟩ := c
  subst h
  rfl

/-- Start configuration of a decider. -/
def initD (x : Word) : M.Cfg :=
  ⟨some M.main, M.init, Function.update (fun _ => []) M.kin (x.map encSym)⟩

/-- Start configuration of a verifier: input and witness loaded. -/
def initV (x w : Word) : M.Cfg :=
  ⟨some M.main, M.init,
    Function.update (Function.update (fun _ => []) M.kw (w.map encSym)) M.kin (x.map encSym)⟩

theorem initD_kin (x : Word) : (M.initD x).stk M.kin = x.map encSym := by
  change Function.update (fun _ => []) M.kin (x.map encSym) M.kin = _
  rw [Function.update_self]

theorem initV_kin (x w : Word) : (M.initV x w).stk M.kin = x.map encSym := by
  change Function.update (Function.update (fun _ => []) M.kw (w.map encSym)) M.kin
    (x.map encSym) M.kin = _
  rw [Function.update_self]

theorem initV_kw (x w : Word) : (M.initV x w).stk M.kw = w.map encSym := by
  change Function.update (Function.update (fun _ => []) M.kw (w.map encSym)) M.kin
    (x.map encSym) M.kw = _
  rw [Function.update_of_ne M.kw_ne_kin, Function.update_self]

/-- A verifier started with the empty witness is the decider. -/
theorem initV_nil (x : Word) : M.initV x [] = M.initD x := by
  unfold initV initD
  congr 2
  funext k
  by_cases hk : k = M.kw
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

/-- Starting from `c₀`, the machine halts within `T` steps with `1` on top of the output. -/
def AccFrom (O : Oracle) (c₀ : M.Cfg) (T : ℕ) : Prop :=
  ∃ n ≤ T, ∃ c : M.Cfg,
    M.run O c₀ n = some c ∧ c.l = none ∧ (c.stk M.kout).head? = some 1

/-- `M` with oracle `O` decides `L`, halting within `T(|x|)` steps. -/
def DecidesIn (O : Oracle) (L : Lang) (T : ℕ → ℕ) : Prop :=
  ∀ x : Word, ∃ n ≤ T x.length, ∃ c : M.Cfg,
    M.run O (M.initD x) n = some c ∧ c.l = none ∧
      (x ∈ L ↔ (c.stk M.kout).head? = some 1)

/-- `M` with oracle `O` accepts `(x, w)` within `T` steps. -/
def AcceptsIn (O : Oracle) (x w : Word) (T : ℕ) : Prop := M.AccFrom O (M.initV x w) T

variable {M}

/-- If we know where the machine halts, acceptance is a statement about that configuration. -/
theorem accFrom_iff_of_run {O : Oracle} {c₀ c : M.Cfg} {n T : ℕ} (hn : n ≤ T)
    (h : M.run O c₀ n = some c) (hc : c.l = none) :
    M.AccFrom O c₀ T ↔ (c.stk M.kout).head? = some 1 := by
  constructor
  · rintro ⟨n', -, c', h', hc', hh⟩
    obtain ⟨-, rfl⟩ := iter_unique h (M.step_of_halted O hc) h' (M.step_of_halted O hc')
    exact hh
  · exact fun hh => ⟨n, hn, c, h, hc, hh⟩

/-- A decider's verdict, phrased as acceptance. -/
theorem DecidesIn.mem_iff {O : Oracle} {L : Lang} {T : ℕ → ℕ} (h : M.DecidesIn O L T)
    (x : Word) : x ∈ L ↔ M.AccFrom O (M.initD x) (T x.length) := by
  obtain ⟨n, hn, c, hrun, hc, hiff⟩ := h x
  rw [hiff, accFrom_iff_of_run hn hrun hc]

variable (M)

/-- A bound on the number of pushes in one step. -/
def pushB : ℕ := Finset.univ.sup fun l => pushCount (M.m l)

theorem pushCount_le_pushB (l : Fin M.b) : pushCount (M.m l) ≤ M.pushB :=
  Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)

theorem step_length_le (O : Oracle) {c d : M.Cfg} (h : M.step O c = some d)
    (k : Fin (M.a + 2)) : (d.stk k).length ≤ (c.stk k).length + M.pushB := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : TM2.stepAux (M.m l) (M.ans v (O (M.q₁ ⟨some l, v, S⟩) (M.q₂ ⟨some l, v, S⟩))) S
        = d := Option.some.inj h
    subst h'
    exact le_trans (stepAux_length_le (M.m l) _ S k)
      (Nat.add_le_add_left (M.pushCount_le_pushB l) _)

/-- In `n` steps a stack grows by at most `n * pushB`. -/
theorem run_length_le (O : Oracle) {c d : M.Cfg} {n : ℕ} (h : M.run O c n = some d)
    (k : Fin (M.a + 2)) : (d.stk k).length ≤ (c.stk k).length + n * M.pushB := by
  induction n generalizing d with
  | zero =>
    have : c = d := Option.some.inj h
    subst this
    simp
  | succ n ih =>
    change (iter (M.step O) c n).bind _ = some d at h
    cases hrun : iter (M.step O) c n with
    | none =>
      rw [hrun] at h
      cases h
    | some e =>
      rw [hrun] at h
      have h1 := ih hrun
      have h2 := M.step_length_le O (show M.step O e = some d from h) k
      have h3 : (n + 1) * M.pushB = n * M.pushB + M.pushB := by ring
      omega

/-- Queries are no longer than the first query stack can have become. -/
theorem q₁_length_le (O : Oracle) {c d : M.Cfg} {n : ℕ} (h : M.run O c n = some d) :
    (M.q₁ d).length ≤ (c.stk M.kq₁).length + n * M.pushB := by
  unfold q₁
  rw [List.length_map]
  exact M.run_length_le O h _

/-- A run depends on the oracle only through the answers to the queries actually made. -/
theorem run_congr {O O' : Oracle} {c : M.Cfg} {n : ℕ}
    (h : ∀ k < n, ∀ d, M.run O c k = some d →
      O (M.q₁ d) (M.q₂ d) = O' (M.q₁ d) (M.q₂ d)) :
    M.run O c n = M.run O' c n :=
  iter_congr fun k hk d hd => by
    unfold step
    rw [h k hk d hd]

/-- Acceptance within `T` steps depends only on the answers to the queries made in the first
`T` steps. -/
theorem accFrom_congr {O O' : Oracle} {c₀ : M.Cfg} {T : ℕ}
    (h : ∀ k < T, ∀ d, M.run O c₀ k = some d →
      O (M.q₁ d) (M.q₂ d) = O' (M.q₁ d) (M.q₂ d)) :
    M.AccFrom O c₀ T ↔ M.AccFrom O' c₀ T := by
  have key : ∀ n ≤ T, M.run O c₀ n = M.run O' c₀ n := fun n hn =>
    M.run_congr fun k hk d hd => h k (lt_of_lt_of_le hk hn) d hd
  constructor
  · rintro ⟨n, hn, c, hr, hc, hh⟩
    exact ⟨n, hn, c, by rw [← key n hn]; exact hr, hc, hh⟩
  · rintro ⟨n, hn, c, hr, hc, hh⟩
    exact ⟨n, hn, c, by rw [key n hn]; exact hr, hc, hh⟩

theorem initD_stk_length_le (x : Word) (k : Fin (M.a + 2)) :
    ((M.initD x).stk k).length ≤ x.length := by
  change (Function.update (fun _ => []) M.kin (x.map encSym) k).length ≤ _
  by_cases hk : k = M.kin
  · subst hk
    simp
  · rw [Function.update_of_ne hk]
    simp

theorem initV_stk_length_le (x w : Word) (k : Fin (M.a + 2)) :
    ((M.initV x w).stk k).length ≤ x.length + w.length := by
  change (Function.update (Function.update (fun _ => []) M.kw (w.map encSym)) M.kin
    (x.map encSym) k).length ≤ _
  by_cases hk : k = M.kin
  · subst hk
    simp
  · rw [Function.update_of_ne hk]
    by_cases hk' : k = M.kw
    · subst hk'
      simp
    · rw [Function.update_of_ne hk']
      simp

/-- Fewer than `2 ^ n` steps cannot produce every word of length `n`, whatever word `g` we
read off each configuration. -/
theorem exists_avoiding (O : Oracle) (c₀ : M.Cfg) (g : M.Cfg → Word) {n T : ℕ}
    (h : T < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ ∀ k < T, ∀ d, M.run O c₀ k = some d → g d ≠ w := by
  classical
  let Q : Finset Word := (Finset.range T).image fun k => ((M.run O c₀ k).map g).getD []
  let W : Finset Word := (Finset.univ : Finset (Fin n → Bool)).image List.ofFn
  have hW : W.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  have hQ : Q.card ≤ T := Finset.card_image_le.trans (by simp)
  obtain ⟨w, hwW, hwQ⟩ : ∃ w ∈ W, w ∉ Q := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show W ⊆ Q from hcon)
    omega
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hwW
  refine ⟨List.ofFn f, by simp, fun k hk d hd heq => hwQ ?_⟩
  refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
  simp [hd, heq]

/-- Fewer than `2 ^ n` steps cannot query every word of length `n`. -/
theorem exists_unqueried (O : Oracle) (c₀ : M.Cfg) {n T : ℕ} (h : T < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ ∀ k < T, ∀ d, M.run O c₀ k = some d → M.q₂ d ≠ w :=
  M.exists_avoiding O c₀ M.q₂ h

end OMachine

/-- A machine that halts immediately; it makes `OMachine` nonempty. -/
instance : Inhabited OMachine :=
  ⟨{ a := 0, b := 1, c := 1, s := 0, m := fun _ => .halt, main := 0, init := 0,
     kout := 0, kq₁ := 0, kq₂ := 0, ans := fun v _ => v }⟩

/-! ## The relativized classes -/

/-- `L` is decided in polynomial time relative to `O`. -/
def InPO (O : Oracle) (L : Lang) : Prop :=
  ∃ (M : OMachine) (p : Polynomial ℕ), M.DecidesIn O L fun n => p.eval n

/-- `L` has a polynomial-time verifier relative to `O`, with polynomially bounded
witnesses. -/
def InNPO (O : Oracle) (L : Lang) : Prop :=
  ∃ (V : OMachine) (p q : Polynomial ℕ), ∀ x : Word,
    x ∈ L ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧ V.AcceptsIn O x w (p.eval x.length)

/-- The class P relative to `O`. -/
def PO (O : Oracle) : Set Lang := {L | InPO O L}

/-- The class NP relative to `O`. -/
def NPO (O : Oracle) : Set Lang := {L | InNPO O L}

/-- A decider is a verifier that needs no witness. -/
theorem InPO.inNPO {O : Oracle} {L : Lang} (h : InPO O L) : InNPO O L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨M, p, 0, fun x => ?_⟩
  rw [hM.mem_iff x]
  constructor
  · intro hacc
    refine ⟨[], by simp, ?_⟩
    unfold OMachine.AcceptsIn
    rw [M.initV_nil]
    exact hacc
  · rintro ⟨w, hw, hacc⟩
    have hw' : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst hw'
    unfold OMachine.AcceptsIn at hacc
    rw [M.initV_nil] at hacc
    exact hacc

/-- **P^O ⊆ NP^O** for every oracle. -/
theorem PO_subset_NPO (O : Oracle) : PO O ⊆ NPO O := fun _ h => InPO.inNPO h

end PvsNP
