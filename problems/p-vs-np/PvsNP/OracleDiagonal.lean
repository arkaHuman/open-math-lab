import PvsNP.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# One oracle defeating all countably many adaptive strategies

For every fixed countable family of strategies, a *single* oracle can give exactly
one marked word `b :: w` for each tail length `n`, while determining the bit `b`
on length-n inputs requires 2^n deterministic queries infinitely often. The strategy
may ask arbitrary words, including words much longer than the current input.

Both outcomes have a unique, length-n witness checkable with one oracle call.
The bounded version provides an executable table for executable clock families.
The unbounded local-computation version necessarily has a noncomputable table.
Neither version provides a polynomial-time verifier without oracle access.
-/

namespace PvsNP.OracleDiagonal

abbrev Table := Word → Bool

/-- A strategy sees the input and the list of prior answers, newest first.
It may stop with a bit, query an arbitrary binary word, or fail to produce an action. -/
abbrev Strategy := Word → Word → Option (Bool ⊕ Word)

/-- Fuel counts oracle queries only. Producing the next action costs nothing.
A result of `none` includes exhaustion of the query budget. -/
def run (D : Strategy) (A : Table) (x : Word) : ℕ → Word → Option Bool
  | 0, h => match D x h with
    | some (.inl b) => some b
    | _ => none
  | k + 1, h => match D x h with
    | some (.inl b) => some b
    | some (.inr q) => run D A x k (A q :: h)
    | none => none

theorem run_mono {D : Strategy} {A : Table} {x h : Word} {b : Bool} {k l : ℕ}
    (hne : run D A x k h = some b) (hle : k ≤ l) : run D A x l h = some b := by
  induction k generalizing h l with
  | zero =>
    cases l with
    | zero => exact hne
    | succ l =>
      cases ha : D x h with
      | none => simp [run, ha] at hne
      | some a => cases a <;> simp [run, ha] at hne ⊢; assumption
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases ha : D x h with
      | none => simp [run, ha] at hne
      | some a =>
        cases a with
        | inl b' => simpa [run, ha] using hne
        | inr q =>
          simp only [run, ha] at hne ⊢
          exact ih hne (by omega)

/-- Only the actual execution path needs to be preserved, including if it times out. -/
def finite_trace (D : Strategy) (A : Table) (x h : Word) : (k : ℕ) →
    {S : Finset Word // S.card ≤ k ∧ ∀ B : Table,
      (∀ q ∈ S, B q = A q) → run D B x k h = run D A x k h}
  | 0 => ⟨∅, by simp, fun _ _ => rfl⟩
  | k + 1 => by
    cases ha : D x h with
    | none => exact ⟨∅, by simp, fun _ _ => by simp [run, ha]⟩
    | some a =>
      cases a with
      | inl b => exact ⟨∅, by simp, fun _ _ => by simp [run, ha]⟩
      | inr q =>
        obtain ⟨S, hcard, heq⟩ := finite_trace D A x (A q :: h) k
        refine ⟨insert q S, (Finset.card_insert_le q S).trans (by omega), fun B hB => ?_⟩
        simp only [run, ha, hB q (Finset.mem_insert_self _ _)]
        exact heq B (fun w hw => hB w (Finset.mem_insert_of_mem hw))

private theorem unused {n : ℕ} {S : Finset Word} (b : Bool) (h : S.card < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ b :: w ∉ S := by
  let f : (Fin n → Bool) → Word := fun v => b :: List.ofFn v
  have hf : Function.Injective f := by
    intro v w hvw
    exact List.ofFn_injective (List.cons.inj hvw).2
  have hcard : S.card < (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    exact h
  obtain ⟨q, hq, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
  exact ⟨List.ofFn v, List.length_ofFn, hn⟩

private def tails : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (tails n).map (false :: ·) ++ (tails n).map (true :: ·)

private theorem mem_tails {n : ℕ} {w : Word} : w ∈ tails n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [tails]
  | succ n ih =>
    cases w with
    | nil => simp [tails]
    | cons b w => cases b <;> simp [tails, ih]

private def pick {n : ℕ} {S : Finset Word} (b : Bool) (h : S.card < 2 ^ n) :
    {w : Word // w.length = n ∧ b :: w ∉ S} := by
  let p := fun w => decide (b :: w ∉ S)
  have hex : ((tails n).find? p).isSome := by
    obtain ⟨w, hw, hu⟩ := unused b h
    exact List.find?_isSome.mpr ⟨w, mem_tails.mpr hw, decide_eq_true hu⟩
  have hsome := Option.some_get hex
  have hp := List.find?_some hsome.symm
  exact ⟨_, mem_tails.mp (List.mem_of_find?_eq_some hsome.symm), of_decide_eq_true hp⟩

/-- One marked word at each positive length. -/
structure Board where
  mark : ℕ → Bool × Word
  length : ∀ n, (mark n).2.length = n

def Board.table (B : Board) : Table
  | [] => false
  | b :: w => decide (B.mark w.length = (b, w))

/-- The two languages are distinguished by the leading bit of the mark. -/
def language (A : Table) (b : Bool) : Lang :=
  {x | ∃ w : Word, w.length = x.length ∧ A (b :: w) = true}

theorem mem_iff (B : Board) (x : Word) (b : Bool) :
    x ∈ language B.table b ↔ (B.mark x.length).1 = b := by
  constructor
  · rintro ⟨w, hw, ha⟩
    simp only [Board.table, decide_eq_true_eq, hw] at ha
    exact congrArg Prod.fst ha
  · intro h
    refine ⟨(B.mark x.length).2, B.length _, ?_⟩
    simp [Board.table, B.length, ← h]

theorem unique_witness (B : Board) (x : Word) :
    ∃! z : Bool × Word, z.2.length = x.length ∧ B.table (z.1 :: z.2) = true := by
  refine ⟨B.mark x.length, ⟨B.length _, by simp [Board.table, B.length]⟩, ?_⟩
  rintro ⟨b, w⟩ ⟨hw, ha⟩
  simp only [Board.table, decide_eq_true_eq, hw] at ha
  exact ha.symm

theorem complement (B : Board) (b : Bool) :
    language B.table (!b) = (language B.table b)ᶜ := by
  ext x
  rw [Set.mem_compl_iff, mem_iff, mem_iff]
  cases b <;> cases (B.mark x.length).1 <;> simp

/-- Any correct answer at x must use at least 2^|x| queries. -/
def Hard (B : Board) (D : Strategy) (b : Bool) (x : Word) : Prop :=
  ∀ (r : ℕ) (d : Bool), run D B.table x r [] = some d →
    (x ∈ language B.table b ↔ d = true) → 2 ^ x.length ≤ r

private structure Stage where
  base : Board
  cut : ℕ

private def Fits (s : Stage) (B : Board) := ∀ i < s.cut, B.mark i = s.base.mark i

/-- Erase only the tail length being diagonalized. The resulting temporary
table need not contain a mark at that length. -/
private def blank (B : Board) (n : ℕ) : Table
  | [] => false
  | b :: w => if w.length = n then false else B.table (b :: w)

/-- Freeze the entire queried prefix, not just the length being diagonalized.
Lengths of queried words have no a priori bound in terms of the input. -/
private def extend (s : Stage) (D : Strategy) (b : Bool) (lo : ℕ) :
    {t : Stage // s.cut < t.cut ∧ ∀ B, Fits t B →
      Fits s B ∧ ∃ m ≥ lo, Hard B D b (List.replicate (2 ^ m) false)} := by
  let m := max lo (Nat.log 2 s.cut + 1)
  let n := 2 ^ m
  let x : Word := List.replicate n false
  have hlen : x.length = n := List.length_replicate
  have hcut : s.cut < n := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.cut)
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let k := 2 ^ n - 1
  let A := blank s.base n
  obtain ⟨S, hcard, heq⟩ := finite_trace D A x [] k
  have hsize : S.card < 2 ^ n := by
    have hpos : 0 < 2 ^ n := by positivity
    dsimp [k] at hcard
    omega
  let bit := if run D A x k [] = some true then !b else b
  obtain ⟨w, hw, hu⟩ := pick bit hsize
  let next : Board := {
    mark := Function.update s.base.mark n (bit, w)
    length := by
      intro i
      by_cases hi : i = n
      · subst i; simpa using hw
      · simp [Function.update_of_ne hi, s.base.length] }
  let t : Stage := ⟨next, max n (S.sup List.length) + 1⟩
  have hnew : n < t.cut := Nat.lt_succ_of_le (le_max_left _ _)
  refine ⟨t, hcut.trans hnew, fun B hB => ?_⟩
  have hmark : B.mark n = (bit, w) := by
    rw [hB n hnew]
    exact Function.update_self _ _ _
  have hsame (i : ℕ) (hi : i < t.cut) (hne : i ≠ n) : B.mark i = s.base.mark i := by
    rw [hB i hi]
    exact Function.update_of_ne hne _ _
  refine ⟨fun i hi => hsame i (hi.trans (hcut.trans hnew)) (hi.trans hcut).ne,
    m, le_max_left _ _, ?_⟩
  have hagree : ∀ q ∈ S, B.table q = A q := by
    rintro (_ | ⟨c, v⟩) hq
    · rfl
    have hv : v.length < t.cut := by
      have hq' : (c :: v).length ≤ S.sup List.length := Finset.le_sup hq
      exact lt_of_lt_of_le (by simp) (hq'.trans ((le_max_right n _).trans (Nat.le_succ _)))
    by_cases hvn : v.length = n
    · have hne : (bit, w) ≠ (c, v) := by
        rintro he
        have hh := Prod.mk.inj he
        exact hu (by rwa [hh.1, hh.2])
      simp [Board.table, A, blank, hvn, hmark, hne]
    · simp [Board.table, A, blank, hvn, hsame v.length hv hvn]
  intro r d hr hd
  by_contra! hlt
  rw [hlen] at hlt
  have happ : run D A x k [] = some d := by
    rw [← heq B.table hagree]
    exact run_mono hr (by dsimp [k]; omega)
  rw [mem_iff, hlen, hmark] at hd
  cases d <;> simp [bit, happ] at hd


private def stages {ι : Type*} (D : ι → Strategy) (f : ℕ → ι × Bool × ℕ) : ℕ → Stage
  | 0 => ⟨⟨fun n => (false, List.replicate n false), fun _ => List.length_replicate⟩, 0⟩
  | j + 1 => (extend (stages D f j) (D (f j).1) (f j).2.1 (f j).2.2).val

/-- Stop at the first stage whose frozen prefix covers the requested length. -/
private def firstStage (S : ℕ → Stage) (i j : ℕ) : ℕ → ℕ
  | 0 => j
  | k + 1 => if i < (S j).cut then j else firstStage S i (j + 1) k

/-- Executable when the indexed strategies and schedule are executable.
No efficiency is claimed for constructing the oracle. -/
def boardFor {ι : Type*} (D : ι → Strategy) (f : ℕ → ι × Bool × ℕ) : Board :=
  let S := stages D f
  let atIndex := fun i => (S (firstStage S i 0 (i + 1))).base
  ⟨fun i => (atIndex i).mark i, fun i => (atIndex i).length i⟩

theorem boardFor_hard {ι : Type*} (D : ι → Strategy) {f : ℕ → ι × Bool × ℕ}
    (hf : Function.Surjective f) (i : ι) (b : Bool) (lo : ℕ) :
    ∃ m ≥ lo, Hard (boardFor D f) (D i) b (List.replicate (2 ^ m) false) := by
  let S := stages D f
  have hs (j : ℕ) : (S j).cut < (S (j + 1)).cut ∧ ∀ B, Fits (S (j + 1)) B →
      Fits (S j) B ∧ ∃ m ≥ (f j).2.2,
        Hard B (D (f j).1) (f j).2.1 (List.replicate (2 ^ m) false) :=
    (extend (S j) (D (f j).1) (f j).2.1 (f j).2.2).property
  have hcut (j : ℕ) : j ≤ (S j).cut := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hs j).1)
  have stable {j k : ℕ} (hle : j ≤ k) : Fits (S j) (S k).base := by
    induction k, hle using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k _ ih =>
      intro i hi
      have hnext := ((hs k).2 (S (k + 1)).base (fun _ _ => rfl)).1
      have hmono : Monotone fun r => (S r).cut := (strictMono_nat_of_lt_succ
        (f := fun r => (S r).cut) fun r => (hs r).1).monotone
      exact (hnext i (lt_of_lt_of_le hi (hmono ‹j ≤ k›))).trans (ih i hi)
  have cover (i j k : ℕ) (h : i < j + k) : i < (S (firstStage S i j k)).cut := by
    induction k generalizing j with
    | zero => exact lt_of_lt_of_le (by simpa using h) (hcut j)
    | succ k ih =>
      rw [firstStage]
      split
      · assumption
      · exact ih _ (by omega)
  have hfit (j : ℕ) : Fits (S j) (boardFor D f) := by
    intro t ht
    rcases le_total j (firstStage S t 0 (t + 1)) with h | h
    · exact stable h t ht
    · exact (stable h t (cover t 0 (t + 1) (by omega))).symm
  obtain ⟨j, hj⟩ := hf (i, b, lo)
  simpa only [hj] using ((hs j).2 (boardFor D f) (hfit (j + 1))).2

/-- One board simultaneously defeats the entire family at arbitrarily large
powers of two, for each choice of the desired leading bit. The family can be
any countable collection of strategies fixed before choosing the oracle. -/
theorem diagonal {ι : Type*} [Countable ι] [Nonempty ι] (D : ι → Strategy) :
    ∃ B : Board, ∀ (i : ι) (b : Bool) (lo : ℕ), ∃ m ≥ lo,
      Hard B (D i) b (List.replicate (2 ^ m) false) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (ι × Bool × ℕ)
  exact ⟨boardFor D f, boardFor_hard D hf⟩

/-- A natural-number polynomial is eventually smaller than 2^n along n = 2^m.
This suffices for the subsequence on which diagonalization takes place. -/
private theorem poly_lt_exp (p : Polynomial ℕ) {m : ℕ}
    (hm : p.eval 1 + p.natDegree + 4 ≤ m) : p.eval (2 ^ m) < 2 ^ (2 ^ m) := by
  have sq_le {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  have bound (n : ℕ) (hn : 0 < n) : p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.eval_eq_sum,
      Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
      (Polynomial.le_natDegree_of_mem_supp i hi))
  have hsum : p.eval 1 + m * p.natDegree ≤ 2 ^ m := by
    refine le_trans ?_ (sq_le (show 4 ≤ m by omega))
    have hdeg : p.natDegree + 1 ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left m hdeg]
  calc
    p.eval (2 ^ m) ≤ p.eval 1 * (2 ^ m) ^ p.natDegree := bound _ (by positivity)
    _ < 2 ^ (p.eval 1) * (2 ^ m) ^ p.natDegree :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (p.eval 1 + m * p.natDegree) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hsum

/-- Uniform correctness under a polynomial query budget. -/
def Decides (D : Strategy) (A : Table) (L : Lang) (p : Polynomial ℕ) : Prop :=
  ∀ x : Word, ∃ d, run D A x (p.eval x.length) [] = some d ∧ (x ∈ L ↔ d = true)

private theorem not_decides {B : Board} {D : Strategy} {b : Bool}
    (hh : ∀ lo, ∃ m ≥ lo, Hard B D b (List.replicate (2 ^ m) false)) (p : Polynomial ℕ) :
    ¬ Decides D B.table (language B.table b) p := by
  intro hc
  obtain ⟨m, hm, h⟩ := hh (p.eval 1 + p.natDegree + 4)
  obtain ⟨d, hd, he⟩ := hc (List.replicate (2 ^ m) false)
  have hle := h _ d hd he
  rw [List.length_replicate] at hle
  exact (poly_lt_exp p hm).not_ge hle

/-! ## Explicit bounded variant

`evaln` bounds the partial-recursive evaluator, including the sizes of
intermediate numbers. Its fuel is not a Turing machine step count. The clock
family is arbitrary and fixed before choosing the table. For any executable
family the construction is executable, with no polynomial runtime guarantee.
-/

abbrev Clocks := ℕ → Word → Word → ℕ

def clocked (K : Clocks) (d : Nat.Partrec.Code × ℕ) : Strategy := fun x h =>
  (Nat.Partrec.Code.evaln (K d.2 x h) d.1 (Encodable.encode (x, h))).bind
    (Encodable.decode (α := Bool ⊕ Word))

private def schedule (j : ℕ) : (Nat.Partrec.Code × ℕ) × Bool × ℕ :=
  (Encodable.decode j).getD default

def clockedBoard (K : Clocks) : Board := boardFor (clocked K) schedule

theorem clocked_separation (K : Clocks) :
    let A := (clockedBoard K).table
    (∀ x : Word, ∃! z : Bool × Word,
        z.2.length = x.length ∧ A (z.1 :: z.2) = true) ∧
    (∀ d b p, ¬ Decides (clocked K d) A (language A b) p) := by
  have hs : Function.Surjective schedule := by
    intro z
    exact ⟨Encodable.encode z, by unfold schedule; rw [Encodable.encodek]; rfl⟩
  exact ⟨unique_witness _, fun d b => not_decides (boardFor_hard (clocked K) hs d b)⟩

/-! ## Unbounded local computation -/

/-- A concrete countable family. Arbitrarily long partial recursive computations
are allowed between queries. The program takes an encoded pair of input and
answer history and returns an encoded answer or query. Divergence and malformed
output are treated as failure. -/
noncomputable def program (c : Nat.Partrec.Code) : Strategy := by
  classical
  exact fun x h => (c.eval (Encodable.encode (x, h))).toOption.bind
    (Encodable.decode (α := Bool ⊕ Word))

/-- Deterministic polynomial query complexity with uniform partial recursive
local computation and no bound on query length. -/
def PolyQuery (A : Table) (L : Lang) : Prop :=
  ∃ (c : Nat.Partrec.Code) (p : Polynomial ℕ), Decides (program c) A L p

/-- Even arbitrary preprocessing and postprocessing by a fixed program cannot
decide these languages with polynomially many adaptive oracle queries. -/
theorem oracle_separation :
    ∃ A : Table,
      (∀ x : Word, ∃! z : Bool × Word,
        z.2.length = x.length ∧ A (z.1 :: z.2) = true) ∧
      (∀ b : Bool, language A (!b) = (language A b)ᶜ) ∧
      (∀ b : Bool, ¬ PolyQuery A (language A b)) := by
  obtain ⟨B, hB⟩ := diagonal program
  refine ⟨B.table, unique_witness B, complement B, ?_⟩
  rintro b ⟨c, p, hc⟩
  exact not_decides (hB c b) p hc

/-! ## An exact obstruction to transferring the separation

Unrestricted computation between queries is powerful enough that a computable
characteristic function always fits the model, with no oracle calls at all.
Thus these particular hard languages and their oracle are noncomputable.
-/

theorem zero_queries (A : Table) {L : Lang} {f : Word → Bool}
    (hf : Computable f) (hs : ∀ x, x ∈ L ↔ f x = true) : PolyQuery A L := by
  have hcomp : Computable (fun z : Word × Word => (Sum.inl (f z.1) : Bool ⊕ Word)) :=
    Computable.sumInl.comp (hf.comp Computable.fst)
  unfold Computable Partrec at hcomp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hcomp
  refine ⟨c, 0, fun x => ⟨f x, ?_, hs x⟩⟩
  have hout : program c x [] = some (.inl (f x)) := by
    classical
    have hval : (c.eval (Encodable.encode (x, ([] : Word)))).toOption =
        some (Encodable.encode (Sum.inl (f x) : Bool ⊕ Word)) := by
      rw [Part.toOption_eq_some_iff, hc]
      simp
    unfold program
    rw [hval]
    exact Encodable.encodek _
  simp [run, hout]

/-- Given a computable table with one mark per positive length, search
the codes of candidate marks until the unique mark is found. -/
theorem computable_of_unique {A : Table} (ha : Computable A)
    (hu : ∀ x : Word, ∃! z : Bool × Word, z.2.length = x.length ∧ A (z.1 :: z.2) = true)
    (b : Bool) : ∃ f : Word → Bool, Computable f ∧ ∀ x, x ∈ language A b ↔ f x = true := by
  let read := fun n => (Encodable.decode (α := Bool × Word) n).getD (false, [])
  let test := fun (x : Word) n => decide ((read n).2.length = x.length) &&
    A ((read n).1 :: (read n).2)
  have hread : Computable read := Computable.decode.option_getD (Computable.const _)
  have htest : Computable₂ test := by
    have hr : Computable fun z : Word × ℕ => read z.2 := hread.comp Computable.snd
    have hw := Computable.snd.comp hr
    exact Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hw)
        (Computable.list_length.comp Computable.fst))
      (ha.comp (Computable.list_cons.comp (Computable.fst.comp hr) hw))
  have hit (x : Word) : ∃ k, k ∈ Nat.rfind (test x : ℕ →. Bool) := by
    obtain ⟨z, hz, -⟩ := hu x
    have h : test x (Encodable.encode z) = true := by
      simp only [test, read, Encodable.encodek, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq]
      exact hz
    obtain ⟨k, hk, _⟩ := Nat.rfind_min' h
    exact ⟨k, hk⟩
  choose witness hw using hit
  have hc : Computable witness := (Partrec.rfind htest.partrec₂).of_eq_tot hw
  refine ⟨fun x => decide ((read (witness x)).1 = b),
    Primrec.eq.decide.to_comp.comp (Computable.fst.comp (hread.comp hc)) (Computable.const _),
    fun x => ?_⟩
  have ht : test x (witness x) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec (hw x))).symm
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw', hw''⟩
    have he := (hu x).unique (y₁ := read (witness x)) (y₂ := (b, w)) ht ⟨hw', hw''⟩
    exact congrArg Prod.fst he
  · intro h
    exact ⟨(read (witness x)).2, ht.1, by rw [← h]; exact ht.2⟩

theorem noncomputable_oracle {A : Table}
    (hu : ∀ x : Word, ∃! z : Bool × Word, z.2.length = x.length ∧ A (z.1 :: z.2) = true)
    {b : Bool} (hh : ¬ PolyQuery A (language A b)) : ¬ Computable A := by
  intro ha
  obtain ⟨_, hf, hs⟩ := computable_of_unique ha hu b
  exact hh (zero_queries A hf hs)

end PvsNP.OracleDiagonal
