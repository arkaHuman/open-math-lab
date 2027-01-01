import Mathlib
import PvsNP.CSP
import PvsNP.Haken

/-!
# Extended resolution refutes the pigeonhole principle in polynomial size

This file formalizes Cook's theorem (1976): *extended resolution* has refutations of the
pigeonhole clauses with polynomially many lines.  For plain resolution this project proves an
exponential lower bound on the same clauses (`PvsNP.Haken.resolution_php_lower_bound`), so the
two systems are separated on this family.

## The system

Variables are `EVar V = V ⊕ ℕ`: original variables `Sum.inl v` and extension variables
`Sum.inr k`.  A derivation `ERLines φ k L` is a list of lines `L` (newest first) using `k`
extension variables.  Each line is

* an axiom: a clause of `φ` (`ERLines.ax`);
* a weakening of an earlier line (`ERLines.weaken`), or the resolvent of two earlier lines on
  their head literals (`ERLines.res`): the same conventions as `PvsNP.Haken.ResLines`;
* one of the three clauses `¬q ∨ a ∨ b`, `¬a ∨ q`, `¬b ∨ q` of an extension step
  (`ERLines.ext`) defining `q ↔ a ∨ b`, where `q` is the extension variable of index `k` and
  `a`, `b` are literals over original variables and extension variables of index `< k`.

Freshness is by indexing: `ERLines.old` shows that every line of a derivation with `k` extension
variables mentions only original variables and extension variables of index `< k`, so the
variable introduced by an extension step occurs neither in `φ`, nor in an earlier line, nor in
`a`, `b`.  A conjunction `r ↔ a ∧ b` is obtained as `¬r ↔ ¬a ∨ ¬b`, because `a`, `b` are
literals.

## Main results

* `ERLines.sound`: every assignment of the original variables satisfying `φ` extends to the
  extension variables so that all lines are satisfied; `ERLines.unsat`: a derivation of the empty
  clause shows that `φ` is unsatisfiable.
* `ERLines.of_resLines`: a resolution derivation (`PvsNP.Haken.ResLines`) is an extended
  resolution derivation with the same number of lines and no extension step.
* `cook_step`: Cook's reduction.  From the clauses of `PHP_{m+1}` (in any variables) one
  derives the clauses of `PHP_m` in new variables with at most `60 * (m + 1) ^ 3` further lines
  and `2 * ((m + 1) * m)` new extension variables.
* `er_php_refutation`: for every `n` the pigeonhole clauses `php n` have an extended resolution
  refutation with at most `61 * (n + 1) ^ 4` lines.  All lines are counted: axioms, definition
  clauses, weakenings and resolvents.  `er_php_refutation_vars` adds that at most
  `21 * (n + 1) ^ 4` extension variables are used.
* `resolution_vs_extended_resolution`: the separation.  Every resolution refutation of `php n`
  has at least `2 ^ (n / 90)` lines, an extended resolution refutation with at most
  `61 * (n + 1) ^ 4` lines exists.  `er_shorter_than_resolution` makes the comparison explicit
  for `n ≥ 5400`.

## Idea of the proof

Pigeons are `Fin (m + 2)`, holes `Fin (m + 1)`, and `p i j` says that pigeon `i` sits in hole
`j`.  For `i < m + 1` and `j < m` define
`q i j ↔ p i j ∨ (p i m ∧ p (m + 1) j)`: if the last pigeon sits in hole `j` and pigeon `i` sits
in the last hole, move pigeon `i` to hole `j`.  With binary definitions this is
`s i j ↔ ¬p i m ∨ ¬p (m + 1) j` and `q i j ↔ p i j ∨ ¬s i j`.  The pigeon clauses of `PHP_m` in
the variables `q` are derived with `12 * m + 10` lines each (`can_pigeon`), the hole clauses
with `60` lines each (`can_hole`, an explicit derivation with twelve resolution steps).  The
step is iterated down to `PHP_0`, whose pigeon clause is the empty clause.

## What is not proved

Extended resolution is polynomially equivalent to extended Frege; this equivalence is not
formalized here.  No superpolynomial lower bound is known for extended resolution, and none is
proved here.  The file gives an upper bound and a separation from resolution on one family of
formulas.  It says nothing about P versus NP.
-/

namespace PvsNP.ER

open PvsNP.SAT
open PvsNP.Haken (Var pigeonClause holeClause PHPAx php mem_php)

variable {V : Type}

/-! ### The system -/

/-- Variables of extended resolution: original variables and extension variables. -/
abbrev EVar (V : Type) := V ⊕ ℕ

/-- The variable is an original variable or an extension variable of index `< k`. -/
def Old (k : ℕ) : EVar V → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < k

@[simp] theorem old_inl (k : ℕ) (v : V) : Old k (Sum.inl v : EVar V) := trivial

@[simp] theorem old_inr (k j : ℕ) : Old k (Sum.inr j : EVar V) ↔ j < k := Iff.rfl

theorem Old.mono {k k' : ℕ} {w : EVar V} (h : Old k w) (hk : k ≤ k') : Old k' w := by
  cases w with
  | inl v => trivial
  | inr j => exact lt_of_lt_of_le ((old_inr k j).mp h) hk

/-- Rename the variables of a clause. -/
def ren {A B : Type} (f : A → B) (C : Clause A) : Clause B := C.map fun l => (f l.1, l.2)

/-- A clause over the original variables, read as a clause of extended resolution. -/
abbrev lift (C : Clause V) : Clause (EVar V) := ren Sum.inl C

/-- The complementary literal. -/
def neg {W : Type} (l : Lit W) : Lit W := (l.1, !l.2)

/-- The three clauses saying `q ↔ a ∨ b`, where `q` is the extension variable of index `k`. -/
def defClauses (k : ℕ) (a b : Lit (EVar V)) : List (Clause (EVar V)) :=
  [[(Sum.inr k, false), a, b], [neg a, (Sum.inr k, true)], [neg b, (Sum.inr k, true)]]

/-- Extended resolution derivations from `φ`: the list of lines, newest first, of a derivation
that uses the extension variables of index `< k`. -/
inductive ERLines (φ : CNF V) : ℕ → List (Clause (EVar V)) → Prop
  | nil : ERLines φ 0 []
  | ax {k : ℕ} {L : List (Clause (EVar V))} {C : Clause V} : ERLines φ k L → C ∈ φ →
      ERLines φ k (lift C :: L)
  | weaken {k : ℕ} {L : List (Clause (EVar V))} {C D : Clause (EVar V)} : ERLines φ k L →
      C ∈ L → (∀ l ∈ C, l ∈ D) → (∀ l ∈ D, Old k l.1) → ERLines φ k (D :: L)
  | res {k : ℕ} {L : List (Clause (EVar V))} {C D : Clause (EVar V)} (v : EVar V) :
      ERLines φ k L → ((v, true) :: C) ∈ L → ((v, false) :: D) ∈ L →
      ERLines φ k ((C ++ D) :: L)
  | ext {k : ℕ} {L : List (Clause (EVar V))} (a b : Lit (EVar V)) : ERLines φ k L →
      Old k a.1 → Old k b.1 → ERLines φ (k + 1) (defClauses k a b ++ L)

variable {φ : CNF V} {k : ℕ}

/-- Freshness: a derivation with `k` extension variables mentions only original variables and
extension variables of index `< k`. -/
theorem ERLines.old {L : List (Clause (EVar V))} (h : ERLines φ k L) :
    ∀ C ∈ L, ∀ l ∈ C, Old k l.1 := by
  induction h with
  | nil => intro C hC; simp at hC
  | @ax k L C _ hC ih =>
    intro D hD l hl
    rcases List.mem_cons.mp hD with rfl | hD
    · obtain ⟨l', -, rfl⟩ := List.mem_map.mp hl
      trivial
    · exact ih D hD l hl
  | @weaken k L C D _ hC hsub hD ih =>
    intro E hE l hl
    rcases List.mem_cons.mp hE with rfl | hE
    · exact hD l hl
    · exact ih E hE l hl
  | @res k L C D v _ hC hD ih =>
    intro E hE l hl
    rcases List.mem_cons.mp hE with rfl | hE
    · rcases List.mem_append.mp hl with hl | hl
      · exact ih _ hC l (List.mem_cons_of_mem _ hl)
      · exact ih _ hD l (List.mem_cons_of_mem _ hl)
    · exact ih E hE l hl
  | @ext k L a b _ ha hb ih =>
    intro E hE l hl
    rcases List.mem_append.mp hE with hE | hE
    · have hk : Old (k + 1) (Sum.inr k : EVar V) := Nat.lt_succ_self k
      have ha' : Old (k + 1) a.1 := ha.mono (Nat.le_succ k)
      have hb' : Old (k + 1) b.1 := hb.mono (Nat.le_succ k)
      simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact hk
        · exact ha'
        · exact hb'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ha'
        · exact hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hb'
        · exact hk
    · exact (ih E hE l hl).mono (Nat.le_succ k)

/-- The variable introduced by an extension step does not occur in any earlier line. -/
theorem ERLines.fresh {L : List (Clause (EVar V))} (h : ERLines φ k L) {C : Clause (EVar V)}
    (hC : C ∈ L) {l : Lit (EVar V)} (hl : l ∈ C) : l.1 ≠ Sum.inr k := by
  intro e
  have := h.old C hC l hl
  rw [e] at this
  exact lt_irrefl k this

/-- Every extension step contributes three lines. -/
theorem ERLines.three_mul_le {L : List (Clause (EVar V))} (h : ERLines φ k L) :
    3 * k ≤ L.length := by
  induction h with
  | nil => simp
  | ax _ _ ih => simp only [List.length_cons]; omega
  | weaken _ _ _ _ ih => simp only [List.length_cons]; omega
  | res _ _ _ _ ih => simp only [List.length_cons]; omega
  | ext _ _ _ _ _ ih => simp only [List.length_append, defClauses, List.length_cons,
      List.length_nil]; omega

/-! ### Soundness -/

/-- Changing extension variables of index `≥ k` does not change old variables. -/
theorem elim_old {a : V → Bool} {e e' : ℕ → Bool} (h : ∀ j < k, e' j = e j) {w : EVar V}
    (hw : Old k w) : Sum.elim a e' w = Sum.elim a e w := by
  cases w with
  | inl v => rfl
  | inr j => exact h j hw

/-- Changing extension variables of index `≥ k` does not change clauses over old variables. -/
theorem satClause_old {a : V → Bool} {e e' : ℕ → Bool} (h : ∀ j < k, e' j = e j)
    {C : Clause (EVar V)} (hC : ∀ l ∈ C, Old k l.1) (hs : satClause (Sum.elim a e) C) :
    satClause (Sum.elim a e') C := by
  obtain ⟨l, hl, hs⟩ := hs
  exact ⟨l, hl, by rw [elim_old h (hC l hl)]; exact hs⟩

/-- An assignment giving the new variable the value of `a ∨ b` satisfies the definition. -/
theorem sat_defClauses {g : EVar V → Bool} {x y : Lit (EVar V)}
    (hq : g (Sum.inr k) = (decide (g x.1 = x.2) || decide (g y.1 = y.2))) :
    ∀ C ∈ defClauses k x y, satClause g C := by
  have hneg : ∀ z : Lit (EVar V), g z.1 ≠ z.2 → g (neg z).1 = (neg z).2 := by
    intro z hz
    simp only [neg]
    cases h1 : g z.1 <;> cases h2 : z.2 <;> simp_all
  intro C hC
  simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · by_cases hx : g x.1 = x.2
    · exact ⟨x, by simp, hx⟩
    · by_cases hy : g y.1 = y.2
      · exact ⟨y, by simp, hy⟩
      · exact ⟨(Sum.inr k, false), by simp, by simp [hq, hx, hy]⟩
  · by_cases hx : g x.1 = x.2
    · exact ⟨(Sum.inr k, true), by simp, by simp [hq, hx]⟩
    · exact ⟨neg x, by simp, hneg x hx⟩
  · by_cases hy : g y.1 = y.2
    · exact ⟨(Sum.inr k, true), by simp, by simp [hq, hy]⟩
    · exact ⟨neg y, by simp, hneg y hy⟩

/-- Soundness of extended resolution: every assignment of the original variables that satisfies
`φ` extends to the extension variables so that all lines of the derivation are satisfied. -/
theorem ERLines.sound {L : List (Clause (EVar V))} (h : ERLines φ k L) {a : V → Bool}
    (ha : satCNF a φ) : ∃ e : ℕ → Bool, ∀ C ∈ L, satClause (Sum.elim a e) C := by
  induction h with
  | nil => exact ⟨fun _ => false, fun C hC => by simp at hC⟩
  | @ax k L C _ hC ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e, fun D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD
    · obtain ⟨l, hl, hs⟩ := ha C hC
      exact ⟨(Sum.inl l.1, l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, hs⟩
    · exact he D hD
  | @weaken k L C D _ hC hsub hD ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e, fun E hE => ?_⟩
    rcases List.mem_cons.mp hE with rfl | hE
    · obtain ⟨l, hl, hs⟩ := he C hC
      exact ⟨l, hsub l hl, hs⟩
    · exact he E hE
  | @res k L C D v _ hC hD ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e, fun E hE => ?_⟩
    rcases List.mem_cons.mp hE with rfl | hE
    · obtain ⟨l, hl, hs⟩ := he _ hC
      obtain ⟨l', hl', hs'⟩ := he _ hD
      rcases List.mem_cons.mp hl with rfl | hl
      · rcases List.mem_cons.mp hl' with rfl | hl'
        · have : true = false := hs.symm.trans hs'
          cases this
        · exact ⟨l', List.mem_append_right _ hl', hs'⟩
      · exact ⟨l, List.mem_append_left _ hl, hs⟩
    · exact he E hE
  | @ext k L x y hL hx hy ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ : ∃ e' : ℕ → Bool, e' = Function.update e k
      (decide (Sum.elim a e x.1 = x.2) || decide (Sum.elim a e y.1 = y.2)) := ⟨_, rfl⟩
    have hagree : ∀ j < k, e' j = e j := fun j hj => by
      rw [he', Function.update_of_ne (Nat.ne_of_lt hj)]
    refine ⟨e', fun C hC => ?_⟩
    rcases List.mem_append.mp hC with hC | hC
    · refine sat_defClauses ?_ C hC
      rw [elim_old hagree hx, elim_old hagree hy]
      simp [he']
    · exact satClause_old hagree (hL.old C hC) (he C hC)

/-- A derivation of the empty clause in extended resolution shows that `φ` is unsatisfiable. -/
theorem ERLines.unsat {L : List (Clause (EVar V))} (h : ERLines φ k L) (h0 : [] ∈ L) :
    ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  obtain ⟨e, he⟩ := h.sound ha
  obtain ⟨l, hl, -⟩ := he [] h0
  simp at hl

/-- Resolution is the special case of extended resolution without extension steps. -/
theorem ERLines.of_resLines {L : List (Clause V)} (h : Haken.ResLines φ L) :
    ERLines φ 0 (L.map lift) := by
  induction h with
  | nil => exact ERLines.nil
  | @ax L C _ hC ih => exact ih.ax hC
  | @weaken L C D _ hC hsub ih =>
    refine ih.weaken (C := lift C) (List.mem_map.mpr ⟨C, hC, rfl⟩) ?_ ?_
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨l', hsub l' hl', rfl⟩
    · intro l hl
      obtain ⟨l', -, rfl⟩ := List.mem_map.mp hl
      trivial
  | @res L C D v _ hC hD ih =>
    have h1 : ((Sum.inl v, true) :: lift C) ∈ L.map lift := List.mem_map.mpr ⟨_, hC, rfl⟩
    have h2 : ((Sum.inl v, false) :: lift D) ∈ L.map lift := List.mem_map.mpr ⟨_, hD, rfl⟩
    have h3 := ih.res (Sum.inl v) h1 h2
    have e : lift (C ++ D) = lift C ++ lift D := List.map_append
    rw [List.map_cons, e]
    exact h3

/-! ### Derived rules with line counts -/

/-- `Can φ k L₀ n E`: every derivation with `k` extension variables that contains the lines
`L₀` can be prolonged by at most `n` lines, without extension steps, so that it contains `E`. -/
def Can (φ : CNF V) (k : ℕ) (L₀ : List (Clause (EVar V))) (n : ℕ) (E : Clause (EVar V)) :
    Prop :=
  ∀ L, ERLines φ k L → (∀ C ∈ L₀, C ∈ L) →
    ∃ M, ERLines φ k (M ++ L) ∧ M.length ≤ n ∧ E ∈ M ++ L

variable {L₀ : List (Clause (EVar V))}

/-- A line that is already present costs nothing. -/
theorem Can.hyp {E : Clause (EVar V)} (h : E ∈ L₀) : Can φ k L₀ 0 E :=
  fun _ hL hsub => ⟨[], hL, le_rfl, hsub E h⟩

/-- The line budget may be increased. -/
theorem Can.mono {n n' : ℕ} {E : Clause (EVar V)} (h : Can φ k L₀ n E) (hn : n ≤ n') :
    Can φ k L₀ n' E := by
  intro L hL hsub
  obtain ⟨M, hM, hlen, hE⟩ := h L hL hsub
  exact ⟨M, hM, hlen.trans hn, hE⟩

/-- An axiom costs one line. -/
theorem Can.ax {C : Clause V} (h : C ∈ φ) : Can φ k L₀ 1 (lift C) :=
  fun _ hL _ => ⟨[lift C], hL.ax h, le_rfl, List.mem_cons_self⟩

/-- Weakening costs one line. -/
theorem Can.weak {n : ℕ} {C E : Clause (EVar V)} (h : Can φ k L₀ n C)
    (hsub : ∀ l ∈ C, l ∈ E) (hE : ∀ l ∈ E, Old k l.1) : Can φ k L₀ (n + 1) E := by
  intro L hL hL₀
  obtain ⟨M, hM, hlen, hC⟩ := h L hL hL₀
  exact ⟨E :: M, hM.weaken hC hsub hE, by simpa using hlen, List.mem_cons_self⟩

/-- Resolution on the variable `v` between clauses seen as sets, with any side literals: the
conclusion `E` contains `C` without `v` and `D` without `¬v`.  It costs four lines: two
weakenings bringing the premises into the form `v ∨ E`, `¬v ∨ E`, the resolvent `E ∨ E`, and a
final weakening to `E`. -/
theorem Can.res {a b : ℕ} {C D E : Clause (EVar V)} (v : EVar V) (hC : Can φ k L₀ a C)
    (hD : Can φ k L₀ b D) (h1 : ∀ l ∈ C, l ∈ (v, true) :: E)
    (h2 : ∀ l ∈ D, l ∈ (v, false) :: E) (hE : ∀ l ∈ E, Old k l.1) :
    Can φ k L₀ (a + b + 4) E := by
  intro L hL hL₀
  obtain ⟨M₁, hM₁, hlen₁, hC'⟩ := hC L hL hL₀
  by_cases hv : (v, true) ∈ C
  · have hvo : Old k v := hM₁.old C hC' _ hv
    obtain ⟨M₂, hM₂, hlen₂, hD'⟩ :=
      hD (M₁ ++ L) hM₁ fun X hX => List.mem_append_right _ (hL₀ X hX)
    have hC'' : C ∈ M₂ ++ (M₁ ++ L) := List.mem_append_right _ hC'
    have hvE : ∀ (s : Bool), ∀ l ∈ (v, s) :: E, Old k l.1 := by
      intro s l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hvo
      · exact hE l hl
    have s1 := hM₂.weaken hC'' h1 (hvE true)
    have s2 := s1.weaken (List.mem_cons_of_mem _ hD') h2 (hvE false)
    have s3 := s2.res (C := E) (D := E) v (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self
    have s4 := s3.weaken (C := E ++ E) (D := E) List.mem_cons_self
      (fun l hl => by simpa using hl) hE
    refine ⟨E :: (E ++ E) :: ((v, false) :: E) :: ((v, true) :: E) :: (M₂ ++ M₁), ?_, ?_,
      List.mem_cons_self⟩
    · simpa [List.append_assoc] using s4
    · simp only [List.length_cons, List.length_append]
      omega
  · refine ⟨E :: M₁, hM₁.weaken hC' (fun l hl => ?_) hE, ?_, List.mem_cons_self⟩
    · rcases List.mem_cons.mp (h1 l hl) with rfl | h
      · exact absurd hl hv
      · exact h
    · simp only [List.length_cons]
      omega

/-- Deriving a list of clauses, each within budget `n`. -/
theorem Can.list {ι : Type} {n : ℕ} (g : ι → Clause (EVar V)) (p : ι → Prop)
    (h : ∀ x, p x → Can φ k L₀ n (g x)) (xs : List ι) {L : List (Clause (EVar V))}
    (hL : ERLines φ k L) (hL₀ : ∀ C ∈ L₀, C ∈ L) :
    ∃ M, ERLines φ k (M ++ L) ∧ M.length ≤ n * xs.length ∧
      ∀ x ∈ xs, p x → g x ∈ M ++ L := by
  induction xs with
  | nil => exact ⟨[], hL, by simp, fun x hx => by simp at hx⟩
  | cons x xs ih =>
    obtain ⟨M, hM, hlen, hmem⟩ := ih
    by_cases hp : p x
    · obtain ⟨M', hM', hlen', hx⟩ :=
        h x hp (M ++ L) hM fun C hC => List.mem_append_right _ (hL₀ C hC)
      refine ⟨M' ++ M, by rw [List.append_assoc]; exact hM', ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.mul_succ]
        omega
      · intro y hy hpy
        rw [List.append_assoc]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact List.mem_append_right _ (hmem y hy hpy)
    · refine ⟨M, hM, ?_, ?_⟩
      · rw [List.length_cons, Nat.mul_succ]
        omega
      · intro y hy hpy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hpy hp
        · exact hmem y hy hpy

/-- Deriving a finite family of clauses, each within budget `n`. -/
theorem Can.family {ι : Type} [Fintype ι] {n : ℕ} (g : ι → Clause (EVar V)) (p : ι → Prop)
    (h : ∀ x, p x → Can φ k L₀ n (g x)) {L : List (Clause (EVar V))}
    (hL : ERLines φ k L) (hL₀ : ∀ C ∈ L₀, C ∈ L) :
    ∃ M, ERLines φ k (M ++ L) ∧ M.length ≤ n * Fintype.card ι ∧
      ∀ x, p x → g x ∈ M ++ L := by
  obtain ⟨M, hM, hlen, hmem⟩ := Can.list g p h (Finset.univ : Finset ι).toList hL hL₀
  refine ⟨M, hM, ?_, fun x hx => hmem x (Finset.mem_toList.mpr (Finset.mem_univ x)) hx⟩
  rwa [Finset.length_toList, Finset.card_univ] at hlen

/-- `N` extension steps in a row: the definitions `a t ∨ b t` get the indices `k + t`. -/
theorem ERLines.ext_fin {L : List (Clause (EVar V))} (hL : ERLines φ k L) :
    ∀ (N : ℕ) (a b : Fin N → Lit (EVar V)), (∀ t, Old k (a t).1) → (∀ t, Old k (b t).1) →
      ∃ M, ERLines φ (k + N) (M ++ L) ∧ M.length = 3 * N ∧
        ∀ t : Fin N, ∀ C ∈ defClauses (k + t) (a t) (b t), C ∈ M := by
  intro N
  induction N with
  | zero => intro a b _ _; exact ⟨[], hL, rfl, fun t => t.elim0⟩
  | succ N ih =>
    intro a b ha hb
    obtain ⟨M, hM, hlen, hmem⟩ :=
      ih (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => ha _) (fun t => hb _)
    have h := hM.ext (a (Fin.last N)) (b (Fin.last N)) ((ha _).mono (Nat.le_add_right k N))
      ((hb _).mono (Nat.le_add_right k N))
    refine ⟨defClauses (k + N) (a (Fin.last N)) (b (Fin.last N)) ++ M, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      exact h
    · rw [List.length_append, hlen]
      simp only [defClauses, List.length_cons, List.length_nil]
      omega
    · intro t
      induction t using Fin.lastCases with
      | last => intro C hC; exact List.mem_append_left _ hC
      | cast s => intro C hC; exact List.mem_append_right _ (hmem s C hC)

/-- A finite family of extension steps: for every `x` a new variable `idx x` defined as
`a x ∨ b x`, with `3` lines per definition. -/
theorem ERLines.ext_family {ι : Type} [Fintype ι] {L : List (Clause (EVar V))}
    (hL : ERLines φ k L) (a b : ι → Lit (EVar V)) (ha : ∀ x, Old k (a x).1)
    (hb : ∀ x, Old k (b x).1) :
    ∃ (M : List (Clause (EVar V))) (idx : ι → ℕ),
      ERLines φ (k + Fintype.card ι) (M ++ L) ∧ M.length = 3 * Fintype.card ι ∧
      (∀ x, idx x < k + Fintype.card ι) ∧
      ∀ x, ∀ C ∈ defClauses (idx x) (a x) (b x), C ∈ M := by
  classical
  obtain ⟨e, -⟩ : ∃ e : ι ≃ Fin (Fintype.card ι), e = e := ⟨Fintype.equivFin ι, rfl⟩
  obtain ⟨M, hM, hlen, hmem⟩ := hL.ext_fin (Fintype.card ι) (fun t => a (e.symm t))
    (fun t => b (e.symm t)) (fun t => ha _) (fun t => hb _)
  refine ⟨M, fun x => k + e x, hM, hlen, fun x => Nat.add_lt_add_left (e x).isLt k,
    fun x C hC => hmem (e x) C ?_⟩
  simpa using hC

/-! ### Cook's reduction: the derivations -/

/-- Replace the literals `R j` of a clause by `Q j`, one at a time, using clauses `D j` that
contain at most `¬R j`, `Q j` and side literals already present in the clause. -/
theorem can_replace {ι : Type} {c : ℕ} (R Q : ι → EVar V) (D : ι → Clause (EVar V))
    (pre : Clause (EVar V)) (hD : ∀ j, Can φ k L₀ c (D j))
    (hDsub : ∀ j, ∀ l ∈ D j, l ∈ (R j, false) :: (Q j, true) :: pre)
    (hR : ∀ j, Old k (R j)) (hQ : ∀ j, Old k (Q j)) :
    ∀ (todo : List ι) (X : Clause (EVar V)) (a : ℕ), (∀ l ∈ pre, l ∈ X) →
      (∀ l ∈ X, Old k l.1) → Can φ k L₀ a (X ++ todo.map fun j => (R j, true)) →
      Can φ k L₀ (a + (c + 4) * todo.length) (X ++ todo.map fun j => (Q j, true)) := by
  intro todo
  induction todo with
  | nil => intro X a _ _ h; simpa using h
  | cons j js ih =>
    intro X a hpre hX h
    have step : Can φ k L₀ (a + c + 4)
        ((X ++ [(Q j, true)]) ++ js.map fun j => (R j, true)) := by
      refine Can.res (R j) h (hD j) ?_ ?_ ?_
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_left _ hl))
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hl)
      · intro l hl
        rcases List.mem_cons.mp (hDsub j l hl) with rfl | hl
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ (hpre l hl)))
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · exact hX l hl
          · rw [List.mem_singleton.mp hl]
            exact hQ j
        · obtain ⟨j', -, rfl⟩ := List.mem_map.mp hl
          exact hR j'
    have h' := ih (X ++ [(Q j, true)]) (a + c + 4)
      (fun l hl => List.mem_append_left _ (hpre l hl)) (by
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hX l hl
        · rw [List.mem_singleton.mp hl]
          exact hQ j) step
    have e : a + c + 4 + (c + 4) * js.length = a + (c + 4) * (j :: js).length := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    rw [e] at h'
    simpa [List.append_assoc] using h'

/-- The pigeon clause of `PHP_m` in the new variables `Q j`.  Here `P j` and `N j` say that the
pigeon under consideration, respectively the last pigeon, sits in hole `j` (so the last hole is
`Fin.last m`); `S j ↔ ¬P (last) ∨ ¬N j` and `Q j ↔ P j ∨ ¬S j`.  At most `12 * m + 10` lines. -/
theorem can_pigeon {m : ℕ} (P N : Fin (m + 1) → EVar V) (Q S : Fin m → EVar V)
    (hL : ERLines φ k L₀)
    (hp : ((List.finRange (m + 1)).map fun j => (P j, true)) ∈ L₀)
    (hn : ((List.finRange (m + 1)).map fun j => (N j, true)) ∈ L₀)
    (hh : [(P (Fin.last m), false), (N (Fin.last m), false)] ∈ L₀)
    (e1 : ∀ j : Fin m, [(P j.castSucc, false), (Q j, true)] ∈ L₀)
    (e2 : ∀ j : Fin m, [(S j, false), (P (Fin.last m), false), (N j.castSucc, false)] ∈ L₀)
    (e3 : ∀ j : Fin m, [(S j, true), (Q j, true)] ∈ L₀) :
    Can φ k L₀ (12 * m + 10) ((List.finRange m).map fun j => (Q j, true)) := by
  have oP : ∀ j, Old k (P j) := fun j =>
    hL.old _ hp (P j, true) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have oN : ∀ j, Old k (N j) := fun j =>
    hL.old _ hn (N j, true) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have oQ : ∀ j, Old k (Q j) := fun j => hL.old _ (e1 j) (Q j, true) (by simp)
  -- splitting off the last hole from a pigeon clause
  have split : ∀ (R : Fin (m + 1) → EVar V) (X : Clause (EVar V)),
      (R (Fin.last m), true) ∈ X →
      ∀ l ∈ (List.finRange (m + 1)).map (fun j => (R j, true)),
        l ∈ X ++ (List.finRange m).map fun j : Fin m => (R j.castSucc, true) := by
    intro R X hX l hl
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    induction j using Fin.lastCases with
    | last => exact List.mem_append_left _ hX
    | cast j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  -- first chain: `Q 0 ∨ … ∨ Q (m-1) ∨ P last`
  have c1 : Can φ k L₀ (1 + (0 + 4) * (List.finRange m).length)
      ([(P (Fin.last m), true)] ++ (List.finRange m).map fun j => (Q j, true)) := by
    refine can_replace (fun j : Fin m => P j.castSucc) Q
      (fun j => [(P j.castSucc, false), (Q j, true)]) [] (fun j => Can.hyp (e1 j))
      (fun j l hl => hl) (fun j => oP _) oQ (List.finRange m) [(P (Fin.last m), true)] 1
      (by simp) (by simp [oP]) ?_
    refine Can.weak (Can.hyp hp) (split P _ (by simp)) ?_
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [List.mem_singleton.mp hl]
      exact oP _
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
      exact oP _
  -- the clauses `¬P last ∨ ¬N j ∨ Q j`
  have T : ∀ j : Fin m,
      Can φ k L₀ 4 [(P (Fin.last m), false), (N j.castSucc, false), (Q j, true)] := fun j =>
    Can.res (S j) (Can.hyp (e3 j)) (Can.hyp (e2 j)) (by simp) (by simp) (by simp [oP, oN, oQ])
  -- second chain: `¬P last ∨ Q 0 ∨ … ∨ Q (m-1) ∨ N last`
  have c2 : Can φ k L₀ (1 + (4 + 4) * (List.finRange m).length)
      ([(P (Fin.last m), false), (N (Fin.last m), true)] ++
        (List.finRange m).map fun j => (Q j, true)) := by
    refine can_replace (fun j : Fin m => N j.castSucc) Q
      (fun j => [(P (Fin.last m), false), (N j.castSucc, false), (Q j, true)])
      [(P (Fin.last m), false)] T ?_ (fun j => oN _) oQ (List.finRange m)
      [(P (Fin.last m), false), (N (Fin.last m), true)] 1 (by simp) (by simp [oP, oN]) ?_
    · intro j l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      tauto
    · refine Can.weak (Can.hyp hn) (split N _ (by simp)) ?_
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact oP _
        · exact oN _
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
        exact oN _
  have oT : ∀ l ∈ (List.finRange m).map (fun j => (Q j, true)), Old k l.1 := by
    intro l hl
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    exact oQ j
  -- remove `N last` with the hole axiom of the last hole
  have g : Can φ k L₀ (1 + (4 + 4) * (List.finRange m).length + 0 + 4)
      ((P (Fin.last m), false) :: (List.finRange m).map fun j => (Q j, true)) := by
    refine Can.res (a := 1 + (4 + 4) * (List.finRange m).length) (b := 0) (N (Fin.last m)) c2
      (Can.hyp hh) ?_ (by simp) ?_
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact oP _
      · exact oT l hl
  -- resolve the two chains on `P last`
  have fin := Can.res (P (Fin.last m)) c1 g (E := (List.finRange m).map fun j => (Q j, true))
    (fun l hl => by simpa using hl) (fun l hl => by simpa using hl) oT
  refine fin.mono ?_
  rw [List.length_finRange]
  omega

/-- The hole clause `¬Q ∨ ¬Q'` of `PHP_m` in the new variables, for two distinct pigeons `i`,
`i'` and a hole `j`; `l` is the last hole and `n` the last pigeon of `PHP_{m+1}`.  An explicit
derivation with twelve resolution steps from the definitions and four hole axioms; at most `60`
lines. -/
theorem can_hole (Q Q' S S' pij pi'j pil pi'l pnj : EVar V) (hL : ERLines φ k L₀)
    (d1 : [(Q, false), (pij, true), (S, false)] ∈ L₀)
    (d2 : [(pil, true), (S, true)] ∈ L₀)
    (d3 : [(pnj, true), (S, true)] ∈ L₀)
    (d1' : [(Q', false), (pi'j, true), (S', false)] ∈ L₀)
    (d2' : [(pi'l, true), (S', true)] ∈ L₀)
    (d3' : [(pnj, true), (S', true)] ∈ L₀)
    (H1 : [(pij, false), (pi'j, false)] ∈ L₀)
    (H2 : [(pil, false), (pi'l, false)] ∈ L₀)
    (H3 : [(pij, false), (pnj, false)] ∈ L₀)
    (H3' : [(pi'j, false), (pnj, false)] ∈ L₀) :
    Can φ k L₀ 60 [(Q, false), (Q', false)] := by
  have oQ : Old k Q := hL.old _ d1 (Q, false) (by simp)
  have oQ' : Old k Q' := hL.old _ d1' (Q', false) (by simp)
  have o1 : Old k pij := hL.old _ d1 (pij, true) (by simp)
  have o2 : Old k pil := hL.old _ d2 (pil, true) (by simp)
  have o3 : Old k pnj := hL.old _ d3 (pnj, true) (by simp)
  have o4 : Old k pi'j := hL.old _ d1' (pi'j, true) (by simp)
  have o5 : Old k pi'l := hL.old _ d2' (pi'l, true) (by simp)
  -- `Q → p i j ∨ p i l` and `Q → p i j ∨ p n j`, and the same for `i'`
  have A : Can φ k L₀ 4 [(Q, false), (pij, true), (pil, true)] :=
    Can.res S (Can.hyp d2) (Can.hyp d1) (by simp) (by simp) (by simp [oQ, o1, o2])
  have B : Can φ k L₀ 4 [(Q, false), (pij, true), (pnj, true)] :=
    Can.res S (Can.hyp d3) (Can.hyp d1) (by simp) (by simp) (by simp [oQ, o1, o3])
  have A' : Can φ k L₀ 4 [(Q', false), (pi'j, true), (pi'l, true)] :=
    Can.res S' (Can.hyp d2') (Can.hyp d1') (by simp) (by simp) (by simp [oQ', o4, o5])
  have B' : Can φ k L₀ 4 [(Q', false), (pi'j, true), (pnj, true)] :=
    Can.res S' (Can.hyp d3') (Can.hyp d1') (by simp) (by simp) (by simp [oQ', o4, o3])
  -- `Q' → ¬p i j`
  have R1 : Can φ k L₀ 8 [(Q', false), (pnj, true), (pij, false)] :=
    Can.res pi'j B' (Can.hyp H1) (by simp) (by simp) (by simp [oQ', o3, o1])
  have R2 : Can φ k L₀ 12 [(Q', false), (pij, false)] :=
    Can.res pnj R1 (Can.hyp H3) (by simp) (by simp) (by simp [oQ', o1])
  -- hence `Q ∧ Q' → p i l` and `Q ∧ Q' → p n j`
  have R3 : Can φ k L₀ 20 [(Q, false), (Q', false), (pil, true)] :=
    Can.res pij A R2 (by simp) (by simp) (by simp [oQ, oQ', o2])
  have R4 : Can φ k L₀ 20 [(Q, false), (Q', false), (pnj, true)] :=
    Can.res pij B R2 (by simp) (by simp) (by simp [oQ, oQ', o3])
  -- `Q' ∧ p n j → p i' l`
  have R5 : Can φ k L₀ 8 [(Q', false), (pi'l, true), (pnj, false)] :=
    Can.res pi'j A' (Can.hyp H3') (by simp) (by simp) (by simp [oQ', o5, o3])
  have R6 : Can φ k L₀ 32 [(Q, false), (Q', false), (pi'l, true)] :=
    Can.res pnj R4 R5 (by simp) (by simp) (by simp [oQ, oQ', o5])
  -- two pigeons in the last hole
  have R7 : Can φ k L₀ 36 [(Q, false), (Q', false), (pil, false)] :=
    Can.res pi'l R6 (Can.hyp H2) (by simp) (by simp) (by simp [oQ, oQ', o2])
  exact Can.res pil R3 R7 (by simp) (by simp) (by simp [oQ, oQ'])

/-! ### Cook's reduction: one step -/

/-- The lines `L` contain the clauses of `PHP_m` written in the variables `f`. -/
def HasPHP (m : ℕ) (f : Var m → EVar V) (L : List (Clause (EVar V))) : Prop :=
  ∀ C, PHPAx m C → ren f C ∈ L

theorem ren_pigeon {m : ℕ} (f : Var m → EVar V) (i : Fin (m + 1)) :
    ren f (pigeonClause i) = (List.finRange m).map fun j => (f (i, j), true) := by
  simp [ren, pigeonClause, List.map_map, Function.comp_def]

theorem ren_hole {m : ℕ} (f : Var m → EVar V) (i i' : Fin (m + 1)) (j : Fin m) :
    ren f (holeClause i i' j) = [(f (i, j), false), (f (i', j), false)] := rfl

/-- The arithmetic of one reduction step. -/
theorem step_arith (m : ℕ) :
    60 * ((m + 1) * ((m + 1) * m)) + (12 * m + 10) * (m + 1) + 3 * ((m + 1) * m) +
      3 * ((m + 1) * m) ≤ 60 * (m + 1) ^ 3 := by
  nlinarith [Nat.zero_le m, Nat.zero_le (m * m)]

/-- **Cook's reduction step.**  If a derivation contains the clauses of `PHP_{m+1}` in some
variables `f`, then it can be prolonged by at most `60 * (m + 1) ^ 3` lines (definition clauses
of `2 * ((m + 1) * m)` new extension variables, weakenings and resolvents) so that it contains
the clauses of `PHP_m` in new variables `f'`. -/
theorem cook_step {m : ℕ} {L : List (Clause (EVar V))} (hL : ERLines φ k L)
    (f : Var (m + 1) → EVar V) (hf : HasPHP (m + 1) f L) :
    ∃ (k' : ℕ) (M : List (Clause (EVar V))) (f' : Var m → EVar V),
      ERLines φ k' (M ++ L) ∧ HasPHP m f' (M ++ L) ∧ M.length ≤ 60 * (m + 1) ^ 3 ∧
      k' = k + 2 * ((m + 1) * m) := by
  -- the clauses of `PHP_{m+1}`
  have hpig : ∀ i : Fin (m + 1 + 1),
      ((List.finRange (m + 1)).map fun j => (f (i, j), true)) ∈ L := fun i => by
    rw [← ren_pigeon]
    exact hf _ (Or.inl ⟨i, rfl⟩)
  have hhole : ∀ (i i' : Fin (m + 1 + 1)) (j : Fin (m + 1)), i ≠ i' →
      [(f (i, j), false), (f (i', j), false)] ∈ L := fun i i' j h =>
    hf _ (Or.inr ⟨i, i', j, h, rfl⟩)
  have of : ∀ x, Old k (f x) := fun x =>
    hL.old _ (hpig x.1) (f x, true) (List.mem_map.mpr ⟨x.2, List.mem_finRange _, rfl⟩)
  -- the definitions `s i j ↔ ¬p i m ∨ ¬p (m+1) j`
  obtain ⟨M₁, s, hM₁, hlen₁, hs, hdef₁⟩ := hL.ext_family (ι := Var m)
    (fun x => (f (x.1.castSucc, Fin.last m), false))
    (fun x => (f (Fin.last (m + 1), x.2.castSucc), false)) (fun x => of _) (fun x => of _)
  -- the definitions `q i j ↔ p i j ∨ ¬s i j`
  obtain ⟨M₂, q, hM₂, hlen₂, -, hdef₂⟩ := hM₁.ext_family (ι := Var m)
    (fun x => (f (x.1.castSucc, x.2.castSucc), true))
    (fun x => (Sum.inr (s x), false)) (fun x => (of _).mono (Nat.le_add_right _ _))
    (fun x => hs x)
  have hcard : Fintype.card (Var m) = (m + 1) * m := by simp
  have hsubL : ∀ C ∈ L, C ∈ M₂ ++ (M₁ ++ L) := fun C hC =>
    List.mem_append_right _ (List.mem_append_right _ hC)
  -- the six definition clauses
  have he2 : ∀ x : Var m, [(Sum.inr (s x), false), (f (x.1.castSucc, Fin.last m), false),
      (f (Fin.last (m + 1), x.2.castSucc), false)] ∈ M₂ ++ (M₁ ++ L) := fun x =>
    List.mem_append_right _ (List.mem_append_left _ (hdef₁ x _ (by simp [defClauses])))
  have hd2 : ∀ x : Var m, [(f (x.1.castSucc, Fin.last m), true), (Sum.inr (s x), true)] ∈
      M₂ ++ (M₁ ++ L) := fun x =>
    List.mem_append_right _ (List.mem_append_left _ (hdef₁ x _ (by simp [defClauses, neg])))
  have hd3 : ∀ x : Var m, [(f (Fin.last (m + 1), x.2.castSucc), true),
      (Sum.inr (s x), true)] ∈ M₂ ++ (M₁ ++ L) := fun x =>
    List.mem_append_right _ (List.mem_append_left _ (hdef₁ x _ (by simp [defClauses, neg])))
  have hd1 : ∀ x : Var m, [(Sum.inr (q x), false), (f (x.1.castSucc, x.2.castSucc), true),
      (Sum.inr (s x), false)] ∈ M₂ ++ (M₁ ++ L) := fun x =>
    List.mem_append_left _ (hdef₂ x _ (by simp [defClauses]))
  have he1 : ∀ x : Var m, [(f (x.1.castSucc, x.2.castSucc), false), (Sum.inr (q x), true)] ∈
      M₂ ++ (M₁ ++ L) := fun x =>
    List.mem_append_left _ (hdef₂ x _ (by simp [defClauses, neg]))
  have he3 : ∀ x : Var m, [(Sum.inr (s x), true), (Sum.inr (q x), true)] ∈
      M₂ ++ (M₁ ++ L) := fun x =>
    List.mem_append_left _ (hdef₂ x _ (by simp [defClauses, neg]))
  -- the pigeon clauses of `PHP_m`
  obtain ⟨M₃, hM₃, hlen₃, hmem₃⟩ := Can.family (L₀ := M₂ ++ (M₁ ++ L)) (n := 12 * m + 10)
    (ι := Fin (m + 1)) (fun i => (List.finRange m).map fun j => (Sum.inr (q (i, j)), true))
    (fun _ => True)
    (fun i _ => can_pigeon (fun j => f (i.castSucc, j)) (fun j => f (Fin.last (m + 1), j))
      (fun j => Sum.inr (q (i, j))) (fun j => Sum.inr (s (i, j))) hM₂ (hsubL _ (hpig _))
      (hsubL _ (hpig _)) (hsubL _ (hhole _ _ _ (Fin.castSucc_ne_last i)))
      (fun j => he1 (i, j)) (fun j => he2 (i, j)) (fun j => he3 (i, j)))
    hM₂ (fun C hC => hC)
  -- the hole clauses of `PHP_m`
  obtain ⟨M₄, hM₄, hlen₄, hmem₄⟩ := Can.family (L₀ := M₂ ++ (M₁ ++ L)) (n := 60)
    (ι := Fin (m + 1) × Fin (m + 1) × Fin m)
    (fun x => [(Sum.inr (q (x.1, x.2.2)), false), (Sum.inr (q (x.2.1, x.2.2)), false)])
    (fun x => x.1 ≠ x.2.1)
    (fun x hx => can_hole _ _ _ _ _ _ _ _ _ hM₂ (hd1 (x.1, x.2.2)) (hd2 (x.1, x.2.2))
      (hd3 (x.1, x.2.2)) (hd1 (x.2.1, x.2.2)) (hd2 (x.2.1, x.2.2)) (hd3 (x.2.1, x.2.2))
      (hsubL _ (hhole x.1.castSucc x.2.1.castSucc x.2.2.castSucc
        fun e => hx (Fin.castSucc_injective _ e)))
      (hsubL _ (hhole x.1.castSucc x.2.1.castSucc (Fin.last m)
        fun e => hx (Fin.castSucc_injective _ e)))
      (hsubL _ (hhole x.1.castSucc (Fin.last (m + 1)) x.2.2.castSucc (Fin.castSucc_ne_last _)))
      (hsubL _ (hhole x.2.1.castSucc (Fin.last (m + 1)) x.2.2.castSucc
        (Fin.castSucc_ne_last _))))
    hM₃ (fun C hC => List.mem_append_right _ hC)
  refine ⟨k + Fintype.card (Var m) + Fintype.card (Var m), M₄ ++ (M₃ ++ (M₂ ++ M₁)),
    fun x => Sum.inr (q x), ?_, ?_, ?_, by rw [hcard]; omega⟩
  · simpa [List.append_assoc] using hM₄
  · have e : M₄ ++ (M₃ ++ (M₂ ++ M₁)) ++ L = M₄ ++ (M₃ ++ (M₂ ++ (M₁ ++ L))) := by
      simp [List.append_assoc]
    rw [e]
    rintro C (⟨i, rfl⟩ | ⟨i, i', j, hii, rfl⟩)
    · rw [ren_pigeon]
      exact List.mem_append_right _ (hmem₃ i trivial)
    · rw [ren_hole]
      exact hmem₄ (i, i', j) hii
  · have hcard' : Fintype.card (Fin (m + 1) × Fin (m + 1) × Fin m) =
        (m + 1) * ((m + 1) * m) := by simp
    rw [hcard] at hlen₁ hlen₂
    rw [hcard'] at hlen₄
    rw [Fintype.card_fin] at hlen₃
    have := step_arith m
    simp only [List.length_append]
    omega

/-! ### Iteration and the upper bound -/

/-- Iterating Cook's step from `PHP_m` down to `PHP_0`, whose pigeon clause is empty: a
derivation containing the clauses of `PHP_m` can be prolonged to a refutation by at most
`60 * m ^ 4` lines. -/
theorem cook_iterate : ∀ (m : ℕ) {k : ℕ} {L : List (Clause (EVar V))} (f : Var m → EVar V),
    ERLines φ k L → HasPHP m f L →
    ∃ (k' : ℕ) (M : List (Clause (EVar V))),
      ERLines φ k' (M ++ L) ∧ [] ∈ M ++ L ∧ M.length ≤ 60 * m ^ 4 := by
  intro m
  induction m with
  | zero =>
    intro k L f hL hf
    refine ⟨k, [], hL, ?_, by simp⟩
    have := hf (pigeonClause (0 : Fin 1)) (Or.inl ⟨0, rfl⟩)
    simpa [ren, pigeonClause] using this
  | succ m ih =>
    intro k L f hL hf
    obtain ⟨k₁, M₁, f', hM₁, hf', hlen₁, -⟩ := cook_step hL f hf
    obtain ⟨k₂, M₂, hM₂, h0, hlen₂⟩ := ih f' hM₁ hf'
    refine ⟨k₂, M₂ ++ M₁, by rw [List.append_assoc]; exact hM₂,
      by rw [List.append_assoc]; exact h0, ?_⟩
    have h1 : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
    have h2 : (m + 1) ^ 3 + m ^ 4 ≤ (m + 1) ^ 4 :=
      calc (m + 1) ^ 3 + m ^ 4 = (m + 1) ^ 3 + m ^ 3 * m := by ring
        _ ≤ (m + 1) ^ 3 + (m + 1) ^ 3 * m := Nat.add_le_add_left (Nat.mul_le_mul_right m h1) _
        _ = (m + 1) ^ 4 := by ring
    rw [List.length_append]
    omega

/-- All axioms of the pigeonhole principle, written down with at most `(n + 1) ^ 3` lines. -/
theorem php_axioms (n : ℕ) : ∃ L : List (Clause (EVar (Var n))),
    ERLines (php n) 0 L ∧ HasPHP n Sum.inl L ∧ L.length ≤ (n + 1) ^ 3 := by
  obtain ⟨M₁, hM₁, hlen₁, hmem₁⟩ := Can.family (φ := php n) (k := 0) (L₀ := []) (n := 1)
    (ι := Fin (n + 1)) (fun i => lift (pigeonClause i)) (fun _ => True)
    (fun i _ => Can.ax (mem_php.mpr (Or.inl ⟨i, rfl⟩))) ERLines.nil (fun C hC => hC)
  obtain ⟨M₂, hM₂, hlen₂, hmem₂⟩ := Can.family (φ := php n) (k := 0) (L₀ := []) (n := 1)
    (ι := Fin (n + 1) × Fin (n + 1) × Fin n) (fun x => lift (holeClause x.1 x.2.1 x.2.2))
    (fun x => x.1 ≠ x.2.1)
    (fun x hx => Can.ax (mem_php.mpr (Or.inr ⟨x.1, x.2.1, x.2.2, hx, rfl⟩))) hM₁
    (fun C hC => by simp at hC)
  refine ⟨M₂ ++ (M₁ ++ []), hM₂, ?_, ?_⟩
  · rintro C (⟨i, rfl⟩ | ⟨i, i', j, hii, rfl⟩)
    · exact List.mem_append_right _ (hmem₁ i trivial)
    · exact hmem₂ (i, i', j) hii
  · have hcard : Fintype.card (Fin (n + 1) × Fin (n + 1) × Fin n) =
        (n + 1) * ((n + 1) * n) := by simp
    rw [hcard] at hlen₂
    rw [Fintype.card_fin] at hlen₁
    have : (n + 1) * ((n + 1) * n) + (n + 1) ≤ (n + 1) ^ 3 := by
      nlinarith [Nat.zero_le n, Nat.zero_le (n * n)]
    simp only [List.length_append, List.length_nil]
    omega

/-- **Cook's theorem.**  For every `n` the pigeonhole clauses `php n` (`n + 1` pigeons, `n`
holes) have an extended resolution refutation with at most `61 * (n + 1) ^ 4` lines. -/
theorem er_php_refutation (n : ℕ) : ∃ (k : ℕ) (L : List (Clause (EVar (Var n)))),
    ERLines (php n) k L ∧ [] ∈ L ∧ L.length ≤ 61 * (n + 1) ^ 4 := by
  obtain ⟨L₀, hL₀, hphp, hlen₀⟩ := php_axioms n
  obtain ⟨k, M, hM, h0, hlen⟩ := cook_iterate n Sum.inl hL₀ hphp
  refine ⟨k, M ++ L₀, hM, h0, ?_⟩
  have h1 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have h2 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
  rw [List.length_append]
  omega

/-- The refutation of `er_php_refutation` uses at most `21 * (n + 1) ^ 4` extension
variables: every extension step contributes three lines. -/
theorem er_php_refutation_vars (n : ℕ) : ∃ (k : ℕ) (L : List (Clause (EVar (Var n)))),
    ERLines (php n) k L ∧ [] ∈ L ∧ L.length ≤ 61 * (n + 1) ^ 4 ∧ k ≤ 21 * (n + 1) ^ 4 := by
  obtain ⟨k, L, hL, h0, hlen⟩ := er_php_refutation n
  have := hL.three_mul_le
  exact ⟨k, L, hL, h0, hlen, by omega⟩

/-! ### The separation from resolution -/

/-- **Resolution versus extended resolution on the pigeonhole principle.**  For the same clause
set `php n`: every resolution refutation has at least `2 ^ (n / 90)` lines (this is
`PvsNP.Haken.resolution_php_lower_bound`), while an extended resolution refutation with at most
`61 * (n + 1) ^ 4` lines exists. -/
theorem resolution_vs_extended_resolution (n : ℕ) :
    (∀ L : List (Clause (Var n)), Haken.ResLines (php n) L → [] ∈ L →
      2 ^ (n / 90) ≤ L.length) ∧
    ∃ (k : ℕ) (L : List (Clause (EVar (Var n)))),
      ERLines (php n) k L ∧ [] ∈ L ∧ L.length ≤ 61 * (n + 1) ^ 4 :=
  ⟨fun _ hL h0 => Haken.resolution_php_lower_bound n hL h0, er_php_refutation n⟩

/-- The polynomial bound is below the exponential one from `t = 60` on, where `t = n / 90`. -/
theorem poly_lt_exp_aux {t : ℕ} (ht : 60 ≤ t) : 61 * (90 * (t + 1)) ^ 4 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    obtain ⟨u, hu⟩ : ∃ u, u = t + 1 := ⟨_, rfl⟩
    have hu61 : 61 ≤ u := by omega
    have h4 : 61 * u ^ 3 ≤ u ^ 4 := by
      calc 61 * u ^ 3 ≤ u * u ^ 3 := Nat.mul_le_mul_right _ hu61
        _ = u ^ 4 := by ring
    have h2 : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h1 : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) u
    have h0 : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ (by omega)
    have e : (u + 1) ^ 4 = u ^ 4 + 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 := by ring
    have key : (u + 1) ^ 4 ≤ 2 * u ^ 4 := by omega
    have e1 : 61 * (90 * (t + 1 + 1)) ^ 4 = 61 * 90 ^ 4 * (u + 1) ^ 4 := by rw [hu]; ring
    have e2 : 61 * (90 * (t + 1)) ^ 4 = 61 * 90 ^ 4 * u ^ 4 := by rw [hu]; ring
    rw [e2] at ih
    rw [e1, pow_succ]
    calc 61 * 90 ^ 4 * (u + 1) ^ 4 ≤ 61 * 90 ^ 4 * (2 * u ^ 4) := Nat.mul_le_mul_left _ key
      _ = 61 * 90 ^ 4 * u ^ 4 * 2 := by ring
      _ < 2 ^ t * 2 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)

/-- From `n = 5400` on, the upper bound for extended resolution is smaller than the lower bound
for resolution. -/
theorem poly_lt_exp {n : ℕ} (hn : 5400 ≤ n) : 61 * (n + 1) ^ 4 < 2 ^ (n / 90) := by
  have ht : 60 ≤ n / 90 := by omega
  have hle : n + 1 ≤ 90 * (n / 90 + 1) := by omega
  calc 61 * (n + 1) ^ 4 ≤ 61 * (90 * (n / 90 + 1)) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 4)
    _ < 2 ^ (n / 90) := poly_lt_exp_aux ht

/-- For `n ≥ 5400` there is an extended resolution refutation of `php n` that is strictly
shorter than every resolution refutation of `php n`. -/
theorem er_shorter_than_resolution {n : ℕ} (hn : 5400 ≤ n) :
    ∃ (k : ℕ) (L : List (Clause (EVar (Var n)))), ERLines (php n) k L ∧ [] ∈ L ∧
      ∀ L' : List (Clause (Var n)), Haken.ResLines (php n) L' → [] ∈ L' →
        L.length < L'.length := by
  obtain ⟨k, L, hL, h0, hlen⟩ := er_php_refutation n
  refine ⟨k, L, hL, h0, fun L' hL' h0' => ?_⟩
  have h1 := Haken.resolution_php_lower_bound n hL' h0'
  have h2 := poly_lt_exp hn
  omega

end PvsNP.ER
