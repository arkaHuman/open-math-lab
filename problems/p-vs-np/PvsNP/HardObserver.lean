import PvsNP.Reduction
import PvsNP.Comm

/-!
# Linear communication for a linear-time observer

A single finite-stack machine decides palindromes. For every pair of lengths
`a`, `b`, an exact two-party protocol with the cut after the first `a` bits
must communicate at least `min a b` bits, even with arbitrary local computation.
-/

open Turing
namespace PvsNP.HardObserver

/-- Binary palindromes of either parity. -/
def language : Lang := {x | x.reverse = x}

namespace Machine

inductive Port | input | left | right | output
  deriving DecidableEq, Fintype

inductive Phase | copy | rewind | check
  deriving DecidableEq, Fintype

abbrev Reg := Option Bool × Option Bool
abbrev Stmt := TM2.Stmt (fun _ : Port => Bool) Phase Reg
abbrev Config := TM2.Cfg (fun _ : Port => Bool) Phase Reg

def go (p : Phase) : Stmt :=
  .load (fun _ => (none, none)) (.goto fun _ => p)

def answer (b : Bool) : Stmt :=
  .push .output (fun _ => b) .halt

/-- Make two reversed copies, move the second back to the input stack,
then compare the two orientations. -/
def program : Phase → Stmt
  | .copy =>
    .pop .input (fun _ x => (x, none))
      (.branch (fun r => r.1.isSome)
        (.push .left (fun r => r.1.getD false)
          (.push .right (fun r => r.1.getD false) (go .copy)))
        (go .rewind))
  | .rewind =>
    .pop .right (fun _ x => (x, none))
      (.branch (fun r => r.1.isSome)
        (.push .input (fun r => r.1.getD false) (go .rewind))
        (go .check))
  | .check =>
    .pop .input (fun _ x => (x, none))
      (.pop .left (fun r y => (r.1, y))
        (.branch (fun r => decide (r.1 = r.2))
          (.branch (fun r => r.1.isSome) (go .check) (answer true))
          (answer false)))

def decider : Decider where
  tm := {
    K := Port
    Γ := fun _ => Bool
    k₀ := .input
    k₁ := .output
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Phase
    main := .copy
    σ := Reg
    initialState := (none, none)
    m := program }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def store (x l r : Word) : Port → Word
  | .input => x
  | .left => l
  | .right => r
  | .output => []

def cfg (p : Phase) (x l r : Word) : Config :=
  ⟨some p, (none, none), store x l r⟩

theorem initial (x : Word) : decider.init x = cfg .copy x [] [] := by
  unfold Decider.init cfg
  congr 1
  funext k
  change Port at k
  cases k with
  | input => exact List.map_id x
  | left | right | output => rfl

def Ends (c : Config) (t : ℕ) (P : Prop) : Prop :=
  ∃ n ≤ t, ∃ d, runP program c n = some d ∧ d.l = none ∧
    (P ↔ (d.stk .output).head? = some true)

theorem Ends.prev {c d : Config} {t t' : ℕ} {P Q : Prop}
    (h : Ends d t P) (hs : TM2.step program c = some d) (ht : t + 1 ≤ t')
    (hp : Q ↔ P) : Ends c t' Q := by
  obtain ⟨n, hn, e, he, hh, hout⟩ := h
  refine ⟨n + 1, by omega, e, ?_, hh, hp.trans hout⟩
  rw [runP_succ', hs]
  exact he

theorem check (x y : Word) :
    Ends (cfg .check x y []) (x.length + 1) (x = y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨1, le_rfl, _, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    | cons b y =>
      refine ⟨1, le_rfl, _, rfl, rfl, ?_⟩
      change [] = b :: y ↔ some false = some true
      simp
  | cons a x ih =>
    cases y with
    | nil =>
      refine ⟨1, by omega, _, rfl, rfl, ?_⟩
      change a :: x = [] ↔ some false = some true
      simp
    | cons b y =>
      by_cases hab : a = b
      · subst b
        refine (ih y).prev ?_ (by simp) (by simp)
        have hs : Function.update (Function.update (store (a::x) (a::y) []) .input x)
            .left y = store x y [] := by
          funext k
          cases k <;> rfl
        cases a <;> exact congrArg (fun S => some (⟨some .check, (none,none), S⟩ : Config)) hs
      · cases a <;> cases b <;> try contradiction
        all_goals
          refine ⟨1, by omega, _, rfl, rfl, ?_⟩
          constructor
          · intro e
            cases e
          · intro e
            cases e


theorem rewind (r l x : Word) :
    Ends (cfg .rewind x l r) (2 * r.length + x.length + 2) (r.reverse ++ x = l) := by
  induction r generalizing x with
  | nil =>
    refine (check x l).prev ?_ (by simp) (by simp)
    have hs : Function.update (store x l []) .right [] = store x l [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .check, (none,none), S⟩ : Config)) hs
  | cons a r ih =>
    refine (ih (a::x)).prev ?_ (by simp only [List.length_cons]; omega) (by simp)
    have hs : Function.update (Function.update (store x l (a::r)) .right r)
        .input (a::x) = store (a::x) l r := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .rewind, (none,none), S⟩ : Config)) hs

theorem copy (x l : Word) :
    Ends (cfg .copy x l l) (3 * x.length + 2 * l.length + 3)
      ((x.reverse ++ l).reverse = x.reverse ++ l) := by
  induction x generalizing l with
  | nil =>
    refine (rewind l l []).prev ?_ (by simp) (by simp)
    have hs : Function.update (store [] l l) .input [] = store [] l l := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .rewind, (none,none), S⟩ : Config)) hs
  | cons a x ih =>
    refine (ih (a::l)).prev ?_ (by simp only [List.length_cons]; omega) (by simp)
    have hs : Function.update (Function.update (Function.update
        (store (a::x) l l) .input x) .left (a::l)) .right (a::l) =
        store x (a::l) (a::l) := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .copy, (none,none), S⟩ : Config)) hs

open Polynomial in
theorem linear : decider.DecidesInTime language (3 * X + 3) := by
  intro x
  obtain ⟨n, hn, c, hr, hh, hout⟩ := copy x []
  refine ⟨n, ?_, c, ?_, hh, ?_⟩
  · simpa using hn
  · rw [run_eq_runP, initial]
    exact hr
  · change x.reverse = x ↔ (c.stk .output).head? = some true
    simpa [eq_comm] using hout

end Machine

theorem inP : InP language := ⟨_, _, Machine.linear⟩


/-- Equal-length outer blocks around an arbitrary stretch of zeros. -/
theorem outer (x y : Word) (h : x.length = y.length) (k : ℕ) :
    x ++ (List.replicate k false ++ y.reverse) ∈ language ↔ x = y := by
  change (x ++ _).reverse = _ ↔ _
  rw [List.reverse_append, List.reverse_append, List.reverse_reverse,
    List.reverse_replicate, List.append_assoc]
  exact ⟨fun e => (List.append_inj e h.symm).1.symm, fun e => by rw [e]⟩

open Comm

/-- At each cut the smaller side holds arbitrary bits. The larger side
can mirror those bits while filling the center with zeros. The resulting
diagonal pairs require distinct accepting leaves. -/
theorem leaves (a b : ℕ) (p : Prot Word Word Bool)
    (hp : ∀ x y : Word, x.length = a → y.length = b →
      (p.eval x y = true ↔ x ++ y ∈ language)) :
    2 ^ min a b ≤ p.leaves := by
  let n := min a b
  let left := fun u : Fin n → Bool => List.ofFn u ++ List.replicate (a - n) false
  let right := fun u : Fin n → Bool => List.replicate (b - n) false ++ (List.ofFn u).reverse
  have hdiag (u v : Fin n → Bool) : p.eval (left u) (right v) = true ↔ u = v := by
    rw [hp _ _ (by simp [left, n]) (by simp [right, n])]
    have he := outer (List.ofFn u) (List.ofFn v) (by simp) (a - n + (b - n))
    rw [List.replicate_add, List.append_assoc, List.ofFn_inj] at he
    simpa only [left, right, List.append_assoc] using he
  let pair := fun u => (left u, right u)
  have hi : Function.Injective pair := by
    intro u v huv
    exact List.ofFn_injective (List.append_cancel_right (Prod.mk.inj huv).1)
  let S := Finset.univ.image pair
  have hF : Fooling p.eval true S := by
    constructor
    · intro s hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      exact (hdiag u u).mpr rfl
    · intro s hs t ht hne hcross
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
      exact hne (congrArg pair ((hdiag u v).mp hcross.1))
  have h := fooling_le_leaves p true S hF
  rw [Finset.card_image_of_injective _ hi] at h
  simpa [n] using h

/-- No uniform sublinear communication bound across balanced cuts
holds for all polynomial-time observers. -/
theorem cost (a b : ℕ) (p : Prot Word Word Bool)
    (hp : ∀ x y : Word, x.length = a → y.length = b →
      (p.eval x y = true ↔ x ++ y ∈ language)) : min a b ≤ p.cost :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    ((leaves a b p hp).trans p.leaves_le_two_pow_cost)

end PvsNP.HardObserver
