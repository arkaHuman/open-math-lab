import PvsNP.UnaryPadding

/-!
# A periodic reply with one exceptional prefix length

Count the initial run of true bits until the first false or the end
of the word. A residue modulo four and a count saturated at three
distinguish a run of exactly two from all longer runs congruent to two.
-/

open Turing
namespace PvsNP.Advice
open Padding.Unary

def periodic (x : Word) : Bool :=
  decide ((cut x).1 = 2 ∨ (cut x).1 % 4 = 0)

namespace Periodic

abbrev Counter := Fin 4 × Fin 4
abbrev Config := TM2.Cfg (fun _ : Unit => Bool) Counter Bool
abbrev Stmt := TM2.Stmt (fun _ : Unit => Bool) Counter Bool

def count (n : ℕ) : Counter :=
  (⟨n % 4, by omega⟩, ⟨min n 3, by omega⟩)

def next (s : Counter) : Counter :=
  (⟨(s.1.val + 1) % 4, by omega⟩, ⟨min (s.2.val + 1) 3, by omega⟩)

theorem next_count (n : ℕ) : next (count n) = count (n+1) := by
  ext <;> simp only [next, count] <;> omega

def output (s : Counter) : Bool :=
  decide (s.2.val = 2 ∨ s.1.val = 0)

theorem output_count (n : ℕ) :
    output (count n) = true ↔ n = 2 ∨ n % 4 = 0 := by
  rw [output, decide_eq_true_eq]
  simp only [count]
  omega

def program (s : Counter) : Stmt :=
  .pop () (fun _ o => o.getD false)
    (.branch id (.goto fun _ => next s) (.push () (fun _ => output s) .halt))

def machine : Decider where
  tm := {
    K := Unit
    Γ := fun _ => Bool
    k₀ := ()
    k₁ := ()
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Counter
    main := count 0
    σ := Bool
    initialState := true
    m := program }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def cfg (n : ℕ) (x : Word) : Config :=
  ⟨some (count n), true, fun _ => x⟩

theorem initial (x : Word) : machine.init x = cfg 0 x := by
  unfold Decider.init cfg
  congr 1
  funext k
  change Unit at k
  cases k
  exact List.map_id x

theorem advance (n : ℕ) (x : Word) :
    TM2.step program (cfg n (true :: x)) = some (cfg (n+1) x) := by
  unfold cfg
  rw [← next_count]
  rfl

/-- The final transition reports the answer. On an all-true word it
reads past the end and still halts within the same linear bound. -/
theorem run_count (x : Word) (n : ℕ) :
    ∃ c : Config, runP program (cfg n x) ((cut x).1+1) = some c ∧
      c.l = none ∧ (c.stk ()).head? = some (output (count (n + (cut x).1))) := by
  induction x generalizing n with
  | nil => exact ⟨_,rfl,rfl,rfl⟩
  | cons b x ih =>
    cases b with
    | false => exact ⟨_,rfl,rfl,rfl⟩
    | true =>
      obtain ⟨c, hr, hh, ho⟩ := ih (n+1)
      refine ⟨c, ?_, hh, ?_⟩
      · rw [runP_succ', advance]
        exact hr
      · simp only [cut]
        rwa [show n+((cut x).1+1) = n+1+(cut x).1 by omega]

theorem linear : machine.DecidesInTime {x | periodic x = true} (Polynomial.X + 1) := by
  intro x
  obtain ⟨c, hr, hh, ho⟩ := run_count x 0
  refine ⟨(cut x).1+1, ?_, c, ?_, hh, ?_⟩
  · simpa using (cut_le x).1
  · rw [run_eq_runP, initial]
    exact hr
  · change periodic x = true ↔ (c.stk ()).head? = some true
    rw [ho, Nat.zero_add, Option.some.injEq, output_count, periodic, decide_eq_true_eq]

end Periodic

theorem periodic_inP : InP {x | periodic x = true} := ⟨_, _, Periodic.linear⟩

end PvsNP.Advice
