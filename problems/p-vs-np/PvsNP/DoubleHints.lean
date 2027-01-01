import PvsNP.HintCollapse

/-!
# Two length-dependent unary hints

Enumerate pairs by increasing sum. The pair (i,u) has index
(i+u)(i+u+1)/2 + u, polynomial in a common bound. A transducer
counts through this enumeration once per unary input symbol, leaving
the suffix untouched. Thus the two hints can use the existing search
and verification theorem for one hint.
-/

namespace PvsNP.Advice
open Padding.Unary

def DoubleHints (L : Lang) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : I → Lang) (r : Polynomial ℕ),
    (∀ j, InP (A j)) ∧ ∀ n : ℕ, ∃ (j : I) (i u : ℕ),
      i ≤ r.eval n ∧ u ≤ r.eval n ∧ ∀ x : Word, x.length = n →
        (block i (block u x) ∈ A j ↔ x ∈ L)

namespace HintPair
open Turing

private def advance : ℕ × ℕ → ℕ × ℕ
  | (0,b) => (b+1,0)
  | (a+1,b) => (a,b+1)

private def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + n + 1

private theorem triangle_le (n : ℕ) : triangle n ≤ n^2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [triangle, Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
    rw [Nat.pow_two] at ih
    omega

private theorem descend (a b k : ℕ) (h : k ≤ a) :
    advance^[k] (a,b) = (a-k,b+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), show a-k = a-(k+1)+1 by omega]
    rfl

private theorem diagonal (n : ℕ) : advance^[triangle n] (0,0) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Function.iterate_succ_apply', Nat.add_comm (triangle n),
      Function.iterate_add_apply, ih, descend n 0 n le_rfl, Nat.sub_self, zero_add]
    rfl

private theorem pair (a b : ℕ) : advance^[triangle (a+b) + b] (0,0) = (a,b) := by
  rw [Nat.add_comm (triangle _), Function.iterate_add_apply, diagonal,
    descend (a+b) 0 b (by omega), Nat.add_sub_cancel, zero_add]

private def program : Phase → St
  | .readA => .pop .io (fun _ z => z) (.branch (fun z => z.getD false)
      (.pop .factor (fun _ z => z) (.branch Option.isSome
        (send .saved (jump .readA)) (send .factor (jump .copy))))
      (delim .putB))
  | .copy => .pop .saved (fun _ z => z) (.branch Option.isSome
      (send .factor (jump .copy)) (jump .readA))
  | .putB => .pop .saved (fun _ z => z) (.branch Option.isSome
      (send .io (jump .putB)) (delim .putA))
  | .putA => .pop .factor (fun _ z => z) (.branch Option.isSome
      (send .io (jump .putA)) .halt)
  | _ => .halt

private def machine : Decider where
  tm := {
    K := Bin
    k₀ := .io
    k₁ := .io
    Γ := fun _ => Bool
    Λ := Phase
    main := .readA
    σ := Option Bool
    initialState := none
    m := program }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

private theorem initial (x : Word) :
    machine.init x = state (some .readA) x [] 0 0 0 0 := mul_init false x

local macro "pair_tick" : tactic => `(tactic|
  (simp [runP, TM2.step, program, TM2.stepAux, send, jump, delim, state] <;>
    (funext j; cases j <;> simp [List.replicate_succ])))

private theorem copy (x : Word) (a b : ℕ) :
    runP program (state (some .copy) x [] a b 0 0) (b+1) =
      some (state (some .readA) x [] (a+b) 0 0 0) := by
  induction b generalizing a with
  | zero => pair_tick
  | succ b ih =>
    have hs : TM2.step program (state (some .copy) x [] a (b+1) 0 0) =
        some (state (some .copy) x [] (a+1) b 0 0) := by pair_tick
    rw [runP_succ', hs, show a+(b+1) = a+1+b by omega]
    exact ih _

private theorem step (x : Word) (a b : ℕ) :
    ∃ t ≤ b+2, runP program (state (some .readA) (true::x) [] a b 0 0) t =
      some (state (some .readA) x [] (advance (a,b)).1 (advance (a,b)).2 0 0) := by
  cases a with
  | zero =>
    have hs : runP program (state (some .readA) (true::x) [] 0 b 0 0) 1 =
        some (state (some .copy) x [] 1 b 0 0) := by pair_tick
    have hr := copy x 1 b
    rw [Nat.add_comm 1 b] at hr
    exact ⟨1+(b+1), by omega, runP_trans hs hr⟩
  | succ a =>
    refine ⟨1, by omega, ?_⟩
    rw [advance]
    pair_tick

private theorem put_first (x : Word) (a : ℕ) :
    runP program (state (some .putA) x [] a 0 0 0) (a+1) =
      some (state none (List.replicate a true ++ x) [] 0 0 0 0) := by
  induction a generalizing x with
  | zero => pair_tick
  | succ a ih =>
    have hs : TM2.step program (state (some .putA) x [] (a+1) 0 0 0) =
        some (state (some .putA) (true::x) [] a 0 0 0) := by pair_tick
    rw [runP_succ', hs, List.replicate_add, List.append_assoc]
    exact ih _

private theorem put_second (x : Word) (a b : ℕ) :
    runP program (state (some .putB) x [] a b 0 0) (b+1) =
      some (state (some .putA) (false :: (List.replicate b true ++ x)) [] a 0 0 0) := by
  induction b generalizing x with
  | zero => pair_tick
  | succ b ih =>
    have hs : TM2.step program (state (some .putB) x [] a (b+1) 0 0) =
        some (state (some .putB) (true::x) [] a b 0 0) := by pair_tick
    rw [runP_succ', hs, List.replicate_add, List.append_assoc]
    exact ih _

private theorem finish (x : Word) (a b : ℕ) :
    runP program (state (some .putB) (false::x) [] a b 0 0) (b+1+(a+1)) =
      some (state none (block a (block b x)) [] 0 0 0 0) :=
  runP_trans (put_second (false::x) a b) (put_first _ a)

private def unpack (x : Word) (a b : ℕ) : Word :=
  let z := advance^[(cut x).1] (a,b)
  block z.1 (block z.2 (cut x).2)

private theorem scan (x : Word) (a b N : ℕ) (h : a+b+x.length ≤ N) :
    ∃ t ≤ x.length*(N+2)+N+3, runP program (state (some .readA) x [] a b 0 0) t =
      some (state none (unpack x a b) [] 0 0 0 0) := by
  induction x generalizing a b with
  | nil =>
    have hs : runP program (state (some .readA) [] [] a b 0 0) 1 =
        some (state (some .putB) [false] [] a b 0 0) := by pair_tick
    exact ⟨1+(b+1+(a+1)), by omega, runP_trans hs (finish [] a b)⟩
  | cons z x ih =>
    cases z with
    | false =>
      have hs : runP program (state (some .readA) (false::x) [] a b 0 0) 1 =
          some (state (some .putB) (false::x) [] a b 0 0) := by pair_tick
      exact ⟨1+(b+1+(a+1)), by omega, runP_trans hs (finish x a b)⟩
    | true =>
      obtain ⟨t, ht, hs⟩ := step x a b
      rw [List.length_cons] at h
      have ha : (advance (a,b)).1 + (advance (a,b)).2 + x.length ≤ N := by
        cases a <;> simp [advance] <;> omega
      obtain ⟨r, hr, he⟩ := ih _ _ ha
      refine ⟨t+r, by rw [List.length_cons, Nat.succ_mul]; omega, ?_⟩
      exact runP_trans hs he

private theorem poly : PolyTime (fun x : Word => unpack x 0 0) := by
  refine ⟨machine, Polynomial.X * (Polynomial.X+2) + Polynomial.X + 3, fun x => ?_⟩
  obtain ⟨t, ht, hr⟩ := scan x 0 0 x.length (by simp)
  refine ⟨t, by simpa using ht, state none (unpack x 0 0) [] 0 0 0 0, ?_, rfl,
    (List.map_id _).symm⟩
  rw [run_eq_runP, initial]
  exact hr

/-- Unpair a unary index and preserve the original data word. -/
theorem decoder : ∃ f : Word → Word, PolyTime f ∧ ∀ a b : ℕ,
    ∃ i ≤ (a+b)^2+b, ∀ x : Word, f (block i x) = block a (block b x) := by
  refine ⟨_, poly, fun a b => ⟨triangle (a+b)+b, Nat.add_le_add_right (triangle_le _) b, ?_⟩⟩
  intro x
  simp only [unpack, cut_block, pair]

end HintPair

theorem DoubleHints.toHints {L : Lang} (h : DoubleHints L) : Hints L := by
  obtain ⟨I, hI, A, r, hp, hs⟩ := h
  obtain ⟨f, hf, hd⟩ := HintPair.decoder
  let B := fun j => {x | f x ∈ A j}
  refine ⟨I, hI, B, (r+r)^2+r, fun j => Reduces.inP ⟨f, hf, fun _ => Iff.rfl⟩ (hp j), ?_⟩
  intro n
  obtain ⟨j, a, b, ha, hb, he⟩ := hs n
  obtain ⟨i, hi, hi'⟩ := hd a b
  refine ⟨j, i, ?_, fun x hx => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_pow]
    exact hi.trans (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add ha hb) 2) hb)
  · simp only [B, Set.mem_ofPred_eq, hi', he x hx]

theorem DoubleHints.collapse (H : ∀ L : Lang, InNP L → DoubleHints L) : P = NP :=
  Hints.collapse (fun L hL => (H L hL).toHints)

end PvsNP.Advice

#print axioms PvsNP.Advice.HintPair.decoder
#print axioms PvsNP.Advice.DoubleHints.collapse
