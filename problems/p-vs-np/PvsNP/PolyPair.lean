import PvsNP.Join
import PvsNP.Intersection
import PvsNP.UniformDiagonal

/-!
# Computing a marked pair of polynomial-time outputs

Prefix the first transducer's result with true. This forces the existing
intersection machine to run the second transducer, leaving both results
on disjoint stacks. Redirect its halt to a continuation that removes the
marker and transfers the first result through a reversal stack.
-/

open Turing
namespace PvsNP
namespace PolyPair
open Intersection

section
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

private def continueWith : TM2.Stmt Γ Λ σ → TM2.Stmt Γ (Λ ⊕ Option Bool) σ
  | .push k f q => .push k f (continueWith q)
  | .peek k f q => .peek k f (continueWith q)
  | .pop k f q => .pop k f (continueWith q)
  | .load f q => .load f (continueWith q)
  | .branch f q r => .branch f (continueWith q) (continueWith r)
  | .goto f => .goto fun v => .inl (f v)
  | .halt => .goto fun _ => .inr none

private def embed (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ (Λ ⊕ Option Bool) σ :=
  ⟨some (match c.l with | some l => .inl l | none => .inr none), c.var, c.stk⟩

private theorem continue_step [DecidableEq K] (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (continueWith q) v S = embed (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih => exact ih _ _
  | branch f q r hq hr =>
    simp only [continueWith, TM2.stepAux]
    cases f v
    · exact hr _ _
    · exact hq _ _
  | goto f => rfl
  | halt => rfl
end

variable (M N : Decider)

abbrev Labels := IΛ M N ⊕ Option Bool
abbrev State := TM2.Cfg (IΓ M N) (Labels M N) (Iσ M N)
abbrev Stack (M : Decider) := ∀ k, List (M.tm.Γ k)

def program : Labels M N → TM2.Stmt (IΓ M N) (Labels M N) (Iσ M N)
  | .inl l => continueWith (prog M N l)
  | .inr none =>
    .pop (some (.inl M.tm.k₁)) (fun v _ => v)
      (.push (some (.inr N.tm.k₁)) (fun _ => N.outEquiv.symm false)
        (.goto fun _ => .inr (some false)))
  | .inr (some false) =>
    .pop (some (.inl M.tm.k₁)) (fun v o => (v.1, v.2.1, o.map M.outEquiv))
      (.branch (fun v => v.2.2.isSome)
        (.push none (fun v => v.2.2.getD false) (.goto fun _ => .inr (some false)))
        (.goto fun _ => .inr (some true)))
  | .inr (some true) =>
    .pop none (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (some (.inr N.tm.k₁)) (fun v => N.outEquiv.symm (v.2.2.getD false))
          (.push (some (.inr N.tm.k₁)) (fun _ => N.outEquiv.symm true)
            (.goto fun _ => .inr (some true))))
        .halt)

def pairMachine : Decider where
  tm :=
    letI := M.tm.kFin
    letI := N.tm.kFin
    letI := M.tm.ΛFin
    letI := N.tm.ΛFin
    letI := M.tm.σFin
    letI := N.tm.σFin
    { K := Option (M.tm.K ⊕ N.tm.K)
      Γ := IΓ M N
      k₀ := some (.inl M.tm.k₀)
      k₁ := some (.inr N.tm.k₁)
      Γk₀Fin := M.tm.Γk₀Fin
      Λ := Labels M N
      main := .inl (.inr (.inr false))
      σ := Iσ M N
      initialState := (M.tm.initialState, N.tm.initialState, some false)
      m := program M N }
  inEquiv := M.inEquiv
  outEquiv := N.outEquiv

theorem lift {c d : IState M N} {n : ℕ} (h : runP (prog M N) c n = some d) :
    runP (program M N) (embed c) n = some (embed d) := by
  refine lift_run (prog M N) _ embed ?_ h
  exact fun l v S => congrArg some (continue_step (prog M N l) v S)

variable (S : Stack M) (T : Stack N) (u : M.tm.σ) (v : N.tm.σ)

def setOut (M : Decider) (S : Stack M) (x : Word) : Stack M :=
  Function.update S M.tm.k₁ (x.map M.outEquiv.symm)

def stage (l : Option (Option Bool)) (o : Option Bool) (x y z : Word) : State M N :=
  ⟨l.map Sum.inr, (u,v,o), pack (setOut M S x) (setOut N T y) z⟩

theorem remove (x y : Word) :
    runP (program M N) (stage M N S T u v (some none) (some true) (true :: x) y []) 1 =
      some (stage M N S T u v (some (some false)) (some true) x (false :: y) []) := by
  have hx : (pack (setOut M S (true :: x)) (setOut N T y) [] (some (Sum.inl M.tm.k₁)) :
      List (M.tm.Γ M.tm.k₁)) = M.outEquiv.symm true :: x.map M.outEquiv.symm := by
    simp [pack, setOut]
  simp only [stage, runP, Option.bind_some, Option.map_some, TM2.step, program, TM2.stepAux,
    hx, List.tail_cons]
  rw [update_pack_inl, update_pack_inr]
  simp [setOut, Function.update_idem, pack]



theorem reverseFirst (x y z : Word) (o : Option Bool) :
    runP (program M N) (stage M N S T u v (some (some false)) o x y z) (x.length+1) =
      some (stage M N S T u v (some (some true)) none [] y (x.reverse ++ z)) := by
  induction x generalizing z o with
  | nil =>
    have he : (pack (setOut M S []) (setOut N T y) z (some (Sum.inl M.tm.k₁)) :
        List (M.tm.Γ M.tm.k₁)) = [] := by simp [pack, setOut]
    simp only [List.length_nil, stage, runP, Option.bind_some, Option.map_some, TM2.step,
      program, TM2.stepAux, he, List.head?_nil, Option.map_none, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append]
    rw [update_pack_inl]
    simp [setOut]
  | cons a x ih =>
    have h : TM2.step (program M N) (stage M N S T u v (some (some false)) o (a::x) y z) =
        some (stage M N S T u v (some (some false)) (some a) x y (a::z)) := by
      have he : (pack (setOut M S (a::x)) (setOut N T y) z (some (Sum.inl M.tm.k₁)) :
          List (M.tm.Γ M.tm.k₁)) = M.outEquiv.symm a :: x.map M.outEquiv.symm := by
        simp [pack, setOut]
      simp only [stage, Option.map_some, TM2.step, program, TM2.stepAux, he, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Equiv.apply_symm_apply, Option.getD_some]
      rw [update_pack_inl, update_pack_none]
      simp [setOut, pack]
    rw [List.length_cons, runP_succ', h]
    simp only [Option.bind_some, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih _ _

def mark (x : Word) : Word := x.flatMap fun b => [true,b]

theorem emitFirst (z y : Word) (o : Option Bool) :
    runP (program M N) (stage M N S T u v (some (some true)) o [] y z) (z.length+1) =
      some (stage M N S T u v none none [] (mark z.reverse ++ y) []) := by
  induction z generalizing y o with
  | nil =>
    have he : (pack (setOut M S []) (setOut N T y) [] none : Word) = [] := rfl
    simp only [List.length_nil, stage, runP, Option.bind_some, Option.map_some, TM2.step,
      program, TM2.stepAux, he, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.tail_nil, List.reverse_nil, Option.map_none]
    rw [update_pack_none]
    rfl
  | cons a z ih =>
    have h : TM2.step (program M N) (stage M N S T u v (some (some true)) o [] y (a::z)) =
        some (stage M N S T u v (some (some true)) (some a) [] (true :: a :: y) z) := by
      have he : (pack (setOut M S []) (setOut N T y) (a::z) none : Word) = a::z := rfl
      simp only [stage, Option.map_some, TM2.step, program, TM2.stepAux, he, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
      rw [update_pack_none, update_pack_inr, update_pack_inr]
      simp [setOut, pack]
    rw [List.length_cons, runP_succ', h]
    have hp : mark (a :: z).reverse ++ y = mark z.reverse ++ (true :: a :: y) := by
      simp [mark, List.reverse_cons]
    rw [hp]
    exact ih _ _

theorem joinStage (x y : Word) (hs : S M.tm.k₁ = (true :: x).map M.outEquiv.symm)
    (ht : T N.tm.k₁ = y.map N.outEquiv.symm) :
    runP (program M N) (embed (emb₂ u (some true) S []
      (⟨none, v, T⟩ : Cfg N.tm))) (1 + (x.length+1) + (x.length+1)) =
      some (stage M N S T u v none none [] (joinWords x y) []) := by
  have he : embed (emb₂ u (some true) S [] (⟨none, v, T⟩ : Cfg N.tm)) =
      stage M N S T u v (some none) (some true) (true :: x) y [] := by
    unfold stage setOut
    rw [← hs, ← ht, Function.update_eq_self, Function.update_eq_self]
    rfl
  rw [he]
  have hr := reverseFirst M N S T u v x (false::y) [] (some true)
  rw [List.append_nil] at hr
  have hw := emitFirst M N S T u v x.reverse (false::y) none
  rw [List.length_reverse, List.reverse_reverse] at hw
  rw [joinWords, List.append_assoc, List.singleton_append]
  exact runP_trans (runP_trans (remove M N S T u v x y) hr) hw


open Polynomial in
noncomputable def budget (M : Decider) (p q : Polynomial ℕ) : Polynomial ℕ :=
  (X+1+(X+1)+p+1+q) + (1+2*(X + C (pushBound M.tm)*p + 1))

theorem computes {f g : Word → Word} {p q : Polynomial ℕ}
    (hf : M.ComputesInTime (fun x => true :: f x) p) (hg : N.ComputesInTime g q) :
    (pairMachine M N).ComputesInTime (fun x => joinWords (f x) (g x)) (budget M p q) := by
  intro x
  obtain ⟨a, ha, ⟨l,u,S⟩, hM, hl, hs⟩ := hf x
  obtain ⟨b, hb, ⟨k,v,T⟩, hN, hk, ht⟩ := hg x
  change l = none at hl
  change k = none at hk
  subst l k
  change S M.tm.k₁ = (true :: f x).map M.outEquiv.symm at hs
  change T N.tm.k₁ = (g x).map N.outEquiv.symm at ht
  rw [run_eq_runP] at hM hN
  have ht₁ := runP_trans (prepare M N x) (run_first M N hM (N.init x).stk)
  have ht₂ := next_yes M N x u S (by rw [hs]; rfl)
  have ht₃ := run_second M N hN u (some true) S
  have hmain := lift M N (runP_trans (runP_trans ht₁ ht₂) ht₃)
  have hfinish := joinStage M N S T u v (f x) (g x) hs ht
  have hrun := runP_trans hmain hfinish
  refine ⟨x.length+1+(x.length+1)+a+1+b+(1+((f x).length+1)+((f x).length+1)), ?_,
    stage M N S T u v none none [] (joinWords (f x) (g x)) [], ?_, rfl, ?_⟩
  · have hlen := hf.length_le x
    simp only [List.length_cons] at hlen
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  · rw [run_eq_runP]
    exact hrun
  · change setOut N T (joinWords (f x) (g x)) N.tm.k₁ = _
    exact Function.update_self _ _ _

end PolyPair

/-- A single polynomial-time transducer can produce a marked pair of
two independent polynomial-time computations on the same input. -/
theorem PolyTime.joinWords {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => PvsNP.joinWords (f x) (g x)) := by
  obtain ⟨M, p, hM⟩ := (UniformDiagonal.polyTime_prepend [true]).comp hf
  obtain ⟨N, q, hN⟩ := hg
  exact ⟨_, _, PolyPair.computes (f := f) M N hM hN⟩

end PvsNP
