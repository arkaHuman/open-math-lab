import PvsNP.UnaryPadding

/-!
# Polynomially many applications of a transducer

A unary prefix gives the number of rounds. Between calls a buffer holds
the current word in reverse order. Each call pushes a fresh delimiter on
every simulated stack. Reads and pops treat the delimiter as end of stack
and leave it in place, so previous calls' data cannot affect the result.
This also handles machines with coinciding input and output stacks.
-/

open Turing
namespace PvsNP
noncomputable section
namespace Iteration

inductive Extra | io | clock | buf
  deriving DecidableEq, Fintype

inductive Phase | read | scan | next | enter | leave | write
  deriving DecidableEq, Fintype

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

variable (M : Decider)

abbrev Key := M.tm.K ⊕ Extra
abbrev Label := M.tm.Λ ⊕ Phase
abbrev Reg := M.tm.σ × Option Bool
@[reducible] def Alphabet : Key M → Type
  | .inl k => Option (M.tm.Γ k)
  | .inr _ => Bool
abbrev St := TM2.Stmt (Alphabet M) (Label M) (Reg M)
abbrev Config := TM2.Cfg (Alphabet M) (Label M) (Reg M)
abbrev Raw := ∀ k, List (M.tm.Γ k)
abbrev Work := ∀ k, List (Option (M.tm.Γ k))

private def go (l : Phase) : St M :=
  .load (fun _ => (M.tm.initialState, none)) (.goto fun _ => .inr l)

/-- A pop first checks for the delimiter. -/
private def lift : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → St M
  | .push k f q => .push (.inl k) (fun v => some (f v.1)) (lift q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o.join, none)) (lift q)
  | .pop k f q => .peek (.inl k) (fun v o => (f v.1 o.join, o.join.map fun _ => true))
      (.branch (fun v => v.2.isSome)
        (.pop (.inl k) (fun v _ => (v.1, none)) (lift q)) (lift q))
  | .load a q => .load (fun v => (a v.1, none)) (lift q)
  | .branch p q r => .branch (fun v => p v.1) (lift q) (lift r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .leave)

private def reset : List M.tm.K → St M
  | [] => go M .enter
  | k :: ks => .push (.inl k) (fun _ => none) (reset ks)

private def prog : Label M → St M
  | .inl l => lift M (M.tm.m l)
  | .inr .read => .pop (.inr .io) (fun v o => (v.1, o))
      (.branch (fun v => v.2.getD false)
        (.push (.inr .clock) (fun _ => true) (go M .read)) (go M .scan))
  | .inr .scan => .pop (.inr .io) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD false) (go M .scan)) (go M .next))
  | .inr .next => .pop (.inr .clock) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome) (reset M Finset.univ.toList) (go M .write))
  | .inr .enter => .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl M.tm.k₀) (fun v => some (M.inEquiv.symm (v.2.getD false))) (go M .enter))
        (.goto fun _ => .inl M.tm.main))
  | .inr .leave => .peek (.inl M.tm.k₁) (fun v o => (v.1, o.join.map M.outEquiv))
      (.branch (fun v => v.2.isSome)
        (.pop (.inl M.tm.k₁) (fun v _ => v)
          (.push (.inr .buf) (fun v => v.2.getD false) (go M .leave))) (go M .next))
  | .inr .write => .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .io) (fun v => v.2.getD false) (go M .write)) .halt)

private def machine : Decider where
  tm := {
    K := Key M
    k₀ := .inr .io
    k₁ := .inr .io
    Γ := Alphabet M
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Label M
    main := .inr .read
    σ := Reg M
    initialState := (M.tm.initialState, none)
    m := prog M }
  inEquiv := Equiv.refl _
  outEquiv := Equiv.refl _

private def store (G : Work M) (c : ℕ) (z x : Word) : ∀ k, List (Alphabet M k)
  | .inl k => G k
  | .inr .clock => List.replicate c true
  | .inr .buf => z
  | .inr .io => x

private def frame (S : Raw M) (G : Work M) : Work M :=
  fun k => (S k).map some ++ none :: G k

private def stage (l : Phase) (G : Work M) (c : ℕ) (z x : Word) : Config M :=
  ⟨some (.inr l), (M.tm.initialState, none), store M G c z x⟩

private def embed (G : Work M) (c : ℕ) (d : Cfg M.tm) : Config M :=
  ⟨some (d.l.elim (.inr .leave) .inl), (d.var, none), store M (frame M d.stk G) c [] []⟩

variable (G : Work M) (c : ℕ) (z x : Word)

private theorem set_io (y : Word) :
    Function.update (store M G c z x) (.inr .io) y = store M G c z y := by
  funext k
  rcases k with k | (_|_|_) <;> rfl

private theorem set_buf (y : Word) :
    Function.update (store M G c z x) (.inr .buf) y = store M G c y x := by
  funext k
  rcases k with k | (_|_|_) <;> rfl

private theorem set_clock (n : ℕ) :
    Function.update (store M G c z x) (.inr .clock) (List.replicate n true) =
      store M G n z x := by
  funext k
  rcases k with k | (_|_|_) <;> rfl

private theorem set_work (k : M.tm.K) (y : List (Option (M.tm.Γ k))) :
    Function.update (store M G c z x) (.inl k) y =
      store M (Function.update G k y) c z x := by
  funext i
  rcases i with i | (_|_|_)
  · by_cases h : i = k
    · subst i; rw [Function.update_self, store, Function.update_self]
    · have he : (Sum.inl i : Key M) ≠ .inl k := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne he, store, store, Function.update_of_ne h]
  all_goals rfl

private theorem set_frame (S : Raw M) (k : M.tm.K) (y : List (M.tm.Γ k)) :
    Function.update (store M (frame M S G) c z x) (.inl k) (y.map some ++ none :: G k) =
      store M (frame M (Function.update S k y) G) c z x := by
  rw [set_work]
  congr 1
  funext i
  by_cases h : i = k
  · subst i; simp [frame]
  · simp [frame, h]

private theorem step_lift (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : Raw M) :
    TM2.stepAux (lift M q) (v, none) (store M (frame M S G) c [] []) =
      embed M G c (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift, TM2.stepAux]
    rw [← ih]
    congr 1
    exact set_frame M G c [] [] S k (f v :: S k)
  | peek k f q ih =>
    simp only [lift, TM2.stepAux]
    rw [← ih]
    cases h : S k <;> simp [store, frame, h]
  | pop k f q ih =>
    simp only [lift, TM2.stepAux]
    rw [← ih]
    have h := set_frame M G c [] [] S k (S k).tail
    cases he : S k with
    | nil =>
      have e : Function.update S k [] = S := by rw [← he, Function.update_eq_self]
      rw [List.tail_nil, e]
      simp [store, frame, he]
    | cons a y =>
      simp [store, frame, he] at h ⊢
      rw [h]
  | load a q ih => exact ih _ _
  | branch f q r ihq ihr =>
    simp only [lift, TM2.stepAux]
    cases f v
    · exact ihr _ _
    · exact ihq _ _
  | goto f => rfl
  | halt => rfl

private theorem run_lift {d e : Cfg M.tm} {t : ℕ} (h : run M.tm d t = some e) :
    runP (prog M) (embed M G c d) t = some (embed M G c e) := by
  induction t generalizing e with
  | zero => obtain rfl := Option.some.inj h; rfl
  | succ t ih =>
    change (run M.tm d t).bind _ = some e at h
    cases hd : run M.tm d t with
    | none => rw [hd] at h; cases h
    | some a =>
      rw [hd] at h
      change (runP _ _ t).bind _ = _
      rw [ih hd]
      rcases a with ⟨_|l, v, S⟩
      · cases h
      · have he : TM2.stepAux (M.tm.m l) v S = e := Option.some.inj h
        subst e
        exact congrArg some (step_lift M G c (M.tm.m l) v S)

private def mark (ks : List M.tm.K) : Work M :=
  fun k => if k ∈ ks then none :: G k else G k

private theorem reset_step (ks : List M.tm.K) (h : ks.Nodup) (v : Reg M) :
    TM2.stepAux (reset M ks) v (store M G c z []) = stage M .enter (mark M G ks) c z [] := by
  induction ks generalizing G with
  | nil =>
    rw [show mark M G [] = G by funext i; simp [mark]]
    rfl
  | cons k ks ih =>
    obtain ⟨hk, hd⟩ := List.nodup_cons.mp h
    have e : mark M (Function.update G k (none :: G k)) ks = mark M G (k :: ks) := by
      funext i
      by_cases hi : i = k
      · subst i; simp [mark, hk]
      · simp [mark, hi]
    rw [reset, TM2.stepAux, store, set_work, ih _ hd, e]

private theorem next_step :
    runP (prog M) (stage M .next G (c+1) z []) 1 =
      some (stage M .enter (frame M (fun _ => []) G) c z []) := by
  change some (TM2.stepAux (reset M Finset.univ.toList) (M.tm.initialState, some true)
    (Function.update (store M G (c+1) z []) (.inr .clock) (List.replicate c true))) = _
  rw [set_clock, reset_step _ _ _ _ _ (Finset.nodup_toList _)]
  rw [show mark M G Finset.univ.toList = frame M (fun _ => []) G by
    funext k; simp [mark, frame]]

private def ready (y : Word) : Config M :=
  stage M .enter (frame M (M.init y).stk G) c z []

private theorem enter :
    runP (prog M) (ready M G c z x) (z.length+1) =
      some (embed M G c (M.init (z.reverse ++ x))) := by
  induction z generalizing x with
  | nil =>
    change some (TM2.Cfg.mk _ _ (Function.update (store M (frame M (M.init x).stk G)
       c [] []) (.inr .buf) [])) = _
    rw [set_buf]
    rfl
  | cons b z ih =>
    have h : TM2.step (prog M) (ready M G c (b::z) x) =
        some (ready M G c z (b::x)) := by
      change some (TM2.stepAux (Γ := Alphabet M) (.push (.inl M.tm.k₀)
        (fun v => some (M.inEquiv.symm (v.2.getD false))) (go M .enter))
        (M.tm.initialState, some b) (Function.update
          (store M (frame M (M.init x).stk G) c (b::z) []) (.inr .buf) z)) = _
      rw [set_buf, TM2.stepAux]
      have e := set_frame M G c z [] (M.init x).stk M.tm.k₀ ((b::x).map M.inEquiv.symm)
      simp [Decider.init, -List.map_map] at e
      simp only [go, TM2.stepAux, Option.getD_some, ready, stage, store, frame, Decider.init,
        Function.update_self, List.map_cons]
      rw [e]
    rw [List.length_cons, runP_succ', h, Option.bind_some]
    simpa using ih (b::x)

private def leaving (S : Raw M) (v : M.tm.σ) : Config M :=
  ⟨some (.inr .leave), (v, none), store M (frame M
    (Function.update S M.tm.k₁ (x.map M.outEquiv.symm)) G) c z []⟩

private theorem leave (S : Raw M) (v : M.tm.σ) :
    runP (prog M) (leaving M G c z x S v) (x.length+1) =
      some (stage M .next (frame M (Function.update S M.tm.k₁ []) G) c (x.reverse ++ z) []) := by
  induction x generalizing z v with
  | nil =>
    simp [runP, leaving, stage, TM2.step, prog, TM2.stepAux, store, frame, go]
  | cons b x ih =>
    have h : TM2.step (prog M) (leaving M G c z (b::x) S v) =
        some (leaving M G c (b::z) x S M.tm.initialState) := by
      have e := set_frame M G c z [] (Function.update S M.tm.k₁ ((b::x).map M.outEquiv.symm))
        M.tm.k₁ (x.map M.outEquiv.symm)
      rw [Function.update_idem, List.map_cons] at e
      simp [leaving, TM2.step, prog, TM2.stepAux, store, frame, go, -List.map_map]
      rw [e, set_buf]
    rw [List.length_cons, runP_succ', h, Option.bind_some]
    simpa using ih (b::z) M.tm.initialState

private theorem start_enter :
    runP (prog M) (stage M .next G (c+1) x.reverse []) (1 + (x.length+1)) =
      some (embed M G c (M.init x)) := by
  have h := enter M G c x.reverse []
  have he : (M.init []).stk = fun _ => [] := by
    funext i
    by_cases hi : i = M.tm.k₀
    · subst i; simp [Decider.init]
    · simp [Decider.init]
  rw [List.length_reverse, List.reverse_reverse, List.append_nil, ready, he] at h
  exact runP_trans (next_step M G c x.reverse) h

private theorem round {f : Word → Word} {p : Polynomial ℕ} (hf : M.ComputesInTime f p) :
    ∃ t ≤ x.length + p.eval x.length + (f x).length + 3, ∃ H : Work M,
      runP (prog M) (stage M .next G (c+1) x.reverse []) t =
        some (stage M .next H c (f x).reverse []) := by
  obtain ⟨t, ht, ⟨l, v, S⟩, hrun, hh, hout⟩ := hf x
  change l = none at hh
  subst l
  change S M.tm.k₁ = (f x).map M.outEquiv.symm at hout
  have he : Function.update S M.tm.k₁ ((f x).map M.outEquiv.symm) = S := by
    rw [← hout, Function.update_eq_self]
  have h := leave M G c [] (f x) S v
  rw [leaving, he, List.append_nil] at h
  exact ⟨1 + (x.length+1) + t + ((f x).length+1), by omega, _,
    runP_trans (runP_trans (start_enter M G c x) (run_lift M G c hrun)) h⟩

private def done : Config M := ⟨none, (M.tm.initialState, none), store M G 0 [] x⟩

private theorem write :
    runP (prog M) (stage M .write G 0 z x) (z.length+1) =
      some (done M G (z.reverse ++ x)) := by
  induction z generalizing x with
  | nil => exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_buf M G 0 [] x [])
  | cons b z ih =>
    have h : TM2.step (prog M) (stage M .write G 0 (b::z) x) =
        some (stage M .write G 0 z (b::x)) := by
      simp [stage, TM2.step, prog, TM2.stepAux, store, go, set_buf, set_io]
    rw [List.length_cons, runP_succ', h, Option.bind_some]
    simpa using ih (b::x)

private theorem finish :
    runP (prog M) (stage M .next G 0 x.reverse []) (1+(x.length+1)) =
      some (done M G x) := by
  have h : runP (prog M) (stage M .next G 0 x.reverse []) 1 =
      some (stage M .write G 0 x.reverse []) :=
    congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_clock M G 0 x.reverse [] 0)
  have hw := write M G x.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hw
  exact runP_trans h hw

private theorem loop {f : Word → Word} {p : Polynomial ℕ} (hf : M.ComputesInTime f p)
    (N : ℕ) (h : ∀ i ≤ c, (f^[i] x).length ≤ N) :
    ∃ t ≤ c * (N + p.eval N + N + 3) + N + 2, ∃ H : Work M,
      runP (prog M) (stage M .next G c x.reverse []) t = some (done M H (f^[c] x)) := by
  induction c generalizing G x with
  | zero =>
    have hx : x.length ≤ N := h 0 le_rfl
    exact ⟨_, by simp; omega, G, finish M G x⟩
  | succ c ih =>
    obtain ⟨a, ha, H, hr⟩ := round M G c x hf
    have hx : x.length ≤ N := h 0 (Nat.zero_le _)
    have hy : (f x).length ≤ N := h 1 (by omega)
    have hp := poly_eval_mono p hx
    obtain ⟨b, hb, J, hs⟩ := ih H (f x) (fun i hi => h (i+1) (by omega))
    exact ⟨a+b, by rw [Nat.succ_mul]; omega, J, runP_trans hr hs⟩

open Padding.Unary

private theorem count :
    runP (prog M) (stage M .read G c [] x) ((cut x).1 + 1) =
      some (stage M .scan G (c + (cut x).1) [] (cut x).2) := by
  induction x generalizing c with
  | nil =>
    simp [cut, runP, stage, TM2.step, prog, TM2.stepAux, go, store, set_io]
  | cons b x ih =>
    cases b
    · simp [cut, runP, stage, TM2.step, prog, TM2.stepAux, go, store, set_io]
    · have h : TM2.step (prog M) (stage M .read G c [] (true::x)) =
          some (stage M .read G (c+1) [] x) := by
        simp [stage, TM2.step, prog, TM2.stepAux, go, store, set_io]
        exact set_clock M G c [] x (c+1)
      rw [cut, runP_succ', h, Option.bind_some]
      rw [show c + ((cut x).1+1) = (c+1) + (cut x).1 by omega]
      exact ih (c+1)

private theorem scan :
    runP (prog M) (stage M .scan G c z x) (x.length + 1) =
      some (stage M .next G c (x.reverse ++ z) []) := by
  induction x generalizing z with
  | nil => exact congrArg (fun S => some (TM2.Cfg.mk _ _ S)) (set_io M G c z [] [])
  | cons b x ih =>
    have h : TM2.step (prog M) (stage M .scan G c z (b::x)) =
        some (stage M .scan G c (b::z) x) := by
      simp [stage, TM2.step, prog, TM2.stepAux, store, go, set_io, set_buf]
    rw [List.length_cons, runP_succ', h, Option.bind_some]
    simpa using ih (b::z)

private theorem initial :
    (machine M).init x = stage M .read (fun _ => []) 0 [] x := by
  have e : (fun _ => [] : ∀ k, List (Alphabet M k)) = store M (fun _ => []) 0 [] [] := by
    funext k
    rcases k with k | (_|_|_) <;> rfl
  change TM2.Cfg.mk _ _ (Function.update (fun _ => [] : ∀ k, List (Alphabet M k))
    (.inr .io) (x.map id)) = _
  rw [e, List.map_id, set_io]
  rfl

private theorem cut_length : (cut x).1 + (cut x).2.length ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons b x ih => cases b <;> simp [cut]; omega

private theorem unary {f : Word → Word} (hf : PolyTime f) (q : Polynomial ℕ)
    (hlen : ∀ (x : Word) (i : ℕ), (f^[i] x).length ≤ q.eval (x.length+i)) :
    PolyTime (fun x => f^[(cut x).1] (cut x).2) := by
  obtain ⟨M, p, hp⟩ := hf
  refine ⟨machine M, Polynomial.X + 2 + Polynomial.X * (q + p.comp q + q + 3) + q + 2,
    fun x => ?_⟩
  have hl := cut_length x
  have hr := count M (fun _ => []) 0 x
  rw [zero_add] at hr
  have hs := scan M (fun _ => []) (cut x).1 [] (cut x).2
  rw [List.append_nil] at hs
  obtain ⟨t, ht, H, hloop⟩ := loop M (fun _ => []) (cut x).1 (cut x).2 hp (q.eval x.length)
    (fun i hi => le_trans (hlen _ _) (poly_eval_mono q (by omega)))
  have hm := runP_trans (runP_trans hr hs) hloop
  refine ⟨(cut x).1+1+((cut x).2.length+1)+t, ?_,
    done M H (f^[(cut x).1] (cut x).2), ?_, ?_, ?_⟩
  · simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_ofNat]
    have ha := Nat.mul_le_mul_right (q.eval x.length + p.eval (q.eval x.length) +
        q.eval x.length + 3) (show (cut x).1 ≤ x.length by omega)
    omega
  · rw [run_eq_runP, initial]
    exact hm
  · rfl
  · exact (List.map_id _).symm

end Iteration

open Padding.Unary

/-- Polynomially many iterations are polynomial-time computable if the
intermediate words grow at most polynomially in input size and round number. -/
theorem PolyTime.iterate_bounded {f : Word → Word} (hf : PolyTime f) (p q : Polynomial ℕ)
    (hlen : ∀ (x : Word) (i : ℕ), (f^[i] x).length ≤ q.eval (x.length+i)) :
    PolyTime (fun x : Word => f^[p.eval x.length] x) := by
  have h : PolyTime (fun x : Word => block (p.eval x.length) x) :=
    evaluate false p (fun _ => 0) polyTime_id
  have hc := (Iteration.unary hf q hlen).comp h
  simpa only [Function.comp_def, cut_block] using hc

/-- In particular, a length-nonincreasing function can be applied any
polynomial number of times. -/
theorem PolyTime.iterate_poly {f : Word → Word} (hf : PolyTime f)
    (hlen : ∀ x : Word, (f x).length ≤ x.length) (p : Polynomial ℕ) :
    PolyTime (fun x : Word => f^[p.eval x.length] x) := by
  apply hf.iterate_bounded p Polynomial.X
  intro x i
  rw [Polynomial.eval_X]
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hlen _).trans (Nat.le_succ_of_le ih)

/-- Apply the same length-preserving function once for every input bit. -/
theorem PolyTime.iterate_length {f : Word → Word} (hf : PolyTime f)
    (hlen : ∀ x : Word, (f x).length = x.length) :
    PolyTime (fun x : Word => (f^[x.length]) x) := by
  simpa only [Polynomial.eval_X] using hf.iterate_poly (fun x => (hlen x).le) Polynomial.X

end
end PvsNP

#print axioms PvsNP.PolyTime.iterate_bounded
#print axioms PvsNP.PolyTime.iterate_length
