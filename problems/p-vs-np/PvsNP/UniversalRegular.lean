import PvsNP.UniversalPrefix
import Mathlib.Computability.NFA

/-!
# A state lower bound for the fixed universal verifier

A prefix stores a bit string on the interpreter's stack, using only
delimiters and false bits. The suffix checks a proposed string by guarding
and popping once per bit. The first mismatch disables all later pushes
and pops, leaving a rejecting cell on top. Only a perfect match enables
the last push of true. The instructions take one step each.

This embeds equality on n bits in a single length 15n+8, or any greater
length by increasing the time budget. Distinct accepting computations
need distinct states at the cut even for nondeterministic automata.
-/

namespace PvsNP.Universal

private def cell (b : Bool) : Cell := if b then some false else none

def loadBits : Word → List Op
  | [] => []
  | b :: x => loadBits x ++ [.action (.push (cell b))]

def matchBits : Word → List Op
  | [] => [.action (.push (some true))]
  | b :: x => .guard (cell b) :: .action .pop :: matchBits x

def compareBits (x y : Word) := loadBits x ++ matchBits y

private theorem run_load (x w : Word) :
    runOps (loadBits x) (init w) = ⟨⟨x.map cell, [], w⟩, true, []⟩ := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [loadBits, run_append, ih]; rfl

private theorem disabled (y : Word) (d : Data) (g : Word) :
    (runOps (matchBits y) ⟨d,false,g⟩).data = d := by
  induction y generalizing g with
  | nil => rfl
  | cons b y ih => exact ih (false :: g)

private theorem run_match (x y w g : Word) (h : x.length = y.length) :
    (top (runOps (matchBits y) ⟨⟨x.map cell, [], w⟩, true, g⟩).data).getD false = true
      ↔ x = y := by
  induction y generalizing x g with
  | nil =>
    have hx : x = [] := List.length_eq_zero_iff.mp h
    subst x
    exact iff_of_true rfl rfl
  | cons b y ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      have he := ih x (true :: g) (Nat.succ.inj h)
      have hd := disabled y ⟨cell a :: x.map cell, [], w⟩ (true :: g)
      cases a <;> cases b
      · exact he.trans (by simp)
      · change (top (runOps (matchBits y)
          ⟨⟨cell false :: x.map cell, [], w⟩, false, true :: g⟩).data).getD false = true ↔ _
        rw [hd]
        simp [cell, top]
      · change (top (runOps (matchBits y)
          ⟨⟨cell true :: x.map cell, [], w⟩, false, true :: g⟩).data).getD false = true ↔ _
        rw [hd]
        simp [cell, top]
      · exact he.trans (by simp)

private theorem result_compare (x y w : Word) (h : x.length = y.length) :
    result (compareBits x y) w = true ↔ x = y := by
  rw [result, compareBits, run_append, run_load]
  exact run_match x y w [] h

theorem length_load (x : Word) : (loadBits x).length = x.length := by
  induction x <;> simp_all [loadBits]

theorem length_match (y : Word) : (matchBits y).length = 2*y.length + 1 := by
  induction y <;> simp_all [matchBits]
  omega

private def fast : Op → Prop
  | .action .skip | .action .home => False
  | _ => True

private theorem compare_fast (x y : Word) : ∀ o ∈ compareBits x y, fast o := by
  have hx : ∀ o ∈ loadBits x, fast o := by
    induction x <;> simp_all [loadBits, or_imp, fast]
  have hy : ∀ o ∈ matchBits y, fast o := by
    induction y <;> simp_all [matchBits, fast]
  exact fun o ho => (List.mem_append.mp ho).elim (hx o) (hy o)

private theorem run_fast (p : List Op) (s : State) (h : ∀ o ∈ p, fast o) :
    runP Runner.program (Runner.atPhase .fetch (encode p) s) p.length =
      some (Runner.atPhase .fetch [] (runOps p s)) := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih =>
    have h1 := Runner.fetch_correct o (encode p) s
    have he : Runner.launch (encode p) s o = Runner.atPhase .fetch (encode p) (step s o) := by
      have ho := h o List.mem_cons_self
      cases o with
      | action a => cases a <;> first | rfl | exact False.elim ho
      | _ => rfl
    rw [he] at h1
    rw [List.length_cons, Nat.add_comm]
    exact runP_trans h1 (ih (step s o) (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem accepts_compare (x y w : Word) (h : x.length = y.length)
    (a : ℕ) (ha : 3*x.length + 2 ≤ a) :
    Runner.verifier.AcceptsInTime (encode (compareBits x y)) w a ↔ x = y := by
  let p := compareBits x y
  have hr : run Runner.verifier.tm (Runner.verifier.init (encode p) w) (p.length+1) =
      some (Runner.finished (runOps p (init w))) := by
    rw [run_eq_runP, Runner.initial]
    exact runP_trans (run_fast p (init w) (compare_fast x y)) (Runner.report_step _)
  rw [← result_compare x y w h]
  constructor
  · rintro ⟨t, _, c, hc, hl, ho⟩
    obtain ⟨_, rfl⟩ := halted_unique hc hl hr rfl
    exact Option.some.inj ho
  · intro he
    exact ⟨p.length+1, by simp only [p, compareBits, List.length_append,
      length_load, length_match]; omega,
      _, hr, rfl, congrArg some he⟩


/-- The comparison program itself, before putting any clocks on it.
The verdict is independent of the witness and any extra running time. -/
theorem equality_payloads (n : ℕ) :
    ∃ left right : (Fin n → Bool) → Word,
      (∀ u, (left u).length = 4*n) ∧
      (∀ v, (right v).length = 8*n+4) ∧
      (∀ u v w a, 3*n+2 ≤ a →
        (Runner.verifier.AcceptsInTime (left u ++ right v) w a ↔ u = v)) := by
  refine ⟨fun u => encode (loadBits (List.ofFn u)),
    fun v => encode (matchBits (List.ofFn v)), ?_, ?_, ?_⟩
  · intro u
    simp [length_load]
  · intro v
    simp [length_match]
    omega
  · intro u v w a ha
    rw [← encode_append]
    exact (accepts_compare (List.ofFn u) (List.ofFn v) w (by simp) a (by simpa using ha)).trans
      List.ofFn_injective.eq_iff

private def storePart (k : ℕ) (x : Word) : Word :=
  List.replicate (3*x.length+2+k) true ++ [false,false] ++ encode (loadBits x)

private theorem parts (x y : Word) (k : ℕ) (h : x.length = y.length) :
    storePart k x ++ encode (matchBits y) ∈ FixedClocks.language fixed ↔ x = y := by
  have he : storePart k x ++ encode (matchBits y) =
      Padding.pack (encode (compareBits x y)) (3*x.length+2+k) 0 := by
    simp [storePart, compareBits, Padding.pack]
  rw [he, fixed, FixedClocks.at_packed]
  simp only [accepts_compare x y _ h _ (Nat.le_add_right _ k)]
  exact ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨[], le_rfl, e⟩⟩

/-- An equality matrix at each length 15n+8+k. All the inputs use
witness budget zero and programs with no guesses. -/
theorem equality_words (n k : ℕ) :
    ∃ left right : (Fin n → Bool) → Word,
      (∀ u, (left u).length = 7*n+4+k) ∧
      (∀ v, (right v).length = 8*n+4) ∧
      (∀ u v, left u ++ right v ∈ FixedClocks.language fixed ↔ u = v) := by
  refine ⟨fun u => storePart k (List.ofFn u),
    fun v => encode (matchBits (List.ofFn v)), ?_, ?_, ?_⟩
  · intro u
    simp [storePart, length_load]
    omega
  · intro v
    simp [length_match]
    omega
  · intro u v
    rw [parts _ _ k (by simp)]
    exact List.ofFn_injective.eq_iff

private theorem split_accepts {σ : Type} (M : NFA Bool σ) (x y : Word) :
    x ++ y ∈ M.accepts ↔ ∃ q ∈ M.evalFrom M.start x, y ∈ M.acceptsFrom {q} := by
  rw [NFA.mem_accepts, NFA.evalFrom_append]
  constructor
  · rintro ⟨s, hs, hr⟩
    obtain ⟨q, hq, hqs⟩ := NFA.mem_evalFrom_iff_exists.mp hr
    exact ⟨q, hq, s, hs, hqs⟩
  · rintro ⟨q, hq, s, hs, hqs⟩
    exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.mpr ⟨q, hq, hqs⟩⟩

/-- A single length suffices for the lower bound. The automaton can
be chosen separately for every length. -/
theorem nfa_lower {σ : Type} [Fintype σ] (N : ℕ) (hN : 8 ≤ N) (M : NFA Bool σ)
    (h : ∀ z : Word, z.length = N → (z ∈ M.accepts ↔ z ∈ FixedClocks.language fixed)) :
    2^((N-8)/15) ≤ Fintype.card σ := by
  let n := (N-8)/15
  obtain ⟨u, v, hu, hv, he⟩ := equality_words n (N-(15*n+8))
  have eq (x y : Fin n → Bool) :
      (∃ q ∈ M.evalFrom M.start (u x), v y ∈ M.acceptsFrom {q}) ↔ x = y := by
    rw [← split_accepts, h _ (by rw [List.length_append, hu, hv]; dsimp [n]; omega), he]
  choose q reach finish using fun x => (eq x x).mpr rfl
  have hi : Function.Injective q := by
    intro x y e
    exact (eq x y).mp ⟨q y, e ▸ reach x, finish y⟩
  simpa [Fintype.card_fun, n] using Fintype.card_le_of_injective q hi

theorem not_regular : ¬ Language.IsRegular (FixedClocks.language fixed) := by
  rintro ⟨σ, hs, M, hM⟩
  have h := nfa_lower (15*Fintype.card σ + 8) (by omega) M.toNFA
    (fun _ _ => by rw [DFA.toNFA_correct, hM]; rfl)
  rw [show (15*Fintype.card σ + 8 - 8)/15 = Fintype.card σ by omega] at h
  exact (Nat.lt_two_pow_self).not_ge h

end PvsNP.Universal

#print axioms PvsNP.Universal.equality_words
#print axioms PvsNP.Universal.nfa_lower
#print axioms PvsNP.Universal.not_regular
