import PvsNP.PolyPair

/-!
# Computing a local coloring from the first differing bit

For words of equal length the first difference contributes its doubled
position and the bit on the left. Equal words receive twice their common
length. Thus two consecutive nonidentical words cannot have the same
color, even if the second is a fixed point.
-/

open Turing
namespace PvsNP.Coloring

def firstDiff : Word → Word → ℕ
  | a :: x, b :: y => if a = b then firstDiff x y + 2 else a.toNat
  | _, _ => 0

theorem firstDiff_le (x y : Word) : firstDiff x y ≤ 2 * x.length := by
  induction x generalizing y with
  | nil => simp [firstDiff]
  | cons a x ih =>
    cases y with
    | nil => simp [firstDiff]
    | cons b y =>
      have := ih y
      cases a <;> cases b <;> simp [firstDiff] <;> omega

theorem firstDiff_ne (x y z : Word) (hxy : y.length = x.length) (hyz : z.length = y.length)
    (hne : x ≠ y) : firstDiff x y ≠ firstDiff y z := by
  induction x generalizing y z with
  | nil => simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at hxy
    | cons b y =>
      cases z with
      | nil => simp at hyz
      | cons c z =>
        simp only [List.length_cons, Nat.succ.injEq] at hxy hyz
        by_cases hab : a = b
        · subst b
          have := ih y z hxy hyz (fun e => hne (by rw [e]))
          cases a <;> cases c <;> simp [firstDiff] <;> omega
        · cases a <;> cases b <;> cases c <;> simp [firstDiff] at hab ⊢

namespace Machine

/-- The second argument stores the marked portion read so far in reverse.
On a missing separator the answer is the empty unary word. -/
def parse : Word → Word → ℕ
  | [], _ | [true], _ => 0
  | false :: y, r => firstDiff r.reverse y
  | true :: a :: x, r => parse x (a :: r)

theorem parse_join (x y r : Word) :
    parse (joinWords x y) r = firstDiff (r.reverse ++ x) y := by
  induction x generalizing r with
  | nil => simp [joinWords, parse]
  | cons a x ih =>
    have he : joinWords (a :: x) y = true :: a :: joinWords x y := by simp [joinWords]
    rw [he, parse, ih]
    simp

inductive Port | input | scratch | left | output
  deriving DecidableEq, Fintype

inductive Phase | scan | restore | compare
  deriving DecidableEq, Fintype

abbrev Reg := Option Bool × Option Bool
abbrev Config := TM2.Cfg (fun _ : Port => Bool) Phase Reg
abbrev Stmt := TM2.Stmt (fun _ : Port => Bool) Phase Reg

def go (p : Phase) : Stmt :=
  .load (fun _ => (none,none)) (.goto fun _ => p)

def mark (q : Stmt) : Stmt := .push .output (fun _ => true) q

/-- Each equal pair appends two unary marks. Stop at the first
difference, appending one last mark only if the left bit is true. -/
def compare : Stmt :=
  .pop .left (fun _ o => (o, none))
    (.pop .input (fun v o => (v.1, o))
      (.branch (fun v => v.1.isSome && v.2.isSome)
        (.branch (fun v => decide (v.1 = v.2))
          (mark (mark (go .compare)))
          (.branch (fun v => v.1.getD false) (mark .halt) .halt))
        .halt))

def program : Phase → Stmt
  | .scan =>
    .pop .input (fun _ o => (o,none))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.pop .input (fun _ o => (o,none))
            (.branch (fun v => v.1.isSome)
              (.push .scratch (fun v => v.1.getD false) (go .scan)) .halt))
          (go .restore))
        .halt)
  | .restore =>
    .pop .scratch (fun _ o => (o,none))
      (.branch (fun v => v.1.isSome)
        (.push .left (fun v => v.1.getD false) (go .restore)) (go .compare))
  | .compare => compare

def machine : Decider where
  tm := {
    K := Port
    Γ := fun _ => Bool
    k₀ := .input
    k₁ := .output
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Phase
    main := .scan
    σ := Reg
    initialState := (none, none)
    m := program }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def store (z r x : Word) (n : ℕ) : Port → Word
  | .input => z
  | .scratch => r
  | .left => x
  | .output => List.replicate n true

def cfg (p : Phase) (z r x : Word) (n : ℕ) : Config :=
  ⟨some p, (none, none), store z r x n⟩

theorem initial (z : Word) : machine.init z = cfg .scan z [] [] 0 := by
  unfold Decider.init cfg
  congr 1
  funext k
  change Port at k
  cases k with
  | input => exact List.map_id z
  | scratch | left | output => rfl

def Ends (c : Config) (t n : ℕ) : Prop :=
  ∃ i ≤ t, ∃ d, runP program c i = some d ∧ d.l = none ∧ d.stk .output = List.replicate n true

theorem Ends.prev {c d : Config} {t u n m : ℕ} (h : Ends d t n)
    (hs : TM2.step program c = some d) (ht : t + 1 ≤ u) (he : n = m) : Ends c u m := by
  obtain ⟨i, hi, e, hr, hh, ho⟩ := h
  refine ⟨i+1, by omega, e, ?_, hh, he ▸ ho⟩
  rw [runP_succ', hs]
  exact hr


theorem same_step (a : Bool) (x y : Word) (n : ℕ) :
    TM2.step program (cfg .compare (a::y) [] (a::x) n) =
      some (cfg .compare y [] x (n+2)) := by
  have hs : Function.update (Function.update (Function.update (Function.update
      (store (a::y) [] (a::x) n) .left x) .input y) .output (List.replicate (n+1) true))
      .output (List.replicate (n+2) true) = store y [] x (n+2) := by
    funext k
    cases k <;> rfl
  cases a <;> exact congrArg (fun S => some (⟨some .compare, (none,none), S⟩ : Config)) hs

theorem compare_run (x y : Word) (n : ℕ) :
    Ends (cfg .compare y [] x n) (x.length+1) (n + firstDiff x y) := by
  induction x generalizing y n with
  | nil => exact ⟨1, le_rfl, _, rfl, rfl, rfl⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨1, by omega, _, rfl, rfl, rfl⟩
    | cons b y =>
      by_cases hab : a = b
      · subst b
        refine (ih y (n+2)).prev (same_step a x y n) le_rfl ?_
        simp [firstDiff]
        omega
      · cases a <;> cases b <;> first | contradiction | exact ⟨1, by omega, _, rfl, rfl, rfl⟩

theorem restore (y r x : Word) :
    Ends (cfg .restore y r x 0) (2*r.length + x.length + 2)
      (firstDiff (r.reverse ++ x) y) := by
  induction r generalizing x with
  | nil =>
    refine (compare_run x y 0).prev ?_ (by simp) (by simp)
    have hs : Function.update (store y [] x 0) .scratch [] = store y [] x 0 := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .compare, (none,none), S⟩ : Config)) hs
  | cons a r ih =>
    refine (ih (a::x)).prev ?_ (by simp only [List.length_cons]; omega) (by simp)
    have hs : Function.update (Function.update (store y (a::r) x 0)
        .scratch r) .left (a::x) = store y r (a::x) 0 := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .restore, (none,none), S⟩ : Config)) hs

theorem scan : ∀ z r : Word,
    Ends (cfg .scan z r [] 0) (2*z.length + 2*r.length + 3) (parse z r)
  | [], r => by exact ⟨1, by omega, _, rfl, rfl, rfl⟩
  | [true], r => by exact ⟨1, by omega, _, rfl, rfl, rfl⟩
  | false :: y, r => by
    refine (restore y r []).prev ?_ (by simp only [List.length_nil]; omega) (by simp [parse])
    have hs : Function.update (store (false::y) r [] 0) .input y = store y r [] 0 := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .restore, (none,none), S⟩ : Config)) hs
  | true :: a :: z, r => by
    refine (scan z (a::r)).prev ?_ (by simp only [List.length_cons]; omega) rfl
    have hs : Function.update (Function.update (Function.update (store (true::a::z) r [] 0)
        .input (a::z)) .input z) .scratch (a::r) = store z (a::r) [] 0 := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some .scan, (none,none), S⟩ : Config)) hs

theorem poly : PolyTime (fun z => List.replicate (parse z []) true) := by
  refine ⟨machine, 2*Polynomial.X+3, fun z => ?_⟩
  obtain ⟨i, hi, d, hr, hh, ho⟩ := scan z []
  refine ⟨i, by simpa using hi, d, ?_, hh, ?_⟩
  · rw [run_eq_runP, initial]
    exact hr
  · change d.stk .output = (List.replicate (parse z []) true).map id
    rw [List.map_id]
    exact ho

end Machine


theorem polyTime_firstDiff {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => List.replicate (firstDiff (f x) (g x)) true) := by
  simpa only [Function.comp_def, Machine.parse_join, List.reverse_nil, List.nil_append]
    using Machine.poly.comp (hf.joinWords hg)

/-- The top color handles fixed points. Every non-loop edge has distinct
endpoint colors, and the unary output is computable in polynomial time. -/
theorem local_colors_tight {f : Word → Word} (hf : PolyTime f)
    (hlen : ∀ x, (f x).length = x.length) :
    ∃ c : Word → ℕ, (∀ x, c x ≤ 2*x.length) ∧
      (∀ x, x ≠ f x → c x ≠ c (f x)) ∧ PolyTime (fun x => List.replicate (c x) true) :=
  ⟨fun x => firstDiff x (f x), fun x => firstDiff_le x (f x),
    fun x => firstDiff_ne x (f x) (f (f x)) (hlen x) (hlen (f x)),
    polyTime_firstDiff polyTime_id hf⟩

theorem local_colors {f : Word → Word} (hf : PolyTime f)
    (hlen : ∀ x, (f x).length = x.length) :
    ∃ c : Word → ℕ, (∀ x, c x ≤ 2*x.length+1) ∧
      (∀ x, x ≠ f x → c x ≠ c (f x)) ∧ PolyTime (fun x => List.replicate (c x) true) := by
  obtain ⟨c, hb, he, hc⟩ := local_colors_tight hf hlen
  exact ⟨c, fun x => Nat.le_succ_of_le (hb x), he, hc⟩

end PvsNP.Coloring
