import PvsNP.UniversalCore
import PvsNP.UniversalMachine

/-!
# Extracting selected bits of an instruction tape

One transition reads four bits, applies a fixed finite lookup, and
optionally pushes a bit. A final incomplete block produces no output.
The output stack puts later selected bits before earlier ones.
-/

open Turing
namespace PvsNP.Universal
namespace ExtractOps

variable (g : Op → Option Bool)

def collect : Word → Word
  | a :: b :: c :: d :: x =>
    collect x ++ (g (Runner.decode a b c d)).toList
  | _ => []

theorem block (o : Op) (x : Word) :
    collect g (o.bits ++ x) = collect g x ++ (g o).toList := by
  rcases o with (a|(_|b)|_|_)
  · rcases a with ((_ | b)|_|_|_|_) <;> rfl
  all_goals rfl

theorem correct (p : List Op) :
    collect g (encode p) = (p.filterMap g).reverse := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    change collect g (o.bits ++ encode p) = _
    rw [block, ih]
    cases h : g o <;> simp [List.filterMap, h]

abbrev Reg := Bool × Bool × Bool × Option Bool
abbrev Config := TM2.Cfg (fun _ : Bool => Bool) Unit Reg
abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Unit Reg

def blank : Reg := (false, false, false, none)
def next : Stmt := .load (fun _ => blank) (.goto fun _ => ())

def selected (v : Reg) : Option Bool :=
  g (Runner.decode v.1 v.2.1 v.2.2.1 (v.2.2.2.getD false))

def emit : Stmt :=
  .branch (fun v => (selected g v).isSome)
    (.push true (fun v => (selected g v).getD false) next) next

/-- Only the last pop needs an emptiness flag. Its success also
guarantees that all three preceding bits were present. -/
def program (_ : Unit) : Stmt :=
  .pop false (fun _ o => (o.getD false, false, false, none))
    (.pop false (fun v o => (v.1, o.getD false, false, none))
      (.pop false (fun v o => (v.1, v.2.1, o.getD false, none))
        (.pop false (fun v o => (v.1, v.2.1, v.2.2.1, o))
          (.branch (fun v => v.2.2.2.isSome) (emit g) .halt))))

def machine : Decider where
  tm := {
    K := Bool
    Γ := fun _ => Bool
    k₀ := false
    k₁ := true
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := Unit
    main := ()
    σ := Reg
    initialState := blank
    m := program g }
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool

def store (x y : Word) : Bool → Word
  | false => x
  | true => y

def cfg (x y : Word) : Config := ⟨some (), blank, store x y⟩

theorem initial (x : Word) : (machine g).init x = cfg x [] := by
  unfold Decider.init cfg
  congr 1
  funext k
  change Bool at k
  cases k with
  | false => exact List.map_id x
  | true => rfl

theorem full_step (a b c d : Bool) (x y : Word) :
    TM2.step (program g) (cfg (a::b::c::d::x) y) =
      some (cfg x ((g (Runner.decode a b c d)).toList ++ y)) := by
  have hs : Function.update (Function.update (Function.update (Function.update
      (store (a::b::c::d::x) y) false (b::c::d::x)) false (c::d::x)) false (d::x))
      false x = store x y := by
    funext k
    cases k <;> rfl
  change some (TM2.stepAux (emit g) (a,b,c,some d)
    (Function.update (Function.update (Function.update (Function.update
      (store (a::b::c::d::x) y) false (b::c::d::x)) false (c::d::x)) false (d::x))
      false x)) = _
  rw [hs]
  simp only [emit, TM2.stepAux, selected, Option.getD_some]
  cases g (Runner.decode a b c d) with
  | none => rfl
  | some e =>
    have ho : Function.update (store x y) true (e::y) = store x (e::y) := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨some (), blank, S⟩ : Config)) ho


theorem executes : ∀ x y : Word, ∃ e,
    runP (program g) (cfg x y) (x.length / 4 + 1) = some e ∧
      e.l = none ∧ e.stk true = collect g x ++ y
  | [], y => by
    rw [show ([] : Word).length / 4 + 1 = 1 by simp]
    exact ⟨_, rfl, rfl, rfl⟩
  | [a], y => by
    rw [show ([a] : Word).length / 4 + 1 = 1 by simp]
    exact ⟨_, rfl, rfl, rfl⟩
  | [a,b], y => by
    rw [show ([a,b] : Word).length / 4 + 1 = 1 by simp]
    exact ⟨_, rfl, rfl, rfl⟩
  | [a,b,c], y => by
    rw [show ([a,b,c] : Word).length / 4 + 1 = 1 by simp]
    exact ⟨_, rfl, rfl, rfl⟩
  | a::b::c::d::x, y => by
    obtain ⟨e, hr, hh, ho⟩ :=
      executes x ((g (Runner.decode a b c d)).toList ++ y)
    refine ⟨e, ?_, hh, ?_⟩
    · rw [show (a::b::c::d::x).length / 4 = x.length / 4 + 1 by
        simp only [List.length_cons]; omega, runP_succ', full_step]
      exact hr
    · rw [collect, List.append_assoc]
      exact ho

theorem poly : PolyTime (collect g) := by
  refine ⟨machine g, Polynomial.X + 1, fun x => ?_⟩
  obtain ⟨e, hr, hh, ho⟩ := executes g x []
  refine ⟨x.length / 4 + 1, by simp; omega, e, ?_, hh, ?_⟩
  · rw [run_eq_runP, initial]
    exact hr
  · change e.stk true = (collect g x).map id
    simpa using ho

end ExtractOps

theorem extract_ops (g : Op → Option Bool) :
    ∃ f : Word → Word, PolyTime f ∧
      ∀ p : List Op, f (encode p) = (p.filterMap g).reverse :=
  ⟨_, ExtractOps.poly g, ExtractOps.correct g⟩

end PvsNP.Universal
