import PvsNP.PrefixChallenge

/-!
# Explicit certified observers for individual bits

Stack zero is both input and output. A false bit is encoded with a true
output flag. An empty stack therefore rejects. At position zero even the
command table can be empty, since an absent instruction defaults to halt.
-/

open Turing
namespace PvsNP.Flag
open UniformDiagonal ProgramSound

def flag : DCode :=
  (⟨[],0,0,0,0,0,((true,[]),(false,[])),((false,[]),(false,[]))⟩,[1])

def pops : ℕ → Cmd
  | 0 => .halt
  | i+1 => .read true 0 0 [] (pops i)

/-- The fixed number of pops is written into a single finite statement. -/
def flagAt (i : ℕ) : DCode :=
  ({flag.1 with cmds := if i = 0 then [] else [pops i]}, [1])

@[simp] theorem flagAt_zero : flagAt 0 = flag := rfl

private theorem entry (i : ℕ) : lookup (flagAt i).1.cmds 0 .halt = pops i := by
  cases i <;> rfl

private theorem ticks_one (i n : ℕ) : ticks (flagAt i).2 n = 1 := by
  simp [flagAt, ticks, lookup]

private theorem exec_pops (i v : ℕ) (S : Memory) :
    ((pops i).exec v S).label = none ∧
      ((pops i).exec v S).mem 0 = (S 0).drop i := by
  induction i generalizing v S with
  | zero => exact ⟨rfl, by simp [pops, Cmd.exec]⟩
  | succ i ih =>
    simp only [pops, Cmd.exec, ite_true]
    exact (ih _ _).imp_right fun he => by
      rw [he, Function.update_self, List.drop_tail]

private theorem read_bit (x : Word) (i : ℕ) :
    (((x.map (bit flag.1.inputBits)).drop i).head?.map Prod.fst).getD false = true ↔
      x[i]? = some false := by
  rw [List.head?_drop, List.getElem?_map]
  rcases x[i]? with (_ | (_ | _)) <;> decide

theorem testAt_iff (i : ℕ) (x : Word) :
    testD (flagAt i) x = true ↔ x[i]? = some false := by
  rw [testD, ticks_one, Program.accepts, Program.run]
  let S := ((flagAt i).1.init x []).mem
  change (flagAt i).1.run 0 ((lookup (flagAt i).1.cmds 0 .halt).exec 0 S) = true ↔ _
  obtain ⟨hl, hs⟩ := exec_pops i 0 S
  rw [entry, Program.run, hl]
  change (((((pops i).exec 0 S).mem 0).head?).map Prod.fst).getD false = true ↔ _
  rw [hs]
  exact read_bit x i

theorem test_iff (x : Word) : testD flag x = true ↔ x.head? = some false := by
  simpa only [flagAt_zero, ← List.head?_drop, List.drop_zero] using testAt_iff 0 x


private theorem decode_pops (i : ℕ) (v : Reg 0) (S : Stacks 0) :
    ∃ u U, TM2.stepAux (decodeCmd 0 (pops i)) v S =
      (⟨some (.inl (some true)), u, U⟩ : Conf 0) ∧
      U (.inr 0) = (S (.inr 0)).drop i := by
  induction i generalizing v S with
  | zero => exact ⟨v, S, rfl, by simp⟩
  | succ i ih =>
    let T := Function.update S (.inr 0) (S (.inr 0)).tail
    let w : Reg 0 :=
      (clip 0 (readReg 0 [] v.1.val (S (.inr 0)).head?.toList), none)
    obtain ⟨u, U, he, hu⟩ := ih w T
    refine ⟨u, U, he, ?_⟩
    rw [hu]
    simp only [T, Function.update_self, List.drop_tail]

private theorem run_table (i : ℕ) (x : Word) :
    ∃ d : Conf 0,
      runP (steps (flagAt i).1 0) ((machine (flagAt i).1 0).init x)
        (x.length + 1 + (x.length + 1) + 1 + 1) = some d ∧ d.l = none ∧
      (x[i]? = some false ↔ (d.stk (.inl false)).head? = some true) := by
  rw [machine_init]
  have h₁ := phase1 (flagAt i).1 0 x [] none
  rw [List.append_nil] at h₁
  have h₂ := phase2 (flagAt i).1 0 x.reverse [] none
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  let S := storeAt 0 0 [] [] (x.map (bit flag.1.inputBits))
  obtain ⟨u, U, he, hu⟩ := decode_pops i (0, none) S
  have h₃ : runP (steps (flagAt i).1 0) (⟨some (.inr 0),(0,none),S⟩ : Conf 0) 1 =
      some (⟨some (.inl (some true)),u,U⟩ : Conf 0) := by
    change some (TM2.stepAux (decodeCmd 0 (lookup (flagAt i).1.cmds 0 .halt)) (0,none) S) = _
    rw [entry, he]
  have h₄ : ∃ d : Conf 0, runP (steps (flagAt i).1 0)
      (⟨some (.inl (some true)),u,U⟩ : Conf 0) 1 = some d ∧ d.l = none ∧
      (x[i]? = some false ↔ (d.stk (.inl false)).head? = some true) := by
    refine ⟨_, rfl, rfl, ?_⟩
    change x[i]? = some false ↔ some (((U (.inr 0)).head?.map Prod.fst).getD false) = some true
    rw [Option.some.injEq, hu]
    exact (read_bit x i).symm
  obtain ⟨d, hd, hh, ho⟩ := h₄
  exact ⟨d, runP_trans (runP_trans (runP_trans h₁ h₂) h₃) hd, hh, ho⟩

theorem validAt (i : ℕ) (x : Word) : ValidAt (flagAt i) x = true := by
  obtain ⟨d, hr, hh, ho⟩ := run_table i x
  apply (valid_iff _ _).mpr
  refine ⟨x.length + 1 + (x.length + 1) + 1 + 1, ?_,
    (check_iff _ _ _ _).mpr ⟨d, ?_, hh, (testAt_iff i x).trans ho⟩⟩
  · rw [deadline, ticks_one]
    omega
  · rw [run_eq_runP]
    exact hr

theorem valid (x : Word) : ValidAt flag x = true := validAt 0 x

end PvsNP.Flag
