import Mathlib
import PvsNP.Gates
import PvsNP.ShannonUpper
import PvsNP.Khrapchenko

/-!
# Symmetric functions have linear-size circuits
-/

namespace PvsNP.SymmetricUpper

open PvsNP.Gates PvsNP.ShannonUpper

variable {ι : Type}

/-! ## Part 1: half adder and full adder -/

theorem AvailS.ins {F : Set (BFun ι)} {f : BFun ι} (h : AvailS F f) (g : BFun ι) :
    AvailS (insert g F) f :=
  availS_mono h (Set.subset_insert _ _)

theorem availS_self (F : Set (BFun ι)) (g : BFun ι) : AvailS (insert g F) g :=
  Or.inl (Set.mem_insert _ _)

/-- **Half adder**, five NAND gates: two bits `a, b` become a sum bit `u` and a carry bit `v`
with `a + b = u + 2 * v`. -/
theorem reach_halfAdder {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a b : BFun ι}
    (ha : AvailS F a) (hb : AvailS F b) :
    ∃ (u v : BFun ι) (F' : Set (BFun ι)), Reach (s + 5) F' ∧ F ⊆ F' ∧ u ∈ F' ∧ v ∈ F' ∧
      (∀ x, u x = (a x ^^ b x)) ∧ (∀ x, v x = (a x && b x)) ∧
      ∀ x, (a x).toNat + (b x).toNat = (u x).toNat + 2 * (v x).toNat := by
  have h1 := h.gate ha hb
  have h2 := h1.gate (ha.ins _) (availS_self _ _)
  have h3 := h2.gate ((hb.ins _).ins _) ((availS_self _ _).ins _)
  have h4 := h3.gate ((availS_self _ _).ins _) (availS_self _ _)
  have h5 := h4.gate ((((availS_self _ _).ins _).ins _).ins _)
    ((((availS_self _ _).ins _).ins _).ins _)
  refine ⟨_, _, _, h5, fun y hy => by simp [hy], by simp, by simp, fun x => ?_, fun x => ?_,
    fun x => ?_⟩ <;>
  · simp only [nand]
    cases a x <;> cases b x <;> rfl

/-- **Full adder**, nine NAND gates: three bits `a, b, c` become a sum bit `u` and a carry bit
`v` with `a + b + c = u + 2 * v`. -/
theorem reach_fullAdder {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a b c : BFun ι}
    (ha : AvailS F a) (hb : AvailS F b) (hc : AvailS F c) :
    ∃ (u v : BFun ι) (F' : Set (BFun ι)), Reach (s + 9) F' ∧ F ⊆ F' ∧ u ∈ F' ∧ v ∈ F' ∧
      (∀ x, u x = (a x ^^ b x ^^ c x)) ∧
      (∀ x, v x = (a x && b x || a x && c x || b x && c x)) ∧
      ∀ x, (a x).toNat + (b x).toNat + (c x).toNat = (u x).toNat + 2 * (v x).toNat := by
  -- t1 = nand a b
  have h1 := h.gate ha hb
  -- t2 = nand a t1
  have h2 := h1.gate (ha.ins _) (availS_self _ _)
  -- t3 = nand b t1
  have h3 := h2.gate ((hb.ins _).ins _) ((availS_self _ _).ins _)
  -- s1 = nand t2 t3  (= a xor b)
  have h4 := h3.gate ((availS_self _ _).ins _) (availS_self _ _)
  -- t4 = nand s1 c
  have h5 := h4.gate (availS_self _ _) ((((hc.ins _).ins _).ins _).ins _)
  -- t5 = nand s1 t4
  have h6 := h5.gate ((availS_self _ _).ins _) (availS_self _ _)
  -- t6 = nand c t4
  have h7 := h6.gate ((((((hc.ins _).ins _).ins _).ins _).ins _).ins _)
    ((availS_self _ _).ins _)
  -- u = nand t5 t6
  have h8 := h7.gate ((availS_self _ _).ins _) (availS_self _ _)
  -- v = nand t1 t4
  have h9 := h8.gate (((((((availS_self _ _).ins _).ins _).ins _).ins _).ins _).ins _)
    ((((availS_self _ _).ins _).ins _).ins _)
  refine ⟨_, _, _, h9, fun y hy => by simp [hy], by simp, by simp, fun x => ?_, fun x => ?_,
    fun x => ?_⟩ <;>
  · simp only [nand]
    cases a x <;> cases b x <;> cases c x <;> rfl

end PvsNP.SymmetricUpper
