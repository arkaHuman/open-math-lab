import PvsNP.CircuitSupport

/-!
# Two circuits for a four-bit truth table

Lean verifies the two upper bounds for all sixteen inputs. The separate
exhaustive C++ search for a deterministic lower bound is not imported as
a theorem here. The least significant bit of an index is input zero.
-/

namespace PvsNP.Projection.FourBits
open Simulation

def withWitness : Circuit (4+1) 8 :=
  ![(0,4), (1,5), (2,6), (1,7), (3,7), (0,8), (6,10), (9,11)]

def deterministic : Circuit 4 9 :=
  ![(0,0), (1,2), (1,4), (1,5), (2,5), (0,7), (3,8), (6,9), (10,11)]

def index (x : Bits 4) : ℕ :=
  (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat

def target (x : Bits 4) := (0xdf19 : ℕ).testBit (index x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_table : ∀ a b c d : Bool, let x : Bits 4 := ![a,b,c,d]
    deterministic.eval x = target x ∧
    (withWitness.eval (Fin.append x ![false]) || withWitness.eval (Fin.append x ![true])) =
      target x := by
  decide +kernel

theorem table (x : Bits 4) :
    deterministic.eval x = target x ∧ (accepts withWitness x ↔ target x = true) := by
  have hx : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  have h := check_table (x 0) (x 1) (x 2) (x 3)
  dsimp only at h
  rw [hx] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2, Bool.or_eq_true]
  constructor
  · rintro ⟨w, hw⟩
    have hw' : ![w 0] = w := by funext i; fin_cases i; rfl
    rw [← hw'] at hw
    cases h0 : w 0
    · exact Or.inl (by simpa only [h0] using hw)
    · exact Or.inr (by simpa only [h0] using hw)
  · rintro (h0|h1)
    · exact ⟨![false], h0⟩
    · exact ⟨![true], h1⟩

theorem same_function (x : Bits 4) : accepts withWitness x ↔ deterministic.eval x = true := by
  rw [(table x).1, (table x).2]

end PvsNP.Projection.FourBits
