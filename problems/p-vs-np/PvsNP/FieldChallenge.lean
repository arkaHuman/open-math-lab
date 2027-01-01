import PvsNP.FieldBound
import PvsNP.CrossInput
import PvsNP.CrossChallenge
import PvsNP.BitObserver

/-!
# A prefix including certified, nonconstant observers

The index bound is a consequence of the particular numbering of
program fields. It restricts which reads can affect subsequent control.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge PairSearch ProgramSound UniformDiagonal

theorem cross_below {j : ℕ} (hj : j < fieldBound) : Crosses ((scheme 0).test j) := by
  change Crosses (dispatch testD j)
  unfold dispatch
  cases h : (Encodable.decode j : Option DCode) with
  | none => exact fun _ _ _ _ _ _ _ => rfl
  | some d => exact cross_input d (field_bound hj h)

theorem field_hit {k : ℕ} (hk : k ≤ fieldBound) (d m : ℕ)
    (hm : sufficient k d ≤ m) : hit k d m = true :=
  hit_cross (fun _ hj => cross_below (hj.trans_le hk)) _ _ hm

theorem field_solved {k : ℕ} (hk : k ≤ fieldBound) : Solved fixed k :=
  solved_cross (fun _ hj => cross_below (hj.trans_le hk))

theorem genuine_observer : ∃ j < fieldBound, Certified (scheme fixed) j ∧
    ∀ x : Word, (scheme fixed).test j x = true ↔ x.head? = some false := by
  refine ⟨Encodable.encode Flag.flag,bit_below,
    (certified_iff ValidAt _).mpr ⟨_,Encodable.encodek Flag.flag, Flag.valid⟩,?_⟩
  intro x
  change dispatch testD (Encodable.encode Flag.flag) x = true ↔ _
  rw [dispatch_encode]
  exact Flag.test_iff x

end PvsNP.Universal.Slice
