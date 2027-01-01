import PvsNP.FiniteSlice
import PvsNP.PrefixChallenge

/-!
# Exact first successes of the executable test

A complete opcode has four bits. A shorter program cannot accept.
A single push supplies the first example at payload length four.
For the initial stretch of the raw enumeration all tests are false.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge UniformDiagonal

private theorem short_reject {x : Word} (h : x.length < 4) (w : Word) (a : ℕ) :
    ¬ Runner.verifier.AcceptsInTime x w a := by
  have he : ∃ c : Cfg Runner.verifier.tm,
      run Runner.verifier.tm (Runner.verifier.init x w) 1 = some c ∧ c.l = none ∧
      (c.stk Runner.verifier.tm.k₁).head? = some (Runner.verifier.outEquiv.symm false) := by
    match x with
    | [] => exact ⟨_,rfl,rfl,rfl⟩
    | [b] => cases b <;> exact ⟨_,rfl,rfl,rfl⟩
    | [b,c] => cases b <;> cases c <;> exact ⟨_,rfl,rfl,rfl⟩
    | [b,c,d] => cases b <;> cases c <;> cases d <;> exact ⟨_,rfl,rfl,rfl⟩
    | _::_::_::_::_ => simp at h; omega
  obtain ⟨c,hc,hl,hf⟩ := he
  rintro ⟨n,_,c',hr,hh,ho⟩
  obtain ⟨_,rfl⟩ := halted_unique hc hl hr hh
  exact Bool.false_ne_true (Runner.verifier.outEquiv.symm.injective
    (Option.some.inj (hf.symm.trans ho)))

theorem necessary {k d m : ℕ} (h : hit k d m = true) : 59 ≤ m ∧ 4^d ≤ m := by
  obtain ⟨x,_,_,hd,ht,hx,_⟩ := (hit_iff _ _ _).mp h
  have le : 4 ≤ x.length := by
    by_contra! hs
    have hmem := (label_iff _ _).mp hx
    rw [word,fixed,FixedClocks.at_packed] at hmem
    obtain ⟨w,_,hw⟩ := hmem
    exact short_reject hs w _ hw
  rw [timed_length] at ht
  exact ⟨by nlinarith,(Nat.pow_le_pow_left le d).trans hd⟩

private def pushBit (b : Bool) : Word := encode [.action (.push (some b))]

private theorem push_ok (b : Bool) {m : ℕ} (hm : 59 ≤ m) :
    label m (pushBit b) = true ↔ b = true := by
  have ht : (timed (pushBit b)).length ≤ m := hm
  rw [label_iff,as_padded ht,pushBit,timed_more,accepts_program]
  change (∃ w : Word, w.length ≤ 4 ∧ b = true) ↔ _
  exact ⟨fun ⟨_,_,e⟩ => e,fun h => ⟨[],by simp,h⟩⟩

theorem initial_iff {k d m : ℕ} (hk : k ≤ prefixBound) :
    hit k d m = true ↔ 59 ≤ m ∧ 4^d ≤ m := by
  refine ⟨necessary,fun ⟨hm,hd⟩ => (hit_iff _ _ _).mpr ?_⟩
  refine ⟨pushBit true,pushBit false,rfl,hd,hm,(push_ok true hm).mpr rfl,
    (Bool.not_eq_true _).mp (mt (push_ok false hm).mp Bool.false_ne_true),?_⟩
  intro j
  have hj := j.isLt.trans_le hk
  exact Or.inl ((small_test_false hj _).trans (small_test_false hj _).symm)

theorem initial_hit {k : ℕ} (hk : k ≤ 10^181) : hit k k (max 59 (4^k)) = true :=
  (initial_iff (hk.trans prefixBound_large.le)).mpr ⟨le_max_left _ _,le_max_right _ _⟩

end PvsNP.Universal.Slice
