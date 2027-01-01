import PvsNP.SliceWindow
import PvsNP.SliceBarrier

/-!
# The highest successful depth at one length

This score is a total computation with no program index to choose.
Separation is equivalent to its unboundedness. If unbounded, the score
exceeds every fixed threshold on arbitrarily late polynomial intervals.
The length bound limits how rapidly it could ever grow.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge

theorem weaker {j k m : ℕ} (hj : j ≤ k) (hk : hit k k m = true) :
    hit j j m = true := by
  obtain ⟨x,y,he,hs,ht,hx,hy,h⟩ := (hit_iff _ _ _).mp hk
  refine (hit_iff _ _ _).mpr ⟨x,y,he,?_,ht,hx,hy,fun i => h ⟨i.val,by omega⟩⟩
  have hpos : 0 < x.length := by
    by_contra! hzero
    have e : x = y := by
      rw [List.length_eq_zero_iff.mp (by omega : x.length = 0),
        List.length_eq_zero_iff.mp (by omega : y.length = 0)]
    exact Bool.false_ne_true (hy.symm.trans (e ▸ hx))
  exact (Nat.pow_le_pow_right hpos hj).trans hs

/-- The maximum is zero when there are no positive successes. -/
def depth (m : ℕ) : ℕ :=
  Nat.findGreatest (fun k => hit k k m = true) (Nat.log 4 m)

theorem le_depth {k m : ℕ} (hk : 0 < k) : k ≤ depth m ↔ hit k k m = true := by
  constructor
  · intro h
    have hi : depth m ≠ 0 := by omega
    have he : hit (depth m) (depth m) m = true :=
      (Nat.findGreatest_eq_iff (P := fun j => hit j j m = true)
        (k := Nat.log 4 m) (m := depth m) |>.mp rfl).2.1 hi
    exact weaker h he
  · intro h
    obtain ⟨hm,hle⟩ := necessary h
    exact Nat.le_findGreatest ((Nat.le_log_iff_pow_le (by decide) (by omega : m ≠ 0)).mpr hle) h

theorem depth_iff :
    (∀ K : ℕ, ∃ m, K < depth m) ↔ PNeNP := by
  constructor
  · intro h
    apply one_length_iff.mp
    intro k
    obtain ⟨m,hm⟩ := h k
    exact ⟨m,weaker (Nat.le_succ _) ((le_depth (Nat.succ_pos k)).mp hm)⟩
  · intro h K
    obtain ⟨m,hm⟩ := one_length_iff.mpr h (K+1)
    exact ⟨m,(le_depth (Nat.succ_pos K)).mpr hm⟩

theorem depth_windows (h : PNeNP) (K b : ℕ) (p : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n → K < depth m := by
  obtain ⟨n,hn,hw⟩ := long_windows h (K+1) (K+1) b p
  exact ⟨n,hn,fun m hm hp => (le_depth (Nat.succ_pos K)).mpr (hw m hm hp)⟩

theorem bounded_iff_equal :
    (∃ K, ∀ m, depth m ≤ K) ↔ P = NP := by
  rw [← not_iff_not]
  change (¬ ∃ K, ∀ m, depth m ≤ K) ↔ PNeNP
  push Not
  exact depth_iff

/-- A direct bridge from the computable predicate to the original
challenge for the single fixed code. -/
theorem fixed_iff :
    (∀ k, Solved fixed k) ↔ ∀ k, ∃ m, hit k k m = true :=
  every_depth_iff.trans one_length_iff.symm

theorem solved_at_window {k b : ℕ} (hb : k ≤ b)
    (hw : ∀ i ≤ 2^k, hit k k (b+i) = true) : Solved fixed k :=
  solved_of_block hb fun i hi => mixed (hw i hi)

theorem depth_bound (c : ℕ) :
    ∃ K, ∀ m, K ≤ depth m →
      (c * depth m * Nat.log 2 (depth m)) ^ depth m ≤ m := by
  obtain ⟨K,hK⟩ := length_floor c
  exact ⟨K+1,fun m hm => hK _ (by omega) m ((le_depth (by omega)).mp le_rfl)⟩

end PvsNP.Universal.Slice
