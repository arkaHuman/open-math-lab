import PvsNP.BoundedPositive
import PvsNP.FreeWitness
import PvsNP.FlagReply

/-!
# A bounded score that can imitate the unrestricted search

Limit the certificate's witness to four bits. The resulting score
must eventually be constant, since a fixed polynomial-time list
can test all 31 words of length at most four. Nonetheless a tape
checking just four alternating bits succeeds against every one-bit
reply. Leading pops leave the empty work stack unchanged and let the
same example occupy all lengths from 25 onward.
-/

namespace PvsNP.Universal.Positive
open Advice Polynomial

def shortSuccess (k N : ℕ) : Bool :=
  decide (k ≤ N) && anyList instructions N fun t =>
    decide (k ≤ t.length) && anyList [true,false] 4 (miss k t)

theorem short_iff (k N : ℕ) : shortSuccess k N = true ↔
    ∃ (t : List Op) (w : Word), t.length ≤ N ∧ w.length ≤ 4 ∧ miss k t w = true := by
  have bits : ∀ a : Bool, a ∈ [true,false] := by decide
  simp only [shortSuccess,Bool.and_eq_true,decide_eq_true_eq,anyList_iff complete_ops,anyList_iff bits]
  constructor
  · rintro ⟨_,t,ht,_,w,hw,h⟩
    exact ⟨t,w,ht,hw,h⟩
  · rintro ⟨t,w,ht,hw,h⟩
    have hk := ((miss_iff _ _ _).mp h).1
    exact ⟨hk.trans ht,t,ht,hk,w,hw,h⟩

def shortHigh (N : ℕ) := Nat.findGreatest (fun k => shortSuccess k N = true) N

private theorem short_spec {N : ℕ} (hp : 0 < shortHigh N) :
    shortSuccess (shortHigh N) N = true :=
  (Nat.findGreatest_eq_iff (P := fun j => shortSuccess j N = true)
    (k := N) (m := shortHigh N) |>.mp rfl).2.1 hp.ne'

theorem short_le_high (N : ℕ) : shortHigh N ≤ high N := by
  rcases Nat.eq_zero_or_pos (shortHigh N) with h | h
  · omega
  obtain ⟨t,w,ht,_,hm⟩ := (short_iff _ _).mp (short_spec h)
  exact (le_high h).mpr ((success_iff _ _).mpr ⟨t,w,ht,hm⟩)

theorem shortHigh_mono : Monotone shortHigh := by
  intro N M h
  rcases Nat.eq_zero_or_pos (shortHigh N) with hp | hp
  · omega
  obtain ⟨t,w,ht,hw,hm⟩ := (short_iff _ _).mp (short_spec hp)
  apply Nat.le_findGreatest (P := fun j => shortSuccess j M = true)
    (((short_le_high N).trans (high_le N)).trans h)
  exact (short_iff _ _).mpr ⟨t,w,ht.trans h,hw,hm⟩

theorem short_bound : ∃ K, ∀ N, shortHigh N ≤ K := by
  obtain ⟨f,hf,hcode⟩ := unary_decode
  obtain ⟨K,hK⟩ := eventually_misses_list hf (C 32)
  refine ⟨K,fun N => ?_⟩
  by_contra! h
  obtain ⟨t,w,_,hw,hm⟩ := (short_iff _ _).mp (short_spec (lt_of_le_of_lt (Nat.zero_le _) h))
  obtain ⟨i,hi,he⟩ := hcode w
  have hl : i ≤ (C 32 : Polynomial ℕ).eval (encode t).length := by
    rw [eval_C]
    exact hi.le.trans (Nat.pow_le_pow_right (by decide) (show w.length+1 ≤ 5 by omega))
  have hn := hK _ h.le t w hm i hl
  rw [he] at hn
  exact Bool.false_ne_true (hn.symm.trans ((miss_iff _ _ _).mp hm).2.2.1)

theorem short_stable : ∃ K N : ℕ, ∀ m ≥ N, shortHigh m = K := by
  classical
  obtain ⟨B,hB⟩ := short_bound
  let P := fun k => ∃ N, shortHigh N = k
  let K := Nat.findGreatest P B
  obtain ⟨N,hN⟩ : P K := Nat.findGreatest_spec (P := P) (hB 0) ⟨0,rfl⟩
  exact ⟨K,N,fun m hm => le_antisymm
    (Nat.le_findGreatest (P := P) (hB m) ⟨m,rfl⟩)
    (hN.ge.trans (shortHigh_mono hm))⟩

def stretch (a : ℕ) (t : List Op) := List.replicate a (Op.action .pop) ++ t

theorem result_stretch (a : ℕ) (t : List Op) (w : Word) :
    result (stretch a t) w = result t w := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [stretch,List.replicate_succ,List.cons_append]
    exact ih

theorem stretch_length (a : ℕ) (t : List Op) : (stretch a t).length = a + t.length := by
  simp [stretch]

theorem four_bits {N : ℕ} (hl : 25 ≤ N) (hu : N ≤ initialBound) :
    shortSuccess N N = true := by
  obtain ⟨u,hlen,hw⟩ := alternating_tape 2
  let t := stretch (N-25) u
  have ht : t.length = N := by rw [show t = stretch _ u from rfl,stretch_length]; omega
  refine (short_iff _ _).mpr ⟨t,alternating 2,ht.le,(alternating_length 2).le,
    (miss_iff _ _ _).mpr ⟨ht.ge,by rw [alternating_length]; omega,?_,?_⟩⟩
  · rw [show t = stretch _ u from rfl,result_stretch,hw]
    exact List.take_of_length_le (alternating_length 2).le
  · intro j hj
    obtain ⟨i,hi⟩ := reads_cross (reply_cross (hj.trans_le hu)) (input (encode t))
    apply (Bool.not_eq_true _).mp
    intro ha
    have hgood : result u (guess j (encode t)) = true := (result_stretch _ _ _).symm.trans ha
    have hc := support_lower _ _ _ hi 2 ((hw _).mp hgood)
    rw [Finset.card_singleton] at hc
    omega

set_option exponentiation.threshold 4000 in
theorem initialBound_large : 10^3908 < initialBound := by decide

private theorem missing : ∀ i : Fin 13, (Encodable.decode i.val : Option TotalTest.Code) = none := by
  decide +kernel

private theorem one_bit {N : ℕ} (hp : 0 < N) (hs : N < 25) :
    shortSuccess N N = true := by
  let t := stretch (N-1) [.action .guess]
  have ht : t.length = N := by simp only [t,stretch_length,List.length_cons,List.length_nil]; omega
  refine (short_iff _ _).mpr ⟨t,[true],ht.le,by decide,(miss_iff _ _ _).mpr
    ⟨ht.ge,by rw [ht]; exact hp,?_,?_⟩⟩
  · unfold t
    rw [result_stretch]
    rfl
  intro j hj
  let x := input (encode t)
  have ne : (guess j (encode t)).head? ≠ some true := by
    by_cases he : j % 2 = 0
    · have h : j/2 < 2*(x.length+1) := by
        simp only [x,input,Padding.length_pack,length_encode,ht]
        omega
      have er : reply j = fun z : Word => decide (z[j/2]? = some false) := by
        funext z
        simp [reply,he]
      rw [guess,er]
      exact no_true_first _ _ h
    · have er : reply j = fun _ => false := by
        funext z
        have hd : (Encodable.decode (j/2) : Option TotalTest.Code) = none :=
          missing ⟨j/2,by omega⟩
        simp only [reply,he,ite_false,TotalTest.answer,hd,Option.map_none,Option.getD_none]
      rw [guess,er,seek_false]
      decide
  have no (w : Word) (h : w.head? ≠ some true) : result t w = false := by
    unfold t
    rw [result_stretch]
    rcases w with (_ | ⟨(_|_),w⟩) <;> first | rfl | exact (h rfl).elim
  exact no _ ne

/-- Exact agreement through the initial index bound, including the
empty tape bound. At N=0 both scores are zero by convention. -/
theorem initial_scores {N : ℕ} (hu : N ≤ initialBound) : shortHigh N = N ∧ high N = N := by
  have h1 := short_le_high N
  have h2 := high_le N
  rcases Nat.eq_zero_or_pos N with rfl|hp
  · omega
  have hs : shortSuccess N N = true := by
    rcases le_or_gt 25 N with hl|hl
    · exact four_bits hl hu
    · exact one_bit hp hl
  have h3 : N ≤ shortHigh N := Nat.le_findGreatest (P := fun j => shortSuccess j N = true) le_rfl hs
  omega

/-- An unbounded lead over this explicit bounded comparison sequence
is equivalent to the fixed-program goal. -/
theorem lead_iff :
    (∀ k, FiniteChallenge.Solved fixed k) ↔ ∀ c : ℕ, ∃ N, shortHigh N + c < high N := by
  refine every_depth_iff.trans (high_iff.symm.trans ?_)
  obtain ⟨K,hK⟩ := short_bound
  constructor
  · intro h c
    obtain ⟨N,hN⟩ := h (K+c)
    exact ⟨N,lt_of_le_of_lt (Nat.add_le_add_right (hK N) c) hN⟩
  · intro h c
    obtain ⟨N,hN⟩ := h c
    exact ⟨N,by omega⟩

end PvsNP.Universal.Positive
