import PvsNP.PeriodicLimit
import PvsNP.CubeMixed
import PvsNP.GuessComplete

/-!
# Leaving a freely chosen part of the witness

An alternating prefix defeats all rules reading too few positions. The
remaining bits can vary independently at exactly the same tape length.
Another k searches that each have only a bounded number of possible
outputs at this length cannot together account for all the witnesses.
This covers, in particular, any fixed finite list of regular replies,
including a rule that can generate the alternating prefix alone.

The chosen positive witness is exactly the tape's reversed list of guard
bits. One polynomial-time proposal recovers it for every member of the
family, placing an upper bound on the depths these examples can reach.
-/

namespace PvsNP.Universal.Positive
open Advice

def tries (f : Word → Bool) (t : List Op) := Advice.seek f (input (encode t))

/-- One possible summary per search. Equal summaries on tapes of
this length must imply equal proposed witnesses. -/
def SmallRange (f : Word → Bool) (m s : ℕ) : Prop :=
  ∃ key : List Op → Fin s,
    ∀ t u, List.length t = m → List.length u = m → key t = key u →
      tries f t = tries f u

/-- All tapes in the family have exactly the same length. They force
a prefix made of r alternating pairs followed by 2n independent bits. -/
theorem free_witness (k n r : ℕ) (f : Fin k → Word → Bool) (sizes : Fin k → ℕ)
    (hc : ∑ j, sizes j < 2^(2*n))
    (hr : ∀ j, SmallRange (f j) (12*(r+n)+1) (sizes j)) :
    ∃ (t : List Op) (w : Word), t.length = 12*(r+n)+1 ∧ w.length = 2*(r+n) ∧
      (t.filterMap guardBit).reverse = w ∧ result t w = true ∧
      (∀ j, result t (tries (f j) t) = false) ∧
      ∀ g : Word → Bool, ∀ S : Finset ℕ, Reads g (input (encode t)) S → S.card < r →
        result t (tries g t) = false := by
  classical
  let W := fun x : Bits (2*n) => alternating r ++ List.ofFn x
  have wl (x) : (W x).length = 2*(r+n) := by simp [W]; omega
  choose tape ht he hg using fun x => prefix_tape' (r+n) (W x) (wl x)
  choose key hk using hr
  have hmiss : ∃ x, ∀ j, result (tape x) (tries (f j) (tape x)) = false := by
    by_contra! all
    choose j hj using all
    let name := fun x => (⟨j x,key (j x) (tape x)⟩ : Σ i, Fin (sizes i))
    have unique : Function.Injective name := by
      intro x y eq
      have je : j x = j y := congrArg Sigma.fst eq
      have ke : key (j y) (tape x) = key (j y) (tape y) := by
        unfold name at eq
        rw [je] at eq
        exact eq_of_heq (Sigma.mk.inj eq).2
      have hx : (tries (f (j x)) (tape x)).take (2*(r+n)) = W x :=
        (he x _).mp (by simpa using hj x)
      have hy : (tries (f (j y)) (tape y)).take (2*(r+n)) = W y :=
        (he y _).mp (by simpa using hj y)
      rw [je,hk (j y) _ _ (ht x) (ht y) ke,hy] at hx
      exact List.ofFn_injective (List.append_cancel_left hx.symm)
    have le := Fintype.card_le_of_injective name unique
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_sigma] at le
    exact hc.not_ge le
  obtain ⟨x,hx⟩ := hmiss
  refine ⟨tape x,W x,ht x,wl x,hg x,(he x _).mpr (List.take_of_length_le (wl x).le),hx,?_⟩
  intro g S hS hsmall
  apply (Bool.not_eq_true _).mp
  intro hw
  have h := congrArg (List.take (2*r)) ((he x _).mp hw)
  rw [List.take_take,min_eq_left (by omega : 2*r ≤ 2*(r+n))] at h
  have e : (W x).take (2*r) = alternating r := by
    unfold W
    rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  exact hsmall.not_ge (support_lower g _ S hS r (h.trans e))

private theorem tries_congr {T : Type} (key : Word → T) (hc : Cube.Compatible key)
    (f : Word → Bool) (hf : ∀ x y, key x = key y → f x = f y)
    (t u : List Op) (ht : t.length = u.length)
    (hk : key (input (encode t)) = key (input (encode u))) :
    tries f t = tries f u := by
  have hl : (input (encode t)).length = (input (encode u)).length := by
    simp only [input,Padding.length_pack,length_encode,ht]
  refine seek_agree f _ _ hl (fun p _ => hf _ _ ?_)
  unfold query joinWords
  rw [hl]
  simp only [← List.append_assoc]
  exact hc rfl hk

theorem regular_range (k : ℕ) (f : Fin k → Word → Bool)
    (hf : ∀ j, Language.IsRegular {x | f j x = true}) :
    ∃ s : ℕ, ∀ m j, SmallRange (f j) m s := by
  obtain ⟨T,hT,key,hc,ha⟩ := Cube.regular_summary f hf
  refine ⟨Fintype.card T,fun m j =>
    ⟨fun t => Fintype.equivFin T (key (input (encode t))),?_⟩⟩
  intro t u ht hu he
  exact tries_congr key hc _ (fun _ _ h => ha _ _ h j) t u (ht.trans hu.symm)
    ((Fintype.equivFin T).injective he)

theorem regular_and_sparse_guard (k : ℕ) (f : Fin k → Word → Bool)
    (hf : ∀ j, Language.IsRegular {x | f j x = true}) (r b : ℕ) :
    ∃ (t : List Op) (w : Word), max k b ≤ t.length ∧ w.length ≤ t.length ∧
      (t.filterMap guardBit).reverse = w ∧ result t w = true ∧
      (∀ j, result t (tries (f j) t) = false) ∧
      ∀ g : Word → Bool, ∀ S : Finset ℕ, Reads g (input (encode t)) S → S.card < r →
        result t (tries g t) = false := by
  obtain ⟨s,hs⟩ := regular_range k f hf
  let n := k*s+k+b
  have hc : ∑ _j : Fin k, s < 2^(2*n) := by
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact lt_of_le_of_lt (by unfold n; omega : k*s ≤ 2*n) Nat.lt_two_pow_self
  obtain ⟨t,w,ht,hw,hg,ha,h1,h2⟩ := free_witness k n r f _ hc (hs _)
  exact ⟨t,w,by unfold n at ht; omega,by omega,hg,ha,h1,h2⟩

theorem regular_and_sparse (k : ℕ) (f : Fin k → Word → Bool)
    (hf : ∀ j, Language.IsRegular {x | f j x = true}) (r b : ℕ) :
    ∃ (t : List Op) (w : Word), max k b ≤ t.length ∧ w.length ≤ t.length ∧
      result t w = true ∧ (∀ j, result t (tries (f j) t) = false) ∧
      ∀ g : Word → Bool, ∀ S : Finset ℕ, Reads g (input (encode t)) S → S.card < r →
        result t (tries g t) = false := by
  obtain ⟨t,w,ht,hw,_,ha,h1,h2⟩ := regular_and_sparse_guard k f hf r b
  exact ⟨t,w,ht,hw,ha,h1,h2⟩

/-- A single enumerated reply rule returns the exact guard sequence.
The length cap in the proposal representation never truncates it. -/
theorem guard_index :
    ∃ j, ∀ t : List Op, guess j (encode t) = (t.filterMap guardBit).reverse := by
  obtain ⟨f,hf,he⟩ := extract_ops guardBit
  obtain ⟨j,hj⟩ := represents hf
  refine ⟨j, fun t => ?_⟩
  rw [hj, he, List.take_of_length_le]
  rw [List.length_reverse, length_encode]
  exact (List.length_filterMap_le guardBit t).trans (by omega)

/-- Whenever the displayed guard witness succeeds, no choice of a
different witness for the same tape can yield a sufficiently deep miss. -/
theorem free_witness_limit :
    ∃ K, ∀ k ≥ K, ∀ (t : List Op) (w : Word),
      (t.filterMap guardBit).reverse = w → result t w = true →
      ∀ u : Word, miss k t u = false := by
  obtain ⟨j,hj⟩ := guard_index
  refine ⟨j+1,fun k hk t w hg hw u => (Bool.not_eq_true _).mp fun hm => ?_⟩
  have hf := ((miss_iff k t u).mp hm).2.2.2 j hk
  rw [hj,hg,hw] at hf
  exact Bool.false_ne_true hf.symm

end PvsNP.Universal.Positive
