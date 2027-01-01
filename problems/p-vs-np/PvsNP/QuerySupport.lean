import PvsNP.PositiveDepth
import PvsNP.TotalCross
import PvsNP.CrossCharacter
import PvsNP.AlternatingTape
import PvsNP.QueryChange

/-!
# How many positions in the search questions matter?

After fixing the tape, let S be a set of positions determining the
replies on its extension queries. The set can depend on the tape.
Writing a pair of different bits requires a change at some position
of S. Disjoint pairs of consecutive replies use disjoint locations.
An alternating target of length 2n therefore needs at least n positions.
-/

namespace PvsNP.Universal.Positive
open Advice UniformDiagonal FiniteChallenge Slice

/-- Only queries about this input, on the specified domain of partial
suffixes, need to be determined by the coordinates in S. -/
def Reads (f : Word → Bool) (x : Word) (S : Finset ℕ) : Prop :=
  ∀ p q : Word, p.length ≤ x.length → q.length ≤ x.length →
    (∀ i ∈ S, (query x p)[i]? = (query x q)[i]?) → f (query x p) = f (query x q)

private theorem strip_prefix (f : Word → Bool) (x : Word) {n : ℕ} (hn : 0 < n)
    (r : ℕ) (h : (strip (replySuffix f x r)).take (2*n) = alternating n) :
    ∃ s ≤ r, (replySuffix f x s).take (2*n) = alternating n := by
  induction r with
  | zero =>
    have e := congrArg List.length h
    rw [alternating_length] at e
    rw [List.length_take] at e
    change min (2*n) 0 = 2*n at e
    omega
  | succ r ih =>
    simp only [replySuffix] at h
    cases e : f (query x (replySuffix f x r)) with
    | false =>
      rw [e] at h
      obtain ⟨s,hs,he⟩ := ih h
      exact ⟨s,by omega,he⟩
    | true =>
      rw [e] at h
      exact ⟨r,by omega,h⟩

private theorem changed (f : Word → Bool) (x : Word) (S : Finset ℕ) (h : Reads f x S)
    (p : Word) (hp : p.length < x.length)
    (he : f (query x (f (query x p) :: p)) ≠ f (query x p)) :
    ∃ i ∈ S, 2*(x.length-p.length) ≤ i ∧ i ≤ 2*(x.length-p.length)+2 := by
  have hn : ∃ i ∈ S, (query x p)[i]? ≠ (query x (f (query x p) :: p))[i]? := by
    by_contra! hbad
    exact he (h _ _ hp.le (by simp; omega) hbad).symm
  obtain ⟨i,hi,hu⟩ := hn
  have e := changed_position _ _ _ hp i hu
  exact ⟨i,hi,by omega,by omega⟩

private theorem used (f : Word → Bool) (x : Word) (S : Finset ℕ) (h : Reads f x S)
    (n r : ℕ) (hr : r ≤ x.length+1)
    (he : (replySuffix f x r).take (2*n) = alternating n) :
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = n ∧ ∀ i ∈ U, 2*(x.length+2-r) ≤ i := by
  induction n generalizing r with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    have len := congrArg List.length he
    rw [List.length_take,replySuffix_length,alternating_length] at len
    obtain ⟨t,rfl⟩ : ∃ t, r = t+2 := ⟨r-2,by omega⟩
    let p := replySuffix f x t
    have hp : p.length = t := replySuffix_length f x t
    rw [show 2*(n+1) = (2*n+1)+1 by omega] at he
    simp only [replySuffix,List.take_succ_cons,alternating,List.cons.injEq] at he
    obtain ⟨hb,hc,ht⟩ := he
    obtain ⟨i,hi,hl,hu⟩ := changed f x S h p (by omega)
      (by unfold p; rw [hb,hc]; decide)
    obtain ⟨U,hU,hcard,hmin⟩ := ih t (by omega) ht
    have fresh : i ∉ U := fun hi' => by have := hmin i hi'; omega
    refine ⟨insert i U,Finset.insert_subset hi hU,by rw [Finset.card_insert_of_notMem fresh,hcard],?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hm
    · omega
    · have := hmin j hm
      omega

theorem support_lower (f : Word → Bool) (x : Word) (S : Finset ℕ) (h : Reads f x S)
    (n : ℕ) (he : (Advice.seek f x).take (2*n) = alternating n) : n ≤ S.card := by
  by_cases hn : 0 < n
  · obtain ⟨r,hr,he'⟩ := strip_prefix f x hn (x.length+1) he
    obtain ⟨U,hU,hcard,_⟩ := used f x S h n r hr he'
    exact hcard ▸ Finset.card_le_card hU
  · omega

/-- The same tape works for every reply rule meeting the position
bound. There is no restriction on how many such rules are tested. -/
theorem against_sparse (n : ℕ) :
    ∃ t : List Op, t.length = 12*n+1 ∧ result t (alternating n) = true ∧
      ∀ f : Word → Bool, ∀ S : Finset ℕ, Reads f (input (encode t)) S →
        S.card < n → result t (Advice.seek f (input (encode t))) = false := by
  obtain ⟨t,ht,ht'⟩ := alternating_tape n
  refine ⟨t,ht,(ht' _).mpr (List.take_of_length_le (alternating_length n).le),?_⟩
  intro f S hS hs
  exact (Bool.not_eq_true _).mp fun hw =>
    hs.not_ge (support_lower f _ S hS n ((ht' _).mp hw))

theorem reads_cross {f : Word → Bool} (h : Crosses f) (x : Word) :
    ∃ i : ℕ, Reads f x {i} := by
  obtain ⟨i,hi⟩ := (cross_iff f).mp h (3*x.length+4)
  refine ⟨i,fun p q hp hq he => hi _ _ (query_length x p (by omega))
    (query_length x q (by omega)) (he i (Finset.mem_singleton_self _))⟩

def initialBound := 2 * Nat.pair fieldBound 0

theorem reply_cross {j : ℕ} (hj : j < initialBound) : Crosses (reply j) := by
  by_cases he : j%2 = 0
  · apply (cross_iff _).mpr
    exact fun _ => ⟨j/2,fun x y _ _ h => by simp only [reply,he,ite_true,h]⟩
  · have h : j/2 < Nat.pair fieldBound 0 := by unfold initialBound at hj; omega
    rw [show reply j = TotalTest.answer (j/2) by funext x; simp [reply,he]]
    exact TotalTest.cross_below_pair h

/-- The ordinary test, with the actual enumeration of reply functions,
has certificates in this whole initial range. Every accepting witness
of our example is forced to begin with the alternating prefix. -/
theorem initial {k n : ℕ} (hk : k ≤ initialBound) (hn : 2 ≤ n) (hl : k ≤ 12*n+1) :
    ∃ t : List Op, t.length = 12*n+1 ∧ miss k t (alternating n) = true := by
  obtain ⟨t,ht,hw,hr⟩ := against_sparse n
  refine ⟨t,ht,(miss_iff _ _ _).mpr ⟨by omega,by rw [alternating_length]; omega,hw,?_⟩⟩
  intro j hj
  obtain ⟨i,hi⟩ := reads_cross (reply_cross (hj.trans_le hk)) (input (encode t))
  exact hr _ _ hi (by rw [Finset.card_singleton]; omega)

end PvsNP.Universal.Positive
