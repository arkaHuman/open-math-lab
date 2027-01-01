import PvsNP.FiniteChallenge

/-!
# Converting same-length collisions to increasing-length challenges

At each length we ask for one accepted and one rejected word with a
common vector of certified answers. Among more lengths than possible
vectors, two such pairs have the same vector. The shorter yes input and
longer no input are then a legal challenge. The counting bound uses the
number of certified descriptions, which may be much smaller than k.
-/

namespace PvsNP.FiniteChallenge
open PairSearch

abbrev ValidIndex (e k : ℕ) := {j : Fin k // Certified (scheme e) j}

def profile (e k : ℕ) (x : Word) : ValidIndex e k → Bool :=
  fun j => (scheme e).test j.val x

def Mixed (e k n : ℕ) : Prop :=
  ∃ x y : Word, x.length = n ∧ y.length = n ∧
    x ∈ FixedClocks.language e ∧ y ∉ FixedClocks.language e ∧ profile e k x = profile e k y

theorem solved_of_profile {e k : ℕ} {x y : Word} (hx : x ∈ FixedClocks.language e)
    (hy : y ∉ FixedClocks.language e) (hl : k ≤ x.length) (hlt : x.length < y.length)
    (he : profile e k x = profile e k y) : Solved e k := by
  have hx' : (scheme e).candidate 0 x = true := hx
  have hy' : (scheme e).candidate 0 y = false := (Bool.not_eq_true _).mp hy
  obtain ⟨r,hr⟩ := exists_first (Nat.zero_le k) hx' hy' (decide_eq_true ⟨hl,hlt⟩)
    (fun j hj hc => congrFun he ⟨⟨j,hj⟩,hc⟩)
  exact ⟨r,decide_eq_true hr.1⟩

theorem solved_of_many {e k : ℕ} {ι : Type} [Fintype ι] (len : ι → ℕ)
    (hi : Function.Injective len) (hk : ∀ i, k ≤ len i)
    (hc : 2 ^ Nat.card (ValidIndex e k) < Fintype.card ι)
    (hm : ∀ i, Mixed e k (len i)) : Solved e k := by
  classical
  choose x y hx hy ha hb he using hm
  let f := fun i => profile e k (x i)
  obtain ⟨i,j,hn,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa [Nat.card_eq_fintype_card] using hc)
  rcases lt_or_gt_of_ne (hi.ne hn) with hlt|hlt
  · exact solved_of_profile (ha i) (hb j) (by rw [hx]; exact hk i)
      (by rw [hx,hy]; exact hlt) (h.trans (he j))
  · exact solved_of_profile (ha j) (hb i) (by rw [hx]; exact hk j)
      (by rw [hx,hy]; exact hlt) (h.symm.trans (he i))

theorem solved_of_block {e k b : ℕ} (hb : k ≤ b)
    (hm : ∀ i ≤ 2^k, Mixed e k (b+i)) : Solved e k := by
  classical
  have hk : Nat.card (ValidIndex e k) ≤ k := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective
      (Subtype.val : ValidIndex e k → Fin k) Subtype.val_injective
  exact solved_of_many (fun i : Fin (2^k+1) => b+i.val)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) (fun i => by omega)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hk))
    (fun i => hm i (Nat.le_of_lt_succ i.isLt))

/-- If the challenge fails, only a bounded number of lengths can have
same-length collisions. The bound is on their count, not their sizes. -/
theorem few_mixed {e k : ℕ} (h : ¬ Solved e k) (S : Finset ℕ)
    (hs : ∀ n ∈ S, k ≤ n ∧ Mixed e k n) :
    S.card ≤ 2 ^ Nat.card (ValidIndex e k) := by
  by_contra! hlt
  apply h
  apply solved_of_many (fun n : S => n.val) Subtype.val_injective
  · exact fun n => (hs _ n.property).1
  · simpa using hlt
  · exact fun n => (hs _ n.property).2

end PvsNP.FiniteChallenge
