import PvsNP.SliceDepth

/-!
# Equal-length pairs when observers cannot compare two input blocks

The hypothesis is local to each length. If two diagonal answers match,
the crossed input must retain that answer. This includes every test that
may choose an arbitrary position by length but can only use that bit.
The proof uses all raw answers and needs no certification cutoff.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge

def Crosses (test : Word → Bool) : Prop :=
  ∀ u v x y : Word, u.length = v.length → x.length = y.length →
    test (u ++ x) = test (v ++ y) → test (u ++ x) = test (u ++ y)

def width (k : ℕ) := 12*(k+1)+4

def sufficient (k d : ℕ) :=
  max ((width k)^d) ((width k+3)^2 + width k + width k + 2)

theorem hit_cross {k : ℕ} (hc : ∀ j < k, Crosses ((scheme 0).test j))
    (d m : ℕ) (hm : sufficient k d ≤ m) : hit k d m = true := by
  obtain ⟨left,right,hl,hr,he⟩ := equality_payloads (k+1)
  have len (u v : Bits (k+1)) : (left u ++ right v).length = width k := by
    rw [List.length_append,hl,hr,width]
    omega
  let z := List.replicate (clock m (width k)) true ++ [false] ++
    List.replicate (width k) true ++ [false]
  have hw (u v : Bits (k+1)) : word m (left u ++ right v) = (z ++ left u) ++ right v := by
    rw [word,len,List.append_assoc]
    rfl
  let f := fun x : Bits (k+1) => fun j : Fin k => (scheme 0).test j (word m (left x ++ right x))
  obtain ⟨u,v,huv,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨hd,ht⟩ := max_le_iff.mp hm
  have ha : 3*(k+1)+2 ≤ clock m (width k) := by
    have : 3*(k+1)+2 ≤ (width k+3)^2 := by unfold width; nlinarith
    unfold clock
    omega
  have val (a b : Bits (k+1)) : label m (left a ++ right b) = true ↔ a = b := by
    rw [label_iff,word,len,fixed,FixedClocks.at_packed]
    exact ⟨fun ⟨w,_,hw⟩ => (he a b w _ ha).mp hw,fun hab =>
      ⟨[],Nat.zero_le _,(he a b [] _ ha).mpr hab⟩⟩
  refine (hit_iff _ _ _).mpr ⟨left u ++ right u,left u ++ right v,by rw [len,len],
    by rw [len]; exact hd, by rw [timed_length,len]; exact ht,
    (val _ _).mpr rfl,(Bool.not_eq_true _).mp (mt (val _ _).mp huv),?_⟩
  intro j
  left
  have e : (scheme 0).test j (word m (left u ++ right u)) =
      (scheme 0).test j (word m (left v ++ right v)) := congrFun hf j
  rw [hw,hw] at e ⊢
  exact hc j j.isLt _ _ _ _ (by simp only [List.length_append,hl]) (by rw [hr,hr]) e

theorem solved_cross {k : ℕ} (hc : ∀ j < k, Crosses ((scheme 0).test j)) :
    Solved fixed k := by
  apply solved_at_window (b := k+sufficient k k) (by omega)
  exact fun i _ => hit_cross hc k _ (by omega)

end PvsNP.Universal.Slice
