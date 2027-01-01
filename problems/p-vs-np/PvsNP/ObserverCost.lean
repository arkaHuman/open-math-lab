import PvsNP.Comm
import PvsNP.PatternCollision
import PvsNP.UniversalRegular
import PvsNP.PrefixChallenge

/-!
# Communication needed to block the fixed program

A protocol may depend on the input length. It sees a left and a right
word, and must return the observer's answer on their concatenation.
If the total communication cost of all certified observers is sublinear
at a fixed cut, we obtain equal-length collisions and hence a proposal.

The simpler finite bound at the end applies to the actual enumeration.
-/

namespace PvsNP.Comm.Prot

variable {X Y Z I : Type}

/-- Each diagonal input names the leaf it reached. If two names agree,
then using the right half of the second input leaves the answer unchanged. -/
theorem cross_trace (p : Prot X Y Z) (u : I → X) (v : I → Y) :
    ∃ f : I → Fin p.leaves, ∀ x y, f x = f y → p.eval (u x) (v x) = p.eval (u x) (v y) := by
  induction p with
  | leaf b => exact ⟨fun _ => ⟨0,by simp [leaves]⟩, fun _ _ _ => rfl⟩
  | alice a l r ihl ihr | bob a l r ihl ihr =>
    obtain ⟨f,hf⟩ := ihl
    obtain ⟨g,hg⟩ := ihr
    let bit : I → Bool := by first | exact a ∘ u | exact a ∘ v
    let code := fun x : I => if bit x then (g x).val + l.leaves else (f x).val
    have hc (x : I) : code x < l.leaves + r.leaves := by
      unfold code
      split <;> omega
    refine ⟨fun x => ⟨code x,hc x⟩,fun x y h => ?_⟩
    have he : code x = code y := congrArg Fin.val h
    cases hx : bit x <;> cases hy : bit y <;> simp [code,hx,hy] at he
    · simp only [bit, Function.comp_apply] at hx hy
      simpa [eval,hx,hy] using hf x y (by omega)
    · omega
    · omega
    · simp only [bit, Function.comp_apply] at hx hy
      simpa [eval,hx,hy] using hg x y (by omega)

end PvsNP.Comm.Prot

namespace PvsNP.Universal
open Comm FiniteChallenge PairSearch Filter

abbrev Bits (n : ℕ) := Fin n → Bool

/-- An observer may use a different protocol at each length. Nothing
is assumed about the costs of the two players' local computations. -/
def ProtocolAt (test : Word → Bool) (n d : ℕ) : Prop :=
  ∃ p : Prot Word Word Bool, p.cost ≤ d ∧
    ∀ x y : Word, x.length = 7*n+4 → y.length = 8*n+4 → p.eval x y = test (x ++ y)

def SublinearAtCut (test : Word → Bool) : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∃ d : ℕ, m*d < n ∧ ProtocolAt test n d

/-- A diagonal certificate need only guarantee the crossed answer for
two strings with the same certificate. The statement does not require
a protocol to supply the certificates. -/
theorem mixed_of_codes {k n : ℕ} (left right : Bits n → Word)
    (hl : ∀ u, (left u).length = 7*n+4) (hr : ∀ v, (right v).length = 8*n+4)
    (he : ∀ u v, left u ++ right v ∈ FixedClocks.language fixed ↔ u = v)
    (sizes : Fin k → ℕ) (small : ∏ i, sizes i < 2^n)
    (codes : ∀ i : Fin k, Bits n → Fin (sizes i))
    (hc : ∀ i : Fin k, Certified (scheme fixed) i → ∀ x y, codes i x = codes i y →
      (scheme fixed).test i (left x ++ right x) = (scheme fixed).test i (left x ++ right y)) :
    Mixed fixed k (15*n+8) := by
  let f := fun x : Bits n => fun i => codes i x
  have ht : Fintype.card (∀ i, Fin (sizes i)) < Fintype.card (Bits n) := by
    simpa [Fintype.card_pi, Bits] using small
  obtain ⟨x,y,hxy,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f ht
  refine ⟨left x ++ right x, left x ++ right y, ?_, ?_, (he _ _).mpr rfl,
    mt (he _ _).mp hxy, ?_⟩
  · rw [List.length_append,hl,hr]; omega
  · rw [List.length_append,hl,hr]; omega
  · funext j
    exact hc j.val j.property x y (congrFun hf j.val)

theorem mixed_of_cost {k n : ℕ} (d : Fin k → ℕ)
    (hd : ∑ i, d i < n) (hp : ∀ i : Fin k, Certified (scheme fixed) i →
      ProtocolAt ((scheme fixed).test i) n (d i)) : Mixed fixed k (15*n+8) := by
  obtain ⟨left,right,hl,hr,he⟩ := equality_words n 0
  have aux (i : Fin k) :
      ∃ f : Bits n → Fin (2^d i), Certified (scheme fixed) i → ∀ x y, f x = f y →
        (scheme fixed).test i (left x ++ right x) =
          (scheme fixed).test i (left x ++ right y) := by
    by_cases hv : Certified (scheme fixed) i
    · obtain ⟨p,hc,heval⟩ := hp i hv
      obtain ⟨g,hg⟩ := p.cross_trace left right
      have hle := p.leaves_le_two_pow_cost.trans (Nat.pow_le_pow_right (by decide) hc)
      refine ⟨fun x => Fin.castLE hle (g x),fun _ x y h => ?_⟩
      rw [← heval _ _ (hl x) (hr x), ← heval _ _ (hl x) (hr y)]
      exact hg _ _ (Fin.ext (congrArg (@Fin.val (2^d i)) h))
    · exact ⟨fun _ => ⟨0,by positivity⟩,fun h => False.elim (hv h)⟩
  choose code hc using aux
  apply mixed_of_codes left right hl hr he (fun i => 2^d i) _ code hc
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_lt_pow_right (by decide) hd


/-- One window of finitely many low-cost protocols suffices. -/
theorem solved_window {k b : ℕ} (hb : k ≤ 15*b+8)
    (hc : ∀ n, b ≤ n → n ≤ b+2^k → ∃ d : Fin k → ℕ,
      (∑ i, d i) < n ∧ ∀ i : Fin k, Certified (scheme fixed) i →
        ProtocolAt ((scheme fixed).test i) n (d i)) :
    Solved fixed k := by
  classical
  have hk : Nat.card (ValidIndex fixed k) ≤ k := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective
      (Subtype.val : ValidIndex fixed k → Fin k) Subtype.val_injective
  refine solved_of_many (fun i : Fin (2^k+1) => 15*(b+i.val)+8)
    (fun i j h => Fin.ext (by dsimp at h; omega)) (fun i => by omega)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hk)) ?_
  intro i
  obtain ⟨d,hd,hp⟩ := hc (b+i.val) (by omega) (by omega)
  exact mixed_of_cost d hd hp

theorem solved_sublinear {k : ℕ} (h : ∀ i < k, Certified (scheme fixed) i →
    SublinearAtCut ((scheme fixed).test i)) : Solved fixed k := by
  have cheap (i : Fin k) : ∀ᶠ n in atTop, ∃ d : ℕ, (k+1)*d < n ∧
      (Certified (scheme fixed) i → ProtocolAt ((scheme fixed).test i) n d) := by
    by_cases hv : Certified (scheme fixed) i
    · filter_upwards [h i i.isLt hv (k+1)] with n hn
      obtain ⟨d,hd,hp⟩ := hn
      exact ⟨d,hd,fun _ => hp⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact ⟨0,by simpa using hn,fun hh => (hv hh).elim⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_all.mpr cheap)
  apply solved_window (b := b+k+1) (by omega)
  intro n hbn _
  choose d hd hp using hb n (by omega)
  refine ⟨d,?_,hp⟩
  have hc : (k+1) * (∑ i, d i) ≤ k * n := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hd i).le)
  by_contra! hle
  have := (Nat.mul_le_mul_left (k+1) hle).trans hc
  rw [Nat.add_mul,one_mul] at this
  omega

theorem solved_prefix {k : ℕ} (hk : k ≤ firstBeyond) : Solved fixed k :=
  solved_through_first prefix_pair hk

theorem solved_initial {k : ℕ} (hk : k ≤ 10^181) : Solved fixed k :=
  solved_of_small prefix_pair (hk.trans prefixBound_large.le)

end PvsNP.Universal
