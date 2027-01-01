import PvsNP.GuessComplete
import PvsNP.RichPairs

/-!
# What a single deep positive certificate would imply

A missed search on a successful tape forces the entire length of its
extension questions to be hard for any specified finite family of
polynomial-time decision rules with bounded hints. From that one length
we recover a polynomial interval of original hits at a target depth.

The threshold can depend on the target and on the polynomials. This is
a local implication between finite certificates. It does not assume the
existence of arbitrarily deep certificates.
-/

namespace PvsNP.Universal.Positive
open Advice Padding.Unary Polynomial FiniteChallenge Slice

noncomputable def questionSize : Polynomial ℕ := 3*((X+3)^2+X+X+2)+4

theorem questionSize_eval (x : Word) :
    questionSize.eval x.length = 3*(input x).length+4 := by
  simp [questionSize,input]

/-- One language B suffices for the reduction. A miss forces *each*
classifier to make an error at this length for *each* allowed hint. -/
theorem hard_questions :
    ∃ B : Lang, InNP B ∧
      ∀ (I : Type) [Fintype I] (A : I → Lang), (∀ j, InP (A j)) →
      ∀ r : Polynomial ℕ, ∃ K, ∀ k ≥ K, ∀ t w, miss k t w = true →
        ∀ j i, i ≤ r.eval (questionSize.eval (encode t).length) →
        ¬ ∀ z : Word, z.length = questionSize.eval (encode t).length →
          (block i z ∈ A j ↔ z ∈ B) := by
  let W := Padding.checked Runner.verifier
  obtain ⟨B,hB,hQ⟩ := extension W
  refine ⟨B,hB,fun I _ A hA r => ?_⟩
  choose f hf hs using fun j => hinted_search W (hA j)
  let pad := fun z : Word => block (cut z).1 (input (cut z).2)
  have hp : PolyTime pad := restore_poly (timed_poly.comp cut_poly)
  choose d hd using fun j => eventually_misses_list ((hf j).comp hp) (r.comp questionSize)
  refine ⟨Finset.univ.sup d,fun k hk t w hw j i hi hdec => ?_⟩
  obtain ⟨_,_,hy,_⟩ := (miss_iff _ _ _).mp hw
  let x := encode t
  let y := input x
  have hn : questionSize.eval (encode t).length = 3*y.length+4 := questionSize_eval _
  have he : y = Padding.pack x ((x.length+3)^2) x.length := rfl
  have fit : 2*((x.length+3)^2) + 2*x.length + 3 ≤ 2*y.length := by
    rw [he,Padding.length_pack]
    omega
  have halts (u : Word) (a : ℕ) (hu : W.AcceptsInTime y u a) :
      W.AcceptsInTime y u (2*y.length) :=
    (Padding.checked_iff _ _ _ _ _ _ fit).mpr (Padding.checked_sound _ _ _ _ _ _ hu)
  have yes : y ∈ Padding.language Runner.verifier := by
    rw [he,Padding.pack_iff]
    exact (tape_yes t).mpr ⟨w,hy⟩
  have correct (p : Word) (h : p.length ≤ y.length) :
      block i (query y p) ∈ A j ↔ Extends W y p :=
    (hdec _ ((query_length y p (by omega)).trans hn.symm)).trans (hQ y p h halts)
  have ha := hs j y i correct yes
  have good : result t (f j (block i y)) = true :=
    (Runner.accepts_iff _ _).mp (Padding.checked_sound _ x _ _ _ _ ha).2
  have bad := hd j k ((Finset.le_sup (f := d) (Finset.mem_univ j)).trans hk)
    t w hw i (by rwa [eval_comp])
  have hf' : result t (f j (block i y)) = false := by
    simpa only [Function.comp_apply,pad,cut_block,y,x] using bad
  exact Bool.false_ne_true (hf'.symm.trans good)

/-- At one prescribed polynomial of the certificate length, the
window guarantee is simultaneous for all tags. -/
theorem tagged_interval (k d b : ℕ) (p r : Polynomial ℕ) :
    ∃ (K : ℕ) (Q : Polynomial ℕ), ∀ j ≥ K, ∀ t w, miss j t w = true →
      let n := Q.eval (encode t).length
      (encode t).length ≤ n ∧ b ≤ n ∧
        ∀ m, n ≤ m → m ≤ p.eval n →
          ∀ v : Word, v.length = tagLength r m → Tagged k d m (tag v) := by
  obtain ⟨B,hB,ht⟩ := hard_questions
  obtain ⟨I,hI,D,P,R,hD,hs⟩ := hints_at_gap k d b p r B hB
  obtain ⟨g,hg,hg'⟩ := HintPair.decoder
  let A := fun a : I => {x | g x ∈ D a}
  have hA (a : I) : InP (A a) := Reduces.inP ⟨g,hg,fun _ => Iff.rfl⟩ (hD a)
  obtain ⟨K,hK⟩ := ht I A hA ((R+R)^2+R)
  refine ⟨K,P.comp questionSize,fun j hj t w hw => ?_⟩
  dsimp only
  rw [eval_comp]
  let l := questionSize.eval (encode t).length
  obtain ⟨h1,h2,dec⟩ := hs l
  refine ⟨le_trans ?_ h1,h2,fun m hm hm' v hv => ?_⟩
  · unfold l
    rw [questionSize_eval,input,Padding.length_pack]
    omega
  by_contra bad
  obtain ⟨a,i,u,hi,hu,ok⟩ := dec ⟨m,hm,hm',v,hv,bad⟩
  obtain ⟨z,hz,he⟩ := hg' i u
  apply hK j hj t w hw a z
  · simp only [eval_add,eval_pow]
    exact hz.trans (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add hi hu) 2) hu)
  · intro x hx
    change g (block z x) ∈ D a ↔ _
    rw [he]
    exact ok x hx

theorem rectangle_interval (k d b : ℕ) (p r : Polynomial ℕ) :
    ∃ (K : ℕ) (Q : Polynomial ℕ), ∀ j ≥ K, ∀ t w, miss j t w = true →
      let n := Q.eval (encode t).length
      (encode t).length ≤ n ∧ b ≤ n ∧
        ∀ m, n ≤ m → m ≤ p.eval n → Rectangle k d m (r.eval m + 1) := by
  let q := (X+1) * C (2^k) * r
  obtain ⟨K,Q,hQ⟩ := tagged_interval k d b p q
  refine ⟨K,Q,fun j hj t w hw => ?_⟩
  obtain ⟨hl,hb,ha⟩ := hQ j hj t w hw
  refine ⟨hl,hb,fun m hm hp => rectangle_of_tags (ha m hm hp) ?_⟩
  simpa only [q,eval_mul,eval_C,eval_add,eval_one,eval_X] using many_tags q m

/-- A single certificate beyond a threshold gives the 2^k+1 consecutive
hits needed for a legal increasing-length proposal. -/
theorem miss_to_check (k : ℕ) :
    ∃ (K : ℕ) (Q : Polynomial ℕ), ∀ j ≥ K, ∀ t w, miss j t w = true →
      let n := Q.eval (encode t).length
      k ≤ n ∧ (∀ i ≤ 2^k, hit k k (n+i) = true) ∧ Solved fixed k := by
  obtain ⟨K,Q,hQ⟩ := rectangle_interval k k k (X+C (2^k)) 0
  refine ⟨K,Q,fun j hj t w hw => ?_⟩
  obtain ⟨_,hk,ha⟩ := hQ j hj t w hw
  let n := Q.eval (encode t).length
  have hits (i : ℕ) (hi : i ≤ 2^k) : hit k k (n+i) = true := by
    obtain ⟨x,y,_,_,h⟩ := ha (n+i) (Nat.le_add_right _ _)
      (by rw [eval_add,eval_X,eval_C]; exact Nat.add_le_add_left hi n)
    exact (hit_iff _ _ _).mpr ⟨_,_,h 0 0⟩
  exact ⟨hk,hits,solved_at_window hk hits⟩

end PvsNP.Universal.Positive
