import PvsNP.AdviceMenu
import PvsNP.AdviceSearch
import PvsNP.AdviceVerifier

/-!
# Removing constant advice for the fixed code

One of finitely many deciders may be right on each input length. Its
index need not be computable from the length. Give every decider a turn
at constructing a witness. All its queries have one common length, so one
of these deterministic attempts uses the correct answers throughout.
Check every proposed witness against the original verifier and clock.

This proves an equivalence with same-length collisions. An unconditional
proof of those collisions for arbitrary certified observers is still open.
-/

namespace PvsNP.Advice
open UniformDiagonal

theorem Menu.collapse (h : Menu (FixedClocks.language Universal.fixed)) : P = NP := by
  apply p_eq_np_iff.mpr
  rintro L ⟨V,p,q,hV⟩
  have he : L = witnessLang V p q := Set.ext hV
  rw [he]
  let W := Padding.checked V
  obtain ⟨B,hB,hQ⟩ := extension W
  obtain ⟨I,hI,A,hA,hs⟩ := h.all_np hB
  choose f hf hc using fun i => search W (hA i)
  let pad := fun x : Word => Padding.pack x (p.eval x.length) (q.eval x.length)
  apply V.inP_of_proposals p q (fun i => f i ∘ pad) (fun i => (hf i).comp (Padding.compute p q))
  intro x hx
  let y := pad x
  have ht : 2*p.eval x.length + 2*q.eval x.length + 3 ≤ 2*y.length := by
    unfold y pad
    rw [Padding.length_pack]
    omega
  have halts (w : Word) (t : ℕ) (hw : W.AcceptsInTime y w t) :
      W.AcceptsInTime y w (2*y.length) :=
    (Padding.checked_iff V x w _ _ _ ht).mpr (Padding.checked_sound V x w _ _ t hw)
  obtain ⟨i,hi⟩ := hs (3*y.length+4)
  have hpred (u : Word) (hu : u.length ≤ y.length) :
      query y u ∈ A i ↔ Extends W y u :=
    (hi _ (query_length y u (by omega))).trans (hQ y u hu halts)
  have hy : y ∈ Padding.language V := (Padding.pack_iff V x _ _).mpr hx
  have ha := hc i y hpred hy
  exact ⟨i,Padding.checked_sound V x (f i y) _ _ _ ha⟩

end PvsNP.Advice

namespace PvsNP.Universal
open Advice FiniteChallenge

theorem same_length_iff :
    (∀ k b : ℕ, ∃ n ≥ b, Mixed fixed k n) ↔ PNeNP := by
  constructor
  · intro hm
    apply every_depth_iff.mp
    intro k
    classical
    let S := {n : ℕ | k ≤ n ∧ Mixed fixed k n}
    have hS : S.Infinite := by
      intro h
      obtain ⟨b,hb⟩ := h.bddAbove
      obtain ⟨n,hn,hc⟩ := hm k (b+k+1)
      have := hb (show n ∈ S from ⟨by omega,hc⟩)
      omega
    obtain ⟨s,hs,hcard⟩ := hS.exists_subset_card_eq (2^Nat.card (ValidIndex fixed k)+1)
    by_contra h
    have hlt := few_mixed (e := fixed) (k := k) h s (fun n hn => hs hn)
    omega
  · intro h k b
    by_contra! hn
    exact h (menu_of_unmixed hn).collapse

theorem same_length_of_any (h : ∃ e, ∀ k, Solved e k) :
    ∀ k b : ℕ, ∃ n ≥ b, Mixed fixed k n :=
  same_length_iff.mpr (FiniteChallenge.separation_iff.mpr h)

end PvsNP.Universal
