import PvsNP.LinearVerifier
import PvsNP.UnaryPadding
import PvsNP.Complement

/-!
# NP is closed under polynomial-time many-one reductions

A larger time allowance might permit a late acceptance. A larger witness
allowance might permit an invalid witness. Compute the two original bounds
on the reduced input and carry them along in unary. The machine in
LinearVerifier enforces both limits even on an arbitrarily generous outer
clock. This also gives a family of linear-time tests for P versus NP.
-/

namespace PvsNP

/-- Every language in NP reduces to one with witness limit n and deadline
2n, where n is the length of the padded input. -/
theorem InNP.reduces_linear {L : Lang} (h : InNP L) :
    ∃ V : Verifier, L ≤ₚ Padding.language V := by
  obtain ⟨V,p,q,hV⟩ := h
  exact ⟨V, _, Padding.compute p q, fun x => (hV x).trans (Padding.pack_iff V x _ _).symm⟩

/-- Closure uses the verifier for the original target. Its time and witness
polynomials are evaluated on the transformed word, not on the source word. -/
theorem Reduces.inNP {L L' : Lang} (h : L ≤ₚ L') (h' : InNP L') : InNP L := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨V,p,q,hV⟩ := h'
  exact Padding.preimage V (f := f) (a := fun x => p.eval (f x).length)
    (b := fun x => q.eval (f x).length) ((Padding.compute p q).comp hf)
    (fun x => (he x).trans (hV (f x)))

theorem Reduces.compl {L L' : Lang} (h : L ≤ₚ L') : Lᶜ ≤ₚ L'ᶜ := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun x => not_congr (he x)⟩

theorem Reduces.inCoNP {L L' : Lang} (h : L ≤ₚ L') (h' : L' ∈ coNP) : L ∈ coNP :=
  h.compl.inNP h'

theorem inNP_iff_linear_reduction (L : Lang) :
    InNP L ↔ ∃ V : Verifier, L ≤ₚ Padding.language V := by
  exact ⟨InNP.reduces_linear, fun ⟨V,hV⟩ => hV.inNP (Padding.inNP V)⟩

/-- This is a family indexed by a verifier, not one universal language. -/
theorem pNeNP_iff_linear : PNeNP ↔ ∃ V : Verifier, ¬ InP (Padding.language V) := by
  constructor
  · intro h
    obtain ⟨L,hn,hp⟩ := pNeNP_iff.mp h
    obtain ⟨V,hV⟩ := hn.reduces_linear
    exact ⟨V,fun he => hp (hV.inP he)⟩
  · rintro ⟨V,hV⟩
    exact pNeNP_iff.mpr ⟨_, Padding.inNP V, hV⟩

end PvsNP
