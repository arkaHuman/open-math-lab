import Mathlib

/-!
# k-wise independent sample spaces

Placeholder header (rewritten at the end).
-/

namespace PvsNP.KWise

open Finset

/-- `X : Ω → ι → α` is a `k`-wise independent uniform family: for every set `I` of at most `k`
indices and every target `v`, exactly a `1 / |α| ^ |I|` fraction of the sample points `ω`
satisfy `X ω i = v i` for all `i ∈ I` (stated by counting, without division). -/
def IsKWise {Ω ι α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] (k : ℕ)
    (X : Ω → ι → α) : Prop :=
  ∀ I : Finset ι, I.card ≤ k → ∀ v : ι → α,
    #{ω | ∀ i ∈ I, X ω i = v i} * Fintype.card α ^ I.card = Fintype.card Ω

section Basic

variable {Ω ι α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]

/-- `k`-wise independence implies `j`-wise independence for `j ≤ k`. -/
theorem IsKWise.mono {k j : ℕ} {X : Ω → ι → α} (h : IsKWise k X) (hjk : j ≤ k) :
    IsKWise j X :=
  fun I hI v => h I (hI.trans hjk) v

/-- Reindexing a `k`-wise independent family along an injection keeps it `k`-wise
independent. -/
theorem IsKWise.comp_embedding {κ : Type*} {k : ℕ} {X : Ω → ι → α} (h : IsKWise k X)
    (f : κ ↪ ι) : IsKWise k (fun ω j => X ω (f j)) := by
  classical
  intro J hJ v
  rcases J.eq_empty_or_nonempty with rfl | ⟨j0, -⟩
  · simp
  let w : ι → α := fun i => if hi : ∃ j, f j = i then v hi.choose else v j0
  have hw : ∀ j, w (f j) = v j := by
    intro j
    have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
    simp only [w, dif_pos hex]
    rw [f.injective hex.choose_spec]
  have hset : ({ω | ∀ j ∈ J, X ω (f j) = v j} : Finset Ω) =
      {ω | ∀ i ∈ J.map f, X ω i = w i} := by
    ext ω
    simp [hw]
  rw [hset, ← J.card_map f]
  exact h _ (by rwa [J.card_map]) w

end Basic

end PvsNP.KWise
