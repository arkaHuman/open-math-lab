import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A pair avoiding two families of forbidden sets

A color class of size s supplies s² distinct crosses. Each forbidden
family can rule out at most sr of them, and excluding the diagonal
costs at most another s. Thus s > 2r+1 suffices.
-/

namespace PvsNP.Universal.Slice
open Finset

variable {I α β : Type} [Fintype I] [DecidableEq α] [Fintype β] {r : ℕ}

theorem avoiding_cross_ne (u v : I → α) (c : I → β) (F G : α → Finset α)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hF : ∀ x, (F x).card ≤ r) (hG : ∀ x, (G x).card ≤ r)
    (h : (2*r+1)*Fintype.card β < Fintype.card I) :
    ∃ i j : I, i ≠ j ∧ c i = c j ∧ v j ∉ F (u i) ∧ u i ∉ G (v j) := by
  classical
  rw [Nat.mul_comm] at h
  obtain ⟨b,hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c h
  let S := Finset.univ.filter fun i => c i = b
  let rows := S.biUnion fun i => ({u i} : Finset α) ×ˢ F (u i)
  let cols := S.biUnion fun j => G (v j) ×ˢ ({v j} : Finset α)
  let diag := S.image fun i => (u i, v i)
  have hr : rows.card ≤ S.card * r := by
    refine card_biUnion_le.trans ?_
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      S.sum_le_card_nsmul (fun i => (({u i} : Finset α) ×ˢ F (u i)).card) r
        (fun i _ => by simpa only [card_product, card_singleton, one_mul] using hF (u i))
  have hc : cols.card ≤ S.card * r := by
    refine card_biUnion_le.trans ?_
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      S.sum_le_card_nsmul (fun j => (G (v j) ×ˢ ({v j} : Finset α)).card) r
        (fun j _ => by simpa only [card_product, card_singleton, mul_one] using hG (v j))
  have hs : 2*r+1 < S.card := hb
  have hlt : (rows ∪ cols ∪ diag).card < (S.image u ×ˢ S.image v).card := by
    rw [card_product, card_image_of_injective _ hu, card_image_of_injective _ hv]
    calc
      _ ≤ (rows ∪ cols).card + diag.card := card_union_le _ _
      _ ≤ rows.card + cols.card + S.card := Nat.add_le_add (card_union_le _ _) card_image_le
      _ ≤ S.card*r + S.card*r + S.card := Nat.add_le_add_right (Nat.add_le_add hr hc) _
      _ = S.card * (2*r+1) := by rw [two_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      _ < _ := Nat.mul_lt_mul_of_pos_left hs (by omega)
  obtain ⟨⟨x,y⟩, hxy, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ S.image u from hx)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show y ∈ S.image v from hy)
  refine ⟨i, j, ?_, (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm, ?_, ?_⟩
  · rintro rfl
    exact hgood (mem_union.mpr (Or.inr (mem_image.mpr ⟨i,hi,rfl⟩)))
  · intro hbad
    exact hgood (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_biUnion.mpr
      ⟨i,hi,mem_product.mpr ⟨mem_singleton.mpr rfl,hbad⟩⟩)))))
  · intro hbad
    exact hgood (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨j,hj,mem_product.mpr ⟨hbad,mem_singleton.mpr rfl⟩⟩)))))

theorem avoiding_cross (u v : I → α) (c : I → β) (F G : α → Finset α)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hF : ∀ x, (F x).card ≤ r) (hG : ∀ x, (G x).card ≤ r)
    (h : (2*r+1)*Fintype.card β < Fintype.card I) :
    ∃ i j : I, c i = c j ∧ v j ∉ F (u i) ∧ u i ∉ G (v j) := by
  obtain ⟨i,j,_,hij⟩ := avoiding_cross_ne u v c F G hu hv hF hG h
  exact ⟨i,j,hij⟩

end PvsNP.Universal.Slice
