import PvsNP.Andreev

/-!
# Nisan–Wigderson designs from polynomials

The graphs of the polynomials of degree less than `d` over a field with `q` elements form a
combinatorial design: `q ^ d` subsets of a universe of `q ^ 2` points, each of size `q`, any
two of which meet in fewer than `d` points (`nw_design`).

Such designs are the combinatorial ingredient of the Nisan–Wigderson generator, which turns
a function that is hard on average for small circuits into a pseudorandom generator. The
generator and its analysis are not formalized here.
-/

namespace PvsNP.Monotone

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Different polynomials of degree less than `d ≤ q` have different graphs. -/
theorem graph_injective {d : ℕ} (hd : d ≤ Fintype.card F) :
    Function.Injective (graph : (Fin d → F) → Finset (F × F)) := by
  intro c c' h
  refine eq_of_ev_eq c c' univ (by rw [card_univ]; exact hd) fun a _ => ?_
  have hmem : (a, ev c a) ∈ graph c' := by
    rw [← h]
    exact (mem_graph c _).mpr rfl
  exact ((mem_graph c' _).mp hmem).symm

/-- Two different polynomials of degree less than `d` agree in fewer than `d` points. -/
theorem card_graph_inter_lt {d : ℕ} (c c' : Fin d → F) (hne : c ≠ c') :
    (graph c ∩ graph c').card < d := by
  by_contra hge
  have hge' : d ≤ (graph c ∩ graph c').card := not_lt.mp hge
  apply hne
  have hinj : Set.InjOn Prod.fst (↑(graph c ∩ graph c') : Set (F × F)) := by
    intro p hp p' hp' h
    have h1 := (mem_graph c p).mp (mem_inter.mp (mem_coe.mp hp)).1
    have h2 := (mem_graph c p').mp (mem_inter.mp (mem_coe.mp hp')).1
    exact Prod.ext h (by rw [← h1, ← h2, h])
  refine eq_of_ev_eq c c' ((graph c ∩ graph c').image Prod.fst) ?_ fun a ha => ?_
  · rw [card_image_of_injOn hinj]
    exact hge'
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    rw [(mem_graph c p).mp (mem_inter.mp hp).1, (mem_graph c' p).mp (mem_inter.mp hp).2]

/-- **A Nisan–Wigderson design**: `q ^ d` sets of size `q` in a universe of size `q ^ 2`
with pairwise intersections smaller than `d`. -/
theorem nw_design {d : ℕ} (hd : d ≤ Fintype.card F) :
    ∃ 𝒮 : Finset (Finset (F × F)), 𝒮.card = Fintype.card F ^ d ∧
      (∀ A ∈ 𝒮, A.card = Fintype.card F) ∧
      ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → (A ∩ B).card < d := by
  refine ⟨univ.image (graph : (Fin d → F) → Finset (F × F)), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (graph_injective hd), card_univ, Fintype.card_fun,
      Fintype.card_fin]
  · intro A hA
    obtain ⟨c, -, rfl⟩ := mem_image.mp hA
    unfold graph
    rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ]
  · intro A hA B hB hAB
    obtain ⟨c, -, rfl⟩ := mem_image.mp hA
    obtain ⟨c', -, rfl⟩ := mem_image.mp hB
    exact card_graph_inter_lt c c' fun h => hAB (by rw [h])

end PvsNP.Monotone
