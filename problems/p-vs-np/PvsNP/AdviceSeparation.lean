import PvsNP.UniformDiagonal
import PvsNP.CircuitSimulation

/-!
# A length-dependent language outside NP and coNP with constant-size circuits

Read the signed diagonal only on the unary representative 0ⁿ, then give the
same answer on every binary word of length n. A nonuniform circuit family
can hardwire that one answer at each length.
-/

namespace PvsNP
open UniformDiagonal Simulation

def lengthDiagonal : Lang := {x | List.replicate x.length false ∈ signedDiagonal}

theorem lengthDiagonal_outside : lengthDiagonal ∉ NP ∪ coNP := by
  intro h
  obtain ⟨n, _, hn⟩ := signed_slices h 0
  have bad := hn (List.replicate n false) List.length_replicate
  simp only [lengthDiagonal, Set.mem_ofPred_eq, List.length_replicate] at bad
  exact iff_not_self bad

theorem lengthDiagonal_constant (n : ℕ) :
    ∃ s ≤ 3, ∃ C : Circuit n s, ∀ x, List.ofFn x ∈ lengthDiagonal ↔ C.eval x = true := by
  obtain ⟨s, hs, C, hC⟩ := (cost_const (emptyCircuit n)
    (flipOnLengths testSigned (List.replicate n false))).realize
  refine ⟨s, hs, C, fun x => ?_⟩
  rw [hC]
  simp only [lengthDiagonal, signedDiagonal, Set.mem_ofPred_eq, List.length_ofFn]

theorem lengthDiagonal_hasPolyCircuits : HasPolyCircuits lengthDiagonal := by
  refine ⟨Polynomial.C 3, fun n => ?_⟩
  rw [Polynomial.eval_C]
  exact lengthDiagonal_constant n

theorem P_ssubset_polyCircuits : P ⊂ {L | HasPolyCircuits L} := by
  refine ⟨fun _ h => InP.hasPolyCircuits h, fun h => ?_⟩
  exact lengthDiagonal_outside (Or.inl (P_subset_NP (h lengthDiagonal_hasPolyCircuits)))

end PvsNP
