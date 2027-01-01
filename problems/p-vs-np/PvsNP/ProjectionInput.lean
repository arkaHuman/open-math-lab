import PvsNP.Tape
import PvsNP.CircuitSimulation

/-!
# Hardwiring a suffix after a variable data prefix

Each input marker expands to two fixed bits followed by one input wire.
Every bit of the suffix is fixed. The polynomial depends only on the
decider, even when the suffix varies arbitrarily with the input length.
-/

namespace PvsNP.Tape
open Simulation

private theorem presented_input {n s : ℕ} (C : Circuit n s) (q : List Op) :
    Presented C (fun x => encode (((List.ofFn x).map Op.data) ++ q)) := by
  suffices ∀ is : List (Fin n),
      Presented C (fun x => encode (((is.map x).map Op.data) ++ q)) by
    simpa only [List.ofFn_eq_map] using this (List.finRange n)
  intro is
  induction is with
  | nil => exact presented_const C (encode q)
  | cons i is ih =>
    intro j p
    rcases j with _ | _ | _ | j
    · exact (cost_const C (p (some false))).weaken (by decide)
    · exact (cost_const C (p (some false))).weaken (by decide)
    · exact cost_input_test C i (fun b => p (some b))
    · exact ih j p

theorem input_circuits {L : Lang} (h : InP L) :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (q : List Op),
      ∃ s ≤ p.eval (n + q.length), ∃ C : Circuit n s, ∀ x,
        encode (((List.ofFn x).map Op.data) ++ q) ∈ L ↔ C.eval x = true := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨(sizePoly M.toVerifier p).comp (3 * Polynomial.X) + 2, fun n q => ?_⟩
  let y : Bits n → Word := fun x => encode (((List.ofFn x).map Op.data) ++ q)
  have hc := bit_cost (C := emptyCircuit n) (y := y) (w := fun _ => [])
    M.toVerifier (fun D => presented_input D q) (fun D => presented_const D [])
    (p.eval (3 * (n + q.length)))
  obtain ⟨s, hs, C, he⟩ := hc.realize
  refine ⟨s, ?_, C, fun x => ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, eval_sizePoly] using hs
  · change y x ∈ L ↔ C.eval x = true
    have hlen : (y x).length = 3 * (n + q.length) := by simp [y]
    rw [he, (M.decidesInTime_iff L p |>.mp hM).as_verifier, hlen]
    exact (bit_spec _ _ _ _).symm

end PvsNP.Tape

#print axioms PvsNP.Tape.input_circuits
