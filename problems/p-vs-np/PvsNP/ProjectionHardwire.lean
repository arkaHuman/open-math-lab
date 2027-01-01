import PvsNP.ProjectionInput
import PvsNP.SignalSubstitution

/-!
# Hardwiring an encoded tape in a nonuniform circuit family

The constant true needs just one gate, shared by the entire suffix.
Input substitution and placing the output last then cost two more gates.
-/

namespace PvsNP.Tape
open Simulation

private theorem available_input {n r : ℕ} {B : Circuit n r}
    (hc : ∀ b : Bool, Avail B (fun _ => b)) (q : List Op) (j : ℕ) :
    Avail B (fun x => (encode (((List.ofFn x).map Op.data) ++ q))[j]?.getD false) := by
  suffices ∀ (is : List (Fin n)) (k : ℕ),
      Avail B (fun x => (encode (((is.map x).map Op.data) ++ q))[k]?.getD false) by
    simpa only [List.ofFn_eq_map] using this (List.finRange n) j
  intro is
  induction is with
  | nil => exact fun k => hc ((encode q)[k]?.getD false)
  | cons i is ih =>
    rintro (_ | _ | _ | k)
    · exact hc false
    · exact hc false
    · exact avail_input B i
    · exact ih k

theorem poly_input_circuits {L : Lang} (h : HasPolyCircuits L) :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (q : List Op),
      ∃ s ≤ p.eval (n + q.length), ∃ C : Circuit n s, ∀ x,
        encode (((List.ofFn x).map Op.data) ++ q) ∈ L ↔ C.eval x = true := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.comp (3 * Polynomial.X) + 3, fun n q => ?_⟩
  let m := 3 * (n + q.length)
  let y : Bits n → Word := fun x => encode (((List.ofFn x).map Op.data) ++ q)
  let f : Bits n → Bits m := fun x => pad m (y x)
  have hf (x : Bits n) : List.ofFn (f x) = y x := by
    apply List.ext_getElem (by simp [y, m])
    intro j hj hj'
    simp only [List.getElem_ofFn, f, pad, List.getElem?_eq_getElem hj', Option.getD_some]
  obtain ⟨s, hs, C, hC⟩ := hp m
  obtain ⟨B, _, hB⟩ := add_gate (avail_false (emptyCircuit n)) (avail_false (emptyCircuit n))
  have hc (b : Bool) : Avail B (fun _ => b) := by
    cases b with
    | false => exact avail_false B
    | true => simpa [hB] using avail_eval B
  obtain ⟨E, _, hw⟩ := substitute_signals B C f (fun i => available_input hc q i.val)
  obtain ⟨D, hd⟩ := finish (hw (m + s - 1))
  refine ⟨_, ?_, D, fun x => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    change 0 + 1 + s + 2 ≤ p.eval m + 3
    omega
  · have he : D.eval x = C.eval (f x) := congrFun hd x
    rw [he, ← hC, hf]

end PvsNP.Tape

#print axioms PvsNP.Tape.poly_input_circuits
