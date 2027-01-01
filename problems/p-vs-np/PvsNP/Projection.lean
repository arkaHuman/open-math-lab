import PvsNP.CircuitSupport
import PvsNP.SignalSubstitution
import PvsNP.TapeCompiler
import PvsNP.TapeVerifier
import PvsNP.ProjectionInput

/-!
# From P = NP to uniform bounds on the cost of eliminating witnesses

There is one fixed language of instruction tapes, with a linear verifier.
For a given NAND circuit its program is hardwired as a suffix of the
query. Only the data instructions depend on the input. No uniformity in
the choice of the circuits being projected is required.

Unused inputs and witnesses are discarded first. The final polynomial
depends on the number of gates alone, even for circuits with an arbitrarily
large number of declared inputs or existential bits.
-/

namespace PvsNP.Projection
open Simulation Tape

variable {n m s : ℕ}

/-- The same polynomial must work for all dimensions and all circuits. -/
def PolyBound : Prop :=
  ∃ p : Polynomial ℕ, ∀ {n m s : ℕ} (C : Circuit (n+m) s),
    ∃ t ≤ p.eval s, ∃ D : Circuit n t, ∀ x, accepts C x ↔ D.eval x = true

theorem pad_ofFn (w : Bits m) : pad m (List.ofFn w) = w := by
  funext i
  simp [pad, i.isLt]

/-- Each projected function is one slice of a fixed language in NP. -/
theorem represents (C : Circuit (n+m) s) :
    ∃ q : List Op, q.length ≤ m + (n+m+s+1)^2 * 10 ∧ ∀ x : Bits n,
      accepts C x ↔ encode (((List.ofFn x).map Op.data) ++ q) ∈ language := by
  obtain ⟨body, hlen, hrun⟩ := compile_circuit C
  refine ⟨List.replicate m Op.guess ++ body, by simp; omega, fun x => ?_⟩
  rw [← List.append_assoc, accepts_program]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨List.ofFn w, ?_, ?_⟩
    · simp only [length_encode, List.length_append, List.length_ofFn,
        List.length_map, List.length_replicate]
      omega
    · rw [hrun, pad_ofFn, hw]
  · rintro ⟨w, _, hw⟩
    exact ⟨pad m w, (hrun x w).symm.trans hw⟩

/-- Both sides of the smaller circuit have at most 2s+1 input slots.
Only two extra gates are needed for the substitution. -/
theorem small_arity (C : Circuit (n+m) s) :
    ∃ k ≤ 2*s+1, ∃ t ≤ s+2, ∃ B : Circuit (k+k) t, ∃ f : Bits n → Bits k,
      (∀ i, Avail (emptyCircuit n) (fun x => f x i)) ∧
      (∀ x, accepts C x ↔ accepts B (f x)) := by
  obtain ⟨t, ht, B, hb⟩ :=
    rewire C (restore (support C) n m) (restore_avail _ _ _)
  refine ⟨_, support_size C, t, ht, B, compress (support C) 0,
    compress_avail _ _ _, fun x => ?_⟩
  rw [accepts_compress]
  unfold accepts
  exact exists_congr fun w => by rw [hb]

/-- Size bound for one family of hardwired queries. -/
def SliceBound : Prop :=
  ∃ p : Polynomial ℕ, ∀ (n : ℕ) (q : List Op),
    ∃ s ≤ p.eval (n + q.length), ∃ C : Circuit n s, ∀ x,
      encode (((List.ofFn x).map Op.data) ++ q) ∈ language ↔ C.eval x = true

theorem of_slices (h : SliceBound) : PolyBound := by
  obtain ⟨p, hp⟩ := h
  let X := Polynomial.X (R := ℕ)
  refine ⟨p.comp (4*X+2 + (5*X+5)^2 * 10) + 2, ?_⟩
  intro n m s C
  obtain ⟨k,hk,t,ht,B,f,hf,he⟩ := small_arity C
  obtain ⟨q,hq,hr⟩ := represents B
  obtain ⟨u,hu,D,hd⟩ := hp k q
  obtain ⟨r,hr',E,he'⟩ := rewire D f hf
  refine ⟨r, ?_, E, fun x => ?_⟩
  · simp only [X, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    refine hr'.trans (Nat.add_le_add (hu.trans (poly_eval_mono _ ?_)) le_rfl)
    have hs := Nat.mul_le_mul_right 10
      (Nat.pow_le_pow_left (by omega : k+k+t+1 ≤ 5*s+5) 2)
    omega
  · rw [he, hr, hd, he']

theorem of_tape_inP (h : InP language) : PolyBound :=
  of_slices (input_circuits h)

theorem of_equal (h : P = NP) : PolyBound :=
  of_tape_inP (p_eq_np_iff.mp h _ tape_inNP)

/-- A finite circuit gap beating every polynomial would suffice. -/
theorem separation_of_gap (h : ∀ p : Polynomial ℕ, ∃ n m s : ℕ, ∃ C : Circuit (n+m) s,
    ∀ t ≤ p.eval s, ∀ D : Circuit n t, ¬ ∀ x, accepts C x ↔ D.eval x = true) :
    PNeNP := by
  intro he
  obtain ⟨p, hp⟩ := of_equal he
  obtain ⟨n,m,s,C,hC⟩ := h p
  obtain ⟨t,ht,D,hD⟩ := hp C
  exact hC t ht D hD

end PvsNP.Projection
