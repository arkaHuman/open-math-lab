import PvsNP.EssentialInputs
import PvsNP.CircuitSupport

/-!
# Deterministic synthesis from a small visible support

Branch on just the visible inputs that can affect the projected function.
A constant leaf costs at most one gate and a multiplexer costs four more.
A support may also contain out-of-range wire numbers, which we simply skip.
-/

namespace PvsNP.Projection

open Simulation

variable {n m s : ℕ}

theorem visible_cost (f : Signal n) (S : Finset ℕ)
    (h : ∀ x y : Bits n, (∀ i : Fin n, i.val ∈ S → x i = y i) → f x = f y) :
    ∃ b, b + 4 ≤ 5 * 2^S.card ∧ Cost (emptyCircuit n) b f := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let z : Bits n := fun _ => false
    have he : (fun _ : Bits n => f z) = f := funext fun x => h z x (by simp)
    exact ⟨1, by simp, he ▸ cost_const (emptyCircuit n) (f z)⟩
  | @insert k S hk ih =>
    rw [Finset.card_insert_of_notMem hk, pow_succ]
    by_cases hkn : k < n
    · let i : Fin n := ⟨k, hkn⟩
      let part : Bool → Signal n := fun b x => f (Function.update x i b)
      have hs (b : Bool) (x y : Bits n) (hxy : ∀ j : Fin n, j.val ∈ S → x j = y j) :
          part b x = part b y := by
        apply h
        intro j hj
        by_cases e : j = i
        · subst j
          simp
        · have hne : j.val ≠ k := fun h' => e (Fin.ext h')
          rw [Function.update_of_ne e, Function.update_of_ne e]
          exact hxy j ((Finset.mem_insert.mp hj).resolve_left hne)
      obtain ⟨a, ha, htrue⟩ := ih (part true) (hs true)
      obtain ⟨b, hb, hfalse⟩ := ih (part false) (hs false)
      have he : (fun x : Bits n => cond (x i) (part true x) (part false x)) = f := by
        funext x
        have hu : f (Function.update x i (x i)) = f x := by rw [Function.update_eq_self]
        cases hx : x i <;> rw [hx] at hu <;> exact hu
      have hc := (avail_input (emptyCircuit n) i).free.mux htrue hfalse
      rw [he] at hc
      exact ⟨_, by omega, hc⟩
    · have hs (x y : Bits n) (hxy : ∀ i : Fin n, i.val ∈ S → x i = y i) : f x = f y := by
        apply h
        intro i hi
        exact hxy i ((Finset.mem_insert.mp hi).resolve_left (by omega))
      obtain ⟨b, hb, hc⟩ := ih f hs
      exact ⟨b, by omega, hc⟩

theorem visible_upper (C : Circuit (n+m) s) (S : Finset ℕ)
    (h : ∀ x y : Bits n, (∀ i : Fin n, i.val ∈ S → x i = y i) →
      (accepts C x ↔ accepts C y)) :
    ∃ t ≤ 5 * 2^S.card + 2, ∃ D : Circuit n t, ∀ x, accepts C x ↔ D.eval x = true := by
  classical
  let f : Signal n := fun x => decide (accepts C x)
  have hf (x y : Bits n) (he : ∀ i : Fin n, i.val ∈ S → x i = y i) : f x = f y :=
    Bool.eq_iff_iff.mpr (by simpa [f] using h x y he)
  obtain ⟨b, hb, hc⟩ := visible_cost f S hf
  obtain ⟨t, ht, D, hd⟩ := hc.realize
  exact ⟨t, by omega, D, fun x => by simp [hd, f]⟩

end PvsNP.Projection
