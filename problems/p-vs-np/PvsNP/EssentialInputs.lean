import PvsNP.SignalSubstitution

/-!
# Sharp input count for NAND circuits

Trace a set of queried wires backwards through the gates. Only a queried
gate needs to be replaced by its sources, and the replacement adds at
most one wire. A chain of s NAND gates attains the resulting s+1 bound.
-/

namespace PvsNP.Projection
open Simulation

variable {n s : ℕ}

/-- A set of k wire values after t gates depends on at most k+t inputs.
Sources that have not fired yet read false in the project's semantics. -/
theorem backtrack (C : Circuit n s) (t : ℕ) (ht : t ≤ s) (Q : Finset ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card ≤ Q.card + t ∧
      ∀ x y : Bits n, (∀ i : Fin n, i.val ∈ S → x i = y i) →
        ∀ j ∈ Q, wires C x t j = wires C y t j := by
  induction t generalizing Q with
  | zero =>
    refine ⟨Q ∩ Finset.range n, Finset.inter_subset_right,
      Finset.card_le_card Finset.inter_subset_left, fun x y he j hj => ?_⟩
    by_cases hi : j < n
    · simp only [wires, dite_eq_left hi]
      exact he ⟨j,hi⟩ (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr hi⟩)
    · simp [wires, hi]
  | succ t ih =>
    have hlt : t < s := ht
    by_cases hq : n+t ∈ Q
    · let a := (C ⟨t,hlt⟩).1.val
      let b := (C ⟨t,hlt⟩).2.val
      let T := insert a (insert b (Q.erase (n+t)))
      have hc : T.card ≤ Q.card + 1 := by
        have h₁ := Finset.card_insert_le a (insert b (Q.erase (n+t)))
        have h₂ := Finset.card_insert_le b (Q.erase (n+t))
        have h₃ := Finset.card_erase_add_one hq
        unfold T
        omega
      obtain ⟨S, hs, hsize, h⟩ := ih hlt.le T
      refine ⟨S, hs, by omega, fun x y he j hj => ?_⟩
      by_cases hnew : j = n + t
      · have ha := h x y he a (Finset.mem_insert_self _ _)
        have hb := h x y he b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        simp only [wires, dite_eq_left (And.intro hlt hnew)]
        rw [ha, hb]
      · simp only [wires, hnew, and_false, dite_false]
        exact h x y he j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hnew, hj⟩)))
    · obtain ⟨S, hs, hsize, h⟩ := ih hlt.le Q
      refine ⟨S, hs, by omega, fun x y he j hj => ?_⟩
      have hne : j ≠ n + t := fun e => hq (e ▸ hj)
      simpa only [wires, hne, and_false, dite_false] using h x y he j hj

theorem input_bound (C : Circuit n s) :
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card ≤ s + 1 ∧
      ∀ x y : Bits n, (∀ i : Fin n, i.val ∈ S → x i = y i) → C.eval x = C.eval y := by
  obtain ⟨S, hs, hsize, h⟩ := backtrack C s le_rfl {n + s - 1}
  rw [Finset.card_singleton] at hsize
  exact ⟨S, hs, by omega, fun x y he => h x y he _ (Finset.mem_singleton_self _)⟩

/-- Every index admits two inputs differing only there and giving
different outputs. The pair can vary with the index. -/
def Essential (f : Signal n) : Prop :=
  ∀ i : Fin n, ∃ x y : Bits n, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem essential_lower (C : Circuit n s) (h : Essential C.eval) : n ≤ s+1 := by
  obtain ⟨S, _, hs, he⟩ := input_bound C
  have hr : Finset.range n ⊆ S := by
    intro i hi
    obtain ⟨x, y, hx, hne⟩ := h ⟨i, Finset.mem_range.mp hi⟩
    by_contra hn
    apply hne
    apply he x y
    intro j hj
    apply hx
    intro e
    subst j
    exact hn hj
  simpa using (Finset.card_le_card hr).trans hs

private theorem essential_cons {f : Signal (n+1)} (h : Essential f) :
    Essential (fun x : Bits (n+1+1) => !(x 0 && f (Fin.tail x))) := by
  intro i
  induction i using Fin.cases with
  | zero =>
    have ht : ∃ x, f x = true := by
      obtain ⟨x, y, _, hne⟩ := h 0
      cases he : f x
      · exact ⟨y, by cases hy : f y <;> simp_all⟩
      · exact ⟨x, he⟩
    obtain ⟨x, hx⟩ := ht
    refine ⟨Fin.cons true x, Fin.cons false x, ?_, by simp [hx]⟩
    intro j hj
    induction j using Fin.cases with
    | zero => contradiction
    | succ j => simp
  | succ i =>
    obtain ⟨x, y, he, hne⟩ := h i
    refine ⟨Fin.cons true x, Fin.cons true y, ?_, by simp [hne]⟩
    intro j hj
    induction j using Fin.cases with
    | zero => simp
    | succ j => simpa using he j (mt (congrArg Fin.succ) hj)

/-- Extend a NAND chain by one fresh input. -/
theorem essential_chain (s : ℕ) : ∃ C : Circuit (s+1) s, Essential C.eval := by
  induction s with
  | zero =>
    refine ⟨emptyCircuit 1, fun i => ⟨fun _ => true, fun _ => false, ?_, by decide⟩⟩
    intro j hj
    exact False.elim (hj (by omega))
  | succ s ih =>
    obtain ⟨C, hc⟩ := ih
    obtain ⟨D, _, hd⟩ := substitute_signals (emptyCircuit (s+1+1)) C
      (fun x => Fin.tail x) (fun i => avail_input _ i.succ)
    have hav : Avail D (fun x => C.eval (Fin.tail x)) := hd (s+1+s-1)
    obtain ⟨E, _, he⟩ := add_gate (avail_input D 0) hav
    have h : Essential E.eval := he.symm ▸ essential_cons hc
    have hex : ∃ D : Circuit (s+1+1) (0+s+1), Essential D.eval := ⟨E,h⟩
    rw [Nat.zero_add] at hex
    exact hex

theorem tight_size (s : ℕ) :
    ∃ C : Circuit (s+1) s, ∀ t < s, ∀ D : Circuit (s+1) t, C.eval ≠ D.eval := by
  obtain ⟨C, hc⟩ := essential_chain s
  refine ⟨C, fun t ht D he => ?_⟩
  rw [he] at hc
  have := essential_lower D hc
  omega

end PvsNP.Projection
