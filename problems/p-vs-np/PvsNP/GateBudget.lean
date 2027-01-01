import PvsNP.Shannon

/-!
# Adding gates to the project's NAND circuits

Each circuit exposes all its intermediate signals. Bounds on the extra gates
needed for individual bits can be added to compute an entire layer, after which
any bit of that layer is free to reuse.
-/

namespace PvsNP.Simulation

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Signal (n : ℕ) := Bits n → Bool

variable {n s t u a b c : ℕ} {C : Circuit n s} {D : Circuit n t} {E : Circuit n u}
  {f g h : Signal n}

/-- We can also use the first unwritten wire. Its value is always false, even
on zero-bit inputs, by the semantics of `wires`. -/
def Avail (C : Circuit n s) (f : Signal n) : Prop :=
  ∃ j ≤ n + s, ∀ x, wires C x s j = f x

def Extends (C : Circuit n s) (D : Circuit n t) : Prop :=
  ∀ ⦃f⦄, Avail C f → Avail D f

theorem Extends.refl (C : Circuit n s) : Extends C C := fun _ h => h

theorem Extends.trans (h₁ : Extends C D) (h₂ : Extends D E) : Extends C E :=
  fun _ h => h₂ (h₁ h)

theorem unwritten (C : Circuit n s) (x : Bits n) (t j : ℕ) (hj : n + t ≤ j) :
    wires C x t j = false := by
  induction t with
  | zero => simp [wires, show ¬ j < n by omega]
  | succ t ih =>
    simp only [wires]; rw [dite_eq_right (by omega)]
    exact ih (by omega)

theorem avail_false (C : Circuit n s) : Avail C (fun _ => false) :=
  ⟨n + s, le_rfl, fun x => unwritten C x s _ le_rfl⟩

theorem avail_input (C : Circuit n s) (i : Fin n) : Avail C (fun x => x i) := by
  refine ⟨i.val, by omega, fun x => ?_⟩
  suffices ∀ t, wires C x t i.val = x i from this s
  intro t
  induction t with
  | zero => simp [wires, i.isLt]
  | succ t ih => simp only [wires]; rw [dite_eq_right (by omega), ih]

/-- Add one gate without changing the indices of any existing wires. -/
def snoc (C : Circuit n s) (i j : Fin (n + (s + 1))) : Circuit n (s + 1) :=
  fun k => if hk : k.val < s then
    ((C ⟨k.val, hk⟩).1.castSucc, (C ⟨k.val, hk⟩).2.castSucc) else (i, j)

theorem snoc_prefix (C : Circuit n s) (i j : Fin (n + (s + 1))) (x : Bits n)
    (t : ℕ) (ht : t ≤ s) : wires (snoc C i j) x t = wires C x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    have hl : t < s := ht
    simp only [wires, ih hl.le]
    by_cases hk : k = n + t
    · simp [snoc, hl, hk, show t < s + 1 by omega]
    · simp [hk]

theorem extends_snoc (C : Circuit n s) (i j : Fin (n + (s + 1))) :
    Extends C (snoc C i j) := by
  rintro f ⟨k, hk, he⟩
  rcases hk.eq_or_lt with rfl | hlt
  · have : f = fun _ => false :=
      funext fun x => (he x).symm.trans (unwritten C x s _ le_rfl)
    rw [this]
    exact avail_false _
  · refine ⟨k, by omega, fun x => ?_⟩
    simp [wires, hlt.ne, snoc_prefix C i j x s le_rfl, he]

theorem add_gate (hf : Avail C f) (hg : Avail C g) :
    ∃ D : Circuit n (s + 1), Extends C D ∧ D.eval = fun x => !(f x && g x) := by
  obtain ⟨i, hi, ei⟩ := hf
  obtain ⟨j, hj, ej⟩ := hg
  let i' : Fin (n + (s + 1)) := ⟨i, by omega⟩
  let j' : Fin (n + (s + 1)) := ⟨j, by omega⟩
  refine ⟨snoc C i' j', extends_snoc _ _ _, ?_⟩
  funext x
  change wires _ x (s + 1) (n + s) = _
  simp only [wires, snoc_prefix C i' j' x s le_rfl]
  simp [snoc, i', j', ei x, ej x]

theorem avail_eval (C : Circuit n s) : Avail C C.eval :=
  ⟨n + s - 1, by omega, fun _ => rfl⟩

theorem finish (hf : Avail C f) : ∃ D : Circuit n (s + 2), D.eval = f := by
  obtain ⟨D, _, hd⟩ := add_gate hf hf
  obtain ⟨E, _, he⟩ := add_gate (avail_eval D) (avail_eval D)
  exact ⟨E, by rw [he, hd]; simp⟩

/-- The signal can be computed with at most b new gates, even if other
signals have already been added to the circuit. -/
def Cost (C : Circuit n s) (b : ℕ) (f : Signal n) : Prop :=
  ∀ ⦃t⦄ (D : Circuit n t), Extends C D →
    ∃ u ≤ t + b, ∃ E : Circuit n u, Extends D E ∧ Avail E f

theorem Avail.free (hf : Avail C f) : Cost C 0 f :=
  fun _ D hD => ⟨_, by omega, D, Extends.refl D, hD hf⟩

theorem Cost.weaken (hf : Cost C a f) (hab : a ≤ b) : Cost C b f := by
  intro t D hD
  obtain ⟨u, hu, he⟩ := hf D hD
  exact ⟨u, by omega, he⟩

theorem Cost.nand (hf : Cost C a f) (hg : Cost C b g) :
    Cost C (a + b + 1) (fun x => !(f x && g x)) := by
  intro t D hD
  obtain ⟨u, hu, E, hE, ef⟩ := hf D hD
  obtain ⟨v, hv, F, hF, fg⟩ := hg E (hD.trans hE)
  obtain ⟨G, hG, eg⟩ := add_gate (hF ef) fg
  exact ⟨_, by omega, G, (hE.trans hF).trans hG, eg ▸ avail_eval G⟩

theorem Cost.mux (hf : Cost C a f) (hg : Cost C b g) (hh : Cost C c h) :
    Cost C (3 * a + b + c + 4) (fun x => cond (f x) (g x) (h x)) := by
  have H := (hf.nand hg).nand ((hf.nand hf).nand hh)
  have e : (fun x => !(!(f x && g x) && !(!(f x && f x) && h x))) =
      fun x => cond (f x) (g x) (h x) := by
    funext x
    cases f x <;> simp
  rw [e] at H
  exact H.weaken (by omega)

theorem cost_const (C : Circuit n s) (y : Bool) : Cost C 1 (fun _ => y) := by
  have hf := (avail_false C).free
  cases y with
  | false => exact hf.weaken (by decide)
  | true => exact hf.nand hf

theorem cost_input_test (C : Circuit n s) (i : Fin n) (p : Bool → Bool) :
    Cost C 6 (fun x => p (x i)) := by
  have H := (avail_input C i).free.mux (cost_const C (p true)) (cost_const C (p false))
  have e : (fun x : Bits n => cond (x i) (p true) (p false)) = fun x => p (x i) := by
    funext x
    cases x i <;> rfl
  rw [e] at H
  exact H

/-- All Boolean tests of a value can be computed at the given cost. -/
def Known {α : Type} (C : Circuit n s) (b : ℕ) (v : Bits n → α) : Prop :=
  ∀ p : α → Bool, Cost C b (fun x => p (v x))

variable {α β : Type} {v : Bits n → α}

theorem Known.map (hv : Known C b v) (F : α → β) :
    Known C b (fun x => F (v x)) := fun p => hv (fun y => p (F y))

theorem Known.weaken (hv : Known C a v) (hab : a ≤ b) : Known C b v :=
  fun p => (hv p).weaken hab

def selectCost (α : Type) [Fintype α] (a b : ℕ) : ℕ :=
  Fintype.card α * (3 * a + b + 4)

/-- Select among finitely many signals using a known control value. -/
theorem Known.select [Fintype α] (hv : Known C a v) (G : α → Signal n)
    (hg : ∀ y, Cost C b (G y)) :
    Cost C (selectCost α a b) (fun x => G (v x) x) := by
  classical
  suffices ∀ S : Finset α, Cost C (S.card * (3 * a + b + 4))
      (fun x => if v x ∈ S then G (v x) x else false) by
    simpa [selectCost] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (avail_false C).free
  | @insert y S hy ih =>
    have H := (hv (fun z => decide (z = y))).mux (hg y) ih
    have e : (fun x => cond (decide (v x = y)) (G y x)
        (if v x ∈ S then G (v x) x else false)) =
        (fun x => if v x ∈ insert y S then G (v x) x else false) := by
      funext x
      by_cases h : v x = y <;> simp [h]
    rw [e] at H
    apply H.weaken
    rw [Finset.card_insert_of_notMem hy, Nat.add_mul, one_mul]
    omega

/-- Synthesize a whole layer. Each new signal can then be used any number
of times without paying for it again. -/
theorem layer [Fintype α] (G : α → Signal n) (hg : ∀ i, Cost C b (G i)) :
    ∃ t ≤ s + Fintype.card α * b, ∃ D : Circuit n t, Extends C D ∧ ∀ i, Avail D (G i) := by
  classical
  suffices ∀ S : Finset α, ∃ t ≤ s + S.card * b,
      ∃ D : Circuit n t, Extends C D ∧ ∀ i ∈ S, Avail D (G i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨s, by simp, C, Extends.refl C, by simp⟩
  | @insert y S hy ih =>
    obtain ⟨t, ht, D, hD, hd⟩ := ih
    obtain ⟨u, hu, E, hE, he⟩ := hg y D hD
    rw [Finset.card_insert_of_notMem hy, Nat.add_mul, one_mul]
    refine ⟨u, by omega, E, hD.trans hE, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact he
    · exact hE (hd i hi)

end PvsNP.Simulation

