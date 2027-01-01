import PvsNP.CircuitSimulation

/-!
# Discarding unused bits before eliminating witnesses

For an s-gate circuit at most 2s distinct wires are named as sources.
Including the output wire handles the case of zero gates. We keep one
slot per such wire on each of the input and witness sides. Multiple reads
of the same witness bit must use the same slot.
-/

namespace PvsNP.Projection

open Simulation

variable {n m s : ℕ}

def accepts (C : Circuit (n + m) s) (x : Bits n) : Prop :=
  ∃ w : Bits m, C.eval (Fin.append x w) = true

def support (C : Circuit n s) : Finset ℕ :=
  insert (n + s - 1) ((Finset.univ.image fun j => (C j).1.val) ∪
    (Finset.univ.image fun j => (C j).2.val))

theorem support_size (C : Circuit n s) : (support C).card ≤ 2 * s + 1 := by
  unfold support
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl |>.trans ?_)
  rw [two_mul]
  have bound (f : Fin s → ℕ) : (Finset.univ.image f).card ≤ s := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := f))
  exact Nat.add_le_add (Nat.add_le_add (bound _) (bound _)) le_rfl

theorem eval_eq (C : Circuit n s) {x y : Bits n}
    (h : ∀ i : Fin n, i.val ∈ support C → x i = y i) : C.eval x = C.eval y := by
  suffices ∀ (t j : ℕ), j ∈ support C → wires C x t j = wires C y t j from
    this s _ (Finset.mem_insert_self _ _)
  intro t
  induction t with
  | zero =>
    intro j hj
    by_cases hjn : j < n
    · simpa only [wires, dite_eq_left hjn] using h ⟨j,hjn⟩ hj
    · simp [wires, hjn]
  | succ t ih =>
    intro j hj
    simp only [wires]
    split
    next ht =>
      rw [ih _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨t,ht.1⟩, Finset.mem_univ _, rfl⟩))),
        ih _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨t,ht.1⟩, Finset.mem_univ _, rfl⟩)))]
    next => exact ih _ hj

noncomputable section

def compress (S : Finset ℕ) (offset : ℕ) (x : Bits n) : Bits S.card :=
  fun i => if h : (S.equivFin.symm i).val - offset < n then
    x ⟨_, h⟩ else false

def expand (S : Finset ℕ) (offset n : ℕ) (z : Bits S.card) : Bits n :=
  fun i => if h : offset + i.val ∈ S then z (S.equivFin ⟨_, h⟩) else false

theorem recover {S : Finset ℕ} (d : ℕ) (x : Bits n) (i : Fin n) (hi : d + i.val ∈ S) :
    expand S d n (compress S d x) i = x i := by
  simp [expand, hi, compress, i.isLt]

theorem compress_avail (S : Finset ℕ) (d n : ℕ) (i : Fin S.card) :
    Avail (emptyCircuit n) (fun x => compress S d x i) := by
  by_cases h : (S.equivFin.symm i).val - d < n
  · simpa only [compress, dite_eq_left h] using (avail_input (emptyCircuit n) ⟨_, h⟩)
  · simpa only [compress, dite_eq_right h] using (avail_false (emptyCircuit n))

def restore (S : Finset ℕ) (n m : ℕ) (z : Bits (S.card + S.card)) : Bits (n+m) :=
  Fin.append (expand S 0 n fun i => z (Fin.castAdd S.card i))
    (expand S n m fun i => z (Fin.natAdd S.card i))

theorem restore_avail (S : Finset ℕ) (n m : ℕ) (j : Fin (n+m)) :
    Avail (emptyCircuit (S.card + S.card)) (fun z => restore S n m z j) := by
  induction j using Fin.addCases with
  | left i =>
    by_cases h : 0 + i.val ∈ S
    · simp only [restore, Fin.append_left, expand, dite_eq_left h]
      exact avail_input _ _
    · simp only [restore, Fin.append_left, expand, dite_eq_right h]
      exact avail_false _
  | right i =>
    by_cases h : n + i.val ∈ S
    · simp only [restore, Fin.append_right, expand, dite_eq_left h]
      exact avail_input _ _
    · simp only [restore, Fin.append_right, expand, dite_eq_right h]
      exact avail_false _

theorem eval_compress (C : Circuit (n+m) s) (x : Bits n) (w : Bits m) :
    C.eval (Fin.append x w) =
      C.eval (Fin.append (expand (support C) 0 n (compress (support C) 0 x))
        (expand (support C) n m (compress (support C) n w))) := by
  apply eval_eq
  intro i
  induction i using Fin.addCases with
  | left i =>
    intro hi
    rw [Fin.append_left, Fin.append_left, recover 0 x i (by simpa using hi)]
  | right i =>
    intro hi
    rw [Fin.append_right, Fin.append_right, recover n w i hi]

theorem accepts_compress (C : Circuit (n+m) s) (x : Bits n) :
    accepts C x ↔ ∃ w : Bits (support C).card, C.eval (restore (support C) n m
      (Fin.append (compress (support C) 0 x) w)) = true := by
  simp only [restore, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨compress (support C) n w, (eval_compress C x w).symm.trans hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨expand (support C) n m w, ?_⟩
    refine Eq.trans (eval_eq C ?_) hw
    intro i
    induction i using Fin.addCases with
    | left i =>
      intro hi
      rw [Fin.append_left, Fin.append_left, recover 0 x i (by simpa using hi)]
    | right i => simp

end
end PvsNP.Projection
