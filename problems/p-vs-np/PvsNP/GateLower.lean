import PvsNP.GateCount
import PvsNP.Khrapchenko

/-!
# An explicit circuit lower bound, and formulas as circuits

* `card_le_of_dep`: a function that depends on all `n` of its inputs has no NAND circuit
  with fewer than `n - 1` gates.
* `parity_size`: so parity of `n` bits needs at least `n - 1` gates.

This bound is linear, and it is close to the state of the art: for circuits over a complete
basis the best lower bounds known for any explicit function are also linear in `n`. The
theorem `OneTape.no_machine_of_circuit_lower_bound` would need a superpolynomial one.

* `Formula.size_eval`: a formula is a circuit, with two gates for each conjunction, three
  for each disjunction and one for each negated variable.
-/

namespace PvsNP.Gates

open Finset

variable {ι : Type}

/-- `f` depends on the input `i`: two inputs that differ only at `i` get different values. -/
def Dep (f : BFun ι) (i : ι) : Prop :=
  ∃ x y : ι → Bool, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem dep_nand {a b : BFun ι} {i : ι} (h : Dep (nand a b) i) : Dep a i ∨ Dep b i := by
  obtain ⟨x, y, hxy, hne⟩ := h
  by_contra hcon
  have ha : a x = a y := by
    by_contra hax
    exact hcon (Or.inl ⟨x, y, hxy, hax⟩)
  have hb : b x = b y := by
    by_contra hbx
    exact hcon (Or.inr ⟨x, y, hxy, hbx⟩)
  exact hne (by simp [nand, ha, hb])

/-- A free wire depends on at most one input. -/
theorem dep_free {f : BFun ι} (hf : Free f) (i j : ι) (hi : Dep f i) (hj : Dep f j) : i = j := by
  rcases hf with ⟨k, rfl⟩ | ⟨c, rfl⟩
  · have h1 : i = k := by
      obtain ⟨x, y, hxy, hne⟩ := hi
      by_contra hik
      exact hne (hxy k (Ne.symm hik))
    have h2 : j = k := by
      obtain ⟨x, y, hxy, hne⟩ := hj
      by_contra hjk
      exact hne (hxy k (Ne.symm hjk))
    rw [h1, h2]
  · obtain ⟨x, y, -, hne⟩ := hi
    exact absurd rfl hne

variable [Fintype ι]

open Classical in
/-- The inputs that some function in `G` depends on. -/
noncomputable def deps (G : Finset (BFun ι)) : Finset ι :=
  univ.filter fun i => ∃ g ∈ G, Dep g i

/-- A program with `s` gates, read at `m` wires, depends on at most `s + m` inputs. -/
theorem deps_le {L : List (BFun ι)} (hL : Prog L) :
    ∀ G : Finset (BFun ι), (∀ g ∈ G, Avail L g) → (deps G).card ≤ L.length + G.card := by
  classical
  induction hL with
  | nil =>
    intro G hG
    have hfree : ∀ g ∈ G, Free g := fun g hg => (hG g hg).resolve_left (by simp)
    calc (deps G).card
        ≤ (G.biUnion fun g => univ.filter fun i => Dep g i).card := card_le_card (by
          intro i hi
          obtain ⟨g, hg, hd⟩ := (mem_filter.mp hi).2
          exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨mem_univ _, hd⟩⟩)
      _ ≤ ∑ g ∈ G, (univ.filter fun i => Dep g i).card := card_biUnion_le
      _ ≤ ∑ _g ∈ G, 1 := sum_le_sum fun g hg => card_le_one.mpr fun i hi j hj =>
          dep_free (hfree g hg) i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
      _ = G.card := by simp
      _ ≤ ([] : List (BFun ι)).length + G.card := by simp
  | @snoc L a b hL ha hb ih =>
    intro G hG
    rw [List.length_append, List.length_singleton]
    by_cases hf : nand a b ∈ G
    · have hG' : ∀ g ∈ insert a (insert b (G.erase (nand a b))), Avail L g := by
        intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · exact ha
        rcases mem_insert.mp hg with rfl | hg
        · exact hb
        have hg' := mem_erase.mp hg
        rcases hG g hg'.2 with hmem | hfree
        · rcases List.mem_append.mp hmem with h | h
          · exact Or.inl h
          · exact absurd (List.mem_singleton.mp h) hg'.1
        · exact Or.inr hfree
      have hsub : deps G ⊆ deps (insert a (insert b (G.erase (nand a b)))) := by
        intro i hi
        obtain ⟨g, hg, hd⟩ := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_cases hgf : g = nand a b
        · subst hgf
          rcases dep_nand hd with h | h
          · exact ⟨a, mem_insert_self _ _, h⟩
          · exact ⟨b, mem_insert_of_mem (mem_insert_self _ _), h⟩
        · exact ⟨g, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hgf, hg⟩)), hd⟩
      have h1 := card_insert_le a (insert b (G.erase (nand a b)))
      have h2 := card_insert_le b (G.erase (nand a b))
      have h3 := card_erase_of_mem hf
      have h4 : 0 < G.card := card_pos.mpr ⟨_, hf⟩
      have h5 := ih _ hG'
      have h6 := card_le_card hsub
      omega
    · have hG' : ∀ g ∈ G, Avail L g := by
        intro g hg
        rcases hG g hg with hmem | hfree
        · rcases List.mem_append.mp hmem with h | h
          · exact Or.inl h
          · exact absurd (List.mem_singleton.mp h ▸ hg) hf
        · exact Or.inr hfree
      have h5 := ih G hG'
      omega

/-- **A linear lower bound.** A function that depends on all its `n` inputs needs at least
`n - 1` gates. -/
theorem card_le_of_dep {f : BFun ι} {s : ℕ} (h : Size f s) (hdep : ∀ i, Dep f i) :
    Fintype.card ι ≤ s + 1 := by
  classical
  obtain ⟨L, hL, hlen, hav⟩ := h
  have h1 := deps_le hL {f} (fun g hg => by rw [mem_singleton.mp hg]; exact hav)
  have h2 : deps ({f} : Finset (BFun ι)) = univ :=
    eq_univ_iff_forall.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _, f, mem_singleton_self f, hdep i⟩
  rw [h2, card_univ, card_singleton] at h1
  omega

/-- Parity of `n` bits needs at least `n - 1` NAND gates. -/
theorem parity_size {n s : ℕ} (h : Size (parity : BFun (Fin n)) s) : n ≤ s + 1 := by
  have h1 := card_le_of_dep h fun i =>
    ⟨fun _ => false, flipAt (fun _ => false) i,
      fun j hj => (flipAt_of_ne (fun _ : Fin n => false) hj).symm, by
      rw [parity_flipAt]
      cases parity (fun _ : Fin n => false) <;> simp⟩
  simpa using h1

end PvsNP.Gates

namespace PvsNP

open PvsNP.Gates

/-- The number of NAND gates used to evaluate a formula directly. -/
def Formula.gates {n : ℕ} : Formula n → ℕ
  | .const _ => 0
  | .lit _ c => if c then 0 else 1
  | .and F G => F.gates + G.gates + 2
  | .or F G => F.gates + G.gates + 3

theorem Formula.reach_eval {n : ℕ} (F : Formula n) :
    Reach F.gates ({F.eval} : Set (BFun (Fin n))) := by
  induction F with
  | const c =>
    refine ⟨[], Prog.nil, Nat.zero_le _, fun f hf => ?_⟩
    rw [Set.mem_singleton_iff.mp hf]
    exact Or.inr (Or.inr ⟨c, rfl⟩)
  | lit i c =>
    cases c
    · have h := (reach_empty (ι := Fin n)).neg (a := fun x => x i) (Or.inr (Or.inl ⟨i, rfl⟩))
      refine h.mono (by simp [Formula.gates]) ?_
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      refine Set.mem_insert_iff.mpr (Or.inl ?_)
      funext x
      simp [Formula.eval]
    · refine ⟨[], Prog.nil, Nat.zero_le _, fun f hf => ?_⟩
      rw [Set.mem_singleton_iff.mp hf]
      exact Or.inr (Or.inl ⟨i, by funext x; simp [Formula.eval]⟩)
  | and F G ihF ihG =>
    have h := (ihF.union ihG).conj (a := F.eval) (b := G.eval)
      (Or.inl (Or.inl (Set.mem_singleton _))) (Or.inl (Or.inr (Set.mem_singleton _)))
    refine h.mono (le_refl _) ?_
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact Set.mem_insert_iff.mpr (Or.inl (funext fun x => rfl))
  | or F G ihF ihG =>
    have h := (ihF.union ihG).disj (a := F.eval) (b := G.eval)
      (Or.inl (Or.inl (Set.mem_singleton _))) (Or.inl (Or.inr (Set.mem_singleton _)))
    refine h.mono (le_refl _) ?_
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact Set.mem_insert_iff.mpr (Or.inl (funext fun x => rfl))

/-- A formula is a circuit. -/
theorem Formula.size_eval {n : ℕ} (F : Formula n) : Size F.eval F.gates :=
  F.reach_eval.size (Set.mem_singleton _)

end PvsNP
