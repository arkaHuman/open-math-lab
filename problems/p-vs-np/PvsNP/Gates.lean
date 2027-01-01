import Mathlib

/-!
# Straight-line programs over NAND

A Boolean circuit, written as the list of the functions its gates compute, in order: every
entry is the NAND of two things that are available at that point, namely earlier entries,
inputs, or constants. The length of the list is the number of gates.

* `Prog L`: the list `L` is such a program.
* `Size f s`: `f` is computed by a program with at most `s` gates.
* `Prog.subst`: programs compose. Feeding the inputs of one program with the wires of
  another costs the sum of the two sizes.
* `Reach s F`: all the functions in the set `F` are computed together by one program with at
  most `s` gates. The rules `Reach.gate`, `Reach.union`, `Reach.subst_many`,
  `Reach.disj_many` let one build big circuits without ever handling wire numbers.
* `exists_reach`: every Boolean function on finitely many inputs has a program.
-/

namespace PvsNP.Gates

variable {ι κ : Type}

/-- Boolean functions of the inputs `ι`. -/
abbrev BFun (ι : Type) := (ι → Bool) → Bool

/-- A wire that needs no gate: an input or a constant. -/
def Free (f : BFun ι) : Prop := (∃ i, f = fun x => x i) ∨ ∃ c : Bool, f = fun _ => c

/-- The NAND of two functions. -/
def nand (a b : BFun ι) : BFun ι := fun x => !(a x && b x)

/-- `f` is available in the program `L`: it is computed by a gate, or it is free. -/
def Avail (L : List (BFun ι)) (f : BFun ι) : Prop := f ∈ L ∨ Free f

/-- A straight-line program: each gate is the NAND of two available wires. -/
inductive Prog : List (BFun ι) → Prop
  | nil : Prog []
  | snoc {L : List (BFun ι)} {a b : BFun ι} :
      Prog L → Avail L a → Avail L b → Prog (L ++ [nand a b])

/-- `f` is computed by a circuit with at most `s` NAND gates. -/
def Size (f : BFun ι) (s : ℕ) : Prop := ∃ L, Prog L ∧ L.length ≤ s ∧ Avail L f

theorem Avail.append_right {L : List (BFun ι)} {f : BFun ι} (h : Avail L f)
    (L' : List (BFun ι)) : Avail (L ++ L') f :=
  Or.elim h (fun h => Or.inl (List.mem_append_left _ h)) Or.inr

theorem Avail.append_left {L : List (BFun ι)} {f : BFun ι} (h : Avail L f)
    (L' : List (BFun ι)) : Avail (L' ++ L) f :=
  Or.elim h (fun h => Or.inl (List.mem_append_right _ h)) Or.inr

theorem Prog.append {L L' : List (BFun ι)} (h : Prog L) (h' : Prog L') : Prog (L ++ L') := by
  induction h' with
  | nil => rwa [List.append_nil]
  | snoc _ ha hb ih =>
    rw [← List.append_assoc]
    exact Prog.snoc ih (ha.append_left _) (hb.append_left _)

/-- Substitute the wires `h j` for the inputs of `g`. -/
def comp (h : κ → BFun ι) (g : BFun κ) : BFun ι := fun x => g fun j => h j x

theorem Avail.subst {L : List (BFun κ)} {g : BFun κ} (hg : Avail L g) (H : List (BFun ι))
    (h : κ → BFun ι) (hh : ∀ j, Avail H (h j)) : Avail (H ++ L.map (comp h)) (comp h g) := by
  rcases hg with hg | ⟨j, rfl⟩ | ⟨c, rfl⟩
  · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  · exact (hh j).append_right _
  · exact Or.inr (Or.inr ⟨c, rfl⟩)

/-- **Composition of programs.** -/
theorem Prog.subst {L : List (BFun κ)} (hL : Prog L) {H : List (BFun ι)} (hH : Prog H)
    (h : κ → BFun ι) (hh : ∀ j, Avail H (h j)) : Prog (H ++ L.map (comp h)) := by
  induction hL with
  | nil => simpa using hH
  | snoc _ ha hb ih =>
    rw [List.map_append, ← List.append_assoc]
    exact Prog.snoc ih (ha.subst H h hh) (hb.subst H h hh)

/-! ## Building circuits without wire numbers -/

/-- `f` is in the set `F` or free. -/
def AvailS (F : Set (BFun ι)) (f : BFun ι) : Prop := f ∈ F ∨ Free f

/-- One program with at most `s` gates computes every function in `F`. -/
def Reach (s : ℕ) (F : Set (BFun ι)) : Prop :=
  ∃ L, Prog L ∧ L.length ≤ s ∧ ∀ f ∈ F, Avail L f

theorem Reach.mono {s s' : ℕ} {F F' : Set (BFun ι)} (h : Reach s F) (hs : s ≤ s')
    (hF : F' ⊆ F) : Reach s' F' := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  exact ⟨L, hL, hlen.trans hs, fun f hf => hav f (hF hf)⟩

theorem reach_empty : Reach 0 (∅ : Set (BFun ι)) :=
  ⟨[], Prog.nil, le_refl _, fun _ hf => False.elim hf⟩

theorem Reach.size {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {f : BFun ι} (hf : f ∈ F) :
    Size f s := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  exact ⟨L, hL, hlen, hav f hf⟩

theorem Reach.union {s s' : ℕ} {F F' : Set (BFun ι)} (h : Reach s F) (h' : Reach s' F') :
    Reach (s + s') (F ∪ F') := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  obtain ⟨L', hL', hlen', hav'⟩ := h'
  refine ⟨L ++ L', hL.append hL', by rw [List.length_append]; omega, fun f hf => ?_⟩
  rcases hf with hf | hf
  · exact (hav f hf).append_right _
  · exact (hav' f hf).append_left _

/-- Add one gate. -/
theorem Reach.gate {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a b : BFun ι}
    (ha : AvailS F a) (hb : AvailS F b) : Reach (s + 1) (insert (nand a b) F) := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  have ha' : Avail L a := Or.elim ha (hav a) Or.inr
  have hb' : Avail L b := Or.elim hb (hav b) Or.inr
  refine ⟨L ++ [nand a b], Prog.snoc hL ha' hb',
    by rw [List.length_append, List.length_singleton]; omega, fun f hf => ?_⟩
  rcases hf with rfl | hf
  · exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  · exact (hav f hf).append_right _

theorem nand_self (a : BFun ι) : nand a a = fun x => !a x := by
  funext x
  simp [nand]

/-- Negation costs one gate. -/
theorem Reach.neg {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a : BFun ι} (ha : AvailS F a) :
    Reach (s + 1) (insert (fun x => !a x) F) := by
  have h1 := h.gate ha ha
  rwa [nand_self] at h1

/-- Conjunction costs two gates. -/
theorem Reach.conj {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a b : BFun ι}
    (ha : AvailS F a) (hb : AvailS F b) : Reach (s + 2) (insert (fun x => a x && b x) F) := by
  have h1 := h.gate ha hb
  have h2 := h1.gate (a := nand a b) (b := nand a b) (Or.inl (Set.mem_insert _ _))
    (Or.inl (Set.mem_insert _ _))
  have e : nand (nand a b) (nand a b) = fun x => a x && b x := by
    funext x
    simp only [nand]
    cases a x <;> cases b x <;> rfl
  rw [e] at h2
  exact h2.mono (by omega) (Set.insert_subset_insert (Set.subset_insert _ _))

/-- Disjunction costs three gates. -/
theorem Reach.disj {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {a b : BFun ι}
    (ha : AvailS F a) (hb : AvailS F b) : Reach (s + 3) (insert (fun x => a x || b x) F) := by
  have h1 := h.gate ha ha
  have hb1 : AvailS (insert (nand a a) F) b :=
    Or.elim hb (fun h => Or.inl (Set.mem_insert_of_mem _ h)) Or.inr
  have h2 := h1.gate hb1 hb1
  have h3 := h2.gate (a := nand a a) (b := nand b b)
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (Or.inl (Set.mem_insert _ _))
  have e : nand (nand a a) (nand b b) = fun x => a x || b x := by
    funext x
    simp only [nand]
    cases a x <;> cases b x <;> rfl
  rw [e] at h3
  exact h3.mono (by omega)
    (Set.insert_subset_insert ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

/-- The disjunction of a list of available wires costs three gates per wire. -/
theorem Reach.disj_many {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) (as : List (BFun ι))
    (hav : ∀ a ∈ as, AvailS F a) :
    Reach (s + 3 * as.length) (insert (fun x => as.any fun a => a x) F) := by
  induction as with
  | nil =>
    obtain ⟨L, hL, hlen, hF⟩ := h
    refine ⟨L, hL, Nat.le_add_right_of_le hlen, fun f hf => ?_⟩
    rcases hf with rfl | hf
    · exact Or.inr (Or.inr ⟨false, rfl⟩)
    · exact hF f hf
  | cons a as ih =>
    have ih' := ih fun a' hmem => hav a' (List.mem_cons_of_mem _ hmem)
    have ha : AvailS (insert (fun x => as.any fun a => a x) F) a :=
      Or.elim (hav a (by simp)) (fun h => Or.inl (Set.mem_insert_of_mem _ h)) Or.inr
    have step := ih'.disj (a := a) (b := fun x => as.any fun a => a x) ha
      (Or.inl (Set.mem_insert _ _))
    refine step.mono (by rw [List.length_cons]; omega) ?_
    rintro f (rfl | hf)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hf)

/-- Plug a program into wires that are already there. -/
theorem Reach.subst {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {L : List (BFun κ)}
    (hL : Prog L) (hh : κ → BFun ι) (hav : ∀ j, AvailS F (hh j)) :
    Reach (s + L.length) (F ∪ {f | ∃ g, Avail L g ∧ f = comp hh g}) := by
  obtain ⟨H, hH, hlen, hF⟩ := h
  have hav' : ∀ j, Avail H (hh j) := fun j => Or.elim (hav j) (hF _) Or.inr
  refine ⟨H ++ L.map (comp hh), hL.subst hH hh hav',
    by rw [List.length_append, List.length_map]; omega, fun f hf => ?_⟩
  rcases hf with hf | ⟨g, hg, rfl⟩
  · exact (hF f hf).append_right _
  · exact hg.subst H hh hav'

/-- Plug in many copies of one program. -/
theorem Reach.subst_many {s : ℕ} {F : Set (BFun ι)} (h : Reach s F) {L : List (BFun κ)}
    (hL : Prog L) (hs : List (κ → BFun ι)) (hav : ∀ hh ∈ hs, ∀ j, AvailS F (hh j)) :
    Reach (s + hs.length * L.length)
      (F ∪ {f | ∃ hh ∈ hs, ∃ g, Avail L g ∧ f = comp hh g}) := by
  induction hs with
  | nil =>
    refine h.mono (Nat.le_add_right _ _) ?_
    rintro f (hf | ⟨hh, hmem, -⟩)
    · exact hf
    · simp at hmem
  | cons hh hs ih =>
    have ih' := ih fun hh' hmem => hav hh' (List.mem_cons_of_mem _ hmem)
    have step := ih'.subst hL hh fun j =>
      Or.elim (hav hh (by simp) j) (fun h => Or.inl (Or.inl h)) Or.inr
    refine step.mono ?_ ?_
    · rw [List.length_cons, Nat.add_one_mul]
      exact le_of_eq (Nat.add_assoc _ _ _)
    · rintro f (hf | ⟨hh', hmem, g, hg, rfl⟩)
      · exact Or.inl (Or.inl hf)
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inr ⟨g, hg, rfl⟩
        · exact Or.inl (Or.inr ⟨hh', hmem, g, hg, rfl⟩)

/-- All negated inputs, one gate each. -/
theorem reach_nots (ι : Type) [Fintype ι] :
    Reach (Fintype.card ι) {f : BFun ι | ∃ k, f = fun x => !x k} := by
  classical
  have key : ∀ S : Finset ι, Reach S.card {f : BFun ι | ∃ k ∈ S, f = fun x => !x k} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine reach_empty.mono (Nat.zero_le _) ?_
      rintro f ⟨k, hk, -⟩
      simp at hk
    | insert k S hk ih =>
      have h := ih.neg (a := fun x => x k) (Or.inr (Or.inl ⟨k, rfl⟩))
      refine h.mono (by rw [Finset.card_insert_of_notMem hk]) ?_
      rintro f ⟨k', hk', rfl⟩
      rcases Finset.mem_insert.mp hk' with rfl | hk'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨k', hk', rfl⟩
  refine (key Finset.univ).mono (le_of_eq Finset.card_univ) ?_
  rintro f ⟨k, rfl⟩
  exact ⟨k, Finset.mem_univ k, rfl⟩

/-! ## Every function has a circuit -/

/-- **Every Boolean function on `k` inputs has a NAND circuit with at most `8 * 2 ^ k`
gates.** -/
theorem reach_bound [Fintype κ] (g : BFun κ) :
    Reach (8 * 2 ^ Fintype.card κ) ({g} : Set (BFun κ)) := by
  classical
  have key : ∀ S : Finset κ, ∀ g : BFun κ,
      (∀ x y : κ → Bool, (∀ i ∈ S, x i = y i) → g x = g y) →
      ∃ s, s + 8 ≤ 8 * 2 ^ S.card ∧ Reach s ({g} : Set (BFun κ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g hg
      refine ⟨0, by simp, [], Prog.nil, le_refl _, fun f hf => ?_⟩
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inr (Or.inr ⟨f fun _ => false, funext fun x => hg x _ (by simp)⟩)
    | insert i S hi ih =>
      intro g hg
      have hdep : ∀ c : Bool, ∀ x y : κ → Bool, (∀ k ∈ S, x k = y k) →
          g (Function.update x i c) = g (Function.update y i c) := by
        intro c x y hxy
        apply hg
        intro k hk
        by_cases hki : k = i
        · subst hki
          simp
        · rw [Function.update_of_ne hki, Function.update_of_ne hki]
          exact hxy k ((Finset.mem_insert.mp hk).resolve_left hki)
      obtain ⟨g0, hg0⟩ : ∃ g0 : BFun κ, g0 = fun x => g (Function.update x i false) := ⟨_, rfl⟩
      obtain ⟨g1, hg1⟩ : ∃ g1 : BFun κ, g1 = fun x => g (Function.update x i true) := ⟨_, rfl⟩
      obtain ⟨s0, hs0, h0⟩ := ih g0 (by rw [hg0]; exact hdep false)
      obtain ⟨s1, hs1, h1⟩ := ih g1 (by rw [hg1]; exact hdep true)
      have hU := h0.union h1
      have hA := hU.conj (a := fun x => x i) (b := g1) (Or.inr (Or.inl ⟨i, rfl⟩))
        (Or.inl (Or.inr (Set.mem_singleton _)))
      have hN := hA.neg (a := fun x => x i) (Or.inr (Or.inl ⟨i, rfl⟩))
      have hB := hN.conj (a := fun x => !x i) (b := g0) (Or.inl (Set.mem_insert _ _))
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Or.inl (Set.mem_singleton _)))))
      have hO := hB.disj (a := fun x => x i && g1 x) (b := fun x => !x i && g0 x)
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (Or.inl (Set.mem_insert _ _))
      refine ⟨s0 + s1 + 2 + 1 + 2 + 3, ?_, hO.mono (le_refl _) ?_⟩
      · rw [Finset.card_insert_of_notMem hi, pow_succ]
        omega
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      refine Set.mem_insert_iff.mpr (Or.inl ?_)
      rw [hf]
      funext x
      rw [hg0, hg1]
      have hx : Function.update x i (x i) = x := Function.update_eq_self i x
      cases hxi : x i
      · rw [hxi] at hx
        simp [hx]
      · rw [hxi] at hx
        simp [hx]
  obtain ⟨s, hs, h⟩ := key Finset.univ g fun x y h => by
    rw [funext fun i => h i (Finset.mem_univ i)]
  rw [Finset.card_univ] at hs
  exact h.mono (by omega) fun _ hf => hf

theorem exists_reach [Fintype κ] (g : BFun κ) : ∃ s, Reach s ({g} : Set (BFun κ)) :=
  ⟨_, reach_bound g⟩

/-- Finitely many functions have one circuit computing all of them. -/
theorem exists_reach_family [Fintype κ] {β : Type} [Fintype β] (G : β → BFun κ) :
    ∃ s, Reach s (Set.range G) := by
  classical
  have key : ∀ S : Finset β, ∃ s, Reach s {f : BFun κ | ∃ j ∈ S, f = G j} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, reach_empty.mono (le_refl _) ?_⟩
      rintro f ⟨j, hj, -⟩
      simp at hj
    | insert j S hj ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := exists_reach (G j)
      refine ⟨s' + s, (hs'.union hs).mono (le_refl _) ?_⟩
      rintro f ⟨j', hj', rfl⟩
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr ⟨j', hj', rfl⟩
  obtain ⟨s, hs⟩ := key Finset.univ
  refine ⟨s, hs.mono (le_refl _) ?_⟩
  rintro f ⟨j, rfl⟩
  exact ⟨j, Finset.mem_univ j, rfl⟩

theorem exists_size [Fintype κ] (g : BFun κ) : ∃ s, Size g s := by
  obtain ⟨s, hs⟩ := exists_reach g
  exact ⟨s, hs.size (Set.mem_singleton _)⟩

/-- Replacing the inputs by inputs or constants does not cost gates. -/
theorem Size.comp_free {f : BFun κ} {s : ℕ} (h : Size f s) (hh : κ → BFun ι)
    (hfree : ∀ j, Free (hh j)) : Size (comp hh f) s := by
  obtain ⟨L, hL, hlen, hav⟩ := h
  have hav' : ∀ j, Avail ([] : List (BFun ι)) (hh j) := fun j => Or.inr (hfree j)
  exact ⟨[] ++ L.map (comp hh), hL.subst Prog.nil hh hav', by simpa using hlen,
    hav.subst [] hh hav'⟩

/-- Programs can be padded with idle gates. -/
theorem Prog.pad {L : List (BFun ι)} (h : Prog L) (d : ℕ) :
    ∃ L', Prog L' ∧ L'.length = L.length + d ∧ ∀ f ∈ L, f ∈ L' := by
  induction d with
  | zero => exact ⟨L, h, rfl, fun f hf => hf⟩
  | succ d ih =>
    obtain ⟨L', hL', hlen, hsub⟩ := ih
    have hc : Avail L' (fun _ => false) := Or.inr (Or.inr ⟨false, rfl⟩)
    exact ⟨L' ++ [nand (fun _ => false) (fun _ => false)], Prog.snoc hL' hc hc,
      by rw [List.length_append, List.length_singleton, hlen]; omega,
      fun f hf => List.mem_append_left _ (hsub f hf)⟩

end PvsNP.Gates
