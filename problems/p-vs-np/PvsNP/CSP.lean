import Mathlib

/-!
# From local constraints to CNF

* `SAT.CNF V`: formulas in conjunctive normal form over variables `V`.
* `SAT.ofRel`: any relation on `w` Boolean variables is a CNF with at most `2 ^ w` clauses of
  width `w` (one clause for every forbidden assignment).
* `SAT.Constraint U A`: a constraint on `k` variables that take values in an alphabet `A`.
* `SAT.toCNF`: write every value in `b` bits. A list of constraints of arity at most `k`
  becomes a CNF of width at most `k * b` with at most `2 ^ (k * b)` clauses per constraint
  (`width_toCNF`, `length_toCNF_le`), and the CNF is satisfiable exactly when the constraints
  are (`satisfiable_toCNF`).
-/

namespace PvsNP.SAT

variable {V U A : Type}

/-- A literal: a variable and the value it is asked to take. -/
abbrev Lit (V : Type) := V × Bool

/-- A clause: a disjunction of literals. -/
abbrev Clause (V : Type) := List (Lit V)

/-- A CNF: a conjunction of clauses. -/
abbrev CNF (V : Type) := List (Clause V)

/-- The assignment `a` satisfies the clause `c`. -/
def satClause (a : V → Bool) (c : Clause V) : Prop := ∃ l ∈ c, a l.1 = l.2

/-- The assignment `a` satisfies the CNF `φ`. -/
def satCNF (a : V → Bool) (φ : CNF V) : Prop := ∀ c ∈ φ, satClause a c

/-- Some assignment satisfies `φ`. -/
def Satisfiable (φ : CNF V) : Prop := ∃ a, satCNF a φ

theorem satCNF_append (a : V → Bool) (φ ψ : CNF V) :
    satCNF a (φ ++ ψ) ↔ satCNF a φ ∧ satCNF a ψ := by
  unfold satCNF
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- The clause saying that the variables `vs` do not take the values `β`. -/
def exclude {w : ℕ} (vs : Fin w → V) (β : Fin w → Bool) : Clause V :=
  List.ofFn fun i => (vs i, !β i)

theorem satClause_exclude {w : ℕ} (a : V → Bool) (vs : Fin w → V) (β : Fin w → Bool) :
    satClause a (exclude vs β) ↔ (fun i => a (vs i)) ≠ β := by
  unfold satClause exclude
  constructor
  · rintro ⟨l, hl, h⟩ heq
    obtain ⟨i, rfl⟩ := (List.mem_ofFn).mp hl
    have h1 : a (vs i) = β i := congrFun heq i
    have h2 : a (vs i) = !β i := h
    rw [h1] at h2
    cases hb : β i <;> simp [hb] at h2
  · intro hne
    have hex : ∃ i, a (vs i) ≠ β i := by
      by_contra hall
      exact hne (funext fun i => by
        by_contra hi
        exact hall ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    refine ⟨(vs i, !β i), (List.mem_ofFn).mpr ⟨i, rfl⟩, ?_⟩
    change a (vs i) = !β i
    cases h1 : a (vs i) <;> cases h2 : β i <;> simp_all

open Classical in
/-- A relation on `w` Boolean variables as a CNF: one clause per forbidden assignment. -/
noncomputable def ofRel {w : ℕ} (vs : Fin w → V) (R : (Fin w → Bool) → Prop) : CNF V :=
  ((Finset.univ.filter fun β : Fin w → Bool => ¬ R β).toList).map (exclude vs)

theorem satCNF_ofRel {w : ℕ} (a : V → Bool) (vs : Fin w → V) (R : (Fin w → Bool) → Prop) :
    satCNF a (ofRel vs R) ↔ R fun i => a (vs i) := by
  classical
  unfold satCNF ofRel
  constructor
  · intro h
    by_contra hR
    have hmem : exclude vs (fun i => a (vs i)) ∈
        ((Finset.univ.filter fun β : Fin w → Bool => ¬ R β).toList).map (exclude vs) :=
      List.mem_map.mpr ⟨_, Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩), rfl⟩
    exact (satClause_exclude a vs _).mp (h _ hmem) rfl
  · intro hR c hc
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hc
    have hβ' := (Finset.mem_filter.mp (Finset.mem_toList.mp hβ)).2
    rw [satClause_exclude]
    rintro rfl
    exact hβ' hR

theorem length_ofRel {w : ℕ} (vs : Fin w → V) (R : (Fin w → Bool) → Prop) :
    (ofRel vs R).length ≤ 2 ^ w := by
  classical
  unfold ofRel
  rw [List.length_map, Finset.length_toList]
  calc (Finset.univ.filter fun β : Fin w → Bool => ¬ R β).card
      ≤ (Finset.univ : Finset (Fin w → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ w := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem width_ofRel {w : ℕ} (vs : Fin w → V) (R : (Fin w → Bool) → Prop) :
    ∀ c ∈ ofRel vs R, c.length = w := by
  intro c hc
  unfold ofRel at hc
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hc
  simp [exclude]

/-! ## Constraints over a finite alphabet -/

/-- A constraint: a relation that `k` chosen variables must satisfy. -/
structure Constraint (U A : Type) where
  /-- the arity -/
  k : ℕ
  /-- the variables it looks at -/
  vars : Fin k → U
  /-- the relation they must satisfy -/
  rel : (Fin k → A) → Prop

/-- The assignment `s` satisfies the constraint. -/
def Constraint.Holds (c : Constraint U A) (s : U → A) : Prop := c.rel fun i => s (c.vars i)

variable {b : ℕ}

/-- The Boolean variables of a constraint: bit `j` of its `i`-th variable. -/
def bitVars (c : Constraint U A) (m : Fin (c.k * b)) : U × Fin b :=
  (c.vars (finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2)

theorem bitVars_apply (c : Constraint U A) (i : Fin c.k) (j : Fin b) :
    bitVars c (finProdFinEquiv (i, j)) = (c.vars i, j) := by
  simp [bitVars]

/-- The Boolean relation of a constraint: the bits spell values that satisfy it. -/
def bitRel (code : A → Fin b → Bool) (c : Constraint U A) (β : Fin (c.k * b) → Bool) : Prop :=
  ∃ vals : Fin c.k → A, (∀ i j, β (finProdFinEquiv (i, j)) = code (vals i) j) ∧ c.rel vals

/-- A list of constraints as a CNF over the bits of the variables. -/
noncomputable def toCNF (code : A → Fin b → Bool) (cs : List (Constraint U A)) :
    CNF (U × Fin b) :=
  cs.flatMap fun c => ofRel (bitVars c) (bitRel code c)

theorem satCNF_toCNF (code : A → Fin b → Bool) (cs : List (Constraint U A))
    (a : U × Fin b → Bool) :
    satCNF a (toCNF code cs) ↔ ∀ c ∈ cs, bitRel code c fun m => a (bitVars c m) := by
  constructor
  · intro h c hc
    refine (satCNF_ofRel a (bitVars c) (bitRel code c)).mp fun cl hcl => ?_
    exact h cl (List.mem_flatMap.mpr ⟨c, hc, hcl⟩)
  · intro h cl hcl
    obtain ⟨c, hc, hcl'⟩ := List.mem_flatMap.mp hcl
    exact (satCNF_ofRel a _ _).mpr (h c hc) cl hcl'

/-- **Constraints to CNF.** The CNF is satisfiable exactly when the constraints are. -/
theorem satisfiable_toCNF [Nonempty A] (code : A → Fin b → Bool)
    (hcode : Function.Injective code) (cs : List (Constraint U A)) :
    Satisfiable (toCNF code cs) ↔ ∃ s : U → A, ∀ c ∈ cs, c.Holds s := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    rw [satCNF_toCNF] at ha
    refine ⟨fun u => if h : ∃ v, code v = fun j => a (u, j) then h.choose
      else Classical.arbitrary A, fun c hc => ?_⟩
    obtain ⟨vals, hbits, hrel⟩ := ha c hc
    have hvals : (fun i => (fun u => if h : ∃ v, code v = fun j => a (u, j) then h.choose
        else Classical.arbitrary A) (c.vars i)) = vals := by
      funext i
      have hv : code (vals i) = fun j => a (c.vars i, j) := by
        funext j
        have h1 : a (bitVars c (finProdFinEquiv (i, j))) = code (vals i) j := hbits i j
        rw [bitVars_apply] at h1
        exact h1.symm
      have hex : ∃ v, code v = fun j => a (c.vars i, j) := ⟨vals i, hv⟩
      simp only [hex, ↓reduceDIte]
      exact hcode (hex.choose_spec.trans hv.symm)
    unfold Constraint.Holds
    rw [hvals]
    exact hrel
  · rintro ⟨s, hs⟩
    refine ⟨fun p => code (s p.1) p.2, ?_⟩
    rw [satCNF_toCNF]
    intro c hc
    refine ⟨fun i => s (c.vars i), fun i j => ?_, hs c hc⟩
    change code (s (bitVars c (finProdFinEquiv (i, j))).1) (bitVars c (finProdFinEquiv (i, j))).2 =
      code (s (c.vars i)) j
    rw [bitVars_apply]

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    calc (f x).length + (List.flatMap f l).length ≤ n + l.length * n := Nat.add_le_add h1 h2
      _ = (l.length + 1) * n := by ring

/-- At most `2 ^ (k * b)` clauses per constraint. -/
theorem length_toCNF_le (code : A → Fin b → Bool) (cs : List (Constraint U A)) (k : ℕ)
    (hk : ∀ c ∈ cs, c.k ≤ k) : (toCNF code cs).length ≤ cs.length * 2 ^ (k * b) := by
  unfold toCNF
  refine length_flatMap_le _ _ _ fun c hc => (length_ofRel _ _).trans ?_
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (hk c hc))

/-- Every clause has width at most `k * b`. -/
theorem width_toCNF (code : A → Fin b → Bool) (cs : List (Constraint U A)) (k : ℕ)
    (hk : ∀ c ∈ cs, c.k ≤ k) : ∀ cl ∈ toCNF code cs, cl.length ≤ k * b := by
  intro cl hcl
  unfold toCNF at hcl
  obtain ⟨c, hc, hcl'⟩ := List.mem_flatMap.mp hcl
  rw [width_ofRel _ _ cl hcl']
  exact Nat.mul_le_mul_right _ (hk c hc)

/-- Enough bits give an injective code. -/
theorem exists_code (A : Type) [Fintype A] (b : ℕ) (hb : Fintype.card A ≤ 2 ^ b) :
    ∃ code : A → Fin b → Bool, Function.Injective code := by
  have h : Fintype.card A ≤ Fintype.card (Fin b → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e, e.injective⟩

end PvsNP.SAT
