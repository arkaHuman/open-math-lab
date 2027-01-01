import Mathlib
import PvsNP.CliqueSeparator

/-!
# Monotone real circuits

A *monotone real circuit* computes real numbers from Boolean inputs. Its gates apply arbitrary
functions `φ : ℝ → ℝ → ℝ` that are nondecreasing in both arguments. Monotone Boolean circuits
are the special case `φ = min` (AND) and `φ = max` (OR) on the values `0` and `1`
(`RProg.of_mprog`), but real gates are strictly more powerful. The model was introduced by
Pudlák (1997), who showed that cutting planes refutations yield monotone real circuits by
feasible interpolation.

This file only fixes the model, in the same style as `PvsNP.Monotone.MProg`:

* `RProg t L`: `L` lists the functions `Finset V → ℝ` computed at the nodes, and `t` counts
  the binary gates. Input variables and real constants are free.
* `RProg.monotone`: every function computed is monotone in the set of true inputs.
* `RProg.of_mprog`: a monotone Boolean circuit with `t` gates is a monotone real circuit with
  `t` gates (computing the `0/1` indicators).
* `RSeparates k g`: `g` takes a strictly larger value on every `k`-clique than on every complete
  `(k - 1)`-partite graph.
* `RealSeparatorBound n k B`: the *statement* that every monotone real circuit separating
  `k`-cliques from `(k - 1)`-partite graphs on `n` vertices has at least `B` gates.

`RealSeparatorBound` is a definition, not a theorem: no lower bound for monotone real circuits
is proved in this file. `RealSeparatorBound.boolean` records that such a bound implies the same
bound for monotone Boolean circuits. Nothing here says anything about P versus NP.
-/

namespace PvsNP.MonoReal

open PvsNP.Clique

section Model

variable {V : Type} [DecidableEq V]

/-- A real function of two arguments that is nondecreasing in both. -/
def Mono2 (φ : ℝ → ℝ → ℝ) : Prop := ∀ ⦃a a' b b' : ℝ⦄, a ≤ a' → b ≤ b' → φ a b ≤ φ a' b'

theorem mono2_min : Mono2 min := fun _ _ _ _ ha hb => min_le_min ha hb

theorem mono2_max : Mono2 max := fun _ _ _ _ ha hb => max_le_max ha hb

theorem mono2_add : Mono2 (· + ·) := fun _ _ _ _ ha hb => add_le_add ha hb

/-- Monotone real circuits as straight-line programs. `RProg t L` says that `L` lists the
functions computed at the nodes of a circuit with `t` binary gates, each applying a function
that is nondecreasing in both arguments. Inputs (`0/1`-valued) and real constants are free. -/
inductive RProg : ℕ → List (Finset V → ℝ) → Prop
  | nil : RProg 0 []
  | var {t : ℕ} {L : List (Finset V → ℝ)} (i : V) :
      RProg t L → RProg t ((fun x => if i ∈ x then 1 else 0) :: L)
  | const {t : ℕ} {L : List (Finset V → ℝ)} (c : ℝ) : RProg t L → RProg t ((fun _ => c) :: L)
  | gate {t : ℕ} {L : List (Finset V → ℝ)} {g h : Finset V → ℝ} (φ : ℝ → ℝ → ℝ) :
      Mono2 φ → RProg t L → g ∈ L → h ∈ L → RProg (t + 1) ((fun x => φ (g x) (h x)) :: L)

/-- Every function computed by a monotone real circuit is monotone. -/
theorem RProg.monotone {t : ℕ} {L : List (Finset V → ℝ)} (hL : RProg t L) :
    ∀ g ∈ L, ∀ x y : Finset V, x ⊆ y → g x ≤ g y := by
  induction hL with
  | nil => intro g hg; simp at hg
  | var i _ ih =>
    intro g hg x y hxy
    rcases List.mem_cons.mp hg with rfl | hg
    · by_cases hi : i ∈ x
      · simp [hi, hxy hi]
      · by_cases hi' : i ∈ y <;> simp [hi, hi']
    · exact ih g hg x y hxy
  | const c _ ih =>
    intro g hg x y hxy
    rcases List.mem_cons.mp hg with rfl | hg
    · exact le_rfl
    · exact ih g hg x y hxy
  | gate φ hφ _ hg' hh' ih =>
    intro g hg x y hxy
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hφ (ih _ hg' x y hxy) (ih _ hh' x y hxy)
    · exact ih g hg x y hxy

/-- The `0/1` indicator of a Boolean function. -/
noncomputable def ind (g : Finset V → Prop) : Finset V → ℝ :=
  fun x => @ite ℝ (g x) (Classical.dec _) 1 0

omit [DecidableEq V] in
theorem ind_of_true {g : Finset V → Prop} {x : Finset V} (h : g x) : ind g x = 1 := by
  simp [ind, h]

omit [DecidableEq V] in
theorem ind_of_false {g : Finset V → Prop} {x : Finset V} (h : ¬ g x) : ind g x = 0 := by
  simp [ind, h]

/-- A monotone Boolean circuit is a monotone real circuit with the same number of gates. -/
theorem RProg.of_mprog {t : ℕ} {L : List (Finset V → Prop)} (hL : Monotone.MProg t L) :
    RProg t (L.map ind) := by
  induction hL with
  | nil => exact RProg.nil
  | var i _ ih =>
    have e : ind (fun x : Finset V => i ∈ x) = fun x => if i ∈ x then (1 : ℝ) else 0 := by
      funext x
      by_cases h : i ∈ x
      · rw [ind_of_true (g := fun x : Finset V => i ∈ x) h]; simp [h]
      · rw [ind_of_false (g := fun x : Finset V => i ∈ x) h]; simp [h]
    rw [List.map_cons, e]
    exact RProg.var i ih
  | tt _ ih =>
    have e : ind (fun _ : Finset V => True) = fun _ => (1 : ℝ) := by
      funext x
      exact ind_of_true (g := fun _ : Finset V => True) trivial
    rw [List.map_cons, e]
    exact RProg.const 1 ih
  | ff _ ih =>
    have e : ind (fun _ : Finset V => False) = fun _ => (0 : ℝ) := by
      funext x
      exact ind_of_false (g := fun _ : Finset V => False) (fun h => h)
    rw [List.map_cons, e]
    exact RProg.const 0 ih
  | @and t L g h _ hg hh ih =>
    have e : ind (fun x => g x ∧ h x) = fun x => min (ind g x) (ind h x) := by
      funext x
      by_cases h1 : g x
      · by_cases h2 : h x
        · rw [ind_of_true (g := fun x => g x ∧ h x) ⟨h1, h2⟩, ind_of_true h1, ind_of_true h2,
            min_self]
        · rw [ind_of_false (g := fun x => g x ∧ h x) (fun hh => h2 hh.2), ind_of_true h1,
            ind_of_false h2, min_eq_right zero_le_one]
      · rw [ind_of_false (g := fun x => g x ∧ h x) (fun hh => h1 hh.1), ind_of_false h1]
        by_cases h2 : h x
        · rw [ind_of_true h2, min_eq_left zero_le_one]
        · rw [ind_of_false h2, min_self]
    rw [List.map_cons, e]
    exact RProg.gate min mono2_min ih (List.mem_map_of_mem hg) (List.mem_map_of_mem hh)
  | @or t L g h _ hg hh ih =>
    have e : ind (fun x => g x ∨ h x) = fun x => max (ind g x) (ind h x) := by
      funext x
      by_cases h1 : g x
      · rw [ind_of_true (g := fun x => g x ∨ h x) (Or.inl h1), ind_of_true h1]
        by_cases h2 : h x
        · rw [ind_of_true h2, max_self]
        · rw [ind_of_false h2, max_eq_left zero_le_one]
      · by_cases h2 : h x
        · rw [ind_of_true (g := fun x => g x ∨ h x) (Or.inr h2), ind_of_false h1,
            ind_of_true h2, max_eq_right zero_le_one]
        · rw [ind_of_false (g := fun x => g x ∨ h x) (fun hh => hh.elim h1 h2),
            ind_of_false h1, ind_of_false h2, max_self]
    rw [List.map_cons, e]
    exact RProg.gate max mono2_max ih (List.mem_map_of_mem hg) (List.mem_map_of_mem hh)

end Model

section Separators

variable {n : ℕ}

/-- `g` separates the `k`-cliques from the complete `(k - 1)`-partite graphs: its value on
every complete graph on `k` vertices is strictly larger than its value on every graph `multi h`
of a colouring `h` with `k - 1` colours. -/
def RSeparates (k : ℕ) (g : Finset (Sym2 (Fin n)) → ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (h : Fin n → Fin (k - 1)), S.card = k → g (multi h) < g (complete S)

/-- The indicator of a Boolean separator is a real separator. -/
theorem rSeparates_ind {k : ℕ} {f : Finset (Sym2 (Fin n)) → Prop} (hf : IsSeparator k f) :
    RSeparates k (ind f) := by
  intro S h hS
  rw [ind_of_false (hf.2 h), ind_of_true (hf.1 S hS)]
  exact zero_lt_one

/-- The statement that every monotone real circuit separating `k`-cliques from complete
`(k - 1)`-partite graphs on `n` vertices has at least `B` gates. This is a definition; this
file proves no such bound. -/
def RealSeparatorBound (n k B : ℕ) : Prop :=
  ∀ (t : ℕ) (L : List (Finset (Sym2 (Fin n)) → ℝ)) (g : Finset (Sym2 (Fin n)) → ℝ),
    RProg t L → g ∈ L → RSeparates k g → B ≤ t

/-- A lower bound for monotone real circuits implies the same bound for monotone Boolean
circuits. -/
theorem RealSeparatorBound.boolean {n k B : ℕ} (hB : RealSeparatorBound n k B) {t : ℕ}
    {L : List (Finset (Sym2 (Fin n)) → Prop)} {f : Finset (Sym2 (Fin n)) → Prop}
    (hL : Monotone.MProg t L) (hf : f ∈ L) (hsep : IsSeparator k f) : B ≤ t :=
  hB t (L.map ind) (ind f) (RProg.of_mprog hL) (List.mem_map_of_mem hf) (rSeparates_ind hsep)

end Separators

end PvsNP.MonoReal
