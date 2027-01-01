import PvsNP.SearchSAT

/-!
# The Karp–Lipton argument

Karp and Lipton: if satisfiability has polynomial-size circuits, the polynomial hierarchy
collapses to its second level. The heart of the proof is a change of quantifiers, proved
here for an arbitrary class `𝒟` of candidate decision procedures (think: the circuits of some
polynomial size).

A statement of the form "for every `y`, the formula `φ y` is satisfiable" has the shape
`∀ ∃`. Suppose some member of `𝒟` decides satisfiability. Then the statement is equivalent to

"there is `D ∈ 𝒟` such that for every `y`, the assignment that the self-reduction
`search D` produces for `φ y` satisfies `φ y`",

which has the shape `∃ ∀`, with an inner condition that only evaluates `D` and checks an
assignment (`karp_lipton`). The point is that the inner condition checks the *output* of
`D`, so a wrong `D` cannot cheat: the right-to-left direction needs no assumption on `D`
(`sat_of_search`).

Not formalized: circuits as the class `𝒟`, the classes `Σ₂` and `Π₂`, and the running time
of the self-reduction. Nothing here says anything about P versus NP by itself.
-/

namespace PvsNP.SAT

variable {V : Type}

/-- If the output of the self-reduction satisfies the formula, the formula is satisfiable,
whatever the procedure `D` is. -/
theorem sat_of_search (D : CNF V → Bool) (φ : CNF V) (vs : List V)
    (h : satCNF (asg (search D φ vs)) φ) : Satisfiable φ :=
  ⟨_, h⟩

/-- For a correct decision procedure, the self-reduction succeeds exactly on the satisfiable
formulas. -/
theorem search_sat_iff (D : CNF V → Bool) (hD : ∀ ψ, D ψ = true ↔ Satisfiable ψ) (φ : CNF V)
    (vs : List V) (hvs : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ vs) :
    satCNF (asg (search D φ vs)) φ ↔ Satisfiable φ :=
  ⟨sat_of_search D φ vs, search_correct D hD φ vs hvs⟩

/-- **The Karp–Lipton quantifier switch.** If some procedure in the class `𝒟` decides
satisfiability, then "all the formulas `φ y` are satisfiable" (a `∀ ∃` statement) is
equivalent to an `∃ ∀` statement: some `D ∈ 𝒟` produces, by self-reduction, a satisfying
assignment for every `φ y`. -/
theorem karp_lipton {Y : Type} (φ : Y → CNF V) (vs : Y → List V)
    (hvs : ∀ y, ∀ c ∈ φ y, ∀ l ∈ c, l.1 ∈ vs y) (𝒟 : Set (CNF V → Bool))
    (h𝒟 : ∃ D ∈ 𝒟, ∀ ψ, D ψ = true ↔ Satisfiable ψ) :
    (∀ y, Satisfiable (φ y)) ↔
      ∃ D ∈ 𝒟, ∀ y, satCNF (asg (search D (φ y) (vs y))) (φ y) := by
  constructor
  · intro hsat
    obtain ⟨D, hD𝒟, hD⟩ := h𝒟
    exact ⟨D, hD𝒟, fun y => search_correct D hD (φ y) (vs y) (hvs y) (hsat y)⟩
  · rintro ⟨D, -, hD⟩ y
    exact sat_of_search D (φ y) (vs y) (hD y)

/-- The same with one more quantifier in front: a `∃ ∀ ∃` statement becomes `∃ ∃ ∀`, that
is, a `Σ₃` statement becomes `Σ₂`. -/
theorem karp_lipton_sigma3 {X Y : Type} (φ : X → Y → CNF V) (vs : X → Y → List V)
    (hvs : ∀ x y, ∀ c ∈ φ x y, ∀ l ∈ c, l.1 ∈ vs x y) (𝒟 : Set (CNF V → Bool))
    (h𝒟 : ∃ D ∈ 𝒟, ∀ ψ, D ψ = true ↔ Satisfiable ψ) :
    (∃ x, ∀ y, Satisfiable (φ x y)) ↔
      ∃ x, ∃ D ∈ 𝒟, ∀ y, satCNF (asg (search D (φ x y) (vs x y))) (φ x y) :=
  exists_congr fun x => karp_lipton (φ x) (vs x) (hvs x) 𝒟 h𝒟

end PvsNP.SAT
