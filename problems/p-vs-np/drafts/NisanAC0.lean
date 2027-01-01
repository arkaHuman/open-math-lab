import Mathlib
import PvsNP.ParityAC0
import PvsNP.LMN
import PvsNP.NisanWigderson

/-!
# Nisan's generator for constant-depth circuits

Nisan (1991): the Nisan–Wigderson generator with parity as the hard function fools
constant-depth circuits, unconditionally. The seed is `z : Fin L → Bool`, the design is given
by `m` embeddings `e i : Fin r ↪ Fin L` whose ranges pairwise meet in at most `a` points, and
output bit `i` is the parity of `z` on the `i`-th set (`gen`, `gen_apply`). Tests are gates `C`
of a circuit `G : List (Ckt m)` closed under inputs (the model of `PvsNP.ParityAC0`), and the
gap is in counting form, `gap e T = |#{z | T (gen e z)} * 2 ^ m - #{u | T u} * 2 ^ L|`.

* **Part 1** (`exists_subst_circuit`): replacing each input `i` of `G` by a function of at
  most `a` variables gives a circuit with at most `G.length + 2 * m * (2 ^ a + 1)` gates in
  which every gate has depth at most its old depth plus `2` (each literal becomes a DNF with at
  most `2 ^ a` terms).
* **Part 2** (`exists_predictor`): a gap `Δ` gives a position `k`, a fixing `y` of the seed
  outside the `k`-th set, constants `u₀` and a bit `c` such that `c xor C (inner …)` agrees
  with parity on at least a `1 / 2 + Δ / (m * 2 ^ (m + L))` fraction of the `2 ^ r` free
  inputs, with every inner function depending on at most `a` bits. This is
  `PvsNP.NW.distinguisher_gives_approximator` specialised to parity.
* **Part 3** (`nisan_gap_sq_le`, `nisan_advantage_le`): if `C` has depth at most `d` and
  `68 * s * (16 * s + 1) ^ (d + 1) ≤ r`, then
  `gap ^ 2 * 2 ^ (s + 1) ≤ M' * m ^ 2 * 4 ^ (m + L)` with `M' = G.length + 2 * m * (2 ^ a + 1)`,
  i.e. the advantage `ε = gap / 2 ^ (m + L)` has `ε ^ 2 ≤ M' * m ^ 2 / 2 ^ (s + 1)`. Proof:
  Part 2, then Part 1 turns the predictor into a depth-`(d + 2)` circuit on `r` bits, and
  `PvsNP.LMN.correlation_parity_le` bounds its correlation with parity.
* **Part 4** (`nisan_prime_design`): with the polynomial design over `ZMod p`
  (`PvsNP.NW.exists_prime_design`), a generator from `p ^ 2` to `p ^ t` bits with this bound.
* **Part 5** (`nisan_example`): a prime `p` for which `p ^ 2` seed bits are stretched to
  `p ^ 3` bits and every gate of depth at most `2` in a circuit with at most `2 ^ 100` gates has
  advantage at most `2 ^ (-100)`.

What is NOT here: the generator fools constant-depth circuits only. Derandomizing `BPP` with
the Nisan–Wigderson construction would need a function that is hard for general circuits,
which is open; nothing here says anything about P versus NP. The constants are those of the
LMN statement in `PvsNP.LMN` and are not optimised; the seed length is not tuned to
polylogarithmic form.
-/

namespace PvsNP.NisanAC0

open Finset PvsNP.Switching PvsNP.AC0

open PvsNP.AC0.Ckt (SubClosed mem_gates_self_or_lit subClosed_gates children_mem_gates ofDNF
  eval_ofDNF depth_ofDNF_le size_ofDNF)

variable {m r L : ℕ}

/-! ## Part 1: substituting circuits for the inputs of a circuit -/

/-- Replace every literal `lit i b` of a circuit by the circuit `σ i b`. -/
def subst (σ : Fin m → Bool → Ckt r) : Ckt m → Ckt r
  | .lit i b => σ i b
  | .and cs => .and (cs.map fun c => subst σ c)
  | .or cs => .or (cs.map fun c => subst σ c)

theorem subst_lit (σ : Fin m → Bool → Ckt r) (i : Fin m) (b : Bool) :
    subst σ (.lit i b) = σ i b := by rw [subst]

theorem subst_and (σ : Fin m → Bool → Ckt r) (cs : List (Ckt m)) :
    subst σ (.and cs) = .and (cs.map fun c => subst σ c) := by rw [subst]

theorem subst_or (σ : Fin m → Bool → Ckt r) (cs : List (Ckt m)) :
    subst σ (.or cs) = .or (cs.map fun c => subst σ c) := by rw [subst]

/-- If `σ i b` computes "`h i x` equals `b`", the substituted circuit computes the composite
`x ↦ C (h 0 x, …, h (m - 1) x)`. -/
theorem eval_subst {σ : Fin m → Bool → Ckt r} {h : Fin m → BoolFn r}
    (hσ : ∀ i b x, (σ i b).eval x = (h i x == b)) (x : Fin r → Bool) :
    ∀ C : Ckt m, (subst σ C).eval x = C.eval fun i => h i x := by
  refine Ckt.induction' ?_ ?_ ?_
  · intro i b
    rw [subst_lit, hσ, Ckt.eval_lit]
  · intro cs ih
    rw [subst_and, Ckt.eval_and, Ckt.eval_and, Bool.eq_iff_iff, List.all_eq_true,
      List.all_eq_true]
    constructor
    · intro hall c hc
      rw [← ih c hc]
      exact hall (subst σ c) (List.mem_map.2 ⟨c, hc, rfl⟩)
    · intro hall c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      rw [ih c hc]
      exact hall c hc
  · intro cs ih
    rw [subst_or, Ckt.eval_or, Ckt.eval_or, Bool.eq_iff_iff, List.any_eq_true,
      List.any_eq_true]
    constructor
    · rintro ⟨c', hc', hev⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact ⟨c, hc, by rw [← ih c hc]; exact hev⟩
    · rintro ⟨c, hc, hev⟩
      exact ⟨subst σ c, List.mem_map.2 ⟨c, hc, rfl⟩, by rw [ih c hc]; exact hev⟩

/-- Substituting circuits of depth at most `D` raises the depth by at most `D`. -/
theorem depth_subst_le {σ : Fin m → Bool → Ckt r} {D : ℕ} (hσ : ∀ i b, (σ i b).depth ≤ D) :
    ∀ C : Ckt m, (subst σ C).depth ≤ C.depth + D := by
  have key : ∀ cs : List (Ckt m), (∀ c ∈ cs, (subst σ c).depth ≤ c.depth + D) →
      ((cs.map fun c => subst σ c).map fun c => c.depth).foldr max 0 ≤
        (cs.map fun c => c.depth).foldr max 0 + D := by
    intro cs ih
    apply Ckt.foldr_max_le
    intro a ha
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    have h1 := ih c hc
    have h2 := Ckt.le_foldr_max
      (List.mem_map.2 ⟨c, hc, rfl⟩ : c.depth ∈ cs.map fun c => c.depth)
    omega
  refine Ckt.induction' ?_ ?_ ?_
  · intro i b
    rw [subst_lit, Ckt.depth_lit]
    have := hσ i b
    omega
  · intro cs ih
    rw [subst_and, Ckt.depth_and, Ckt.depth_and]
    have := key cs ih
    omega
  · intro cs ih
    rw [subst_or, Ckt.depth_or, Ckt.depth_or]
    have := key cs ih
    omega

/-- The gates of a circuit after substitution: the images of the old gates, and the gates of
the substituted circuits `σ i true` and `σ i false`. -/
def substGates (σ : Fin m → Bool → Ckt r) (G : List (Ckt m)) : List (Ckt r) :=
  G.map (subst σ) ++ (List.finRange m).flatMap fun i => (σ i true).gates ++ (σ i false).gates

theorem mem_substGates_of_gates (σ : Fin m → Bool → Ckt r) (G : List (Ckt m)) {i : Fin m}
    {b : Bool} {g : Ckt r} (hg : g ∈ (σ i b).gates) : g ∈ substGates σ G := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
  cases b
  · exact List.mem_append_right _ hg
  · exact List.mem_append_left _ hg

theorem subst_mem_substGates (σ : Fin m → Bool → Ckt r) {G : List (Ckt m)} {C : Ckt m}
    (hC : C ∈ G) : subst σ C ∈ substGates σ G :=
  List.mem_append_left _ (List.mem_map.2 ⟨C, hC, rfl⟩)

/-- The new gate list is closed under inputs. -/
theorem subClosed_substGates (σ : Fin m → Bool → Ckt r) {G : List (Ckt m)}
    (hG : SubClosed G) : SubClosed (substGates σ G) := by
  have hlit : ∀ i b, σ i b ∈ substGates σ G ∨ ∃ j c, σ i b = Ckt.lit j c := by
    intro i b
    rcases mem_gates_self_or_lit (σ i b) with h | h
    · exact Or.inl (mem_substGates_of_gates σ G h)
    · exact Or.inr h
  have hkids : ∀ cs : List (Ckt m), (∀ c ∈ cs, c ∈ G ∨ ∃ i b, c = Ckt.lit i b) →
      ∀ c' ∈ cs.map (fun c => subst σ c),
        c' ∈ substGates σ G ∨ ∃ j c, c' = Ckt.lit j c := by
    intro cs hcs c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    rcases hcs c hc with h1 | ⟨i, b, rfl⟩
    · exact Or.inl (subst_mem_substGates σ h1)
    · rw [subst_lit]
      exact hlit i b
  intro g' hg' c' hc'
  rcases List.mem_append.1 hg' with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    cases g with
    | lit i b =>
      rw [subst_lit] at hc'
      rcases children_mem_gates (σ i b) c' hc' with h1 | h1
      · exact Or.inl (mem_substGates_of_gates σ G h1)
      · exact Or.inr h1
    | and cs =>
      rw [subst_and] at hc'
      exact hkids cs (hG _ hg) c' hc'
    | or cs =>
      rw [subst_or] at hc'
      exact hkids cs (hG _ hg) c' hc'
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 hi with h1 | h1
    · rcases subClosed_gates (σ i true) g' h1 c' hc' with h2 | h2
      · exact Or.inl (mem_substGates_of_gates σ G h2)
      · exact Or.inr h2
    · rcases subClosed_gates (σ i false) g' h1 c' hc' with h2 | h2
      · exact Or.inl (mem_substGates_of_gates σ G h2)
      · exact Or.inr h2

/-- The number of gates after substituting circuits with at most `N` gates. -/
theorem length_substGates_le (σ : Fin m → Bool → Ckt r) (G : List (Ckt m)) {N : ℕ}
    (hσ : ∀ i b, (σ i b).size ≤ N) : (substGates σ G).length ≤ G.length + 2 * m * N := by
  unfold substGates
  rw [List.length_append, List.length_map, List.length_flatMap]
  have h := List.sum_le_length_nsmul
    ((List.finRange m).map fun i => ((σ i true).gates ++ (σ i false).gates).length) (2 * N)
    (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_append]
      have h1 := hσ i true
      have h2 := hσ i false
      unfold Ckt.size at h1 h2
      omega)
  rw [List.length_map, List.length_finRange, smul_eq_mul] at h
  have e : m * (2 * N) = 2 * m * N := by ring
  omega

/-- A DNF for a function `g` that depends only on the variables in `D`, or for its negation
(`b = false`): one term for each assignment to `D` on which `g` has the value `b`. -/
noncomputable def juntaDNF (D : Finset (Fin r)) (g : BoolFn r) (b : Bool) : List (Term r) :=
  ({P ∈ D.powerset | g (fun i => decide (i ∈ P)) = b} : Finset (Finset (Fin r))).toList.map
    fun P => D.toList.map fun i => (i, decide (i ∈ P))

theorem length_juntaDNF_le (D : Finset (Fin r)) (g : BoolFn r) (b : Bool) :
    (juntaDNF D g b).length ≤ 2 ^ #D := by
  unfold juntaDNF
  rw [List.length_map, Finset.length_toList, ← Finset.card_powerset]
  exact Finset.card_filter_le _ _

theorem evalDNF_juntaDNF {D : Finset (Fin r)} {g : BoolFn r}
    (hg : ∀ x x', (∀ t ∈ D, x t = x' t) → g x = g x') (b : Bool) (x : Fin r → Bool) :
    evalDNF (juntaDNF D g b) x = (g x == b) := by
  rw [Bool.eq_iff_iff, evalDNF_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨T, hT, hx⟩
    unfold juntaDNF at hT
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hT
    rw [Finset.mem_toList, Finset.mem_filter] at hP
    rw [← hP.2]
    apply hg
    intro t ht
    exact hx (t, decide (t ∈ P)) (List.mem_map.2 ⟨t, Finset.mem_toList.2 ht, rfl⟩)
  · intro hgx
    have hagree : ∀ t ∈ D, x t = decide (t ∈ D.filter fun i => x i = true) := by
      intro t ht
      cases hxt : x t <;> simp [ht, hxt]
    refine ⟨D.toList.map fun i => (i, decide (i ∈ D.filter fun i => x i = true)), ?_, ?_⟩
    · unfold juntaDNF
      refine List.mem_map.2 ⟨D.filter fun i => x i = true, ?_, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [← hgx]
      exact (hg _ _ hagree).symm
    · intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
      exact hagree t (Finset.mem_toList.1 ht)

/-- **Part 1 (substitution).** Let `G` be a circuit on `m` inputs (a list of gates closed
under inputs) and let `h i` be functions of `r` variables, each depending on at most `a` of
them. Then there is a circuit `G'` on `r` variables with at most
`G.length + 2 * m * (2 ^ a + 1)` gates and a map `φ` of gates such that `φ C ∈ G'` computes
`x ↦ C (h 0 x, …, h (m - 1) x)` and has depth at most `C.depth + 2`, for every `C ∈ G`.
(Each literal `x_i = b` is replaced by a DNF with at most `2 ^ a` terms for `h i` or for its
negation.) -/
theorem exists_subst_circuit {G : List (Ckt m)} (hG : SubClosed G) {a : ℕ}
    (h : Fin m → BoolFn r) (D : Fin m → Finset (Fin r)) (hD : ∀ i, #(D i) ≤ a)
    (hjunta : ∀ i x x', (∀ t ∈ D i, x t = x' t) → h i x = h i x') :
    ∃ (G' : List (Ckt r)) (φ : Ckt m → Ckt r), SubClosed G' ∧
      G'.length ≤ G.length + 2 * m * (2 ^ a + 1) ∧
      ∀ C ∈ G, φ C ∈ G' ∧ (φ C).depth ≤ C.depth + 2 ∧
        ∀ x, (φ C).eval x = C.eval fun i => h i x := by
  refine ⟨substGates (fun i b => ofDNF (juntaDNF (D i) (h i) b)) G,
    subst fun i b => ofDNF (juntaDNF (D i) (h i) b), subClosed_substGates _ hG,
    length_substGates_le _ G fun i b => ?_, fun C hC => ⟨subst_mem_substGates _ hC,
      depth_subst_le (fun i b => depth_ofDNF_le _) C, fun x => eval_subst (fun i b x => ?_) x C⟩⟩
  · rw [size_ofDNF]
    have h1 := length_juntaDNF_le (D i) (h i) b
    have h2 : 2 ^ #(D i) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (hD i)
    omega
  · rw [eval_ofDNF, evalDNF_juntaDNF (hjunta i)]

/-! ## The generator and Part 2: the next-bit predictor -/

/-- **Nisan's generator**: the Nisan–Wigderson generator with parity as the hard function.
The design is given by embeddings `e i : Fin r ↪ Fin L` (the `i`-th set is the range of
`e i`); the `i`-th output bit is the parity of the seed on the `i`-th set. -/
def gen (e : Fin m → (Fin r ↪ Fin L)) (z : Fin L → Bool) : Fin m → Bool := NW.gen parity e z

/-- The `i`-th output bit is the parity of the seed bits in the `i`-th design set. -/
theorem gen_apply (e : Fin m → (Fin r ↪ Fin L)) (z : Fin L → Bool) (i : Fin m) :
    gen e z i = decide (Odd #{j ∈ univ.map (e i) | z j = true}) := by
  unfold gen NW.gen parity
  rw [Finset.filter_map, Finset.card_map]
  rfl

/-- The distinguishing gap of a test `T`, in counting form: with `A` the number of seeds
whose output is accepted and `U` the number of accepted strings, `|A * 2 ^ m - U * 2 ^ L|`.
Divided by `2 ^ (m + L)` this is `|Pr[T (gen e z)] - Pr[T u]|`. -/
def gap (e : Fin m → (Fin r ↪ Fin L)) (T : (Fin m → Bool) → Bool) : ℤ :=
  |(#{z : Fin L → Bool | T (gen e z) = true} : ℤ) * 2 ^ m -
    #{u : Fin m → Bool | T u = true} * 2 ^ L|

theorem gap_nonneg (e : Fin m → (Fin r ↪ Fin L)) (T : (Fin m → Bool) → Bool) :
    0 ≤ gap e T := abs_nonneg _

/-- The trivial bound: the gap is at most `2 ^ (m + L)`. -/
theorem gap_le (e : Fin m → (Fin r ↪ Fin L)) (T : (Fin m → Bool) → Bool) :
    gap e T ≤ 2 ^ (m + L) := by
  have h1 : #{z : Fin L → Bool | T (gen e z) = true} ≤ 2 ^ L := by
    have := Finset.card_filter_le (univ : Finset (Fin L → Bool)) fun z => T (gen e z) = true
    simpa using this
  have h2 : #{u : Fin m → Bool | T u = true} ≤ 2 ^ m := by
    have := Finset.card_filter_le (univ : Finset (Fin m → Bool)) fun u => T u = true
    simpa using this
  have h1' : (#{z : Fin L → Bool | T (gen e z) = true} : ℤ) ≤ 2 ^ L := by exact_mod_cast h1
  have h2' : (#{u : Fin m → Bool | T u = true} : ℤ) ≤ 2 ^ m := by exact_mod_cast h2
  have hm : (0 : ℤ) ≤ 2 ^ m := by positivity
  have hL : (0 : ℤ) ≤ 2 ^ L := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1' hm
  have h4 := mul_le_mul_of_nonneg_right h2' hL
  have h5 : (0 : ℤ) ≤ (#{z : Fin L → Bool | T (gen e z) = true} : ℤ) * 2 ^ m := by positivity
  have h6 : (0 : ℤ) ≤ (#{u : Fin m → Bool | T u = true} : ℤ) * 2 ^ L := by positivity
  unfold gap
  rw [abs_le, pow_add]
  constructor <;> nlinarith

/-- The inputs that the predictor feeds to the test: with the seed equal to `w` on the
`k`-th design set and to `y` elsewhere, input `i < k` is the `i`-th output bit of the
generator, and input `i ≥ k` is the constant `u₀ i`. -/
noncomputable def inner (e : Fin m → (Fin r ↪ Fin L)) (k : Fin m) (y : Fin L → Bool)
    (u₀ : Fin m → Bool) (i : Fin m) : BoolFn r :=
  fun w => if i < k then parity (NW.seed (e k) y w ∘ e i) else u₀ i

/-- The variables of `w` on which `inner e k y u₀ i` depends: those whose seed position also
lies in the `i`-th design set (none for `i ≥ k`). -/
def dep (e : Fin m → (Fin r ↪ Fin L)) (k i : Fin m) : Finset (Fin r) :=
  if i < k then NW.depSet e k i else ∅

theorem card_dep_le (e : Fin m → (Fin r ↪ Fin L)) {a : ℕ}
    (ha : ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a) (k i : Fin m) :
    #(dep e k i) ≤ a := by
  unfold dep
  split_ifs with hik
  · exact NW.card_depSet_le e ha (ne_of_lt hik)
  · simp

theorem inner_congr (e : Fin m → (Fin r ↪ Fin L)) (k : Fin m) (y : Fin L → Bool)
    (u₀ : Fin m → Bool) (i : Fin m) {w w' : Fin r → Bool}
    (h : ∀ t ∈ dep e k i, w t = w' t) : inner e k y u₀ i w = inner e k y u₀ i w' := by
  unfold inner
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    have h' : ∀ t ∈ NW.depSet e k i, w t = w' t := by
      intro t ht
      apply h
      unfold dep
      simp only [hik, ↓reduceIte]
      exact ht
    rw [NW.seed_comp_congr e k i y h']
  · simp only [hik, ↓reduceIte]

/-- **Part 2 (Yao's next-bit predictor for Nisan's generator).** If the test `T` has gap at
least `Δ`, there are a position `k`, a fixing `y` of the seed outside the `k`-th design set,
constants `u₀` and a bit `c` such that `w ↦ c xor T (inner e k y u₀ · w)` agrees with parity
on at least a `1 / 2 + Δ / (m * 2 ^ (m + L))` fraction of the `2 ^ r` inputs `w`; and every
input `inner e k y u₀ i` of the test depends on at most `a` bits of `w`. This is
`PvsNP.NW.distinguisher_gives_approximator` for parity. -/
theorem exists_predictor (e : Fin m → (Fin r ↪ Fin L)) {a : ℕ}
    (ha : ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a)
    (T : (Fin m → Bool) → Bool) (Δ : ℕ) (hm : 0 < m) (hdist : (Δ : ℤ) ≤ gap e T) :
    ∃ (k : Fin m) (y : Fin L → Bool) (u₀ : Fin m → Bool) (c : Bool),
      2 ^ r * (m * 2 ^ (m + L) + 2 * Δ) ≤
          2 * m * 2 ^ (m + L) * #{w | xor c (T fun i => inner e k y u₀ i w) = parity w} ∧
        ∀ i, #(dep e k i) ≤ a ∧
          ∀ w w', (∀ t ∈ dep e k i, w t = w' t) → inner e k y u₀ i w = inner e k y u₀ i w' := by
  obtain ⟨k, y, u₀, c, h, -⟩ := NW.distinguisher_gives_approximator parity e ha T Δ hm hdist
  exact ⟨k, y, u₀, c, h, fun i =>
    ⟨card_dep_le e ha k i, fun w w' hw => inner_congr e k y u₀ i hw⟩⟩

/-! ## Part 3: Nisan's theorem -/

/-- The correlation of `f` with parity, in counting form: agreements minus disagreements. -/
def corr (f : BoolFn r) : ℤ := (#{x | f x = parity x} : ℤ) - #{x | ¬ f x = parity x}

/-- Agreements plus disagreements count every input once. -/
theorem card_agree_add_card_disagree (f : BoolFn r) :
    (#{x | f x = parity x} : ℤ) + #{x | ¬ f x = parity x} = 2 ^ r := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r → Bool)))
    fun x => f x = parity x
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact_mod_cast h

/-- Complementing the function (xor with a constant `c`) changes the sign of the correlation
at most; the square is unchanged. -/
theorem corr_xor_sq (c : Bool) (f : BoolFn r) :
    corr (fun x => xor c (f x)) ^ 2 = corr f ^ 2 := by
  have e1 : (univ.filter fun x : Fin r → Bool => xor c (f x) = parity x) =
      univ.filter fun x => (c = false ∧ f x = parity x) ∨ (c = true ∧ ¬ f x = parity x) :=
    filter_congr fun x _ => by cases c <;> cases f x <;> cases parity x <;> decide
  have e2 : (univ.filter fun x : Fin r → Bool => ¬ xor c (f x) = parity x) =
      univ.filter fun x => (c = false ∧ ¬ f x = parity x) ∨ (c = true ∧ f x = parity x) :=
    filter_congr fun x _ => by cases c <;> cases f x <;> cases parity x <;> decide
  show ((#(univ.filter fun x : Fin r → Bool => xor c (f x) = parity x) : ℤ) -
      #(univ.filter fun x : Fin r → Bool => ¬ xor c (f x) = parity x)) ^ 2 =
    ((#(univ.filter fun x : Fin r → Bool => f x = parity x) : ℤ) -
      #(univ.filter fun x : Fin r → Bool => ¬ f x = parity x)) ^ 2
  rw [e1, e2]
  cases c
  · simp
  · simp only [Bool.true_eq_false, false_and, true_and, false_or]
    ring

/-- The arithmetic of Part 3. If `2 ^ r * (K + 2 Δ) ≤ 2 K A` (the predictor agrees with
parity on `A` of the `2 ^ r` inputs) and the correlation `X = 2 A - 2 ^ r` satisfies
`X ^ 2 * 2 ^ s ≤ 2 M 4 ^ r`, then `Δ ^ 2 * 2 ^ (s + 1) ≤ M K ^ 2`. -/
theorem arith_step {K Δ A X M : ℤ} (r s : ℕ) (hK : 0 < K) (hΔ : 0 ≤ Δ)
    (hX : X = 2 * A - 2 ^ r) (hpred : 2 ^ r * (K + 2 * Δ) ≤ 2 * K * A)
    (hcorr : X ^ 2 * 2 ^ s ≤ 2 * M * 4 ^ r) :
    Δ ^ 2 * 2 ^ (s + 1) ≤ M * K ^ 2 := by
  have hR : (0 : ℤ) < 2 ^ r := by positivity
  have h4 : (4 : ℤ) ^ r = (2 ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = 2 ^ r := ⟨_, rfl⟩
  rw [← hRdef] at hR hX hpred
  rw [h4, ← hRdef] at hcorr
  have h1 : 2 * R * Δ ≤ K * X := by rw [hX]; linarith
  have h0 : 0 ≤ 2 * R * Δ := by positivity
  have h2 : (2 * R * Δ) ^ 2 ≤ (K * X) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hS : (0 : ℤ) < 2 ^ s := by positivity
  have h3 : (2 * R * Δ) ^ 2 * 2 ^ s ≤ K ^ 2 * (2 * M * R ^ 2) := by
    calc (2 * R * Δ) ^ 2 * 2 ^ s ≤ (K * X) ^ 2 * 2 ^ s :=
          mul_le_mul_of_nonneg_right h2 hS.le
      _ = K ^ 2 * (X ^ 2 * 2 ^ s) := by ring
      _ ≤ K ^ 2 * (2 * M * R ^ 2) := mul_le_mul_of_nonneg_left hcorr (by positivity)
  have hR2 : (0 : ℤ) < 2 * R ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hR2
  calc 2 * R ^ 2 * (Δ ^ 2 * 2 ^ (s + 1)) = (2 * R * Δ) ^ 2 * 2 ^ s := by ring
    _ ≤ K ^ 2 * (2 * M * R ^ 2) := h3
    _ = 2 * R ^ 2 * (M * K ^ 2) := by ring

/-- **Part 3 (Nisan's theorem, counting form).** Let `e` be a design: `m ≥ 1` sets of size
`r` in a seed of `L` bits, pairwise intersections of size at most `a`. Let the test be a gate
`C` of depth at most `d` in a circuit `G` on `m` inputs (a sub-closed list of gates). If
`68 * s * (16 * s + 1) ^ (d + 1) ≤ r`, then with `M' = G.length + 2 * m * (2 ^ a + 1)`,
`gap ^ 2 * 2 ^ (s + 1) ≤ M' * m ^ 2 * 4 ^ (m + L)`. Normalized, the distinguishing advantage
`ε = gap / 2 ^ (m + L)` satisfies `ε ^ 2 ≤ M' * m ^ 2 / 2 ^ (s + 1)`. -/
theorem nisan_gap_sq_le (e : Fin m → (Fin r ↪ Fin L)) {a : ℕ}
    (ha : ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a) (hm : 0 < m)
    {G : List (Ckt m)} (hG : SubClosed G) {C : Ckt m} (hC : C ∈ G) {d : ℕ}
    (hd : C.depth ≤ d) (s : ℕ) (hr : 68 * s * (16 * s + 1) ^ (d + 1) ≤ r) :
    gap e C.eval ^ 2 * 2 ^ (s + 1) ≤
      ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) * m ^ 2 * 4 ^ (m + L) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ, (Δ : ℤ) = gap e C.eval :=
    ⟨(gap e C.eval).toNat, Int.toNat_of_nonneg (gap_nonneg e _)⟩
  obtain ⟨k, y, u₀, c, hpred, hdep⟩ := exists_predictor e ha C.eval Δ hm hΔ.le
  obtain ⟨G', φ, hG', hlen, hφ⟩ := exists_subst_circuit hG (inner e k y u₀) (dep e k)
    (fun i => (hdep i).1) (fun i => (hdep i).2)
  obtain ⟨hφG, hφd, hφe⟩ := hφ C hC
  have hdepth : (φ C).depth ≤ d + 2 := by omega
  have hcorr := LMN.correlation_parity_le hG' hφG hdepth s (by
    rw [show d + 2 - 1 = d + 1 by omega]
    exact hr)
  -- the predictor is `xor c` of the substituted circuit
  have hfun : (fun w => xor c ((φ C).eval w)) =
      fun w => xor c (C.eval fun i => inner e k y u₀ i w) := by
    funext w
    rw [hφe w]
  have hcorr' : corr (fun w => xor c ((φ C).eval w)) ^ 2 * 2 ^ s ≤
      2 * (G'.length : ℤ) * 4 ^ r := by
    rw [corr_xor_sq c (φ C).eval]
    exact hcorr
  rw [hfun] at hcorr'
  have hsum := card_agree_add_card_disagree
    (fun w => xor c (C.eval fun i => inner e k y u₀ i w))
  beta_reduce at hsum
  have hpred2 : 2 ^ r * (m * 2 ^ (m + L) + 2 * Δ) ≤ 2 * (m * 2 ^ (m + L)) *
      #{w | xor c (C.eval fun i => inner e k y u₀ i w) = parity w} := by
    rw [← mul_assoc]
    exact hpred
  have hpred' : (2 : ℤ) ^ r * ((m * 2 ^ (m + L) : ℕ) + 2 * Δ) ≤
      2 * (m * 2 ^ (m + L) : ℕ) *
        (#{w | xor c (C.eval fun i => inner e k y u₀ i w) = parity w} : ℕ) := by
    exact_mod_cast hpred2
  have hKpos : (0 : ℤ) < ((m * 2 ^ (m + L) : ℕ) : ℤ) := by
    have : 0 < m * 2 ^ (m + L) := Nat.mul_pos hm (by positivity)
    exact_mod_cast this
  have key := arith_step (M := G'.length) r s hKpos (Int.natCast_nonneg Δ)
    (X := corr fun w => xor c (C.eval fun i => inner e k y u₀ i w))
    (by unfold corr; beta_reduce; linarith) hpred' hcorr'
  have hlen' : ((G'.length : ℕ) : ℤ) ≤ ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) := by
    exact_mod_cast hlen
  rw [← hΔ]
  calc (Δ : ℤ) ^ 2 * 2 ^ (s + 1) ≤ (G'.length : ℤ) * ((m * 2 ^ (m + L) : ℕ) : ℤ) ^ 2 := key
    _ ≤ ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) * ((m * 2 ^ (m + L) : ℕ) : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right hlen' (by positivity)
    _ = ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) * m ^ 2 * 4 ^ (m + L) := by
        push_cast
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + L), pow_mul]
        ring

/-- **Part 3, advantage form.** Under the hypotheses of `nisan_gap_sq_le`, if moreover
`M' * m ^ 2 * 4 ^ k ≤ 2 ^ (s + 1)` with `M' = G.length + 2 * m * (2 ^ a + 1)`, then
`gap * 2 ^ k ≤ 2 ^ (m + L)`: the test `C` tells the generator's output from uniform bits
with advantage at most `2 ^ (-k)`. -/
theorem nisan_advantage_le (e : Fin m → (Fin r ↪ Fin L)) {a : ℕ}
    (ha : ∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ a) (hm : 0 < m)
    {G : List (Ckt m)} (hG : SubClosed G) {C : Ckt m} (hC : C ∈ G) {d : ℕ}
    (hd : C.depth ≤ d) (s : ℕ) (hr : 68 * s * (16 * s + 1) ^ (d + 1) ≤ r) {k : ℕ}
    (hk : (G.length + 2 * m * (2 ^ a + 1)) * m ^ 2 * 4 ^ k ≤ 2 ^ (s + 1)) :
    gap e C.eval * 2 ^ k ≤ 2 ^ (m + L) := by
  have h := nisan_gap_sq_le e ha hm hG hC hd s hr
  have hk' : ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) * (m : ℤ) ^ 2 * 4 ^ k ≤
      2 ^ (s + 1) := by exact_mod_cast hk
  have h4 : ∀ n : ℕ, (4 : ℤ) ^ n = (2 ^ n) ^ 2 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hS : (0 : ℤ) < 2 ^ (s + 1) := by positivity
  have hsq : (gap e C.eval * 2 ^ k) ^ 2 ≤ (2 ^ (m + L)) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hS
    calc (gap e C.eval * 2 ^ k) ^ 2 * 2 ^ (s + 1) =
          gap e C.eval ^ 2 * 2 ^ (s + 1) * 4 ^ k := by rw [h4 k]; ring
      _ ≤ ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) * m ^ 2 * 4 ^ (m + L) * 4 ^ k :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ((G.length + 2 * m * (2 ^ a + 1) : ℕ) : ℤ) * m ^ 2 * 4 ^ k * 4 ^ (m + L) := by ring
      _ ≤ 2 ^ (s + 1) * 4 ^ (m + L) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = (2 ^ (m + L)) ^ 2 * 2 ^ (s + 1) := by rw [h4 (m + L)]; ring
  exact (pow_le_pow_iff_left₀ (mul_nonneg (gap_nonneg e _) (by positivity)) (by positivity)
    (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

/-! ## Part 4: the explicit generator from the polynomial design -/

/-- **Part 4 (Nisan's generator with the polynomial design).** For a prime `p` and `t ≤ p`
there are `p ^ t` embeddings `Fin p ↪ Fin (p ^ 2)` (the graphs of the polynomials of degree
less than `t` over `ZMod p`, from `PvsNP.NW.exists_prime_design`) whose ranges pairwise
share at most `t - 1` points, such that the generator `gen e`, stretching `p ^ 2` seed bits
to `p ^ t` output bits, satisfies the bound of `nisan_gap_sq_le` against every test of depth
at most `d` whenever `68 * s * (16 * s + 1) ^ (d + 1) ≤ p`. -/
theorem nisan_prime_design (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : t ≤ p) :
    ∃ e : Fin (p ^ t) → (Fin p ↪ Fin (p ^ 2)),
      (∀ i j, i ≠ j → #(univ.map (e i) ∩ univ.map (e j)) ≤ t - 1) ∧
        ∀ (G : List (Ckt (p ^ t))), SubClosed G → ∀ C ∈ G, ∀ (d s : ℕ), C.depth ≤ d →
          68 * s * (16 * s + 1) ^ (d + 1) ≤ p →
            gap e C.eval ^ 2 * 2 ^ (s + 1) ≤
              ((G.length + 2 * p ^ t * (2 ^ (t - 1) + 1) : ℕ) : ℤ) * ((p ^ t : ℕ) : ℤ) ^ 2 *
                4 ^ (p ^ t + p ^ 2) := by
  obtain ⟨e, he⟩ := NW.exists_prime_design p ht
  have hm : 0 < p ^ t := pow_pos (Fact.out : p.Prime).pos t
  exact ⟨e, he, fun G hG C hC d s hd hr => nisan_gap_sq_le e he hm hG hC hd s hr⟩

/-! ## Part 5: a numerical instance -/

set_option exponentiation.threshold 1100 in
/-- **Part 5 (sanity check).** There is a prime `p` and a design such that Nisan's generator
stretches `p ^ 2` seed bits to `p ^ 3 > p ^ 2` output bits and every test given by a gate of
depth at most `2` in a circuit with at most `2 ^ 100` gates has advantage at most `2 ^ (-100)`
(`gap * 2 ^ 100 ≤ 2 ^ (m + L)`, against the trivial bound `gap ≤ 2 ^ (m + L)` of `gap_le`).
Here `s = 1000` and `p` is a prime with `N < p ≤ 2 N` for `N = 68 * 1000 * 16001 ^ 3`
(Bertrand's postulate). -/
theorem nisan_example : ∃ p : ℕ, p.Prime ∧ p ^ 2 < p ^ 3 ∧
    ∃ e : Fin (p ^ 3) → (Fin p ↪ Fin (p ^ 2)),
      ∀ (G : List (Ckt (p ^ 3))), SubClosed G → G.length ≤ 2 ^ 100 → ∀ C ∈ G,
        C.depth ≤ 2 → gap e C.eval * 2 ^ 100 ≤ 2 ^ (p ^ 3 + p ^ 2) := by
  obtain ⟨p, hp, hNp, hp2N⟩ := Nat.exists_prime_lt_and_le_two_mul (68 * 1000 * 16001 ^ 3)
    (by norm_num)
  have hN : 68 * 1000 * (16 * 1000 + 1) ^ (2 + 1) < p := by norm_num at hNp ⊢; exact hNp
  have : Fact p.Prime := ⟨hp⟩
  have h3p : 3 ≤ p := le_trans (by norm_num) hN.le
  have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  obtain ⟨e, he⟩ := NW.exists_prime_design p h3p
  refine ⟨p, hp, hlt, e, fun G hG hlen C hC hd => ?_⟩
  refine nisan_advantage_le e he (pow_pos hp.pos 3) hG hC hd 1000 hN.le ?_
  have hb : p ^ 3 ≤ (2 * (68 * 1000 * 16001 ^ 3)) ^ 3 := Nat.pow_le_pow_left hp2N 3
  calc (G.length + 2 * p ^ 3 * (2 ^ (3 - 1) + 1)) * (p ^ 3) ^ 2 * 4 ^ 100
      ≤ (2 ^ 100 + 2 * (2 * (68 * 1000 * 16001 ^ 3)) ^ 3 * (2 ^ (3 - 1) + 1)) *
          ((2 * (68 * 1000 * 16001 ^ 3)) ^ 3) ^ 2 * 4 ^ 100 := by gcongr
    _ ≤ 2 ^ (1000 + 1) := by norm_num

end PvsNP.NisanAC0
