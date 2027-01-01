import PvsNP.MonotoneSwitch

/-!
# A superpolynomial lower bound for monotone circuits

Andreev's polynomial function over a finite field `F` with `q` elements has `q ^ 2`
variables, one for every point of the plane `F × F`. `polyFun d x` holds when the input `x`
contains the graph of a polynomial of degree less than `d`. It is a monotone function in NP:
the polynomial is the witness.

* `andreev_lower_bound`: if `2 * q ^ d ≤ 2 ^ c` and `2 * c * d ≤ q`, every monotone circuit
  for `polyFun d` has at least `2 ^ (d - 1)` gates.
* `andreev_zmod`: over `ZMod p`, if `2 * (d * (log₂ p + 1) + 1) * d ≤ p`, the bound holds.
  So `d` can be about `√(p / (2 log₂ p))`, and the bound is exponential in a power of the
  number `p ^ 2` of variables.

The proof applies `criterion` from `MonotoneSwitch.lean`. A small DNF with monomials of size
`d` together with few single variables cannot cover all graphs, because at most one
polynomial passes through `d` given points (`no_cover`). A small CNF with wide clauses
cannot imply the function, because the complement of the union of `c` random function
graphs usually satisfies the CNF and contains no polynomial graph (`no_cnf`).

This is a lower bound for monotone circuits only. Circuits with negations can be
exponentially smaller for monotone functions, so it says nothing about `P` versus `NP`.
-/

namespace PvsNP.Monotone

open Finset Polynomial

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The value at `a` of the polynomial with coefficients `c`. -/
def ev {d : ℕ} (c : Fin d → F) (a : F) : F := ∑ i : Fin d, c i * a ^ (i : ℕ)

/-- The graph of the polynomial with coefficients `c`. -/
def graph {d : ℕ} (c : Fin d → F) : Finset (F × F) := univ.image fun a => (a, ev c a)

theorem mem_graph {d : ℕ} (c : Fin d → F) (p : F × F) : p ∈ graph c ↔ ev c p.1 = p.2 := by
  unfold graph
  constructor
  · intro h
    obtain ⟨a, -, rfl⟩ := mem_image.mp h
    rfl
  · intro h
    exact mem_image.mpr ⟨p.1, mem_univ _, Prod.ext rfl h⟩

/-- Andreev's function: the input contains the graph of a polynomial of degree less than
`d`. -/
def polyFun (d : ℕ) (x : Finset (F × F)) : Prop := ∃ c : Fin d → F, graph c ⊆ x

/-- The polynomial with coefficients `c`. -/
noncomputable def toPoly {d : ℕ} (c : Fin d → F) : F[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

theorem eval_toPoly {d : ℕ} (c : Fin d → F) (a : F) : (toPoly c).eval a = ev c a := by
  simp [toPoly, ev, eval_finsetSum]

theorem coeff_toPoly {d : ℕ} (c : Fin d → F) (j : Fin d) : (toPoly c).coeff j = c j := by
  unfold toPoly
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : ¬ (j : ℕ) = i := fun h => hij (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (mem_univ j) h

/-- A polynomial of degree less than `d` is determined by its values at `d` points. -/
theorem eq_of_ev_eq {d : ℕ} (c c' : Fin d → F) (A : Finset F) (hA : d ≤ A.card)
    (h : ∀ a ∈ A, ev c a = ev c' a) : c = c' := by
  have hp : toPoly c = toPoly c' := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq A ?_ fun a ha => by
      rw [eval_toPoly, eval_toPoly]
      exact h a ha
    refine lt_of_lt_of_le ((degree_sub_le _ _).trans_lt
      (max_lt (degree_sum_fin_lt c) (degree_sum_fin_lt c'))) ?_
    exact_mod_cast hA
  funext j
  rw [← coeff_toPoly c j, hp, coeff_toPoly]

/-- At most `q ^ (d - j)` polynomials pass through `j` given points. -/
theorem card_through_le {d : ℕ} (hd : d ≤ Fintype.card F) (m : Finset (F × F))
    (hm : m.card ≤ d) :
    (univ.filter fun c : Fin d → F => m ⊆ graph c).card ≤ Fintype.card F ^ (d - m.card) := by
  rcases (univ.filter fun c : Fin d → F => m ⊆ graph c).eq_empty_or_nonempty with he | ⟨c₀, hc₀⟩
  · rw [he]
    simp
  · have hc₀' : m ⊆ graph c₀ := (mem_filter.mp hc₀).2
    have hinj : Set.InjOn Prod.fst (m : Set (F × F)) := by
      intro p hp p' hp' h
      have h1 := (mem_graph c₀ p).mp (hc₀' hp)
      have h2 := (mem_graph c₀ p').mp (hc₀' hp')
      exact Prod.ext h (by rw [← h1, ← h2, h])
    have hA : (m.image Prod.fst).card = m.card := card_image_of_injOn hinj
    obtain ⟨A₀, hA₀, -, hA₀c⟩ := exists_subsuperset_card_eq (n := d)
      (subset_univ (m.image Prod.fst)) (by rw [hA]; exact hm) (by rw [card_univ]; exact hd)
    have hB : (A₀ \ m.image Prod.fst).card = d - m.card := by
      have := card_sdiff_add_card_eq_card hA₀
      omega
    calc (univ.filter fun c : Fin d → F => m ⊆ graph c).card
        ≤ (univ : Finset (↥(A₀ \ m.image Prod.fst) → F)).card := by
          refine card_le_card_of_injOn (fun c b => ev c b.1) (fun _ _ => mem_univ _) ?_
          intro c hc c' hc' h
          have hc1 : m ⊆ graph c := (mem_filter.mp (mem_coe.mp hc)).2
          have hc2 : m ⊆ graph c' := (mem_filter.mp (mem_coe.mp hc')).2
          refine eq_of_ev_eq c c' A₀ (le_of_eq hA₀c.symm) fun a ha => ?_
          by_cases haA : a ∈ m.image Prod.fst
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp haA
            rw [(mem_graph c p).mp (hc1 hp), (mem_graph c' p).mp (hc2 hp)]
          · exact congrFun h ⟨a, mem_sdiff.mpr ⟨ha, haA⟩⟩
      _ = Fintype.card F ^ (d - m.card) := by
          rw [card_univ, Fintype.card_fun, Fintype.card_coe, hB]

/-- A DNF with monomials of size `d` and a few single variables cover few graphs. -/
theorem no_cover {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ Fintype.card F) (D : Finset (Finset (F × F)))
    (hD : ∀ A ∈ D, A.card = d) (I : Finset (F × F))
    (h : ∀ x, polyFun d x → dnf D x ∨ ¬ Disjoint I x) :
    Fintype.card F ^ d ≤ D.card + I.card * Fintype.card F ^ (d - 1) := by
  have hsub : (univ : Finset (Fin d → F)) ⊆
      (D.biUnion fun m => univ.filter fun c : Fin d → F => m ⊆ graph c) ∪
        (I.biUnion fun v => univ.filter fun c : Fin d → F => {v} ⊆ graph c) := by
    intro c _
    rcases h (graph c) ⟨c, subset_rfl⟩ with ⟨m, hm, hsub⟩ | hI
    · exact mem_union_left _ (mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨mem_univ _, hsub⟩⟩)
    · obtain ⟨v, hvI, hvg⟩ := not_disjoint_iff.mp hI
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨v, hvI, mem_filter.mpr ⟨mem_univ _, singleton_subset_iff.mpr hvg⟩⟩)
  have h1 : (D.biUnion fun m => univ.filter fun c : Fin d → F => m ⊆ graph c).card ≤ D.card := by
    refine card_biUnion_le.trans ?_
    calc ∑ m ∈ D, (univ.filter fun c : Fin d → F => m ⊆ graph c).card ≤ ∑ _m ∈ D, 1 :=
          sum_le_sum fun m hm => by
            have h0 := card_through_le hd m (le_of_eq (hD m hm))
            rwa [hD m hm, Nat.sub_self, pow_zero] at h0
      _ = D.card := by simp
  have h2 : (I.biUnion fun v => univ.filter fun c : Fin d → F => {v} ⊆ graph c).card ≤
      I.card * Fintype.card F ^ (d - 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ I, (univ.filter fun c : Fin d → F => {v} ⊆ graph c).card
        ≤ ∑ _v ∈ I, Fintype.card F ^ (d - 1) := sum_le_sum fun v _ => by
          have h0 := card_through_le hd {v} (by rw [card_singleton]; exact hd1)
          rwa [card_singleton] at h0
      _ = I.card * Fintype.card F ^ (d - 1) := by rw [sum_const, smul_eq_mul]
  calc Fintype.card F ^ d = (univ : Finset (Fin d → F)).card := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    _ ≤ _ := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))

/-! ### Negative inputs: complements of unions of graphs of arbitrary functions -/

/-- The union of the graphs of the `c` functions `G (i, ·)`. -/
def cloud {c : ℕ} (G : Fin c × F → F) : Finset (F × F) :=
  univ.image fun z : Fin c × F => (z.2, G z)

theorem mem_cloud {c : ℕ} (G : Fin c × F → F) (p : F × F) :
    p ∈ cloud G ↔ ∃ i, G (i, p.1) = p.2 := by
  unfold cloud
  constructor
  · intro h
    obtain ⟨⟨i, a⟩, -, rfl⟩ := mem_image.mp h
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact mem_image.mpr ⟨(i, p.1), mem_univ _, Prod.ext rfl hi⟩

/-- Few tuples of functions miss a given polynomial everywhere. -/
theorem card_bad_le {d : ℕ} (c : ℕ) (c₀ : Fin d → F) :
    (univ.filter fun G : Fin c × F → F => Disjoint (graph c₀) (cloud G)).card ≤
      (Fintype.card F - 1) ^ (c * Fintype.card F) := by
  calc (univ.filter fun G : Fin c × F → F => Disjoint (graph c₀) (cloud G)).card
      ≤ (Fintype.piFinset fun z : Fin c × F => univ.erase (ev c₀ z.2)).card := by
        refine card_le_card fun G hG => ?_
        have hd := (mem_filter.mp hG).2
        refine Fintype.mem_piFinset.mpr fun z => mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
        exact disjoint_left.mp hd ((mem_graph c₀ (z.2, G z)).mpr h.symm)
          ((mem_cloud G _).mpr ⟨z.1, rfl⟩)
    _ = (Fintype.card F - 1) ^ (c * Fintype.card F) := by
        rw [Fintype.card_piFinset, Finset.prod_congr rfl
          (fun z _ => by rw [card_erase_of_mem (mem_univ _), card_univ] :
            ∀ z ∈ (univ : Finset (Fin c × F)),
              (univ.erase (ev c₀ z.2)).card = Fintype.card F - 1),
          prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Functions with prescribed values at the points of an injective family are a
`q ^ (-|ι|)` fraction of all functions. -/
theorem card_prescribed_le {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    (z : ι → W) (hz : Function.Injective z) (b : ι → F) :
    (univ.filter fun G : W → F => ∀ pt, G (z pt) = b pt).card * Fintype.card F ^ Fintype.card ι ≤
      Fintype.card F ^ Fintype.card W := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (W → F) × (ι → F) → (W → F), ∀ p w,
      Ψ p w = if h : ∃ pt, z pt = w then p.2 (Classical.choose h) else p.1 w :=
    ⟨_, fun _ _ => rfl⟩
  have hΨ1 : ∀ p pt, Ψ p (z pt) = p.2 pt := by
    intro p pt
    rw [hΨ]
    split_ifs with h
    · exact congrArg p.2 (hz (Classical.choose_spec h))
    · exact absurd ⟨pt, rfl⟩ h
  have hΨ2 : ∀ p w, (¬ ∃ pt, z pt = w) → Ψ p w = p.1 w := by
    intro p w hw
    rw [hΨ]
    split_ifs
    rfl
  have hinj : Set.InjOn Ψ ((univ.filter fun G : W → F => ∀ pt, G (z pt) = b pt) ×ˢ
      (univ : Finset (ι → F)) : Finset ((W → F) × (ι → F))) := by
    rintro ⟨G, u⟩ hp ⟨G', u'⟩ hp' heq
    have hG : ∀ pt, G (z pt) = b pt := (mem_filter.mp (mem_product.mp (mem_coe.mp hp)).1).2
    have hG' : ∀ pt, G' (z pt) = b pt :=
      (mem_filter.mp (mem_product.mp (mem_coe.mp hp')).1).2
    have hu : u = u' := by
      funext pt
      have h1 := congrFun heq (z pt)
      rwa [hΨ1, hΨ1] at h1
    have hGG : G = G' := by
      funext w
      by_cases hw : ∃ pt, z pt = w
      · obtain ⟨pt, rfl⟩ := hw
        rw [hG pt, hG' pt]
      · have h1 := congrFun heq w
        rwa [hΨ2 _ _ hw, hΨ2 _ _ hw] at h1
    rw [hu, hGG]
  have h := card_le_card_of_injOn Ψ (fun _ _ => mem_univ _) hinj
  simpa only [card_product, card_univ, Fintype.card_fun] using h

/-- Few tuples of functions cover a given set of `s + 1` points. -/
theorem card_cov_le {c s : ℕ} (m : Finset (F × F)) (hm : m.card = s + 1) :
    (univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card * Fintype.card F ^ (s + 1) ≤
      c ^ (s + 1) * Fintype.card F ^ (c * Fintype.card F) := by
  have hsub : (univ.filter fun G : Fin c × F → F => m ⊆ cloud G) ⊆
      (univ : Finset (↥m → Fin c)).biUnion fun φ =>
        univ.filter fun G : Fin c × F → F => ∀ pt : ↥m, G (φ pt, pt.1.1) = pt.1.2 := by
    intro G hG
    have hG' := (mem_filter.mp hG).2
    have hex : ∀ pt : ↥m, ∃ i, G (i, pt.1.1) = pt.1.2 := fun pt =>
      (mem_cloud G pt.1).mp (hG' pt.2)
    choose φ hφ using hex
    exact mem_biUnion.mpr ⟨φ, mem_univ _, mem_filter.mpr ⟨mem_univ _, hφ⟩⟩
  have hφ : ∀ φ : ↥m → Fin c,
      (univ.filter fun G : Fin c × F → F => ∀ pt : ↥m, G (φ pt, pt.1.1) = pt.1.2).card *
        Fintype.card F ^ (s + 1) ≤ Fintype.card F ^ (c * Fintype.card F) := by
    intro φ
    rcases (univ.filter fun G : Fin c × F → F =>
      ∀ pt : ↥m, G (φ pt, pt.1.1) = pt.1.2).eq_empty_or_nonempty with he | ⟨G₀, hG₀⟩
    · rw [he]
      simp
    · have hG₀' := (mem_filter.mp hG₀).2
      have hinj : Function.Injective fun pt : ↥m => (φ pt, pt.1.1) := by
        intro pt pt' h
        have h1 : φ pt = φ pt' := congrArg Prod.fst h
        have h2 : pt.1.1 = pt'.1.1 := congrArg Prod.snd h
        have h3 : pt.1.2 = pt'.1.2 := by rw [← hG₀' pt, ← hG₀' pt', h1, h2]
        exact Subtype.ext (Prod.ext h2 h3)
      have h0 := card_prescribed_le (F := F) (fun pt : ↥m => (φ pt, pt.1.1)) hinj
        (fun pt => pt.1.2)
      rwa [Fintype.card_coe, hm, Fintype.card_prod, Fintype.card_fin] at h0
  calc (univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card * Fintype.card F ^ (s + 1)
      ≤ (∑ φ : ↥m → Fin c, (univ.filter fun G : Fin c × F → F =>
          ∀ pt : ↥m, G (φ pt, pt.1.1) = pt.1.2).card) * Fintype.card F ^ (s + 1) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ φ : ↥m → Fin c, (univ.filter fun G : Fin c × F → F =>
          ∀ pt : ↥m, G (φ pt, pt.1.1) = pt.1.2).card * Fintype.card F ^ (s + 1) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _φ : ↥m → Fin c, Fintype.card F ^ (c * Fintype.card F) := sum_le_sum fun φ _ => hφ φ
    _ = c ^ (s + 1) * Fintype.card F ^ (c * Fintype.card F) := by
        rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, hm]

/-- A CNF with clauses of size `s + 1` that implies the polynomial function has many
clauses. -/
theorem no_cnf {d s : ℕ} (c : ℕ) (C : Finset (Finset (F × F))) (hC : ∀ A ∈ C, A.card = s + 1)
    (h : ∀ x, cnf C x → polyFun d x) :
    Fintype.card F ^ (c * Fintype.card F) * Fintype.card F ^ (s + 1) ≤
      Fintype.card F ^ d * (Fintype.card F - 1) ^ (c * Fintype.card F) *
          Fintype.card F ^ (s + 1) +
        C.card * (c ^ (s + 1) * Fintype.card F ^ (c * Fintype.card F)) := by
  have hsub : (univ : Finset (Fin c × F → F)) ⊆
      ((univ : Finset (Fin d → F)).biUnion fun c₀ =>
          univ.filter fun G : Fin c × F → F => Disjoint (graph c₀) (cloud G)) ∪
        (C.biUnion fun m => univ.filter fun G : Fin c × F → F => m ⊆ cloud G) := by
    intro G _
    by_cases hG : cnf C (cloud G)ᶜ
    · obtain ⟨c₀, hc₀⟩ := h _ hG
      exact mem_union_left _ (mem_biUnion.mpr ⟨c₀, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, subset_compl_iff_disjoint_right.mp hc₀⟩⟩)
    · unfold cnf at hG
      push Not at hG
      obtain ⟨m, hm, hdisj⟩ := hG
      exact mem_union_right _ (mem_biUnion.mpr ⟨m, hm,
        mem_filter.mpr ⟨mem_univ _, disjoint_compl_right_iff.mp hdisj⟩⟩)
  have h1 : ((univ : Finset (Fin d → F)).biUnion fun c₀ =>
      univ.filter fun G : Fin c × F → F => Disjoint (graph c₀) (cloud G)).card ≤
      Fintype.card F ^ d * (Fintype.card F - 1) ^ (c * Fintype.card F) := by
    refine card_biUnion_le.trans ?_
    calc ∑ c₀ : Fin d → F,
          (univ.filter fun G : Fin c × F → F => Disjoint (graph c₀) (cloud G)).card
        ≤ ∑ _c₀ : Fin d → F, (Fintype.card F - 1) ^ (c * Fintype.card F) :=
          sum_le_sum fun c₀ _ => card_bad_le c c₀
      _ = Fintype.card F ^ d * (Fintype.card F - 1) ^ (c * Fintype.card F) := by
          rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin]
  have h2 : (C.biUnion fun m => univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card *
      Fintype.card F ^ (s + 1) ≤
      C.card * (c ^ (s + 1) * Fintype.card F ^ (c * Fintype.card F)) := by
    calc (C.biUnion fun m => univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card *
          Fintype.card F ^ (s + 1)
        ≤ (∑ m ∈ C, (univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card) *
            Fintype.card F ^ (s + 1) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ m ∈ C, (univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card *
            Fintype.card F ^ (s + 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ _m ∈ C, c ^ (s + 1) * Fintype.card F ^ (c * Fintype.card F) :=
          sum_le_sum fun m hm => card_cov_le m (hC m hm)
      _ = C.card * (c ^ (s + 1) * Fintype.card F ^ (c * Fintype.card F)) := by
          rw [sum_const, smul_eq_mul]
  have h0 : Fintype.card F ^ (c * Fintype.card F) = (univ : Finset (Fin c × F → F)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  calc Fintype.card F ^ (c * Fintype.card F) * Fintype.card F ^ (s + 1)
      = (univ : Finset (Fin c × F → F)).card * Fintype.card F ^ (s + 1) := by rw [h0]
    _ ≤ (((univ : Finset (Fin d → F)).biUnion fun c₀ =>
            univ.filter fun G : Fin c × F → F => Disjoint (graph c₀) (cloud G)).card +
          (C.biUnion fun m => univ.filter fun G : Fin c × F → F => m ⊆ cloud G).card) *
          Fintype.card F ^ (s + 1) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
    _ = _ := Nat.add_mul _ _ _
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2

/-! ### Arithmetic -/

theorem bernoulli_aux (a n : ℕ) : a ^ (n + 1) + n * a ^ n ≤ a * (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : a ^ (n + 1 + 1) = a * a * a ^ n := by ring
    have e2 : a ^ (n + 1) = a * a ^ n := by ring
    calc a ^ (n + 1 + 1) + (n + 1) * a ^ (n + 1)
        ≤ (a + 1) * (a ^ (n + 1) + n * a ^ n) := by
          rw [e1, e2]
          obtain ⟨u, hu⟩ : ∃ u, u = a ^ n := ⟨_, rfl⟩
          rw [← hu]
          nlinarith [Nat.zero_le (n * u)]
      _ ≤ (a + 1) * (a * (a + 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (n + 1) := by ring

theorem two_mul_pred_pow_le (a : ℕ) : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have h := bernoulli_aux a (a + 1)
    have e : a ^ (a + 1 + 1) = a * a ^ (a + 1) := by ring
    rw [e] at h
    have h2 : a * (2 * a ^ (a + 1)) ≤ a * (a + 1) ^ (a + 1) := by
      refine le_trans ?_ h
      obtain ⟨u, hu⟩ : ∃ u, u = a ^ (a + 1) := ⟨_, rfl⟩
      rw [← hu]
      nlinarith [Nat.zero_le u]
    exact Nat.le_of_mul_le_mul_left h2 ha

theorem key_pow (q c : ℕ) (hq : 1 ≤ q) : 2 ^ c * (q - 1) ^ (c * q) ≤ q ^ (c * q) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_comm c (a + 1), pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (two_mul_pred_pow_le a) c

/-- **Andreev's polynomial function needs exponentially many monotone gates.** -/
theorem andreev_lower_bound {d c t : ℕ} (hd : 2 ≤ d) (h1 : 2 * Fintype.card F ^ d ≤ 2 ^ c)
    (h2 : 2 * c * d ≤ Fintype.card F) {L : List (Finset (F × F) → Prop)} (hL : MProg t L)
    (hf : polyFun d ∈ L) : 2 ^ (d - 1) ≤ t := by
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  have hc1 : 1 ≤ c := by
    by_contra hc
    have hc0 : c = 0 := by omega
    rw [hc0, pow_zero] at h1
    have hone : 1 ≤ Fintype.card F ^ d := Nat.one_le_pow _ _ hq0
    omega
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ : ∃ q, q = Fintype.card F := ⟨_, rfl⟩
  rw [← hq] at h1 h2 hq0
  obtain ⟨s, hs⟩ : ∃ s, s = q / 2 := ⟨_, rfl⟩
  have h2' : c * (r + 1) * 2 ≤ q := by
    calc c * (r + 1) * 2 = 2 * c * (r + 1) := by ring
      _ ≤ q := h2
  have hcd : c * (r + 1) ≤ s := by
    rw [hs]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h2'
  have hds : r + 1 ≤ s := le_trans (Nat.le_mul_of_pos_left (r + 1) hc1) hcd
  have hs2 : 2 * s ≤ q := by
    rw [hs]
    omega
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have hdq : r + 1 ≤ q := by omega
  rcases criterion r s hr1 hs1 hL hf with ⟨C, hC, hCc, hCf⟩ | ⟨D, hD, hDc, I, hI, hDf⟩
  · -- a small CNF below the function
    have hA := no_cnf c C hC hCf
    rw [← hq] at hA
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ (c * q) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = (q - 1) ^ (c * q) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U, U = q ^ (s + 1) := ⟨_, rfl⟩
    rw [← hQ, ← hP, ← hU] at hA
    have hkey : 2 ^ c * P ≤ Q := by
      rw [hP, hQ]
      exact key_pow q c hq0
    have hQpos : 0 < Q := by
      rw [hQ]
      exact pow_pos hq0 _
    have k1 : 2 * (q ^ (r + 1) * P) ≤ Q := by
      calc 2 * (q ^ (r + 1) * P) = (2 * q ^ (r + 1)) * P := by ring
        _ ≤ 2 ^ c * P := Nat.mul_le_mul_right _ h1
        _ ≤ Q := hkey
    have k2 : U * Q ≤ (2 * (C.card * c ^ (s + 1))) * Q := by
      have k2a : 2 * (q ^ (r + 1) * P) * U ≤ Q * U := Nat.mul_le_mul_right _ k1
      nlinarith [hA, k2a]
    have k3 : U ≤ 2 * (C.card * c ^ (s + 1)) := Nat.le_of_mul_le_mul_right k2 hQpos
    have k4 : (2 * (r * c)) ^ (s + 1) ≤ U := by
      rw [hU]
      refine Nat.pow_le_pow_left ?_ _
      calc 2 * (r * c) ≤ 2 * ((r + 1) * c) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ r))
        _ = 2 * c * (r + 1) := by ring
        _ ≤ q := h2
    have k5 : 2 ^ (s + 1) * (r ^ (s + 1) * c ^ (s + 1)) ≤
        (2 * t) * (r ^ (s + 1) * c ^ (s + 1)) := by
      calc 2 ^ (s + 1) * (r ^ (s + 1) * c ^ (s + 1)) = (2 * (r * c)) ^ (s + 1) := by
            rw [mul_pow, mul_pow]
        _ ≤ U := k4
        _ ≤ 2 * (C.card * c ^ (s + 1)) := k3
        _ ≤ 2 * (t * r ^ (s + 1) * c ^ (s + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCc)
        _ = (2 * t) * (r ^ (s + 1) * c ^ (s + 1)) := by ring
    have k6 : 2 ^ (s + 1) ≤ 2 * t :=
      Nat.le_of_mul_le_mul_right k5 (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
    have k7 : 2 ^ r ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at k6
    linarith
  · -- a small DNF above the function
    have hB := no_cover (F := F) (by omega) (by rw [← hq]; exact hdq) D hD I hDf
    rw [← hq, Nat.add_sub_cancel] at hB
    have e1 : q ^ (r + 1) ≤ t * s ^ (r + 1) + s * q ^ r :=
      hB.trans (Nat.add_le_add hDc (Nat.mul_le_mul_right _ hI))
    have e2 : 2 * (s * q ^ r) ≤ q ^ (r + 1) := by
      calc 2 * (s * q ^ r) = (2 * s) * q ^ r := by ring
        _ ≤ q * q ^ r := Nat.mul_le_mul_right _ hs2
        _ = q ^ (r + 1) := by ring
    have e3 : q ^ (r + 1) ≤ 2 * (t * s ^ (r + 1)) := by linarith
    have e4 : 2 ^ (r + 1) * s ^ (r + 1) ≤ (2 * t) * s ^ (r + 1) := by
      calc 2 ^ (r + 1) * s ^ (r + 1) = (2 * s) ^ (r + 1) := (mul_pow 2 s (r + 1)).symm
        _ ≤ q ^ (r + 1) := Nat.pow_le_pow_left hs2 _
        _ ≤ 2 * (t * s ^ (r + 1)) := e3
        _ = (2 * t) * s ^ (r + 1) := by ring
    have e5 : 2 ^ (r + 1) ≤ 2 * t := Nat.le_of_mul_le_mul_right e4 (pow_pos (by omega) _)
    rw [pow_succ] at e5
    linarith

/-- The bound over a prime field, with the auxiliary parameter chosen. -/
theorem andreev_zmod (p : ℕ) [Fact p.Prime] {d t : ℕ} (hd : 2 ≤ d)
    (hp : 2 * (d * (Nat.log 2 p + 1) + 1) * d ≤ p)
    {L : List (Finset (ZMod p × ZMod p) → Prop)} (hL : MProg t L) (hf : polyFun d ∈ L) :
    2 ^ (d - 1) ≤ t := by
  refine andreev_lower_bound (c := d * (Nat.log 2 p + 1) + 1) hd ?_ ?_ hL hf
  · rw [ZMod.card]
    have h1 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    calc 2 * p ^ d ≤ 2 * (2 ^ (Nat.log 2 p + 1)) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1.le _)
      _ = 2 ^ (d * (Nat.log 2 p + 1) + 1) := by
          rw [← pow_mul]
          ring
  · rw [ZMod.card]
    exact hp

end PvsNP.Monotone
