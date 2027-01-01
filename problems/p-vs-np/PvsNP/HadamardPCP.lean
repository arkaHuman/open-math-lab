import Mathlib
import PvsNP.BLR
import PvsNP.QuadPCP

/-!
# The exponential-length PCP for quadratic equations and for 3-SAT

This file combines the linearity test (`PvsNP.BLR`) with the tensor test and the equation test
for systems of quadratic equations over `ZMod 2` (`PvsNP.QuadPCP`) into one verifier, and
proves its completeness and its soundness against arbitrary proofs. With the translation of
3-CNF formulas into quadratic equations from `PvsNP.QuadPCP` this is the "exponential-length"
PCP for 3-SAT (the statement behind NP ⊆ PCP(poly, 1) in the usual notation: proofs of
exponential length, polynomially many random bits, a constant number of queries), as a
statement about counting accepting random choices.

Names such as `lin`, `linMat`, `tensor`, `IsSolution`, `Rand`, `Shift`, `AcceptsSC`, `cnfA`,
`cnfB` are those of `PvsNP.QuadPCP`; the linear functions of `PvsNP.BLR` appear only as
`BLR.lin`.

## The verifier

The system `(A, b)` has variables indexed by a finite type `ι` and equations indexed by a
finite type `κ`: `∑ i j, A k i j * u i * u j = b k`. A proof is a pair of tables
`f : (ι → ZMod 2) → ZMod 2` (`2 ^ |ι|` bits, `card_vec`) and
`g : (ι → ι → ZMod 2) → ZMod 2` (`2 ^ (|ι| * |ι|)` bits, `card_mat`). A random choice
`ω : Coins ι κ` consists of `(x, y)`, `(X, Y)`, `((r, r'), s)` and `((y₁, y₂), (Y₁, Y₂))`,
and `VAccepts A b f g ω` says that four checks pass:

1. linearity of `f`: `f x + f y = f (x + y)`;
2. linearity of `g`: `g X + g Y = g (X + Y)`;
3. self-corrected tensor test:
   `(f (r + y₁) + f y₁) * (f (r' + y₂) + f y₂) = g (r ⊗ r' + Y₁) + g Y₁`;
4. self-corrected equation test: `g (∑ k, s k • A k + Y₂) + g Y₂ = ∑ k, s k * b k`.

Queries: `3 + 3 + 6 + 2 = 14` bits of the proof are read, seven of `f` and seven of `g`, at
points that depend only on `ω` (`fQueries`, `gQueries`, `Decision`, `vaccepts_iff_decision`).
Randomness: `6 * |ι| + 4 * |ι| ^ 2 + |κ|` random bits (`card_coins`).

## Main results

Part 1, the linearity test for general index types.
* `blr_transport`: soundness of the linearity test for functions on any type that is
  additively equivalent to `Fin N → ZMod 2`.
* `blr_soundness_lin`: for every `f` there is `u` with
  `#{x | f x ≠ lin u x} * 2 ^ |ι| ≤ #{(x, y) | f x + f y ≠ f (x + y)}`.
* `blr_soundness_linMat`: the same for `g`, with `linMat W` and `2 ^ (|ι| * |ι|)`.

Part 2, the verifier.
* `pcp_completeness`: if `u` is a solution, `(lin u, linMat (tensor u))` is accepted on every
  random choice.
* `pcp_soundness`: if the system has no solution, every proof `(f, g)` is accepted on at most
  `63/64` of the random choices: `64 * #{accepting ω} ≤ 63 * #{all ω}`.
  `pcp_dichotomy` states both.
* `card_forall_pi`, `pcp_soundness_repeated`, `pcp_soundness_half`: `t` independent rounds
  accept on at most `(63/64) ^ t` of the sequences of choices; `45` rounds (`630` queries)
  bring this below one half.

Part 3, 3-SAT.
* `cnf_pcp`: for a CNF `φ` with at most three literals per clause and the system
  `(cnfA φ, cnfB φ)`: if `φ` is satisfiable some proof is always accepted, if not every proof
  is accepted on at most `63/64` of the random choices. `cnf_pcp_half`: the same with `45`
  rounds and one half.
* `card_coins_cnf`, `card_proof_cnf`: with `n = |V| + (number of clauses)` the verifier uses
  `6 * n + 4 * n ^ 2 + 2 * (number of clauses)` random bits per round and the proof has
  `2 ^ n + 2 ^ (n * n)` bits.

## Proof of soundness

The linearity test gives `u` with `dist(f, lin u) * 2 ^ |ι| ≤ #rejecting pairs`. If `f`
disagrees with `lin u` on more than `1/64` of the vectors, the linearity test of `f` rejects
more than `1/64` of its pairs. The same holds for `g` and some `linMat W`. Otherwise `f` and
`g` are both `1/64`-close to linear functions and `QuadPCP.soundness_selfCorrect` shows that
the two self-corrected tests accept on at most `7/8` of their random choices. The accepting
choices of the verifier are a product of the accepting choices of the three parts
(`card_vaccepts`), so in every case at most `63/64` of all choices accept. The constant is
not optimised.

## What is not proved

* That the verifier runs in polynomial time is not formalized: the verifier is a predicate
  and the translation of a CNF is a function, without any machine model or running time.
  The complexity classes NP and PCP are not defined here.
* The PCP theorem (proofs of polynomial length checked with logarithmically many random bits
  and a constant number of queries) is NOT proved; the proofs here have exponential length.
* Nothing here says anything about P versus NP by itself.
-/

namespace PvsNP.HadamardPCP

open Finset
open PvsNP.QuadPCP

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Part 1: the linearity test for general index types -/

/-- The linearity test (Blum–Luby–Rubinfeld) of `f` on the pair `p = (x, y)`:
`f x + f y = f (x + y)`. -/
def LinTest {G : Type*} [Add G] (f : G → ZMod 2) (p : G × G) : Prop :=
  f p.1 + f p.2 = f (p.1 + p.2)

instance {G : Type*} [Add G] (f : G → ZMod 2) (p : G × G) : Decidable (LinTest f p) :=
  inferInstanceAs (Decidable (f p.1 + f p.2 = f (p.1 + p.2)))

/-- Soundness of the linearity test, transported along an additive equivalence between `G`
and `Fin N → ZMod 2`: some additive function `L` disagrees with `f` on at most a
`(number of rejecting pairs) / 4 ^ N` fraction of the `2 ^ N` points of `G`. -/
theorem blr_transport {G : Type*} [Add G] [Fintype G] {N : ℕ}
    (φ : G ≃+ (Fin N → ZMod 2)) (f : G → ZMod 2) :
    ∃ L : G → ZMod 2, (∀ x y, L (x + y) = L x + L y) ∧
      #{x : G | f x ≠ L x} * 2 ^ N ≤ #{p : G × G | f p.1 + f p.2 ≠ f (p.1 + p.2)} := by
  obtain ⟨a, ha⟩ := BLR.blr_soundness fun x' : Fin N → ZMod 2 => f (φ.symm x')
  refine ⟨fun x => BLR.lin a (φ x), fun x y => ?_, ?_⟩
  · change BLR.lin a (φ (x + y)) = BLR.lin a (φ x) + BLR.lin a (φ y)
    rw [map_add, BLR.lin_add_right]
  · have h1 : #{x : G | f x ≠ BLR.lin a (φ x)} =
        #{x' : Fin N → ZMod 2 | f (φ.symm x') ≠ BLR.lin a x'} :=
      Finset.card_equiv φ.toEquiv fun x => by simp
    have h2 : #{p : G × G | f p.1 + f p.2 ≠ f (p.1 + p.2)} =
        #{p : (Fin N → ZMod 2) × (Fin N → ZMod 2) |
          f (φ.symm p.1) + f (φ.symm p.2) ≠ f (φ.symm (p.1 + p.2))} :=
      Finset.card_equiv (φ.toEquiv.prodCongr φ.toEquiv) fun p => by simp
    rw [h1, h2]
    exact ha

/-- Vectors indexed by `ι` as vectors indexed by `Fin N`, along `e : ι ≃ Fin N`. -/
def vecEquiv {N : ℕ} (e : ι ≃ Fin N) : (ι → ZMod 2) ≃+ (Fin N → ZMod 2) where
  toFun x := fun k => x (e.symm k)
  invFun z := fun i => z (e i)
  left_inv x := by
    funext i
    simp
  right_inv z := by
    funext k
    simp
  map_add' _ _ := rfl

/-- Matrices indexed by `ι` as vectors indexed by `Fin N`, along `e : ι × ι ≃ Fin N`. -/
def matEquiv {N : ℕ} (e : ι × ι ≃ Fin N) : (ι → ι → ZMod 2) ≃+ (Fin N → ZMod 2) where
  toFun X := fun k => X (e.symm k).1 (e.symm k).2
  invFun z := fun i j => z (e (i, j))
  left_inv X := by
    funext i j
    simp
  right_inv z := by
    funext k
    simp
  map_add' _ _ := rfl

/-- **Soundness of the linearity test for `f`**: some linear function `lin u` disagrees with
`f` on at most a `(number of rejecting pairs) / 4 ^ |ι|` fraction of the `2 ^ |ι|` vectors. -/
theorem blr_soundness_lin (f : (ι → ZMod 2) → ZMod 2) :
    ∃ u : ι → ZMod 2,
      #{x : ι → ZMod 2 | f x ≠ lin u x} * 2 ^ Fintype.card ι ≤
        #{p : (ι → ZMod 2) × (ι → ZMod 2) | f p.1 + f p.2 ≠ f (p.1 + p.2)} := by
  obtain ⟨L, hL, h⟩ := blr_transport (vecEquiv (Fintype.equivFin ι)) f
  obtain ⟨u, rfl⟩ := exists_lin_of_additive L hL
  exact ⟨u, h⟩

/-- **Soundness of the linearity test for `g`**: some linear function `linMat W` disagrees
with `g` on at most a `(number of rejecting pairs) / 4 ^ (|ι| * |ι|)` fraction of the
`2 ^ (|ι| * |ι|)` matrices. -/
theorem blr_soundness_linMat (g : (ι → ι → ZMod 2) → ZMod 2) :
    ∃ W : ι → ι → ZMod 2,
      #{X : ι → ι → ZMod 2 | g X ≠ linMat W X} * 2 ^ (Fintype.card ι * Fintype.card ι) ≤
        #{p : (ι → ι → ZMod 2) × (ι → ι → ZMod 2) | g p.1 + g p.2 ≠ g (p.1 + p.2)} := by
  obtain ⟨L, hL, h⟩ :=
    blr_transport (matEquiv (Fintype.equivFinOfCardEq (Fintype.card_prod ι ι))) g
  obtain ⟨W, rfl⟩ := exists_linMat_of_additive L hL
  exact ⟨W, h⟩

/-! ## Part 2: the verifier -/

/-- The random choices of the verifier: a pair of vectors for the linearity test of `f`, a
pair of matrices for the linearity test of `g`, and the random triple and the shifts for the
self-corrected tensor and equation tests. -/
abbrev Coins (ι κ : Type*) :=
  (((ι → ZMod 2) × (ι → ZMod 2)) × ((ι → ι → ZMod 2) × (ι → ι → ZMod 2))) ×
    (Rand ι κ × Shift ι)

/-- A shortcut instance: the space of random choices is a large product, and without this
shortcut the instance for types built from it (such as `Fin t → Coins ι κ`) is larger than the
default `synthInstance.maxSize` and is not found. -/
instance instFintypeCoins : Fintype (Coins ι κ) := inferInstance

/-- The verifier for the system `(A, b)` accepts the proof `(f, g)` on the random choice `ω`:
the linearity tests of `f` and of `g` pass, and the self-corrected tensor test and equation
test pass. -/
def VAccepts (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (ω : Coins ι κ) : Prop :=
  (LinTest f ω.1.1 ∧ LinTest g ω.1.2) ∧ AcceptsSC A b f g ω.2.1 ω.2.2

instance (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (ω : Coins ι κ) : Decidable (VAccepts A b f g ω) :=
  inferInstanceAs
    (Decidable ((LinTest f ω.1.1 ∧ LinTest g ω.1.2) ∧ AcceptsSC A b f g ω.2.1 ω.2.2))

/-! ### Queries, proof length, randomness -/

/-- The seven points at which the verifier reads `f` on the random choice `ω`: three for the
linearity test and two for each of the two self-corrected queries of the tensor test. -/
def fQueries (ω : Coins ι κ) : Fin 7 → ι → ZMod 2 :=
  ![ω.1.1.1, ω.1.1.2, ω.1.1.1 + ω.1.1.2,
    ω.2.1.1.1 + ω.2.2.1.1, ω.2.2.1.1, ω.2.1.1.2 + ω.2.2.1.2, ω.2.2.1.2]

/-- The seven points at which the verifier reads `g` on the random choice `ω`: three for the
linearity test, two for the self-corrected query of the tensor test and two for the
self-corrected query of the equation test. -/
def gQueries (A : κ → ι → ι → ZMod 2) (ω : Coins ι κ) : Fin 7 → ι → ι → ZMod 2 :=
  ![ω.1.2.1, ω.1.2.2, ω.1.2.1 + ω.1.2.2,
    (fun i j => ω.2.1.1.1 i * ω.2.1.1.2 j) + ω.2.2.2.1, ω.2.2.2.1,
    (fun i j => ∑ k, ω.2.1.2 k * A k i j) + ω.2.2.2.2, ω.2.2.2.2]

/-- The decision of the verifier as a predicate on the seven answers `a` of `f` and the seven
answers `c` of `g`. -/
def Decision (b : κ → ZMod 2) (ω : Coins ι κ) (a c : Fin 7 → ZMod 2) : Prop :=
  (a 0 + a 1 = a 2 ∧ c 0 + c 1 = c 2) ∧
    (a 3 + a 4) * (a 5 + a 6) = c 3 + c 4 ∧ c 5 + c 6 = ∑ k, ω.2.1.2 k * b k

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- **The verifier makes fourteen non-adaptive queries.** Whether it accepts depends only on
the random choice and on the values of `f` at the seven points `fQueries ω` and of `g` at the
seven points `gQueries A ω`. -/
theorem vaccepts_iff_decision (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (f : (ι → ZMod 2) → ZMod 2) (g : (ι → ι → ZMod 2) → ZMod 2) (ω : Coins ι κ) :
    VAccepts A b f g ω ↔
      Decision b ω (fun i => f (fQueries ω i)) (fun i => g (gQueries A ω i)) :=
  Iff.rfl

/-- The first half of a proof is a table of `2 ^ |ι|` bits. -/
theorem card_vec : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

/-- The second half of a proof is a table of `2 ^ (|ι| * |ι|)` bits. -/
theorem card_mat : Fintype.card (ι → ι → ZMod 2) = 2 ^ (Fintype.card ι * Fintype.card ι) := by
  rw [Fintype.card_fun, card_vec, ← pow_mul]

/-- **Randomness.** The verifier uses `6 * |ι| + 4 * |ι| ^ 2 + |κ|` random bits. -/
theorem card_coins :
    Fintype.card (Coins ι κ) =
      2 ^ (6 * Fintype.card ι + 4 * (Fintype.card ι * Fintype.card ι) + Fintype.card κ) := by
  have hκ : Fintype.card (κ → ZMod 2) = 2 ^ Fintype.card κ := by
    rw [Fintype.card_fun, ZMod.card]
  simp only [Fintype.card_prod, card_vec, card_mat, hκ, ← pow_add]
  congr 1
  ring

/-- **Randomness of `t` rounds**: `t` times the random bits of one round. -/
theorem card_coins_repeated (t : ℕ) :
    Fintype.card (Fin t → Coins ι κ) =
      2 ^ ((6 * Fintype.card ι + 4 * (Fintype.card ι * Fintype.card ι) + Fintype.card κ) *
        t) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_coins, ← pow_mul]

/-! ### Completeness -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Completeness.** If `u` solves the system, the proof `(lin u, linMat (u ⊗ u))` is accepted
on every random choice. -/
theorem pcp_completeness (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (u : ι → ZMod 2)
    (hu : IsSolution A b u) (ω : Coins ι κ) :
    VAccepts A b (lin u) (linMat (tensor u)) ω := by
  unfold VAccepts LinTest
  exact ⟨⟨(lin_add u _ _).symm, (linMat_add _ _ _).symm⟩, completeness_selfCorrect A b u hu _ _⟩

/-! ### Soundness -/

/-- Counting pairs that satisfy a condition on each coordinate. -/
theorem card_filter_prod_and {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop)
    (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    #{x : α × β | P x.1 ∧ Q x.2} = #{a : α | P a} * #{c : β | Q c} := by
  rw [← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]

/-- The accepting random choices are a product: pairs passing the linearity test of `f`,
pairs passing the linearity test of `g`, and choices passing the self-corrected tests. -/
theorem card_vaccepts (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) :
    #{ω : Coins ι κ | VAccepts A b f g ω} =
      #{p : (ι → ZMod 2) × (ι → ZMod 2) | LinTest f p} *
        #{p : (ι → ι → ZMod 2) × (ι → ι → ZMod 2) | LinTest g p} *
        #{pq : Rand ι κ × Shift ι | AcceptsSC A b f g pq.1 pq.2} := by
  rw [← card_filter_prod_and (LinTest f) (LinTest g)]
  exact card_filter_prod_and
    (fun a : ((ι → ZMod 2) × (ι → ZMod 2)) × ((ι → ι → ZMod 2) × (ι → ι → ZMod 2)) =>
      LinTest f a.1 ∧ LinTest g a.2)
    (fun c : Rand ι κ × Shift ι => AcceptsSC A b f g c.1 c.2)

/-- If `f` disagrees with a function on `d` of the `P` points of a group, with `64 * d > P`,
and the linearity test rejects at least `d * P` of the `P * P` pairs, then it accepts at most
`63/64` of the pairs. -/
theorem far_arith (P d r a : ℕ) (hfar : ¬ 64 * d ≤ P) (hblr : d * P ≤ r)
    (hsum : a + r = P * P) : 64 * a ≤ 63 * (P * P) := by
  have h1 : P * P ≤ 64 * d * P := Nat.mul_le_mul_right P (by omega)
  nlinarith

/-- The linearity test of `f` accepts at most `63/64` of the pairs, or `f` is `1/64`-close to
a linear function. -/
theorem linTest_f_dichotomy (f : (ι → ZMod 2) → ZMod 2) :
    64 * #{p : (ι → ZMod 2) × (ι → ZMod 2) | LinTest f p} ≤
        63 * (Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2)) ∨
      ∃ u : ι → ZMod 2,
        64 * #{x : ι → ZMod 2 | f x ≠ lin u x} ≤ Fintype.card (ι → ZMod 2) := by
  obtain ⟨u, hu⟩ := blr_soundness_lin f
  by_cases hclose : 64 * #{x : ι → ZMod 2 | f x ≠ lin u x} ≤ Fintype.card (ι → ZMod 2)
  · exact Or.inr ⟨u, hclose⟩
  · left
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset ((ι → ZMod 2) × (ι → ZMod 2)))) (p := fun p => LinTest f p)
    rw [card_univ, Fintype.card_prod] at hsum
    rw [← card_vec] at hu
    exact far_arith _ _ _ _ hclose hu hsum

/-- The linearity test of `g` accepts at most `63/64` of the pairs, or `g` is `1/64`-close to
a linear function. -/
theorem linTest_g_dichotomy (g : (ι → ι → ZMod 2) → ZMod 2) :
    64 * #{p : (ι → ι → ZMod 2) × (ι → ι → ZMod 2) | LinTest g p} ≤
        63 * (Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2)) ∨
      ∃ W : ι → ι → ZMod 2,
        64 * #{X : ι → ι → ZMod 2 | g X ≠ linMat W X} ≤ Fintype.card (ι → ι → ZMod 2) := by
  obtain ⟨W, hW⟩ := blr_soundness_linMat g
  by_cases hclose :
      64 * #{X : ι → ι → ZMod 2 | g X ≠ linMat W X} ≤ Fintype.card (ι → ι → ZMod 2)
  · exact Or.inr ⟨W, hclose⟩
  · left
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset ((ι → ι → ZMod 2) × (ι → ι → ZMod 2)))) (p := fun p => LinTest g p)
    rw [card_univ, Fintype.card_prod] at hsum
    rw [← card_mat] at hW
    exact far_arith _ _ _ _ hclose hW hsum

/-- Arithmetic of the product count: if one of the three factors is small, so is the
product. -/
theorem mul3_arith (af ag acc PP QQ T : ℕ) (hf1 : af ≤ PP) (hg1 : ag ≤ QQ) (hs1 : acc ≤ T)
    (h : 64 * af ≤ 63 * PP ∨ 64 * ag ≤ 63 * QQ ∨ 8 * acc ≤ 7 * T) :
    64 * (af * ag * acc) ≤ 63 * (PP * QQ * T) := by
  rcases h with h | h | h
  · calc 64 * (af * ag * acc) = 64 * af * ag * acc := by ring
      _ ≤ 63 * PP * QQ * T := Nat.mul_le_mul (Nat.mul_le_mul h hg1) hs1
      _ = 63 * (PP * QQ * T) := by ring
  · calc 64 * (af * ag * acc) = af * (64 * ag) * acc := by ring
      _ ≤ PP * (63 * QQ) * T := Nat.mul_le_mul (Nat.mul_le_mul hf1 h) hs1
      _ = 63 * (PP * QQ * T) := by ring
  · calc 64 * (af * ag * acc) = 8 * (af * ag * (8 * acc)) := by ring
      _ ≤ 8 * (PP * QQ * (7 * T)) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.mul_le_mul hf1 hg1) h)
      _ = 56 * (PP * QQ * T) := by ring
      _ ≤ 63 * (PP * QQ * T) := Nat.mul_le_mul_right _ (by norm_num)

/-- **Soundness for arbitrary proofs.** If the system has no solution, every proof `(f, g)`,
linear or not, is accepted on at most `63/64` of the random choices. -/
theorem pcp_soundness (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, IsSolution A b u) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) :
    64 * #{ω : Coins ι κ | VAccepts A b f g ω} ≤ 63 * Fintype.card (Coins ι κ) := by
  have hcard : Fintype.card (Coins ι κ) =
      Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2) *
        (Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2)) *
        Fintype.card (Rand ι κ × Shift ι) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  rw [card_vaccepts, hcard]
  have hf1 : #{p : (ι → ZMod 2) × (ι → ZMod 2) | LinTest f p} ≤
      Fintype.card (ι → ZMod 2) * Fintype.card (ι → ZMod 2) := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [card_univ, Fintype.card_prod]
  have hg1 : #{p : (ι → ι → ZMod 2) × (ι → ι → ZMod 2) | LinTest g p} ≤
      Fintype.card (ι → ι → ZMod 2) * Fintype.card (ι → ι → ZMod 2) := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [card_univ, Fintype.card_prod]
  have hs1 : #{pq : Rand ι κ × Shift ι | AcceptsSC A b f g pq.1 pq.2} ≤
      Fintype.card (Rand ι κ × Shift ι) :=
    (Finset.card_filter_le _ _).trans_eq card_univ
  refine mul3_arith _ _ _ _ _ _ hf1 hg1 hs1 ?_
  rcases linTest_f_dichotomy f with hf | ⟨u, hu⟩
  · exact Or.inl hf
  · rcases linTest_g_dichotomy g with hg | ⟨W, hW⟩
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr (soundness_selfCorrect A b hno f g u W hu hW))

/-- **Completeness and soundness of the verifier.** A solvable system has a proof that is
accepted on every random choice; for an unsolvable system every proof is accepted on at most
`63/64` of the random choices. -/
theorem pcp_dichotomy (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2) :
    ((∃ u, IsSolution A b u) → ∃ f g, ∀ ω : Coins ι κ, VAccepts A b f g ω) ∧
    ((¬ ∃ u, IsSolution A b u) → ∀ f g,
      64 * #{ω : Coins ι κ | VAccepts A b f g ω} ≤ 63 * Fintype.card (Coins ι κ)) :=
  ⟨fun ⟨u, hu⟩ => ⟨lin u, linMat (tensor u), pcp_completeness A b u hu⟩,
    fun hno f g => pcp_soundness A b hno f g⟩

/-! ### Amplification by independent repetition -/

/-- Independent repetitions multiply acceptance counts: a sequence of `t` choices is accepted
in every round for exactly `#{accepted choices} ^ t` sequences. -/
theorem card_forall_pi {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] (t : ℕ) :
    #{ω : Fin t → Ω | ∀ i, P (ω i)} = #{ω : Ω | P ω} ^ t := by
  classical
  have h : (univ.filter fun ω : Fin t → Ω => ∀ i, P (ω i)) =
      Fintype.piFinset fun _ : Fin t => univ.filter P := by
    ext ω
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin]

/-- **Soundness of `t` independent repetitions.** If the system has no solution, every proof
is accepted in all `t` rounds on at most a `(63/64) ^ t` fraction of the sequences of random
choices. -/
theorem pcp_soundness_repeated (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, IsSolution A b u) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) (t : ℕ) :
    64 ^ t * #{ω : Fin t → Coins ι κ | ∀ i, VAccepts A b f g (ω i)} ≤
      63 ^ t * Fintype.card (Fin t → Coins ι κ) := by
  rw [card_forall_pi, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (pcp_soundness A b hno f g) t

/-- **Soundness error one half.** With `45` independent repetitions (`630` queries), every
proof for an unsolvable system is accepted in all rounds on at most half of the sequences of
random choices. -/
theorem pcp_soundness_half (A : κ → ι → ι → ZMod 2) (b : κ → ZMod 2)
    (hno : ¬ ∃ u, IsSolution A b u) (f : (ι → ZMod 2) → ZMod 2)
    (g : (ι → ι → ZMod 2) → ZMod 2) :
    2 * #{ω : Fin 45 → Coins ι κ | ∀ i, VAccepts A b f g (ω i)} ≤
      Fintype.card (Fin 45 → Coins ι κ) := by
  have h := pcp_soundness_repeated A b hno f g 45
  have hnum : 2 * 63 ^ 45 ≤ 64 ^ 45 := by norm_num
  have hpos : 0 < 63 ^ 45 := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 63 ^ 45 * (2 * #{ω : Fin 45 → Coins ι κ | ∀ i, VAccepts A b f g (ω i)})
      = 2 * 63 ^ 45 * #{ω : Fin 45 → Coins ι κ | ∀ i, VAccepts A b f g (ω i)} := by ring
    _ ≤ 64 ^ 45 * #{ω : Fin 45 → Coins ι κ | ∀ i, VAccepts A b f g (ω i)} :=
        Nat.mul_le_mul_right _ hnum
    _ ≤ 63 ^ 45 * Fintype.card (Fin 45 → Coins ι κ) := h

/-- The soundness theorem is not vacuous: the system consisting of the single equation
`0 = 1` in one variable has no solution, so every proof for it is accepted on at most `63/64`
of the random choices. -/
example (f : ((Fin 1 → ZMod 2) → ZMod 2)) (g : (Fin 1 → Fin 1 → ZMod 2) → ZMod 2) :
    64 * #{ω : Coins (Fin 1) (Fin 1) |
        VAccepts (fun _ : Fin 1 => (0 : Fin 1 → Fin 1 → ZMod 2)) (fun _ => 1) f g ω} ≤
      63 * Fintype.card (Coins (Fin 1) (Fin 1)) := by
  refine pcp_soundness _ _ ?_ f g
  rintro ⟨u, hu⟩
  have h := hu 0
  simp at h

/-! ## Part 3: the statement for 3-CNF formulas -/

section CNF

open PvsNP.SAT

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The exponential-length PCP for 3-SAT, one round.** For a CNF `φ` with at most three
literals per clause, with the system of quadratic equations `(cnfA φ, cnfB φ)`: if `φ` is
satisfiable, some proof is accepted on every random choice; if `φ` is not satisfiable, every
proof is accepted on at most `63/64` of the random choices. -/
theorem cnf_pcp (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (Satisfiable φ → ∃ f g,
      ∀ ω : Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length),
        VAccepts (cnfA φ) (cnfB φ) f g ω) ∧
    (¬ Satisfiable φ → ∀ f g,
      64 * #{ω : Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length) |
        VAccepts (cnfA φ) (cnfB φ) f g ω} ≤
      63 * Fintype.card (Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))) := by
  obtain ⟨hc, hs⟩ := pcp_dichotomy (cnfA φ) (cnfB φ)
  exact ⟨fun hsat => hc (exists_isSolution_of_satisfiable φ h3 hsat),
    fun hunsat => hs fun ⟨u, hu⟩ => hunsat (satisfiable_of_isSolution φ u hu)⟩

/-- **The exponential-length PCP for 3-SAT with soundness error one half** (`45` rounds,
`630` queries): if `φ` is satisfiable, some proof is accepted in all rounds on every sequence
of random choices; if not, every proof is accepted in all rounds on at most half of them. -/
theorem cnf_pcp_half (φ : CNF V) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (Satisfiable φ → ∃ f g,
      ∀ ω : Fin 45 → Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length),
        ∀ i, VAccepts (cnfA φ) (cnfB φ) f g (ω i)) ∧
    (¬ Satisfiable φ → ∀ f g,
      2 * #{ω : Fin 45 → Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length) |
        ∀ i, VAccepts (cnfA φ) (cnfB φ) f g (ω i)} ≤
      Fintype.card (Fin 45 → Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length))) := by
  refine ⟨fun hsat => ?_, fun hunsat f g => ?_⟩
  · obtain ⟨f, g, h⟩ := (cnf_pcp φ h3).1 hsat
    exact ⟨f, g, fun ω i => h (ω i)⟩
  · exact pcp_soundness_half (cnfA φ) (cnfB φ)
      (fun ⟨u, hu⟩ => hunsat (satisfiable_of_isSolution φ u hu)) f g

/-- **Randomness for a CNF.** With `n = |V| + (number of clauses)` variables and
`2 * (number of clauses)` equations, one round uses `6 * n + 4 * n ^ 2 + 2 * (number of
clauses)` random bits. -/
theorem card_coins_cnf (φ : CNF V) :
    Fintype.card (Coins (V ⊕ Fin φ.length) (Fin φ.length ⊕ Fin φ.length)) =
      2 ^ (6 * (Fintype.card V + φ.length) +
        4 * ((Fintype.card V + φ.length) * (Fintype.card V + φ.length)) + 2 * φ.length) := by
  rw [card_coins, card_cnf_vars, card_cnf_eqs]

/-- **Proof length for a CNF.** With `n = |V| + (number of clauses)`, a proof consists of two
tables of `2 ^ n` and `2 ^ (n * n)` bits. -/
theorem card_proof_cnf (φ : CNF V) :
    Fintype.card (V ⊕ Fin φ.length → ZMod 2) = 2 ^ (Fintype.card V + φ.length) ∧
      Fintype.card (V ⊕ Fin φ.length → V ⊕ Fin φ.length → ZMod 2) =
        2 ^ ((Fintype.card V + φ.length) * (Fintype.card V + φ.length)) := by
  rw [card_vec, card_mat, card_cnf_vars]
  exact ⟨rfl, rfl⟩

end CNF

end PvsNP.HadamardPCP
