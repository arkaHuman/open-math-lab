import Mathlib
import PvsNP.Isolation
import PvsNP.SetLowerBound

/-!
# Sipser's coding lemma and the leftover hash lemma, in counting form

This file proves the hashing cores of three classical results: Sipser's coding lemma (used
for `BPP ⊆ Σ₂` and for Stockmeyer's approximate counting), its sharpening by Cartesian
powers, and the leftover hash lemma. Everything is stated as counting (in)equalities over
finite types.

Throughout, `hash : H → U → R` is a family of hash functions indexed by a finite type `H`
with finite range `R`, and the only hypothesis is 2-universality in counting form: for
`x ≠ y`, `#{h | hash h x = hash h y} * |R| ≤ |H|` (two distinct points collide with
probability at most `1 / |R|`).

## What is proved

* **2-universal families.** `affine_collision`: the affine maps `x ↦ A x + b` over `ZMod 2`
  of `PvsNP.Isolation` are 2-universal, with equality. `linear_collision`: so are the linear
  maps `x ↦ A x`.
* **Part 1, Sipser's coding lemma.** `Isolates hash S h x` says that no other element of `S`
  has the hash value of `x` under `h`; `Separates hash S hs` says that every `x ∈ S` is
  isolated by some member of the tuple `hs : Fin t → H`.
  * `two_mul_card_not_isolates_le`: if `2 * |S| ≤ |R|`, at most half of the `h` fail to
    isolate a given `x`.
  * `card_not_separates_mul_le`: if `2 * |S| ≤ |R|`, at most a `|S| / 2 ^ t` fraction of the
    `t`-tuples fail to separate `S`; `exists_separates`: so a separating tuple exists when
    `|S| < 2 ^ t` (and `H` is nonempty).
  * `card_le_of_separates`: conversely a separated set has `|S| ≤ t * |R|`, for any family.
  * `coding_lemma`: with `|R| = 2 ^ k` and `k ≤ t`, sets with `|S| ≤ 2 ^ k / 2` have a
    separating `t`-tuple and sets with `|S| > t * 2 ^ k` have none. `affine_coding`,
    `affine_enc_coding`: the same for affine hashes.
* **Part 2, powers.** `power S r` is the set of `r`-tuples of elements of `S`, with
  `card_power : #(power S r) = #S ^ r`. `power_coding`, `approx_count_test`: the test applied
  to `S ^ r` accepts when `|S| ^ r ≤ 2 ^ k / 2` and rejects when `|S| ^ r > t * 2 ^ k`.
  `approx_count_gap`, `approx_count_ratio`: it separates `S₁` from `S₂` for a suitable `k` as
  soon as `4 * t * |S₁| ^ r < |S₂| ^ r`, in particular when `|S₂| ≥ (1 + 1 / q) * |S₁|` and
  `(1 + 1 / q) ^ r > 4 * (r * n + 2)`. `exists_power` shows that such an `r` exists for all
  `n` and `q > 0`, and `approx_count` is the resulting statement: any constant factor
  `1 + 1 / q` can be distinguished.
* **Part 3, leftover hash lemma.** With `c h z = #{x ∈ S | hash h x = z}`:
  * `leftover_collision`: `|R| * ∑ h, ∑ z, c h z ^ 2 ≤ |H| * |S| * (|S| + |R| - 1)`;
  * `leftover_variance`: `∑ h, ∑ z, (|R| * c h z - |S|) ^ 2 ≤ |H| * |R| * |S| * (|R| - 1)`;
  * `leftover_abs`: `(∑ h, ∑ z, | |R| * c h z - |S| |) ^ 2 ≤ |H| ^ 2 * |R| ^ 2 * |S| * (|R| - 1)`;
  * `leftover_statDist`: over `ℝ`, the distribution of `(h, hash h x)` for uniform `h` and
    uniform `x ∈ S` has `ℓ¹` distance at most `√(|R| / |S|)` from uniform on `H × R`
    (statistical distance at most half of that). `linear_leftover` is the case of linear maps.

## Idea of the proofs

Part 1: a union bound over the partners `y ≠ x` gives (a); the tuples that fail to separate
`S` are covered by the sets of tuples all of whose members fail on one `x ∈ S`, each of size
at most `(|H| / 2) ^ t`; and the elements isolated by one `h` have distinct hash values.
Part 3: `∑ z, c h z ^ 2` counts the ordered pairs of `S` colliding under `h`; summing over
`h` and counting twice bounds it by 2-universality; the variance form expands the square
using `∑ z, c h z = |S|`, and the last form is Cauchy–Schwarz.

## What is not proved

Only these counting statements are formalized. The classes `BPP` and `Σ₂`, the statements
about `#P` and approximate counting with machines and oracles (where membership in `S` is
decided by a machine and the separating tuple is quantified existentially), randomness
extractors as a general notion, and all running times are not formalized here. Nothing in
this file says anything about P versus NP by itself.
-/

namespace PvsNP.Coding

open Finset Matrix
open PvsNP.Isolation (AffineHash)

/-! ## 2-universal families -/

section Universal

variable {k n : ℕ}

/-- **The affine family is 2-universal**, with equality: two distinct points collide under
exactly a `2 ^ (-k)` fraction of the affine hashes `(A, b)`. -/
theorem affine_collision {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    #{h : AffineHash k n | h.1 *ᵥ x + h.2 = h.1 *ᵥ y + h.2} *
      Fintype.card (Fin k → ZMod 2) = Fintype.card (AffineHash k n) := by
  have hsurj : Function.Surjective
      (Isolation.evalHom (k := k) x - Isolation.evalHom (k := k) y) := by
    intro w
    obtain ⟨h, hh⟩ := Isolation.evalHom_prod_surjective (k := k) hxy (w, 0)
    rw [AddMonoidHom.prod_apply, Prod.mk.injEq] at hh
    exact ⟨h, by rw [AddMonoidHom.sub_apply, hh.1, hh.2, sub_zero]⟩
  have h := Isolation.card_fiber_mul_card _ hsurj 0
  simpa only [AddMonoidHom.sub_apply, Isolation.evalHom_apply, sub_eq_zero] using h

/-- The difference of the values of a linear map at two points, as a homomorphism of
additive groups in the matrix. -/
def diffHom (x y : Fin n → ZMod 2) : Matrix (Fin k) (Fin n) (ZMod 2) →+ (Fin k → ZMod 2) where
  toFun A := A *ᵥ x - A *ᵥ y
  map_zero' := by simp
  map_add' A B := by
    simp only [Matrix.add_mulVec]
    abel

/-- **The linear family is 2-universal**, with equality: two distinct points collide under
exactly a `2 ^ (-k)` fraction of the `k × n` matrices `A` over the two-element field. -/
theorem linear_collision {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    #{A : Matrix (Fin k) (Fin n) (ZMod 2) | A *ᵥ x = A *ᵥ y} *
      Fintype.card (Fin k → ZMod 2) = Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) := by
  have hsurj : Function.Surjective (diffHom (k := k) x y) := by
    intro w
    obtain ⟨h, hh⟩ := Isolation.evalHom_prod_surjective (k := k) hxy (w, 0)
    rw [AddMonoidHom.prod_apply, Prod.mk.injEq, Isolation.evalHom_apply,
      Isolation.evalHom_apply] at hh
    refine ⟨h.1, ?_⟩
    show h.1 *ᵥ x - h.1 *ᵥ y = w
    rw [← hh.1, eq_neg_of_add_eq_zero_left hh.2]
    abel
  have h := Isolation.card_fiber_mul_card _ hsurj 0
  have hiff : ∀ A : Matrix (Fin k) (Fin n) (ZMod 2),
      diffHom x y A = 0 ↔ A *ᵥ x = A *ᵥ y := fun A => sub_eq_zero
  simpa only [hiff] using h

end Universal

/-! ## Part 1: Sipser's coding lemma -/

section Coding

variable {H U R : Type*}

/-- The hash function `h` isolates `x` in `S`: no other element of `S` has the same hash
value. -/
def Isolates (hash : H → U → R) (S : Finset U) (h : H) (x : U) : Prop :=
  ∀ y ∈ S, y ≠ x → hash h y ≠ hash h x

/-- The tuple `hs` separates `S`: every element of `S` is isolated in `S` by some `hs i`. -/
def Separates (hash : H → U → R) (S : Finset U) {t : ℕ} (hs : Fin t → H) : Prop :=
  ∀ x ∈ S, ∃ i, Isolates hash S (hs i) x

variable [DecidableEq U] [DecidableEq R]

/-- Isolation is decidable. -/
instance (hash : H → U → R) (S : Finset U) (h : H) (x : U) :
    Decidable (Isolates hash S h x) := by
  unfold Isolates
  infer_instance

/-- Separation is decidable. -/
instance (hash : H → U → R) (S : Finset U) {t : ℕ} (hs : Fin t → H) :
    Decidable (Separates hash S hs) := by
  unfold Separates
  infer_instance

/-- The elements isolated by a single hash function have distinct hash values, so there are
at most `|R|` of them. -/
theorem card_isolated_le [Fintype R] (hash : H → U → R) (S : Finset U) (h : H) :
    #{x ∈ S | Isolates hash S h x} ≤ Fintype.card R := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (hash h) (fun _ _ => Finset.mem_coe.2 (mem_univ _)) ?_
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  by_contra hne
  exact hx.2 y hy.1 (Ne.symm hne) hxy.symm

/-- **Coding lemma, converse direction.** If some `t`-tuple of hash functions separates `S`
then `|S| ≤ t * |R|`. No assumption on the family is needed. -/
theorem card_le_of_separates [Fintype R] (hash : H → U → R) (S : Finset U) {t : ℕ}
    (hs : Fin t → H) (hsep : Separates hash S hs) : #S ≤ t * Fintype.card R := by
  have hsub : S ⊆ (univ : Finset (Fin t)).biUnion
      fun i => {x ∈ S | Isolates hash S (hs i) x} := by
    intro x hx
    obtain ⟨i, hi⟩ := hsep x hx
    exact Finset.mem_biUnion.2 ⟨i, mem_univ _, Finset.mem_filter.2 ⟨hx, hi⟩⟩
  calc #S ≤ #((univ : Finset (Fin t)).biUnion fun i => {x ∈ S | Isolates hash S (hs i) x}) :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin t, #{x ∈ S | Isolates hash S (hs i) x} := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin t, Fintype.card R :=
        Finset.sum_le_sum fun i _ => card_isolated_le hash S (hs i)
    _ = t * Fintype.card R := by simp

variable [Fintype H] [Fintype R]

/-- Union bound over the possible partners of `x`: for a 2-universal family, at most a
`|S| / |R|` fraction of the hash functions fail to isolate `x` in `S`. -/
theorem card_not_isolates_mul_le (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) (x : U) :
    #{h : H | ¬ Isolates hash S h x} * Fintype.card R ≤ #S * Fintype.card H := by
  classical
  have hsub : ({h : H | ¬ Isolates hash S h x} : Finset H) ⊆
      (S.erase x).biUnion fun y => {h : H | hash h y = hash h x} := by
    intro h hh
    have hbad : ¬ Isolates hash S h x := (Finset.mem_filter.1 hh).2
    unfold Isolates at hbad
    push Not at hbad
    obtain ⟨y, hy, hne, heq⟩ := hbad
    exact Finset.mem_biUnion.2
      ⟨y, Finset.mem_erase.2 ⟨hne, hy⟩, Finset.mem_filter.2 ⟨mem_univ _, heq⟩⟩
  calc #{h : H | ¬ Isolates hash S h x} * Fintype.card R
      ≤ #((S.erase x).biUnion fun y => {h : H | hash h y = hash h x}) * Fintype.card R :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ y ∈ S.erase x, #{h : H | hash h y = hash h x}) * Fintype.card R :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ y ∈ S.erase x, #{h : H | hash h y = hash h x} * Fintype.card R :=
        Finset.sum_mul ..
    _ ≤ ∑ _y ∈ S.erase x, Fintype.card H :=
        Finset.sum_le_sum fun y hy => hcoll y x (Finset.ne_of_mem_erase hy)
    _ = #(S.erase x) * Fintype.card H := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ #S * Fintype.card H :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))

/-- **Coding lemma (a).** If `2 * |S| ≤ |R|`, at most half of the hash functions of a
2-universal family fail to isolate a given `x` in `S`. -/
theorem two_mul_card_not_isolates_le (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) (hS : 2 * #S ≤ Fintype.card R) (x : U) :
    2 * #{h : H | ¬ Isolates hash S h x} ≤ Fintype.card H := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [Isolates]
  · have hr : 0 < Fintype.card R := by
      have := hne.card_pos
      omega
    have h := card_not_isolates_mul_le hash hcoll S x
    refine Nat.le_of_mul_le_mul_right ?_ hr
    calc 2 * #{h : H | ¬ Isolates hash S h x} * Fintype.card R
        = 2 * (#{h : H | ¬ Isolates hash S h x} * Fintype.card R) := by ring
      _ ≤ 2 * (#S * Fintype.card H) := Nat.mul_le_mul_left _ h
      _ = 2 * #S * Fintype.card H := by ring
      _ ≤ Fintype.card R * Fintype.card H := Nat.mul_le_mul_right _ hS
      _ = Fintype.card H * Fintype.card R := by ring

/-- **Coding lemma (b), counting form.** If `2 * |S| ≤ |R|`, at most a `|S| / 2 ^ t`
fraction of the `t`-tuples of hash functions of a 2-universal family fail to separate `S`. -/
theorem card_not_separates_mul_le (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) (hS : 2 * #S ≤ Fintype.card R) (t : ℕ) :
    #{hs : Fin t → H | ¬ Separates hash S hs} * 2 ^ t ≤ #S * Fintype.card H ^ t := by
  classical
  have hsub : ({hs : Fin t → H | ¬ Separates hash S hs} : Finset (Fin t → H)) ⊆
      S.biUnion fun x => Fintype.piFinset fun _ : Fin t => {h : H | ¬ Isolates hash S h x} := by
    intro hs hh
    have hns : ¬ Separates hash S hs := (Finset.mem_filter.1 hh).2
    unfold Separates at hns
    push Not at hns
    obtain ⟨x, hx, hbad⟩ := hns
    exact Finset.mem_biUnion.2 ⟨x, hx, Fintype.mem_piFinset.2 fun i =>
      Finset.mem_filter.2 ⟨mem_univ _, hbad i⟩⟩
  calc #{hs : Fin t → H | ¬ Separates hash S hs} * 2 ^ t
      ≤ #(S.biUnion fun x => Fintype.piFinset fun _ : Fin t =>
          ({h : H | ¬ Isolates hash S h x} : Finset H)) * 2 ^ t :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ x ∈ S, #(Fintype.piFinset fun _ : Fin t =>
          ({h : H | ¬ Isolates hash S h x} : Finset H))) * 2 ^ t :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ x ∈ S, (2 * #{h : H | ¬ Isolates hash S h x}) ^ t := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.card_piFinset_const, mul_pow, mul_comm]
    _ ≤ ∑ _x ∈ S, Fintype.card H ^ t :=
        Finset.sum_le_sum fun x _ =>
          Nat.pow_le_pow_left (two_mul_card_not_isolates_le hash hcoll S hS x) t
    _ = #S * Fintype.card H ^ t := by rw [Finset.sum_const, smul_eq_mul]

/-- **Coding lemma (b), existence.** If `2 * |S| ≤ |R|` and `|S| < 2 ^ t`, some `t`-tuple of
hash functions of a 2-universal family separates `S`. -/
theorem exists_separates [Nonempty H] (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) (hS : 2 * #S ≤ Fintype.card R) {t : ℕ} (ht : #S < 2 ^ t) :
    ∃ hs : Fin t → H, Separates hash S hs := by
  by_contra hno
  push Not at hno
  have hall : ({hs : Fin t → H | ¬ Separates hash S hs} : Finset (Fin t → H)) = univ :=
    Finset.filter_true_of_mem fun hs _ => hno hs
  have h := card_not_separates_mul_le hash hcoll S hS t
  rw [hall, Finset.card_univ, Fintype.card_pi_const] at h
  have hpos : 0 < Fintype.card H ^ t := pow_pos Fintype.card_pos t
  have h2 : 2 ^ t ≤ #S := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc Fintype.card H ^ t * 2 ^ t ≤ #S * Fintype.card H ^ t := h
      _ = Fintype.card H ^ t * #S := mul_comm _ _
  omega

/-- **Sipser's coding lemma, summary.** Let the family be 2-universal with `|R| = 2 ^ k`
and let `k ≤ t`. If `|S| ≤ 2 ^ k / 2` then some `t`-tuple of hash functions separates `S`;
if `|S| > t * 2 ^ k` then no `t`-tuple does. -/
theorem coding_lemma [Nonempty H] (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    {k t : ℕ} (hR : Fintype.card R = 2 ^ k) (hkt : k ≤ t) (S : Finset U) :
    (2 * #S ≤ 2 ^ k → ∃ hs : Fin t → H, Separates hash S hs) ∧
      (t * 2 ^ k < #S → ¬ ∃ hs : Fin t → H, Separates hash S hs) := by
  refine ⟨fun hS => ?_, fun hS ⟨hs, hsep⟩ => ?_⟩
  · have h2 : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hkt
    have h3 : 0 < 2 ^ k := by positivity
    exact exists_separates hash hcoll S (by rw [hR]; exact hS) (by omega)
  · have h := card_le_of_separates hash S hs hsep
    rw [hR] at h
    omega

end Coding

/-! ### The coding lemma for affine hashes -/

section AffineCoding

variable {U : Type*} [DecidableEq U] {k m t : ℕ}

omit [DecidableEq U] in
/-- The affine family composed with an injective encoding into bit vectors is 2-universal. -/
theorem affine_enc_collision (enc : U → Fin m → ZMod 2) (henc : Function.Injective enc)
    (x y : U) (hxy : x ≠ y) :
    #{h : AffineHash k m | h.1 *ᵥ enc x + h.2 = h.1 *ᵥ enc y + h.2} *
      Fintype.card (Fin k → ZMod 2) ≤ Fintype.card (AffineHash k m) :=
  (affine_collision (henc.ne hxy)).le

/-- **Sipser's coding lemma for affine hashes**, through an injective encoding `enc` of the
elements as `m`-bit vectors: for `k ≤ t`, if `|S| ≤ 2 ^ k / 2` some `t`-tuple of affine
hashes into `k` bits separates `S`, and if `|S| > t * 2 ^ k` no `t`-tuple does. -/
theorem affine_enc_coding (enc : U → Fin m → ZMod 2) (henc : Function.Injective enc)
    (hkt : k ≤ t) (S : Finset U) :
    (2 * #S ≤ 2 ^ k → ∃ hs : Fin t → AffineHash k m,
        Separates (fun (h : AffineHash k m) u => h.1 *ᵥ enc u + h.2) S hs) ∧
      (t * 2 ^ k < #S → ¬ ∃ hs : Fin t → AffineHash k m,
        Separates (fun (h : AffineHash k m) u => h.1 *ᵥ enc u + h.2) S hs) :=
  coding_lemma (fun (h : AffineHash k m) u => h.1 *ᵥ enc u + h.2)
    (affine_enc_collision enc henc) Isolation.card_bits hkt S

/-- **Sipser's coding lemma for affine hashes on bit vectors.** For a set `S` of `n`-bit
vectors and `k ≤ t`: if `|S| ≤ 2 ^ k / 2` some `t`-tuple of pairs `(A, b)` separates `S`
(every `x ∈ S` has an `i` with `A i y + b i ≠ A i x + b i` for all other `y ∈ S`), and if
`|S| > t * 2 ^ k` no `t`-tuple does. -/
theorem affine_coding {n : ℕ} (hkt : k ≤ t) (S : Finset (Fin n → ZMod 2)) :
    (2 * #S ≤ 2 ^ k → ∃ hs : Fin t → AffineHash k n,
        Separates (fun (h : AffineHash k n) x => h.1 *ᵥ x + h.2) S hs) ∧
      (t * 2 ^ k < #S → ¬ ∃ hs : Fin t → AffineHash k n,
        Separates (fun (h : AffineHash k n) x => h.1 *ᵥ x + h.2) S hs) :=
  affine_enc_coding id Function.injective_id hkt S

end AffineCoding

/-! ## Part 3: the leftover hash lemma -/

section Leftover

variable {H U R : Type*} [Fintype R] [DecidableEq R]

/-- The sum of the squared fibre sizes of `hash h` on `S` is the number of ordered pairs of
elements of `S` (equal or not) that collide under `h`. -/
theorem sum_sq_card_fiber (hash : H → U → R) (S : Finset U) (h : H) :
    ∑ z : R, #{x ∈ S | hash h x = z} ^ 2 = #{p ∈ S ×ˢ S | hash h p.1 = hash h p.2} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : U × U => hash h p.1)
    (s := {p ∈ S ×ˢ S | hash h p.1 = hash h p.2}) (t := univ)
    (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext p
  simp only [Finset.mem_product, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx, hxz⟩, hy, hyz⟩
    exact ⟨⟨⟨hx, hy⟩, hxz.trans hyz.symm⟩, hxz⟩
  · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxz⟩
    exact ⟨⟨hx, hxz⟩, hy, hxy.symm.trans hxz⟩

omit [Fintype R] in
/-- The colliding ordered pairs are the `|S|` diagonal pairs and the colliding pairs of
distinct elements. -/
theorem card_collisions (hash : H → U → R) (S : Finset U) (h : H) :
    #{p ∈ S ×ˢ S | hash h p.1 = hash h p.2} =
      #S + #{p ∈ S.offDiag | hash h p.1 = hash h p.2} := by
  classical
  rw [← Finset.diag_union_offDiag, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_diag_offDiag S)),
    Finset.filter_true_of_mem, Finset.diag_card]
  intro p hp
  rw [(Finset.mem_diag.1 hp).2]

variable [Fintype H]

/-- Collisions counted over the whole family, by double counting. -/
theorem sum_sum_sq_card_fiber (hash : H → U → R) (S : Finset U) :
    ∑ h : H, ∑ z : R, #{x ∈ S | hash h x = z} ^ 2 =
      Fintype.card H * #S + ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = hash h p.2} := by
  simp only [sum_sq_card_fiber, card_collisions, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  congr 1
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- **Leftover hash lemma, collision form (additive).** The same as `leftover_collision`
without subtraction: `|R| * ∑ h, ∑ z, c h z ^ 2 + |H| * |S| ≤ |H| * |S| * (|S| + |R|)`. -/
theorem leftover_collision_add (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) :
    Fintype.card R * (∑ h : H, ∑ z : R, #{x ∈ S | hash h x = z} ^ 2) + Fintype.card H * #S ≤
      Fintype.card H * #S * (#S + Fintype.card R) := by
  rw [sum_sum_sq_card_fiber]
  have hoff : Fintype.card R * ∑ p ∈ S.offDiag, #{h : H | hash h p.1 = hash h p.2} ≤
      #S.offDiag * Fintype.card H := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ S.offDiag, Fintype.card R * #{h : H | hash h p.1 = hash h p.2}
        ≤ ∑ _p ∈ S.offDiag, Fintype.card H :=
          Finset.sum_le_sum fun p hp => by
            rw [mul_comm]
            exact hcoll p.1 p.2 (Finset.mem_offDiag.1 hp).2.2
      _ = #S.offDiag * Fintype.card H := by rw [Finset.sum_const, smul_eq_mul]
  have hcard : #S.offDiag * Fintype.card H + #S * Fintype.card H =
      #S * #S * Fintype.card H := by
    rw [← add_mul, Finset.offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  nlinarith [hoff, hcard]

/-- **Leftover hash lemma, collision form.** For a 2-universal family, the expected number
of colliding ordered pairs of `S` is at most `|S| * (|S| + |R| - 1) / |R|`: with
`c h z = #{x ∈ S | hash h x = z}`, `|R| * ∑ h, ∑ z, c h z ^ 2 ≤ |H| * |S| * (|S| + |R| - 1)`. -/
theorem leftover_collision (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) :
    Fintype.card R * (∑ h : H, ∑ z : R, #{x ∈ S | hash h x = z} ^ 2) ≤
      Fintype.card H * #S * (#S + Fintype.card R - 1) := by
  have h := leftover_collision_add hash hcoll S
  rw [Nat.mul_sub_one]
  exact Nat.le_sub_of_add_le h

omit [Fintype H] in
/-- Every element of `S` lies in exactly one fibre. -/
theorem sum_card_fiber (hash : H → U → R) (S : Finset U) (h : H) :
    ∑ z : R, #{x ∈ S | hash h x = z} = #S :=
  (Finset.card_eq_sum_card_fiberwise (f := hash h) (s := S) (t := univ)
    (fun _ _ => Finset.mem_coe.2 (mem_univ _))).symm

/-- **Leftover hash lemma, variance form.** For a 2-universal family, the fibre sizes
`c h z` deviate little from their mean `|S| / |R|`:
`∑ h, ∑ z, (|R| * c h z - |S|) ^ 2 ≤ |H| * |R| * |S| * (|R| - 1)` over `ℤ`. -/
theorem leftover_variance (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) :
    ∑ h : H, ∑ z : R, ((Fintype.card R : ℤ) * #{x ∈ S | hash h x = z} - #S) ^ 2 ≤
      (Fintype.card H : ℤ) * Fintype.card R * #S * (Fintype.card R - 1) := by
  have hsum : ∀ h : H, ∑ z : R, (#{x ∈ S | hash h x = z} : ℤ) = #S := by
    intro h
    exact_mod_cast sum_card_fiber hash S h
  have hexp : ∀ h : H,
      ∑ z : R, ((Fintype.card R : ℤ) * #{x ∈ S | hash h x = z} - #S) ^ 2 =
        (Fintype.card R : ℤ) ^ 2 * (∑ z : R, (#{x ∈ S | hash h x = z} : ℤ) ^ 2) -
          Fintype.card R * (#S : ℤ) ^ 2 := by
    intro h
    calc ∑ z : R, ((Fintype.card R : ℤ) * #{x ∈ S | hash h x = z} - #S) ^ 2
        = ∑ z : R, ((Fintype.card R : ℤ) ^ 2 * (#{x ∈ S | hash h x = z} : ℤ) ^ 2 -
            2 * Fintype.card R * #S * (#{x ∈ S | hash h x = z} : ℤ) + (#S : ℤ) ^ 2) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ = (Fintype.card R : ℤ) ^ 2 * (∑ z : R, (#{x ∈ S | hash h x = z} : ℤ) ^ 2) -
            2 * Fintype.card R * #S * (∑ z : R, (#{x ∈ S | hash h x = z} : ℤ)) +
              Fintype.card R * (#S : ℤ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [hsum]; ring
  have ha := leftover_collision_add hash hcoll S
  have ha' : (Fintype.card R : ℤ) * (∑ h : H, ∑ z : R, (#{x ∈ S | hash h x = z} : ℤ) ^ 2) +
      Fintype.card H * #S ≤ (Fintype.card H : ℤ) * #S * (#S + Fintype.card R) := by
    exact_mod_cast ha
  rw [Finset.sum_congr rfl fun h _ => hexp h, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℤ) (Fintype.card R))]

/-- **Leftover hash lemma, absolute deviation form** (Cauchy–Schwarz):
`(∑ h, ∑ z, | |R| * c h z - |S| |) ^ 2 ≤ |H| ^ 2 * |R| ^ 2 * |S| * (|R| - 1)` over `ℤ`. -/
theorem leftover_abs (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) :
    (∑ h : H, ∑ z : R, |(Fintype.card R : ℤ) * #{x ∈ S | hash h x = z} - #S|) ^ 2 ≤
      (Fintype.card H : ℤ) ^ 2 * (Fintype.card R : ℤ) ^ 2 * #S * (Fintype.card R - 1) := by
  have hv := leftover_variance hash hcoll S
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (H × R)))
    (f := fun p : H × R => |(Fintype.card R : ℤ) * #{x ∈ S | hash p.1 x = p.2} - #S|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_prod, Fintype.sum_prod_type] at hcs
  calc (∑ h : H, ∑ z : R, |(Fintype.card R : ℤ) * #{x ∈ S | hash h x = z} - #S|) ^ 2
      ≤ ((Fintype.card H * Fintype.card R : ℕ) : ℤ) *
          ∑ h : H, ∑ z : R, ((Fintype.card R : ℤ) * #{x ∈ S | hash h x = z} - #S) ^ 2 := hcs
    _ ≤ ((Fintype.card H * Fintype.card R : ℕ) : ℤ) *
          ((Fintype.card H : ℤ) * Fintype.card R * #S * (Fintype.card R - 1)) :=
        mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

/-- **Leftover hash lemma, statistical distance form.** Choose `h` uniformly in a 2-universal
family and `x` uniformly in a nonempty set `S`. The pair `(h, hash h x)` takes the value
`(h, z)` with probability `c h z / (|H| * |S|)`, and the `ℓ¹` distance of this distribution
from the uniform distribution on `H × R` is at most `√(|R| / |S|)`; the statistical distance
is half of that. -/
theorem leftover_statDist [Nonempty H] (hash : H → U → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (S : Finset U) (hS : S.Nonempty) :
    ∑ h : H, ∑ z : R, |(#{x ∈ S | hash h x = z} : ℝ) / (Fintype.card H * #S) -
        1 / (Fintype.card H * Fintype.card R)| ≤ Real.sqrt (Fintype.card R / #S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hs : (0 : ℝ) < #S := by exact_mod_cast Finset.card_pos.2 ⟨x₀, hx₀⟩
  have hr : (0 : ℝ) < Fintype.card R := by
    have : Nonempty R := ⟨hash (Classical.arbitrary H) x₀⟩
    exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Fintype.card H * Fintype.card R * #S := by positivity
  have hterm : ∀ (h : H) (z : R),
      |(#{x ∈ S | hash h x = z} : ℝ) / (Fintype.card H * #S) -
        1 / (Fintype.card H * Fintype.card R)| =
      |(Fintype.card R : ℝ) * #{x ∈ S | hash h x = z} - #S| /
        (Fintype.card H * Fintype.card R * #S) := by
    intro h z
    rw [← abs_of_pos hD, ← abs_div]
    congr 1
    field_simp
  have hA := leftover_abs hash hcoll S
  have hA' : (∑ h : H, ∑ z : R, |(Fintype.card R : ℝ) * #{x ∈ S | hash h x = z} - #S|) ^ 2 ≤
      (Fintype.card H : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * #S * (Fintype.card R - 1) := by
    exact_mod_cast hA
  apply Real.le_sqrt_of_sq_le
  simp only [hterm, ← Finset.sum_div]
  rw [div_pow, div_le_div_iff₀ (by positivity) hs]
  calc (∑ h : H, ∑ z : R, |(Fintype.card R : ℝ) * #{x ∈ S | hash h x = z} - #S|) ^ 2 * #S
      ≤ ((Fintype.card H : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * #S * (Fintype.card R - 1)) *
          #S := mul_le_mul_of_nonneg_right hA' hs.le
    _ ≤ (Fintype.card R : ℝ) * (Fintype.card H * Fintype.card R * #S) ^ 2 := by
        have h0 : (0 : ℝ) ≤ (Fintype.card H : ℝ) ^ 2 * (Fintype.card R : ℝ) ^ 2 * #S * #S := by
          positivity
        nlinarith [h0]

/-- **Leftover hash lemma for linear maps over the two-element field.** For a nonempty set
`S` of `n`-bit vectors, a uniformly random `k × n` matrix `A` and a uniformly random `x ∈ S`,
the `ℓ¹` distance of the distribution of `(A, A x)` from uniform is at most `√(2 ^ k / |S|)`. -/
theorem linear_leftover {k n : ℕ} (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    ∑ A : Matrix (Fin k) (Fin n) (ZMod 2), ∑ z : Fin k → ZMod 2,
      |(#{x ∈ S | A *ᵥ x = z} : ℝ) / (Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) * #S) -
        1 / (Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) * 2 ^ k)| ≤
      Real.sqrt (2 ^ k / #S) := by
  have h := leftover_statDist (fun (A : Matrix (Fin k) (Fin n) (ZMod 2)) x => A *ᵥ x)
    (fun x y hxy => (linear_collision hxy).le) S hS
  rw [Isolation.card_bits] at h
  push_cast at h
  exact h

end Leftover

/-! ## Part 2: sharpening the gap with Cartesian powers -/

section Powers

variable {U : Type*}

/-- The Cartesian power `S ^ r`: the `r`-tuples of elements of `S`. -/
def power (S : Finset U) (r : ℕ) : Finset (Fin r → U) :=
  Fintype.piFinset fun _ => S

/-- Membership in the Cartesian power. -/
theorem mem_power {S : Finset U} {r : ℕ} {f : Fin r → U} : f ∈ power S r ↔ ∀ i, f i ∈ S :=
  Fintype.mem_piFinset

/-- `|S ^ r| = |S| ^ r`. -/
theorem card_power (S : Finset U) (r : ℕ) : #(power S r) = #S ^ r :=
  Fintype.card_piFinset_const S r

/-- **The coding lemma on powers.** For a 2-universal family on `r`-tuples with `|R| = 2 ^ k`
and `k ≤ t`: if `|S| ^ r ≤ 2 ^ k / 2` some `t`-tuple of hash functions separates `S ^ r`, and
if `|S| ^ r > t * 2 ^ k` none does. -/
theorem power_coding [DecidableEq U] {H R : Type*} [Fintype H] [Nonempty H] [Fintype R]
    [DecidableEq R] {r k t : ℕ} (hash : H → (Fin r → U) → R)
    (hcoll : ∀ x y, x ≠ y → #{h : H | hash h x = hash h y} * Fintype.card R ≤ Fintype.card H)
    (hR : Fintype.card R = 2 ^ k) (hkt : k ≤ t) (S : Finset U) :
    (2 * #S ^ r ≤ 2 ^ k → ∃ hs : Fin t → H, Separates hash (power S r) hs) ∧
      (t * 2 ^ k < #S ^ r → ¬ ∃ hs : Fin t → H, Separates hash (power S r) hs) := by
  have h := coding_lemma hash hcoll hR hkt (power S r)
  rwa [card_power] at h

/-- Choice of the number of output bits: if `a > 0`, `4 * a ≤ 2 ^ t` and `4 * t * a < b`,
some `k ≤ t` has `a ≤ 2 ^ k / 2` and `t * 2 ^ k < b`. -/
theorem exists_threshold {a b t : ℕ} (ha : 0 < a) (hat : 4 * a ≤ 2 ^ t)
    (hab : 4 * t * a < b) : ∃ k, k ≤ t ∧ 2 * a ≤ 2 ^ k ∧ t * 2 ^ k < b := by
  obtain ⟨k, h1, h2⟩ := SetLB.exists_pow_window ha
  refine ⟨k, (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans hat), h1, ?_⟩
  calc t * 2 ^ k ≤ t * (4 * a) := Nat.mul_le_mul_left _ h2
    _ = 4 * t * a := by ring
    _ < b := hab

variable {n r : ℕ}

/-- An `r`-tuple of `n`-bit vectors, read as one vector of `r * n` bits. -/
def flatten (f : Fin r → Fin n → ZMod 2) : Fin (r * n) → ZMod 2 :=
  fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Flattening is injective. -/
theorem flatten_injective : Function.Injective (flatten (r := r) (n := n)) := by
  intro f g h
  funext a b
  have h' := congrFun h (finProdFinEquiv (a, b))
  simpa only [flatten, Equiv.symm_apply_apply] using h'

/-- The affine hash `(A, b)` applied to an `r`-tuple of `n`-bit vectors. -/
def tupleHash (k : ℕ) (h : AffineHash k (r * n)) (f : Fin r → Fin n → ZMod 2) :
    Fin k → ZMod 2 :=
  h.1 *ᵥ flatten f + h.2

/-- **The approximate counting test.** For a set `S` of `n`-bit vectors, `r ≥ 0` and
`k ≤ t`: if `|S| ^ r ≤ 2 ^ k / 2` some `t`-tuple of affine hashes into `k` bits separates
`S ^ r`, and if `|S| ^ r > t * 2 ^ k` none does. -/
theorem approx_count_test {k t : ℕ} (hkt : k ≤ t) (r : ℕ) (S : Finset (Fin n → ZMod 2)) :
    (2 * #S ^ r ≤ 2 ^ k → ∃ hs : Fin t → AffineHash k (r * n),
        Separates (tupleHash k) (power S r) hs) ∧
      (t * 2 ^ k < #S ^ r → ¬ ∃ hs : Fin t → AffineHash k (r * n),
        Separates (tupleHash k) (power S r) hs) := by
  have h := affine_enc_coding (k := k) flatten flatten_injective hkt (power S r)
  rw [card_power] at h
  exact h

/-- **The gap after taking powers.** If `S₁` is nonempty, `4 * |S₁| ^ r ≤ 2 ^ t` and
`4 * t * |S₁| ^ r < |S₂| ^ r`, then for some `k ≤ t` the test accepts `S₁` and rejects
`S₂`. -/
theorem approx_count_gap {t : ℕ} (r : ℕ) (S₁ S₂ : Finset (Fin n → ZMod 2)) (h₁ : S₁.Nonempty)
    (ht : 4 * #S₁ ^ r ≤ 2 ^ t) (hgap : 4 * t * #S₁ ^ r < #S₂ ^ r) :
    ∃ k, k ≤ t ∧
      (∃ hs : Fin t → AffineHash k (r * n), Separates (tupleHash k) (power S₁ r) hs) ∧
      ¬ ∃ hs : Fin t → AffineHash k (r * n), Separates (tupleHash k) (power S₂ r) hs := by
  obtain ⟨k, hkt, h1, h2⟩ := exists_threshold (pow_pos h₁.card_pos r) ht hgap
  exact ⟨k, hkt, (approx_count_test hkt r S₁).1 h1, (approx_count_test hkt r S₂).2 h2⟩

/-- **Approximation within a factor `1 + 1 / q`.** If `|S₂| ≥ (1 + 1 / q) * |S₁|` and `r` is
large enough that `(1 + 1 / q) ^ r > 4 * (r * n + 2)`, then with `t = r * n + 2` hash
functions the test accepts `S₁` and rejects `S₂` for some `k ≤ t`. -/
theorem approx_count_ratio {q : ℕ} (r : ℕ) (S₁ S₂ : Finset (Fin n → ZMod 2))
    (h₁ : S₁.Nonempty) (hratio : (q + 1) * #S₁ ≤ q * #S₂)
    (hr : 4 * (r * n + 2) * q ^ r < (q + 1) ^ r) :
    ∃ k, k ≤ r * n + 2 ∧
      (∃ hs : Fin (r * n + 2) → AffineHash k (r * n),
        Separates (tupleHash k) (power S₁ r) hs) ∧
      ¬ ∃ hs : Fin (r * n + 2) → AffineHash k (r * n),
        Separates (tupleHash k) (power S₂ r) hs := by
  have hcard : #S₁ ≤ 2 ^ n := by simpa using S₁.card_le_univ
  have ht : 4 * #S₁ ^ r ≤ 2 ^ (r * n + 2) := by
    calc 4 * #S₁ ^ r ≤ 4 * (2 ^ n) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard r)
      _ = 2 ^ (r * n + 2) := by
        rw [← pow_mul, pow_add, mul_comm n r]
        ring
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · have := h₁.card_pos
      omega
    · exact h
  have hpow : ((q + 1) * #S₁) ^ r ≤ (q * #S₂) ^ r := Nat.pow_le_pow_left hratio r
  rw [mul_pow, mul_pow] at hpow
  have hgap : 4 * (r * n + 2) * #S₁ ^ r < #S₂ ^ r := by
    have ha : 0 < #S₁ ^ r := pow_pos h₁.card_pos r
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ r) ?_
    calc q ^ r * (4 * (r * n + 2) * #S₁ ^ r) = 4 * (r * n + 2) * q ^ r * #S₁ ^ r := by ring
      _ < (q + 1) ^ r * #S₁ ^ r := mul_lt_mul_of_pos_right hr ha
      _ ≤ q ^ r * #S₂ ^ r := hpow
  exact approx_count_gap r S₁ S₂ h₁ ht hgap

/-- A homogeneous form of Bernoulli's inequality: `q ^ m + m * q ^ (m - 1) ≤ (q + 1) ^ m`,
written for `m + 1`. -/
theorem pow_add_mul_pow_le (q m : ℕ) : q ^ (m + 1) + (m + 1) * q ^ m ≤ (q + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (q + 1) * (q ^ (m + 1) + (m + 1) * q ^ m) =
        q ^ (m + 1 + 1) + (m + 1 + 1) * q ^ (m + 1) + (m + 1) * q ^ m := by ring
    calc q ^ (m + 1 + 1) + (m + 1 + 1) * q ^ (m + 1)
        ≤ (q + 1) * (q ^ (m + 1) + (m + 1) * q ^ m) := by rw [h1]; exact Nat.le_add_right _ _
      _ ≤ (q + 1) * (q + 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih
      _ = (q + 1) ^ (m + 1 + 1) := by ring

/-- Exponential beats linear: for every `n` and `q > 0` some `r` has
`(1 + 1 / q) ^ r > 4 * (r * n + 2)`. -/
theorem exists_power (n : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ r, 4 * (r * n + 2) * q ^ r < (q + 1) ^ r := by
  obtain ⟨M, hM⟩ : ∃ M, M = (8 * n + 8) * q ^ 2 := ⟨_, rfl⟩
  refine ⟨2 * (M + 1), ?_⟩
  have hB := pow_add_mul_pow_le q M
  have hkey : (8 * (M + 1) * n + 8) * q ^ 2 < (q + M + 1) ^ 2 := by
    calc (8 * (M + 1) * n + 8) * q ^ 2 ≤ (M + 1) * (8 * n + 8) * q ^ 2 :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (M + 1) * M := by rw [hM]; ring
      _ < (M + 1) * (M + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) (Nat.succ_pos M)
      _ ≤ (q + M + 1) ^ 2 := by nlinarith
  have hpos : 0 < (q ^ M) ^ 2 := by positivity
  calc 4 * (2 * (M + 1) * n + 2) * q ^ (2 * (M + 1))
      = (q ^ M) ^ 2 * ((8 * (M + 1) * n + 8) * q ^ 2) := by ring
    _ < (q ^ M) ^ 2 * (q + M + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hkey hpos
    _ = (q ^ (M + 1) + (M + 1) * q ^ M) ^ 2 := by ring
    _ ≤ ((q + 1) ^ (M + 1)) ^ 2 := Nat.pow_le_pow_left hB 2
    _ = (q + 1) ^ (2 * (M + 1)) := by ring

/-- **Approximate counting by hashing, counting form.** For every `n` and every `q > 0`
there is a number `r` of repetitions such that for all sets `S₁`, `S₂` of `n`-bit vectors with
`S₁` nonempty and `|S₂| ≥ (1 + 1 / q) * |S₁|`, some `k ≤ r * n + 2` makes the test
"some `(r * n + 2)`-tuple of affine hashes into `k` bits separates the `r`-th power" accept
`S₁` and reject `S₂`. -/
theorem approx_count (n : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ r, ∀ S₁ S₂ : Finset (Fin n → ZMod 2), S₁.Nonempty → (q + 1) * #S₁ ≤ q * #S₂ →
      ∃ k, k ≤ r * n + 2 ∧
        (∃ hs : Fin (r * n + 2) → AffineHash k (r * n),
          Separates (tupleHash k) (power S₁ r) hs) ∧
        ¬ ∃ hs : Fin (r * n + 2) → AffineHash k (r * n),
          Separates (tupleHash k) (power S₂ r) hs := by
  obtain ⟨r, hr⟩ := exists_power n hq
  exact ⟨r, fun S₁ S₂ h₁ hratio => approx_count_ratio r S₁ S₂ h₁ hratio hr⟩

end Powers

end PvsNP.Coding
