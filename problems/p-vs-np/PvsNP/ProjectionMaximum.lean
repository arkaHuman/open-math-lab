import PvsNP.ProjectionGap
import PvsNP.EssentialInputs
import PvsNP.ProjectionUpper
import PvsNP.NondetCounting

/-!
# A finite maximum for eliminating arbitrarily many witness bits

For s ≥ 2 the number maxCost s is exactly the smallest uniform bound on
the deterministic size of all existential projections of circuits with
at most s gates. It is computed using only finite types, with no search
over languages, machines, algorithms, or unbounded input arities.
-/

namespace PvsNP.Projection

open Simulation

/-- Finite check. Both blocks have k bits. A smaller active block can
be padded by unused inputs. -/
def Check (s t : ℕ) : Prop :=
  ∀ k : Fin (2*s+2), ∀ u : Fin (s+1), ∀ C : Circuit (k.val+k.val) u.val,
    ∃ v : Fin (t+1), ∃ D : Circuit k.val v.val, ∀ x : Bits k.val,
      accepts C x ↔ D.eval x = true

instance (s t : ℕ) : Decidable (Check s t) := by
  unfold Check accepts
  infer_instance

/-- No a priori bound on the number of visible or hidden inputs. -/
def Enough (s t : ℕ) : Prop :=
  ∀ {n m u : ℕ}, u ≤ s → ∀ C : Circuit (n+m) u,
    ∃ v ≤ t, ∃ D : Circuit n v, ∀ x, accepts C x ↔ D.eval x = true

variable {s t : ℕ}

theorem Enough.check (h : Enough s t) : Check s t := by
  intro k u C
  obtain ⟨v,hv,D,hd⟩ := h (Nat.le_of_lt_succ u.isLt) C
  exact ⟨⟨v, Nat.lt_succ_of_le hv⟩,D,hd⟩

theorem Check.enough (h : Check s t) (hs : 2 ≤ s) (ht : 2 ≤ t) : Enough s t := by
  intro n m u hu C
  let S := support C
  obtain ⟨r,hr,B,hB⟩ := NondetCounting.relabel C (restore S n m) (restore_avail _ _ _) hu hs
  have hk : S.card < 2*s+2 := by
    have : S.card ≤ 2*u+1 := support_size C
    omega
  obtain ⟨v,D,hD⟩ := h ⟨S.card,hk⟩ ⟨r,Nat.lt_succ_of_le hr⟩ B
  obtain ⟨w,hw,E,hE⟩ := NondetCounting.relabel D (compress S 0) (compress_avail S 0 n)
    (Nat.le_of_lt_succ v.isLt) ht
  refine ⟨w, hw, E, fun x => ?_⟩
  rw [hE, ← hD, accepts_compress]
  unfold accepts
  exact exists_congr fun y => by rw [hB]

theorem search_bound (s : ℕ) : Check s (2^(2*s+1) * (s+3) + 1) := by
  intro k u C
  obtain ⟨v,hv,D,hD⟩ := exhaustive_upper C
  have bound := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : k.val ≤ 2*s+1)) (by omega : u.val+3 ≤ s+3))
  exact ⟨⟨v,by omega⟩,D,hD⟩

theorem possible (s : ℕ) : ∃ t : ℕ, 2 ≤ t ∧ Check s t := by
  have h : 0 < 2^(2*s+1) := by positivity
  exact ⟨_, by nlinarith, search_bound s⟩

def maxCost (s : ℕ) : ℕ := Nat.find (possible s)

theorem at_least_two (s : ℕ) : 2 ≤ maxCost s := (Nat.find_spec (possible s)).1

theorem maximum_spec (hs : 2 ≤ s) : Enough s (maxCost s) :=
  (Nat.find_spec (possible s)).2.enough hs (at_least_two _)

theorem maximum_min (ht : 2 ≤ t) (h : Enough s t) : maxCost s ≤ t :=
  Nat.find_min' (possible s) ⟨ht, h.check⟩

theorem Enough.lower (h : Enough s t) : s ≤ t := by
  obtain ⟨C,hC⟩ := tight_size s
  obtain ⟨v,hv,D,hD⟩ := h (n := s+1) (m := 0) le_rfl C
  by_contra! hlt
  apply hC v (by omega) D
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [← hD]
  have he (w : Bits 0) : Fin.append x w = x := by
    funext i
    exact Fin.append_left x w i
  exact ⟨fun hx => ⟨Fin.elim0, by rwa [he]⟩, fun ⟨w,hw⟩ => by rwa [he] at hw⟩

theorem maximum_lower (s : ℕ) : s ≤ maxCost s := by
  by_cases hs : 2 ≤ s
  · exact Enough.lower (maximum_spec hs)
  · exact (le_of_not_ge hs).trans (at_least_two _)

theorem exact_maximum (hs : 2 ≤ s) : maxCost s ≤ t ↔ Enough s t := by
  constructor
  · intro h n m u hu C
    obtain ⟨v,hv,D,hd⟩ := maximum_spec hs hu C
    exact ⟨v,hv.trans h,D,hd⟩
  · exact fun h => maximum_min (hs.trans h.lower) h

theorem maximum_upper (s : ℕ) : maxCost s ≤ 2^(2*s+1) * (s+3) + 1 := by
  have h : 0 < 2^(2*s+1) := by positivity
  exact Nat.find_min' (possible s) ⟨by nlinarith, search_bound s⟩

theorem maximum_mono : Monotone maxCost := by
  intro s t hst
  apply Nat.find_min' (possible s)
  refine ⟨at_least_two _, fun k u C => ?_⟩
  exact (Nat.find_spec (possible t)).2 ⟨k.val,by omega⟩ ⟨u.val,by omega⟩ C

theorem maximum_poly_iff :
    (∃ p : Polynomial ℕ, ∀ s : ℕ, maxCost s ≤ p.eval s) ↔ PolyBound := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.comp (Polynomial.X + 2), ?_⟩
    intro n m s C
    obtain ⟨t,ht,D,hD⟩ := maximum_spec (by omega : 2 ≤ s+2) (by omega : s ≤ s+2) C
    refine ⟨t, ?_, D, hD⟩
    simpa only [Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_ofNat] using ht.trans (hp (s+2))
  · rintro ⟨p, hp⟩
    refine ⟨p + 2, fun s => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_ofNat]
    apply maximum_min (by omega)
    intro n m u hu C
    obtain ⟨v,hv,D,hD⟩ := hp C
    exact ⟨v,(hv.trans (poly_eval_mono _ hu)).trans (by omega),D,hD⟩

theorem np_poly_iff_maximum :
    (∀ L : Lang, InNP L → HasPolyCircuits L) ↔
      ∃ p : Polynomial ℕ, ∀ s : ℕ, maxCost s ≤ p.eval s :=
  np_poly_iff.trans maximum_poly_iff.symm

theorem collapse_iff :
    (∀ L : Lang, HasPolyProjections L ↔ HasPolyCircuits L) ↔ PolyBound := by
  constructor
  · exact fun h => np_poly_iff.mp (fun L hL => (h L).mp hL.hasPolyProjections)
  · rintro ⟨p,hp⟩ L
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨p.comp q, fun n => ?_⟩
      obtain ⟨m,s,hs,C,hC⟩ := hq n
      obtain ⟨t,ht,D,hD⟩ := hp C
      rw [Polynomial.eval_comp]
      exact ⟨t,ht.trans (poly_eval_mono _ hs),D,fun x => (hC x).trans (hD x)⟩
    · rintro ⟨p,hp⟩
      refine ⟨p, fun n => ?_⟩
      obtain ⟨s,hs,C,hC⟩ := hp n
      refine ⟨0,s,hs,C,fun x => ?_⟩
      rw [hC]
      have e (w : Bits 0) : Fin.append x w = x := by
        funext i
        exact Fin.append_left x w i
      exact ⟨fun hx => ⟨Fin.elim0, by rwa [e]⟩, fun ⟨w,hw⟩ => by rwa [e] at hw⟩

theorem separation_of_growth (h : ∀ d : ℕ, ∃ s : ℕ, (s+2)^d < maxCost s) :
    PNeNP := by
  intro he
  obtain ⟨p,hp⟩ := maximum_poly_iff.mpr (of_equal he)
  obtain ⟨d,hd⟩ := polynomial_cap p
  obtain ⟨s,hs⟩ := h d
  exact hs.not_ge ((hp s).trans (hd s))

end PvsNP.Projection
