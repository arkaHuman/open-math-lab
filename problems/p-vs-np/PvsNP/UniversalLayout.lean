import PvsNP.UniversalStacks
import PvsNP.UniversalTree
import PvsNP.UniformDiagonal

/-!
# A finite binary layout for an arbitrary verifier

The witness and input stacks are stored first, one bit per symbol. Other
stacks need only encode the responses to the program's finitely many reads
and the Boolean output test. Their alphabet types may be infinite.
-/

open Turing
namespace PvsNP.Universal

attribute [local instance] FinTM2.ΛFin FinTM2.σFin FinTM2.kFin

private theorem empty_parts {K : Type} {Γ : K → Type} (L : Layout Γ)
    (S : Store Γ) (ks : List K) (h : ∀ k ∈ ks, S k = []) :
    L.parts S ks = List.replicate ks.length none := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change segment ((S k).flatMap (L.bits k)) ++ L.parts S ks = _
    rw [h k (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

private theorem single_bits {α : Type} (e : α ≃ Bool) (f : α → Word)
    (h : ∀ a, f a = [e a]) (w : Word) : (w.map e.symm).flatMap f = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.map_cons, List.flatMap_cons, h, e.apply_symm_apply, ih]; rfl

private theorem initial_data (V : Verifier) (L : Layout V.tm.Γ) (ks : List V.tm.K)
    (hkeys : L.keys = V.kw :: V.tm.k₀ :: ks)
    (hwit : ∀ a, L.bits V.kw a = [V.witEquiv a])
    (hin : ∀ a, L.bits V.tm.k₀ a = [V.inEquiv a]) (x w z : Word) :
    L.data (V.init x w).stk z =
      ⟨w.map some ++ [none] ++ x.map some ++ List.replicate (ks.length + 1) none, [], z⟩ := by
  let S := (V.init x w).stk
  have hs : ∀ k ∈ ks, S k = [] := by
    have hd := L.nodup
    rw [hkeys, List.nodup_cons, List.nodup_cons] at hd
    intro k hk
    have hi : k ≠ V.tm.k₀ := by rintro rfl; exact hd.2.1 hk
    have hw : k ≠ V.kw := by rintro rfl; exact hd.1 (List.mem_cons_of_mem _ hk)
    simp [S, Verifier.init, hi, hw]
  have hw : S V.kw = w.map V.witEquiv.symm := by simp [S, Verifier.init, V.kw_ne]
  have hi : S V.tm.k₀ = x.map V.inEquiv.symm := by simp [S, Verifier.init]
  rw [Layout.data, hkeys]
  change Data.mk (segment ((S V.kw).flatMap (L.bits V.kw)) ++
    (segment ((S V.tm.k₀).flatMap (L.bits V.tm.k₀)) ++ L.parts S ks)) [] z = _
  rw [hw, hi, single_bits V.witEquiv _ hwit, single_bits V.inEquiv _ hin, empty_parts L S ks hs]
  simp [segment, List.replicate_succ]

theorem layout_exists (V : Verifier) :
    ∃ (L : Layout V.tm.Γ) (aux : ℕ),
      (∀ k (a b : V.tm.Γ k), L.bits k a = L.bits k b →
        ∀ r ∈ UniformDiagonal.allReaders V.tm.m, ∀ v, r k a v = r k b v) ∧
      (∀ a b : V.tm.Γ V.tm.k₁, L.bits _ a = L.bits _ b → a = b) ∧
      (∀ x w z : Word, L.data (V.init x w).stk z =
        ⟨w.map some ++ [none] ++ x.map some ++ List.replicate (aux+1) none, [], z⟩) := by
  classical
  let R := UniformDiagonal.allReaders V.tm.m
  let A := Bool × (Fin R.length → V.tm.σ → V.tm.σ)
  let obs : ∀ k, V.tm.Γ k → A := fun k a =>
    (UniformDiagonal.outTag V.tm.k₁ V.outEquiv k a, fun i => R.get i k a)
  obtain ⟨c, n, hc, hlen, hpos⟩ := exists_code A
  let bits : ∀ k, V.tm.Γ k → Word := Function.update
    (Function.update (fun k a => c (obs k a)) V.tm.k₀ (fun a => [V.inEquiv a]))
    V.kw (fun a => [V.witEquiv a])
  let width : V.tm.K → ℕ := Function.update (Function.update (fun _ => n) V.tm.k₀ 1) V.kw 1
  have hw (a : V.tm.Γ V.kw) : bits V.kw a = [V.witEquiv a] := by simp [bits]
  have hin (a : V.tm.Γ V.tm.k₀) : bits V.tm.k₀ a = [V.inEquiv a] := by
    simp [bits, Ne.symm V.kw_ne]
  have he (k : V.tm.K) (a b : V.tm.Γ k) (h : bits k a = bits k b) : obs k a = obs k b := by
    by_cases hkw : k = V.kw
    · subst k
      rw [hw, hw] at h
      exact congrArg _ (V.witEquiv.injective (List.cons.inj h).1)
    by_cases hki : k = V.tm.k₀
    · subst k
      rw [hin, hin] at h
      exact congrArg _ (V.inEquiv.injective (List.cons.inj h).1)
    apply hc
    simpa only [bits, Function.update_of_ne hkw, Function.update_of_ne hki] using h
  let ks := ((Finset.univ.erase V.kw).erase V.tm.k₀).toList
  let L : Layout V.tm.Γ := {
    keys := V.kw :: V.tm.k₀ :: ks
    nodup := by simp [ks, V.kw_ne, Finset.nodup_toList]
    all := by
      intro k
      by_cases hkw : k = V.kw
      · simp [hkw]
      by_cases hki : k = V.tm.k₀ <;> simp [ks, hki, hkw]
    bits := bits
    width := width
    length := by
      intro k a
      by_cases hkw : k = V.kw
      · subst k; simp [hw, width]
      by_cases hki : k = V.tm.k₀
      · subst k; simp [hin, width, Ne.symm V.kw_ne]
      simp [bits, width, hkw, hki, hlen]
    positive := by
      intro k
      by_cases hkw : k = V.kw
      · subst k; simp [width]
      by_cases hki : k = V.tm.k₀ <;> simp [width, hkw, hki, hpos, Ne.symm V.kw_ne] }
  refine ⟨L, ks.length, ?_, ?_, initial_data V L ks rfl hw hin⟩
  · intro k a b h r hr v
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    change R.get i = r at hi
    rw [← hi]
    exact congrFun (congrFun (congrArg Prod.snd (he k a b h)) i) v
  · intro a b h
    have ho := congrArg Prod.fst (he V.tm.k₁ a b h)
    apply V.outEquiv.injective
    simpa [obs, UniformDiagonal.outTag] using ho

end PvsNP.Universal

#print axioms PvsNP.Universal.layout_exists
