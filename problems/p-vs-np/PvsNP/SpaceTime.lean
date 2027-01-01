import PvsNP.OneTape

/-!
# Space bounds time

`time_lt_of_space`: if a one-tape machine halts after `T` steps and its head never leaves a
set `B` of `S` cells, then `T < |Q| * S * |Γ| ^ S`. A halting computation cannot repeat a
configuration, and there are only that many configurations on `S` cells.

This is the inclusion `DSPACE(S) ⊆ DTIME(2 ^ O(S))` for this machine model.
-/

namespace PvsNP.OneTape

variable {Q Γ : Type} (M : Machine Q Γ)

theorem cfgAt_add (c : Cfg Q Γ) (t d : ℕ) :
    cfgAt M c (t + d) = (cfgAt M c t).bind fun c' => cfgAt M c' d := by
  induction d with
  | zero =>
    change cfgAt M c t = _
    cases h : cfgAt M c t <;> rfl
  | succ d ih =>
    rw [← Nat.add_assoc, cfgAt_succ, ih]
    cases h : cfgAt M c t <;> rfl

/-- A halting computation never repeats a configuration. -/
theorem no_repeat (c f : Cfg Q Γ) (T : ℕ) (hT : cfgAt M c T = some f) (hhalt : step M f = none)
    (t1 t2 : ℕ) (h12 : t1 < t2) (h2 : t2 ≤ T) (heq : cfgAt M c t1 = cfgAt M c t2) : False := by
  have h1 : cfgAt M c (t1 + (T - t2)) = some f := by
    rw [cfgAt_add, heq, ← cfgAt_add, show t2 + (T - t2) = T by omega]
    exact hT
  have h3 : cfgAt M c (t1 + (T - t2) + 1) = none := by
    rw [cfgAt_succ, h1]
    exact hhalt
  obtain ⟨d, hd⟩ := cfgAt_some_of_le M hT (t1 + (T - t2) + 1) (by omega)
  rw [h3] at hd
  cases hd

/-- Cells the head never visits keep their content. -/
theorem tape_off (c : Cfg Q Γ) (B : Finset ℤ) (T : ℕ)
    (hB : ∀ t < T, ∀ d, cfgAt M c t = some d → d.pos ∈ B) :
    ∀ t ≤ T, ∀ d, cfgAt M c t = some d → ∀ i, i ∉ B → d.tape i = c.tape i := by
  intro t
  induction t with
  | zero =>
    intro _ d hd i _
    have h0 : c = d := Option.some.inj hd
    rw [h0]
  | succ t ih =>
    intro ht d hd i hi
    obtain ⟨d0, hd0⟩ := cfgAt_some_of_le M hd t (by omega)
    have hstep := cfgAt_step M hd0 hd
    have hne : i ≠ d0.pos := by
      intro h
      rw [h] at hi
      exact hi (hB t (by omega) d0 hd0)
    rw [step_tape M hstep hne, ih (by omega) d0 hd0 i hi]

theorem cfg_ext {d1 d2 : Cfg Q Γ} (hq : d1.q = d2.q) (hp : d1.pos = d2.pos)
    (ht : d1.tape = d2.tape) : d1 = d2 := by
  cases d1
  cases d2
  simp_all

/-- What matters of the configuration at time `t`: state, head position, tape on `B`. -/
def snap (c : Cfg Q Γ) (B : Finset ℤ) (t : ℕ) : Q × ℤ × ({i // i ∈ B} → Γ) :=
  (((cfgAt M c t).getD c).q, ((cfgAt M c t).getD c).pos,
    fun i => ((cfgAt M c t).getD c).tape i)

theorem snap_eq (c : Cfg Q Γ) (B : Finset ℤ) {t : ℕ} {d : Cfg Q Γ} (hd : cfgAt M c t = some d) :
    snap M c B t = (d.q, d.pos, fun i : {i // i ∈ B} => d.tape i) := by
  simp [snap, hd]

/-- **Space bounds time.** A computation that halts after `T` steps with its head confined
to the cells in `B` has `T < |Q| * |B| * |Γ| ^ |B|`. -/
theorem time_lt_of_space [Fintype Q] [Fintype Γ] (c f : Cfg Q Γ) (B : Finset ℤ) (T : ℕ)
    (hT : cfgAt M c T = some f) (hhalt : step M f = none)
    (hB : ∀ t ≤ T, ∀ d, cfgAt M c t = some d → d.pos ∈ B) :
    T < Fintype.card Q * (B.card * Fintype.card Γ ^ B.card) := by
  classical
  by_contra hcon
  have hcon' : Fintype.card Q * (B.card * Fintype.card Γ ^ B.card) ≤ T := not_lt.mp hcon
  have hmaps : ∀ t ∈ Finset.range (T + 1), snap M c B t ∈
      (Finset.univ : Finset Q) ×ˢ (B ×ˢ (Finset.univ : Finset ({i // i ∈ B} → Γ))) := by
    intro t ht
    have ht' : t ≤ T := by
      have := Finset.mem_range.mp ht
      omega
    obtain ⟨d, hd⟩ := cfgAt_some_of_le M hT t ht'
    rw [snap_eq M c B hd]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true]
    exact hB t ht' d hd
  have hcard : ((Finset.univ : Finset Q) ×ˢ
      (B ×ˢ (Finset.univ : Finset ({i // i ∈ B} → Γ)))).card < (Finset.range (T + 1)).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Finset.card_range]
    exact Nat.lt_succ_of_le hcon'
  obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hkey : ∀ t1 t2, t1 ≤ T → t2 ≤ T → snap M c B t1 = snap M c B t2 →
      cfgAt M c t1 = cfgAt M c t2 := by
    intro t1 t2 h1 h2 hs
    obtain ⟨d1, hd1⟩ := cfgAt_some_of_le M hT t1 h1
    obtain ⟨d2, hd2⟩ := cfgAt_some_of_le M hT t2 h2
    rw [snap_eq M c B hd1, snap_eq M c B hd2] at hs
    obtain ⟨hq, hs'⟩ := Prod.mk.inj hs
    obtain ⟨hp, htape⟩ := Prod.mk.inj hs'
    have hoff := tape_off M c B T (fun t ht => hB t ht.le)
    have htape' : d1.tape = d2.tape := by
      funext i
      by_cases hi : i ∈ B
      · exact congrFun htape ⟨i, hi⟩
      · rw [hoff t1 h1 d1 hd1 i hi, hoff t2 h2 d2 hd2 i hi]
    rw [hd1, hd2, cfg_ext hq hp htape']
  have h1 := Finset.mem_range.mp ht1
  have h2 := Finset.mem_range.mp ht2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact no_repeat M c f T hT hhalt t1 t2 hlt (by omega)
      (hkey t1 t2 (by omega) (by omega) heq)
  · exact no_repeat M c f T hT hhalt t2 t1 hgt (by omega)
      (hkey t2 t1 (by omega) (by omega) heq.symm)

end PvsNP.OneTape
