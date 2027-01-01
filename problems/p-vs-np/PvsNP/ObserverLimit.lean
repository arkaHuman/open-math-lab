import PvsNP.HardObserver
import PvsNP.ObserverCost
import PvsNP.AUY

/-!
# Limits of the low-communication criterion

One certified observer needs linear communication at every cut used
by the fixed challenge. Regular observers have a single constant-cost
protocol valid at every length. Thus the sublinear-cost criterion applies
to prefixes of regular observers, but cannot apply at all depths.
-/

namespace PvsNP.Universal

open Comm FiniteChallenge PairSearch ProgramSound UniformDiagonal Filter

/-- The palindrome observer witnesses failure at every length, even
if the protocol may be chosen separately at each length. -/
theorem certified_linear_bound :
    ∃ j, Certified (scheme fixed) j ∧
      ∀ n d, ProtocolAt ((scheme fixed).test j) n d → 7*n+4 ≤ d := by
  obtain ⟨c, he, hv⟩ := ProgramSound.complete HardObserver.inP
  refine ⟨Encodable.encode c,
    (certified_iff ValidAt _).mpr ⟨c, Encodable.encodek c, hv⟩, ?_⟩
  rintro n d ⟨p, hd, hp⟩
  have hc : min (7*n+4) (8*n+4) ≤ p.cost := by
    apply HardObserver.cost
    intro x y hx hy
    rw [hp x y hx hy, ← he]
    change dispatch testD (Encodable.encode c) (x ++ y) = true ↔ testD c (x ++ y) = true
    rw [dispatch_encode]
  omega

theorem certified_linear :
    ∃ j, Certified (scheme fixed) j ∧ ¬ SublinearAtCut ((scheme fixed).test j) := by
  obtain ⟨j, hj, hcost⟩ := certified_linear_bound
  refine ⟨j, hj, fun h => ?_⟩
  obtain ⟨n, d, hd, hp⟩ := (h 1).exists
  have := hcost n d hp
  omega

/-- Even one length satisfying the total-cost hypothesis of
`mixed_of_cost` is impossible once the palindrome observer appears. -/
theorem eventual_cost_floor :
    ∃ K, ∀ k ≥ K, ∀ n (d : Fin k → ℕ),
      (∀ i : Fin k, Certified (scheme fixed) i →
        ProtocolAt ((scheme fixed).test i) n (d i)) →
      7*n+4 ≤ ∑ i, d i := by
  obtain ⟨j, hj, hcost⟩ := certified_linear_bound
  refine ⟨j+1, fun k hk n d hd => ?_⟩
  let i : Fin k := ⟨j,hk⟩
  exact (hcost n (d i) (hd i hj)).trans
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Alice sends the state after her part of the input. Bob runs the
rest of the automaton and sends one answer bit. -/
theorem dfa_protocol {σ : Type} [Fintype σ] (M : DFA Bool σ) (k : ℕ)
    (hk : Fintype.card σ ≤ 2^k) :
    ∃ p : Prot Word Word Bool, p.cost ≤ k + 1 ∧
      ∀ x y, p.eval x y = true ↔ x ++ y ∈ M.accepts := by
  classical
  let q : σ → Prot Word Word Bool := fun s =>
    .bob (fun y => decide (M.evalFrom s y ∈ M.accept)) (.leaf false) (.leaf true)
  obtain ⟨p, hc, hp⟩ := exists_alice_send_fintype k hk M.start M.eval q 1 (fun _ => le_rfl)
  refine ⟨p, hc, fun x y => ?_⟩
  rw [hp, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  simp [q, Prot.eval]

/-- A single finite automaton suffices for constant communication. -/
theorem sublinear_regular {test : Word → Bool}
    (h : Language.IsRegular {x | test x = true}) : SublinearAtCut test := by
  obtain ⟨σ, hs, M, hM⟩ := h
  obtain ⟨p, hc, hp⟩ := dfa_protocol M (Fintype.card σ) Nat.lt_two_pow_self.le
  intro m
  filter_upwards [eventually_gt_atTop (m * p.cost)] with n hn
  refine ⟨p.cost, hn, p, le_rfl, fun x y _ _ => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hp, hM]
  rfl

/-- The finite challenge is solved at every depth where all certified
observers encountered so far are regular. -/
theorem solved_regular {k : ℕ} (h : ∀ i < k, Certified (scheme fixed) i →
    Language.IsRegular {x | (scheme fixed).test i x = true}) : Solved fixed k :=
  solved_sublinear (fun i hi hv => sublinear_regular (h i hi hv))



/-! ## What a fixed bound on witnesses implies for the code argument -/

/-- The verifier used by the fixed description, including both
statement grouping and the compilation overhead. -/
noncomputable def fixedVerifier : Verifier :=
  let W := (Padding.checked Runner.verifier).group 4
  VerifierCode.realize (compile W) (cap W)

open Polynomial

theorem fixedVerifier_lang :
    witnessLang fixedVerifier X X = FixedClocks.language fixed := by
  ext y
  let W := (Padding.checked Runner.verifier).group 4
  have he : FixedClocks.testAt fixed y = FixedClocks.test (compile W, cap W) y :=
    dispatch_encode _ _ _
  change _ ↔ FixedClocks.testAt fixed y = true
  rw [he, FixedClocks.test_iff]
  simp only [witnessLang, Set.mem_ofPred_eq, eval_X]
  rfl

/-- Recover both individual resource bounds for the same witness.
The existential equivalence alone would not identify a short witness. -/
theorem fixedVerifier_atWord (x w : Word) (a b : ℕ) :
    Padding.pack x a b ∈ fixedVerifier.atWord X X w ↔
      w.length ≤ b ∧ Runner.verifier.AcceptsInTime x w a := by
  let W := (Padding.checked Runner.verifier).group 4
  let y := Padding.pack x a b
  have hy : y.length = a + b + x.length + 2 := Padding.length_pack x a b
  have he := VerifierCode.realize_iff W y w (y.length - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y.length)] at he
  change w.length ≤ X.eval y.length ∧
    (VerifierCode.realize (compile W) (cap W)).AcceptsInTime y w (X.eval y.length) ↔ _
  rw [eval_X, he, show W = (Padding.checked Runner.verifier).group 4 by rfl,
    Verifier.group_iff]
  have hc := Padding.checked_iff Runner.verifier x w a b (4*(y.length-1)) (by omega)
  exact ⟨fun h => hc.mp h.2, fun h => ⟨by have := h.1; omega, hc.mpr h⟩⟩

theorem certified_inP {A : Lang} (ha : InP A) :
    ∃ j, Certified (scheme fixed) j ∧
      ∀ x, (scheme fixed).test j x = true ↔ x ∈ A := by
  obtain ⟨c, rfl, hv⟩ := ProgramSound.complete ha
  refine ⟨Encodable.encode c,
    (certified_iff ValidAt _).mpr ⟨c, Encodable.encodek c, hv⟩, fun x => ?_⟩
  change dispatch testD (Encodable.encode c) x = true ↔ testD c x = true
  rw [dispatch_encode]

/-- One certified observer recognizes a subset of the positive inputs
and gives the exact answer on every packed input of bounded budget. -/
theorem certified_short (B : ℕ) :
    ∃ j, Certified (scheme fixed) j ∧
      (∀ y, (scheme fixed).test j y = true → y ∈ FixedClocks.language fixed) ∧
      ∀ x a b, b ≤ B →
        ((scheme fixed).test j (Padding.pack x a b) = true ↔
          Padding.pack x a b ∈ FixedClocks.language fixed) := by
  obtain ⟨j, hj, he⟩ := certified_inP (fixedVerifier.inP_short X X B)
  have hs (y : Word) (hy : (scheme fixed).test j y = true) :
      y ∈ FixedClocks.language fixed := by
    rw [← fixedVerifier_lang]
    exact fixedVerifier.short_subset X X B ((he y).mp hy)
  refine ⟨j, hj, hs, fun x a b hb => ⟨hs _, fun ha => ?_⟩⟩
  rw [fixed, FixedClocks.at_packed] at ha
  obtain ⟨w, hw, hr⟩ := ha
  exact (he _).mpr ⟨w, hw.trans hb, (fixedVerifier_atWord x w a b).mpr ⟨hw, hr⟩⟩


/-- Once the short-witness observer is present, even the arbitrary
codes of `mixed_of_codes` cannot be small for an equality matrix whose
diagonal inputs have a common bound on the packed witness budget.
No condition on the format of off-diagonal inputs is needed. -/
theorem packed_codes_floor (B : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ n (left right : Bits n → Word),
      (∀ u v, left u ++ right v ∈ FixedClocks.language fixed ↔ u = v) →
      (∀ u, ∃ x a b, b ≤ B ∧ left u ++ right u = Padding.pack x a b) →
      ∀ (sizes : Fin k → ℕ) (codes : ∀ i : Fin k, Bits n → Fin (sizes i)),
      (∀ i : Fin k, Certified (scheme fixed) i → ∀ u v, codes i u = codes i v →
        (scheme fixed).test i (left u ++ right u) =
          (scheme fixed).test i (left u ++ right v)) →
      2^n ≤ ∏ i, sizes i := by
  obtain ⟨j, hj, hs, hp⟩ := certified_short B
  refine ⟨j+1, fun k hk n left right he hpack sizes codes hc => ?_⟩
  let idx : Fin k := ⟨j,hk⟩
  let name := fun u : Bits n => fun i => codes i u
  have hi : Function.Injective name := by
    intro u v huv
    apply (he _ _).mp
    apply hs
    rw [← hc idx hj u v (congrFun huv idx)]
    obtain ⟨x, a, b, hb, hw⟩ := hpack u
    have hu := (he u u).mpr rfl
    rw [hw] at hu ⊢
    exact (hp x a b hb).mpr hu
  simpa [Fintype.card_pi, Bits] using Fintype.card_le_of_injective name hi

end PvsNP.Universal
