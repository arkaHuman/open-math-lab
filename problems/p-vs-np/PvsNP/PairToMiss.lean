import PvsNP.PositiveDepth

/-!
# From an observer collision to a positive certificate

Compile the fixed verifier once, using a tape whose length is affine
in the length of the positive input. Whether any of the first j rules
finds a witness for the compiled tape is a polynomial-time observation.
Once this observation is in the profile, its failure on the negative
input forces failure on the positive input. The original accepting
witness, reversed for the tape loader, gives the desired certificate.
-/

namespace PvsNP.Universal.Positive

open FiniteChallenge Polynomial Padding.Unary PairSearch UniformDiagonal

/-- One observer tests whether any of the first j proposals succeeds.
It need only be correct on encodings of actual programs. -/
private theorem pool_success (j : ℕ) :
    ∃ A : Lang, InP A ∧ ∀ t : List Op, encode t ∈ A ↔
      ∃ i < j, result t (guess i (encode t)) = true := by
  choose L hL he using fun i : Fin j => check_list ((guess_poly i).comp cut_poly) 0
  refine ⟨_, inP_any Finset.univ L hL, fun t => ?_⟩
  constructor
  · rintro ⟨i, _, hi⟩
    obtain ⟨a, _, ha⟩ := (he i t).mp hi
    exact ⟨i, i.isLt, by simpa only [Function.comp_apply, cut_block] using ha⟩
  · rintro ⟨i, hi, ha⟩
    refine ⟨⟨i, hi⟩, Finset.mem_univ _, (he _ t).mpr ⟨0, Nat.zero_le _, ?_⟩⟩
    simpa only [Function.comp_apply, cut_block] using ha

private theorem length_tape (aux : ℕ) (pre tick post : List Op) (x : Word) :
    (tape aux pre tick post x).length =
      (tick.length + 2)*x.length + (aux + pre.length + post.length + 2) := by
  simp only [tape, List.length_append, List.length_replicate, List.length_reverse,
    List.length_map, List.length_singleton, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul]
  ring

/-- Both the compiler and the affine length bound are independent of
the depth. The positive witness can be supplied directly by the caller. -/
theorem uniform_pair_to_miss :
    ∃ (T : Word → List Op) (a b : ℕ), 2 ≤ a ∧
      PolyTime (fun x => encode (T x)) ∧
      (∀ x : Word, (T x).length = a*x.length + b) ∧
      ∀ j : ℕ, ∃ K, ∀ k ≥ K, ∀ x y w : Word, j ≤ x.length →
        w.length ≤ x.length → fixedVerifier.AcceptsInTime x w x.length →
        y ∉ FixedClocks.language fixed → profile fixed k x = profile fixed k y →
        miss j (T x) w.reverse = true := by
  obtain ⟨aux, pre, tick, post, hs⟩ := simulation fixedVerifier
  let T := tape aux pre tick post
  have ht : PolyTime (fun x => encode (T x)) := tape_poly aux pre tick post
  refine ⟨T, tick.length + 2, aux + pre.length + post.length + 2, by omega,
    ht, length_tape aux pre tick post, fun j => ?_⟩
  obtain ⟨A, ha, he⟩ := pool_success j
  have hp : InP {x | encode (T x) ∈ A} :=
    Reduces.inP ⟨_, ht, fun _ => Iff.rfl⟩ ha
  obtain ⟨K, hK⟩ := profile_agrees_inP hp
  refine ⟨K, fun k hk x y w hj hw hx hy hag => ?_⟩
  have hlen : x.length ≤ (T x).length := by
    unfold T tape
    simp only [List.length_append, List.length_replicate]
    omega
  refine (miss_iff _ _ _).mpr ⟨hj.trans hlen, by simpa using hw.trans hlen, ?_, ?_⟩
  · apply (hs x w.reverse).mpr
    rwa [List.take_of_length_le (by simpa using hw : w.reverse.length ≤ x.length),
      List.reverse_reverse]
  · intro i hi
    apply (Bool.not_eq_true _).mp
    intro hi'
    have hpos : encode (T x) ∈ A := (he (T x)).mpr ⟨i, hi, hi'⟩
    have hneg : encode (T y) ∈ A := (hK k hk x y hag).mp hpos
    obtain ⟨u, _, hu⟩ := (he (T y)).mp hneg
    apply hy
    rw [← fixedVerifier_lang]
    simp only [witnessLang, Set.mem_ofPred_eq, eval_X]
    exact ⟨_, by rw [List.length_reverse, List.length_take]; exact min_le_left _ _,
      (hs y (guess u (encode (T y)))).mp hu⟩


/-- No inequality between the lengths of the two inputs is needed. -/
theorem pair_to_miss (j : ℕ) :
    ∃ (K : ℕ) (q : Polynomial ℕ), ∀ k ≥ K, ∀ x y : Word, j ≤ x.length →
      x ∈ FixedClocks.language fixed → y ∉ FixedClocks.language fixed →
      profile fixed k x = profile fixed k y →
      ∃ t w, x.length ≤ List.length t ∧ List.length t ≤ q.eval x.length ∧
        miss j t w = true := by
  obtain ⟨T, a, b, ha, _, hl, hj⟩ := uniform_pair_to_miss
  obtain ⟨K, hK⟩ := hj j
  refine ⟨K, C a * X + C b, fun k hk x y hx hpos hneg hag => ?_⟩
  rw [← fixedVerifier_lang] at hpos
  simp only [witnessLang, Set.mem_ofPred_eq, eval_X] at hpos
  obtain ⟨w, hw, hr⟩ := hpos
  refine ⟨T x, w.reverse, ?_, ?_, hK k hk x y w hx hw hr hneg hag⟩
  · rw [hl]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < a)).trans (Nat.le_add_right _ _)
  · simp only [hl, eval_add, eval_C, eval_mul, eval_X, le_refl]

/-- Apply the transfer directly to a passing proposal in the original
finite challenge. Only the length of its positive endpoint enters the
output bound. -/
theorem check_to_miss (j : ℕ) :
    ∃ (K : ℕ) (q : Polynomial ℕ), ∀ k ≥ K, ∀ r : ℕ,
      FiniteChallenge.check fixed k r = true →
      ∃ t w, (proposal r).1.1.length ≤ List.length t ∧
        List.length t ≤ q.eval (proposal r).1.1.length ∧ miss j t w = true := by
  obtain ⟨K, q, hK⟩ := pair_to_miss j
  refine ⟨max K j, q, fun k hk r hr => ?_⟩
  obtain ⟨hx, hy, hl, _⟩ := verdicts hr
  refine hK k (by omega) _ _ (by omega) hx hy ?_
  funext i
  rcases (of_decide_eq_true hr).2.2.2.2 i.val with he | ⟨t, ht⟩
  · exact he
  · exact (Bool.false_ne_true (ht.symm.trans (i.property t))).elim

end PvsNP.Universal.Positive
