import PvsNP.CubeChallenge

/-!
# Mixed finite families of regular and low-degree observers

Collect the state transformations of all the automata in one finite
summary. For the other observers choose the polynomial separately at
each length. A finite sum of sublinear degrees leaves enough room for
a collision on every sufficiently long input length.
-/

namespace PvsNP.Universal.Cube

open PvsNP.Cube Filter

/-- On inputs of length `m` the test has algebraic degree `o(m)` over
the two-element field. No uniformity is required of the polynomials. -/
def SublinearDegree (test : Word → Bool) : Prop :=
  ∀ c : ℕ, ∀ᶠ m : ℕ in atTop, ∃ d : ℕ,
    Degree (fun x : Point m => test (List.ofFn x)) d ∧ c*d ≤ m

variable {k l : ℕ}

/-- The transformations from all possible starting states give a
summary that respects concatenation. -/
theorem regular_summary (reg : Fin k → Word → Bool)
    (hr : ∀ i, Language.IsRegular {x | reg i x = true}) :
    ∃ (T : Type) (_ : Fintype T) (key : Word → T), Compatible key ∧
      ∀ x y, key x = key y → ∀ i, reg i x = reg i y := by
  classical
  choose σ hs M hM using hr
  let _ : ∀ i, Fintype (σ i) := hs
  let key (x : Word) (i : Fin k) (s : σ i) := (M i).evalFrom s x
  refine ⟨∀ i, σ i → σ i, inferInstance, key, ?_, ?_⟩
  · intro x y z w hxy hzw
    funext i s
    have e (u v : Word) : key (u ++ v) i s = key v i (key u i s) :=
      DFA.evalFrom_of_append (M i) s u v
    rw [e, e, hxy, hzw]
  · intro x y h i
    have he (z : Word) : reg i z = true ↔ key z i (M i).start ∈ (M i).accept := by
      change reg i z = true ↔ (M i).eval z ∈ (M i).accept
      rw [← DFA.mem_accepts, hM i]
      rfl
    exact Bool.eq_iff_iff.mpr ((he x).trans (by rw [h]; exact (he y).symm))

private theorem degree_budget (alg : Fin l → Word → Bool)
    (ha : ∀ i, SublinearDegree (alg i)) (B : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ d : Fin l → ℕ,
      (∀ i, Degree (fun x : Point m => alg i (List.ofFn x)) (d i)) ∧
        15 * (((∑ i, d i) + 1) * B) + 8 ≤ m := by
  let c := (l+1) * (30*B)
  filter_upwards [eventually_all.mpr (fun i => ha i c),
    eventually_ge_atTop (2*(15*B+8))] with m hm hm'
  choose d hd hc using hm
  refine ⟨d, hd, ?_⟩
  have hsum : c * ∑ i, d i ≤ l * m := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i))
  have h : 30 * (B * ∑ i, d i) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos l)
    rw [← Nat.mul_assoc 30, ← Nat.mul_assoc]
    exact hsum.trans (Nat.mul_le_mul_right _ (Nat.le_succ l))
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (∑ i, d i) B]
  omega

private theorem ofFn_bits {m : ℕ} (x : Word) (h : x.length = m) :
    List.ofFn (bits m x) = x := by
  apply List.ext_getElem (by simpa using h.symm)
  intro i _ hi
  simp [bits, List.getElem?_eq_getElem hi]

/-- Concatenate the two answer vectors in the given order. -/
def mixedAnswers (reg : Fin k → Word → Bool) (alg : Fin l → Word → Bool)
    (x : Word) : Fin (k+l) → Bool := Fin.append (fun i => reg i x) (fun i => alg i x)

theorem mixed_budget (reg : Fin k → Word → Bool) (alg : Fin l → Word → Bool)
    (hr : ∀ i, Language.IsRegular {x | reg i x = true})
    (ha : ∀ i, SublinearDegree (alg i)) :
    ∀ᶠ m in atTop, Budget (mixedAnswers reg alg) m := by
  obtain ⟨T, hT, key, hc, hs⟩ := regular_summary reg hr
  let B := Fintype.card T
  filter_upwards [degree_budget alg ha B] with m hm
  obtain ⟨d, hd, hb⟩ := hm
  refine ⟨T, hT, key, B, hc, Nat.lt_two_pow_self, fun x hx _ =>
    ⟨l, fun i z => alg i (List.ofFn z), d, hd, hb, ?_⟩⟩
  intro y hy he hp
  have hreg := funext (hs x y he)
  have halg : (fun i => alg i x) = fun i => alg i y := by
    funext i
    simpa only [ofFn_bits x hx, ofFn_bits y hy] using hp i
  exact congrArg₂ Fin.append hreg halg


private theorem split_answers {reg : Fin k → Word → Bool} {alg : Fin l → Word → Bool}
    {x y : Word} (h : mixedAnswers reg alg x = mixedAnswers reg alg y) :
    (∀ i, reg i x = reg i y) ∧ ∀ i, alg i x = alg i y := by
  constructor
  · intro i
    simpa only [mixedAnswers, Fin.append_left] using congrFun h (Fin.castAdd l i)
  · intro i
    simpa only [mixedAnswers, Fin.append_right] using congrFun h (Fin.natAdd k i)

/-- For every sufficiently large length there are opposite answers
at that same length that all the observers fail to distinguish. -/
theorem mixed_every_large_length (reg : Fin k → Word → Bool) (alg : Fin l → Word → Bool)
    (hr : ∀ i, Language.IsRegular {x | reg i x = true})
    (ha : ∀ i, SublinearDegree (alg i)) :
    ∀ᶠ m in atTop, ∃ x y : Word, x.length = m ∧ y.length = m ∧
      x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed ∧
      (∀ i, reg i x = reg i y) ∧ ∀ i, alg i x = alg i y := by
  filter_upwards [eventually_ge_atTop 8, mixed_budget reg alg hr ha] with m hm hb
  obtain ⟨x, y, t, hx, hy, hx', hy', he⟩ := packed_collision hm hb
  exact ⟨_, _, hx, hy, hx', hy', split_answers he⟩

/-- Any finite collection of regular languages together with any finite
collection of Boolean tests of sublinear algebraic degree fails to
distinguish some accepted word from a longer rejected word. Both can
be required to lie beyond any prescribed length. -/
theorem mixed_all_depths (k l : ℕ)
    (reg : Fin k → Word → Bool) (alg : Fin l → Word → Bool)
    (hr : ∀ i, Language.IsRegular {x | reg i x = true})
    (ha : ∀ i, SublinearDegree (alg i)) (b : ℕ) :
    ∃ x y : Word, max b (k+l) ≤ x.length ∧ x.length < y.length ∧
      x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed ∧
      (∀ i, reg i x = reg i y) ∧ ∀ i, alg i x = alg i y := by
  obtain ⟨x, y, hx, hy, hx', hy', he⟩ :=
    all_depths (k+l) (mixedAnswers reg alg) (mixed_budget reg alg hr ha).frequently b
  exact ⟨x, y, hx, hy, hx', hy', split_answers he⟩

end PvsNP.Universal.Cube
