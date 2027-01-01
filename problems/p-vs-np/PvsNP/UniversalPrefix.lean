import PvsNP.UniversalMachine
import PvsNP.FixedClocks

/-!
# Last-bit sensitivity of the fixed universal verifier code

A one-instruction program pushes its own last bit. Its answer is independent
of the witness. Varying only the witness budget moves that bit arbitrarily
far to the right, by one position per unit of budget. Thus at *every* length
at least 55 there are two words with opposite labels and identical prefixes
of length one less than the word length.
-/

namespace PvsNP.Universal

noncomputable def fixed : ℕ := FixedClocks.indexOf Runner.verifier

private def header (b : ℕ) : Word :=
  List.replicate 49 true ++ [false] ++ List.replicate b true

private def stem (b : ℕ) : Word := header b ++ [false, false, false, true]

private theorem header_length (b : ℕ) : (header b).length = b + 50 := by
  simp [header]

private theorem stem_length (b : ℕ) : (stem b).length = b + 54 := by
  simp [stem, header_length]

private theorem stem_label (b : ℕ) (v : Bool) :
    stem b ++ [v] ∈ FixedClocks.language fixed ↔ v = true := by
  let p : List Op := [.action (.push (some v))]
  have he : stem b ++ [v] = Padding.pack (encode p) (((encode p).length+3)^2) b := by
    change (header b ++ [false, false, false, true]) ++ [v] =
      (header b ++ [false]) ++ [false, false, true, v]
    simp
  rw [he, fixed, FixedClocks.at_packed]
  simp only [Runner.accepts_iff]
  change (∃ w : Word, w.length ≤ b ∧ v = true) ↔ _
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨[], Nat.zero_le _, h⟩⟩

/-- The yes word and no word differ at exactly their last bit. -/
theorem last_bit (n : ℕ) (hn : 54 ≤ n) :
    ∃ z : Word, z.length = n ∧ z ++ [true] ∈ FixedClocks.language fixed ∧
      z ++ [false] ∉ FixedClocks.language fixed := by
  refine ⟨stem (n-54), ?_, (stem_label _ _).mpr rfl, ?_⟩
  · rw [stem_length, Nat.sub_add_cancel hn]
  · exact fun h => Bool.false_ne_true ((stem_label _ _).mp h)

/-- Equal-length examples with an arbitrarily long common prefix. -/
theorem equal_length_pair (N : ℕ) :
    ∃ x y : Word, N ≤ x.length ∧ x.length = y.length ∧ x.take N = y.take N ∧
      x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed := by
  obtain ⟨z, hz, hx, hy⟩ := last_bit (N+54) (by omega)
  have h : N ≤ z.length := by omega
  refine ⟨z ++ [true], z ++ [false], ?_, ?_, ?_, hx, hy⟩
  · simp; omega
  · simp
  · rw [List.take_append_of_le_length h, List.take_append_of_le_length h]

/-- The same construction also gives examples of strictly increasing lengths. -/
theorem prefix_pair (N : ℕ) :
    ∃ x y : Word, N ≤ x.length ∧ x.length < y.length ∧ x.take N = y.take N ∧
      x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed := by
  have e : header (N+1) = header N ++ [true] := by
    unfold header
    rw [List.replicate_succ' (n := N), ← List.append_assoc]
  have h : N ≤ (header N).length := by rw [header_length]; omega
  refine ⟨stem N ++ [true], stem (N+1) ++ [false], ?_, ?_, ?_,
    (stem_label _ _).mpr rfl, fun hy => Bool.false_ne_true ((stem_label _ _).mp hy)⟩
  · simp [stem_length]; omega
  · simp [stem_length]
  · simp only [stem, e, List.append_assoc, List.take_append_of_le_length h]

/-- Every deterministic decider of this particular language must inspect
linearly many input symbols. This does not exceed the polynomial-time regime. -/
theorem fixed_time_lower (M : Decider) (T : ℕ → ℕ)
    (h : M.DecidesWithin (FixedClocks.language fixed) T) (n : ℕ) (hn : 54 ≤ n) :
    n ≤ T (n+1) * popBound M.tm := by
  obtain ⟨z, hz, hx, hy⟩ := last_bit n hn
  by_contra! hlt
  exact hy ((M.agree_of_common_prefix h z [true] [false] rfl (by simpa [hz] using hlt)).mp hx)

/-- Identical last-bit sensitivity forces the same bound for verification,
regardless of the length allowed for a witness. -/
theorem fixed_verifier_lower (V : Verifier) (T q : ℕ → ℕ)
    (h : ∀ x : Word, x ∈ FixedClocks.language fixed ↔
      ∃ w : Word, w.length ≤ q x.length ∧ V.AcceptsInTime x w (T x.length))
    (n : ℕ) (hn : 54 ≤ n) : n ≤ T (n+1) * popBound V.tm := by
  obtain ⟨z, hz, hx, hy⟩ := last_bit n hn
  obtain ⟨w, hw, ha⟩ := (h _).mp hx
  simp only [List.length_append, hz, List.length_singleton] at hw ha
  by_contra! hlt
  have hb := V.accepts_of_common_prefix z [true] [false] w (T (n+1))
    (by rwa [hz]) ha
  apply hy
  rw [h, List.length_append, hz, List.length_singleton]
  exact ⟨w, hw, hb⟩

end PvsNP.Universal
