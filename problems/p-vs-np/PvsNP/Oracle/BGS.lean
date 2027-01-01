import PvsNP.Oracle.NPcoNP

/-!
# The Baker–Gill–Solovay theorem

There is an oracle relative to which P = NP and an oracle relative to which P ≠ NP. So no
argument that goes through unchanged when every machine is given the same oracle can settle
P versus NP, in either direction.
-/

namespace PvsNP

/-- **Baker–Gill–Solovay (1975).** There is an oracle `B` with `P^B = NP^B`, and there is an
oracle `A` with `P^A ≠ NP^A`. -/
theorem baker_gill_solovay :
    (∃ B : Oracle, PO B = NPO B) ∧ (∃ A : Oracle, PO A ≠ NPO A) :=
  ⟨exists_oracle_P_eq_NP, exists_oracle_P_ne_NP⟩

/-- The relativization barrier: neither `P^O = NP^O` nor `P^O ≠ NP^O` holds for all oracles
`O`. A proof of either one for the trivial oracle therefore has to use something about
computation that fails in the presence of some oracle. -/
theorem relativization_barrier :
    ¬ (∀ O : Oracle, PO O = NPO O) ∧ ¬ (∀ O : Oracle, PO O ≠ NPO O) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨A, hA⟩ := exists_oracle_P_ne_NP
    exact hA (h A)
  · obtain ⟨B, hB⟩ := exists_oracle_P_eq_NP
    exact h B hB

/-- With the oracle of the separation, the witness is a concrete language:
`sepLang sepO ∈ NP^sepO \ P^sepO`. -/
theorem sepLang_separates : sepLang sepO ∈ NPO sepO ∧ sepLang sepO ∉ PO sepO :=
  ⟨sepLang_inNPO sepO, sepLang_not_inPO⟩

/-- The other separations and collapses, collected.

* relative to `sepO`, a language with a one-step verifier needs more than `2 ^ n - 1`
  deterministic steps;
* relative to `coO`, `NP ≠ coNP` (hence `P ≠ NP`);
* relative to `ncO`, `P ≠ NP ∩ coNP`;
* relative to `colO`, `P = NP = coNP`. -/
theorem oracle_worlds :
    (InNPO sepO (sepLang sepO) ∧
        ∀ M : OMachine, ¬ M.DecidesIn sepO (sepLang sepO) fun n => 2 ^ n - 1) ∧
      (NPO coO ≠ coNPO coO ∧ PO coO ≠ NPO coO) ∧
      (PO ncO ≠ NPO ncO ∩ coNPO ncO) ∧
      (PO colO = NPO colO ∧ NPO colO = coNPO colO) :=
  ⟨⟨sepLang_inNPO sepO, sepLang_exponential⟩, ⟨coO_NP_ne_coNP, coO_P_ne_NP⟩,
    fun h => flagLang_ncO_not_inPO (h ▸ ⟨flagLang_ncO_inNPO, flagLang_ncO_in_coNPO⟩),
    ⟨Set.Subset.antisymm (PO_subset_NPO colO) fun _ h => inPO_of_inNPO_colO h,
      colO_NP_eq_coNP⟩⟩

/-! ## Counting: every relativized class misses some language -/

/-- The language a machine accepts as a verifier with given time and witness bounds. -/
def npLang (O : Oracle) (t : OMachine × Polynomial ℕ × Polynomial ℕ) : Lang :=
  {x | ∃ w : Word, w.length ≤ t.2.2.eval x.length ∧ t.1.AcceptsIn O x w (t.2.1.eval x.length)}

theorem NPO_eq_range (O : Oracle) : NPO O = Set.range (npLang O) := by
  ext L
  constructor
  · rintro ⟨V, p, q, h⟩
    exact ⟨(V, p, q), Set.ext fun x => (h x).symm⟩
  · rintro ⟨⟨V, p, q⟩, rfl⟩
    exact ⟨V, p, q, fun x => Iff.rfl⟩

/-- `NP^O` is a countable class of languages. -/
theorem NPO_countable (O : Oracle) : (NPO O).Countable := by
  rw [NPO_eq_range]
  exact Set.countable_range _

/-- `P^O` is a countable class of languages. -/
theorem PO_countable (O : Oracle) : (PO O).Countable :=
  (NPO_countable O).mono (PO_subset_NPO O)

/-- For every oracle there is a language outside `NP^O` (and so outside `P^O`): there are
uncountably many languages and countably many machines. -/
theorem exists_not_inNPO (O : Oracle) : ∃ L : Lang, ¬ InNPO O L := by
  by_contra h
  push Not at h
  have huniv : NPO O = Set.univ := Set.eq_univ_of_forall h
  have hc : (Set.univ : Set Lang).Countable := huniv ▸ NPO_countable O
  have : Countable (Set Word) := Set.countable_univ_iff.mp hc
  obtain ⟨g, hg⟩ := exists_injective_nat (Set Word)
  have hinj : Function.Injective fun s : Set Word => List.replicate (g s) true :=
    fun a b hab => hg (by simpa using congrArg List.length hab)
  exact Function.cantor_injective _ hinj

end PvsNP
