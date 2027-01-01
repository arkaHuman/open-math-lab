import PvsNP.Intersection
import PvsNP.PairSearch

/-!
# Limits of finite collections of P tests

If a yes/no answer is determined by a finite vector of P tests, the finite
answer table is a finite Boolean combination, hence is itself in P. This
step uses actual closure on the project's stack machines.
-/

namespace PvsNP

theorem InP.union {A B : Lang} (ha : InP A) (hb : InP B) : InP (A ∪ B) := by
  simpa using (ha.compl.inter hb.compl).compl

theorem inP_all {ι : Type} (S : Finset ι) (L : ι → Lang) (h : ∀ i, InP (L i)) :
    InP {x | ∀ i ∈ S, x ∈ L i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using inP_univ
  | @insert i S _ ih =>
    have e : {x | ∀ j ∈ insert i S, x ∈ L j} =
        L i ∩ {x | ∀ j ∈ S, x ∈ L j} := by ext; simp
    rw [e]
    exact (h i).inter ih

theorem inP_any {ι : Type} (S : Finset ι) (L : ι → Lang) (h : ∀ i, InP (L i)) :
    InP {x | ∃ i ∈ S, x ∈ L i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using inP_empty
  | @insert i S _ ih =>
    have e : {x | ∃ j ∈ insert i S, x ∈ L j} =
        L i ∪ {x | ∃ j ∈ S, x ∈ L j} := by ext; simp
    rw [e]
    exact (h i).union ih

/-- No assumption about the algorithmic cost of the final lookup is
needed. Its domain is finite and fixed independently of the input. -/
theorem inP_of_finite_tests {ι : Type} [Fintype ι] (obs : ι → Word → Bool)
    (hs : ∀ j, InP {x | obs j x = true}) {L : Lang}
    (h : ∀ x ∈ L, ∀ y, (∀ j, obs j x = obs j y) → y ∈ L) : InP L := by
  classical
  let cell := fun (v : ι → Bool) (i : ι) => {x : Word | obs i x = v i}
  have hc (v : ι → Bool) (i : ι) : InP (cell v i) := by
    unfold cell
    cases v i
    · simpa [Set.compl_ofPred] using (hs i).compl
    · exact hs i
  let accepted := Finset.univ.filter fun v : ι → Bool => ∃ x ∈ L, ∀ j, obs j x = v j
  have H := inP_any accepted (fun v => {y | ∀ j ∈ Finset.univ, y ∈ cell v j})
    (fun v => inP_all Finset.univ (cell v) (hc v))
  convert H using 1
  ext y
  constructor
  · intro hy
    refine ⟨fun i => obs i y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, fun _ => rfl⟩,
      fun _ _ => rfl⟩
  · rintro ⟨v, hv, hy⟩
    obtain ⟨x, hx, ex⟩ := (Finset.mem_filter.mp hv).2
    exact h x hx y fun j => (ex j).trans (Eq.symm (hy j (Finset.mem_univ j)))

namespace PairSearch
open UniformDiagonal Filter

variable {a : Scheme} {L : Lang}

theorem opposite_pair (h : ¬ InP L)
    (hc : ∀ j, Certified a j → InP {x | a.test j x = true}) (k : ℕ) :
    ∃ x ∈ L, ∃ y ∉ L, ∀ j < k, Certified a j → a.test j x = a.test j y := by
  classical
  by_contra hn
  let I := {j : Fin k // Certified a j}
  apply h
  apply inP_of_finite_tests (fun j : I => a.test j.val) (fun j => hc _ j.property)
  exact fun x hx y he => by
    by_contra hy
    exact hn ⟨x, hx, y, hy, fun j hj hcert => he ⟨⟨j, hj⟩, hcert⟩⟩

theorem often_yes_no (h : ¬ InP L)
    (ha : ∀ k i x y, a.allowed k i x y = true)
    (hc : ∀ j, Certified a j → InP {x | a.test j x = true})
    (hl : ∃ i, ∀ x, a.candidate i x = true ↔ x ∈ L) :
    ∃ᶠ n in atTop, (pair a n).1 ∈ L ∧ (pair a n).2 ∉ L := by
  obtain ⟨i, hi⟩ := hl
  have hh : ∀ k : ℕ, ∃ x y, a.candidate i x = true ∧ a.candidate i y = false ∧
      a.allowed k i x y = true ∧ ∀ j < k, Certified a j → a.test j x = a.test j y := by
    intro k
    obtain ⟨x, hx, y, hy, he⟩ := opposite_pair h hc k
    exact ⟨x, y, (hi x).mpr hx, Bool.not_eq_true _ |>.mp (mt (hi y).mp hy), ha _ _ _ _, he⟩
  apply (frequently_opposite hh).mono
  exact fun n hn => ⟨(hi _).mp hn.1, fun hy => Bool.false_ne_true (hn.2.symm.trans ((hi _).mpr hy))⟩

theorem observers_inP {valid : DCode → Word → Bool}
    (hs : ∀ d, (∀ x, valid d x = true) → InP (codeLang d)) :
    ∀ j, Certified (setup valid) j → InP {x | (setup valid).test j x = true} := by
  intro j hj
  obtain ⟨d, hd, h⟩ := (certified_iff valid j).mp hj
  simpa only [setup, dispatch, hd, Option.map_some, Option.getD_some, codeLang] using hs d h

end PairSearch
end PvsNP
