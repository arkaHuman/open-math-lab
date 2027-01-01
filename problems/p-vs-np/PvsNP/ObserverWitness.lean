import PvsNP.ObserverLimit

/-!
# What positive inputs to a mixed pair must hide

At sufficient depth, no member of a fixed finite family of polynomial-time
functions can produce an accepting witness for the positive input. On the
standard encoding of instruction tapes, this holds even for functions
whose answers may be longer than the allowed witness. The unused suffix
cannot affect a program which reads at most one bit per instruction.
-/

namespace PvsNP.Universal

open FiniteChallenge UniformDiagonal Polynomial

/-- Every fixed polynomial-time language becomes constant on each
profile class once the observer for that language has appeared. -/
theorem profile_agrees_inP {A : Lang} (ha : InP A) :
    ∃ K, ∀ k ≥ K, ∀ x y : Word, profile fixed k x = profile fixed k y →
      (x ∈ A ↔ y ∈ A) := by
  obtain ⟨j, hj, he⟩ := certified_inP ha
  refine ⟨j+1, fun k hk x y h => ?_⟩
  rw [← he, ← he]
  exact iff_of_eq (congrArg (· = true) (congrFun h ⟨⟨j,hk⟩,hj⟩))

/-- A finite pool is blocked simultaneously. The positive-side query
is arbitrary and the negative input need not even be well formed. -/
theorem packed_avoids_pool {ι : Type} [Fintype ι] (f : ι → Word → Word)
    (hf : ∀ i, PolyTime (f i)) :
    ∃ K, ∀ k ≥ K, ∀ (x y : Word) (a b : ℕ),
      y ∉ FixedClocks.language fixed →
      profile fixed k (Padding.pack x a b) = profile fixed k y →
      ∀ i, (f i (Padding.pack x a b)).length ≤ b →
        ¬ Runner.verifier.AcceptsInTime x (f i (Padding.pack x a b)) a := by
  let A := fun i => fixedVerifier.proposed X X (f i)
  have ha : ∀ i, InP (A i) := fun i => fixedVerifier.inP_proposed X X (hf i)
  obtain ⟨K, hK⟩ := profile_agrees_inP (inP_any Finset.univ A ha)
  refine ⟨K, fun k hk x y a b hy h i hi hr => ?_⟩
  obtain ⟨j, _, hj⟩ := (hK k hk _ _ h).mp
    ⟨i, Finset.mem_univ i, (fixedVerifier_atWord _ _ _ _).mpr ⟨hi, hr⟩⟩
  apply hy
  rw [← fixedVerifier_lang]
  exact fixedVerifier.proposed_subset X X (f j) hj

/-- Standard clock and witness budget on a well-formed tape. -/
def packedTape (p : List Op) : Word :=
  Padding.pack (encode p) (((encode p).length + 3)^2) (encode p).length

theorem packedTape_iff (p : List Op) :
    packedTape p ∈ FixedClocks.language fixed ↔
      ∃ w : Word, w.length ≤ (encode p).length ∧ result p w = true := by
  simp only [packedTape, fixed, FixedClocks.at_packed, Runner.accepts_iff]

private theorem top_take (p : List Op) (l r : Tape) (w : Word)
    (active : Bool) (saved : Word) (n : ℕ) (hn : p.length ≤ n) :
    top (runOps p ⟨⟨l,r,w.take n⟩,active,saved⟩).data =
      top (runOps p ⟨⟨l,r,w⟩,active,saved⟩).data := by
  induction p generalizing l r w active saved n with
  | nil => rfl
  | cons o p ih =>
    have h : p.length ≤ n := by simp only [List.length_cons] at hn; omega
    change top (runOps p (step ⟨⟨l,r,w.take n⟩,active,saved⟩ o)).data =
      top (runOps p (step ⟨⟨l,r,w⟩,active,saved⟩ o)).data
    cases o with
    | guard b => exact ih l r w (active && decide (l.head?.getD none = b)) (active::saved) n h
    | alt => exact ih l r w (!active && saved.head?.getD false) saved n h
    | close => exact ih l r w (saved.head?.getD false) saved.tail n h
    | action a =>
      cases active
      · exact ih l r w false saved n h
      cases a with
      | push b => exact ih (b::l) r w true saved n h
      | pop => exact ih l.tail r w true saved n h
      | skip => exact ih (slide l r).1 (slide l r).2 w true saved n h
      | home => exact ih (r.reverse ++ l) [] w true saved n h
      | guess =>
        cases n with
        | zero => simp at hn
        | succ n =>
          cases w with
          | nil => rfl
          | cons b w => exact ih (some b::l) r w true saved n (Nat.le_of_succ_le_succ hn)

/-- No suffix after the first `p.length` witness bits can be used. -/
theorem result_take (p : List Op) (w : Word) (n : ℕ) (hn : p.length ≤ n) :
    result p (w.take n) = result p w :=
  congrArg (fun c => c.getD false) (top_take p [] [] w true [] n hn)


theorem packedTape_any_iff (p : List Op) :
    packedTape p ∈ FixedClocks.language fixed ↔ ∃ w, result p w = true := by
  rw [packedTape_iff]
  constructor
  · exact fun ⟨w, _, hw⟩ => ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.take p.length, ?_, (result_take p w p.length le_rfl).trans hw⟩
    rw [List.length_take, length_encode]
    omega

namespace Unpad

/-- Read a unary block and its terminal false. -/
def dropHeader : Word → Word
  | [] => []
  | false :: z => z
  | true :: z => dropHeader z

def popHeader : OneStmt :=
  .pop () (fun _ o => o) (.branch (fun o => o.getD false) (.goto fun _ => ()) .halt)

theorem pop_run (z : Word) (v : Option Bool) :
    ∃ n ≤ z.length + 1, ∃ b : Option Bool,
      runP (fun _ => popHeader) ⟨some (), v, fun _ => z⟩ n =
        some ⟨none, b, fun _ => dropHeader z⟩ := by
  induction z generalizing v with
  | nil => exact ⟨1, by simp, none, rfl⟩
  | cons a z ih =>
    cases a
    · exact ⟨1, by simp, some false, rfl⟩
    · obtain ⟨n, hn, b, h⟩ := ih (some true)
      refine ⟨n+1, by simp; omega, b, ?_⟩
      rw [runP_succ']
      exact h

theorem poly : PolyTime dropHeader := by
  refine ⟨transducer popHeader, X + 1, fun z => ?_⟩
  obtain ⟨n, hn, b, h⟩ := pop_run z none
  refine ⟨n, by simpa using hn, ⟨none, b, fun _ => dropHeader z⟩, ?_, rfl, (List.map_id _).symm⟩
  rw [transducer_init, run_eq_runP]
  exact h

theorem drop_header (a : ℕ) (z : Word) :
    dropHeader (List.replicate a true ++ false :: z) = z := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, dropHeader, ih]

theorem drop_pack (x : Word) (a b : ℕ) :
    dropHeader (dropHeader (Padding.pack x a b)) = x := by
  simp [Padding.pack, drop_header]

end Unpad

/-- A proposal may have arbitrary polynomial length. Test the proposed
word under a witness budget large enough for the whole proposal, while
keeping the original time bound of the universal tape interpreter. -/
private theorem proposed_result {g : Word → Word} (hg : PolyTime g) :
    ∃ A : Lang, InP A ∧ ∀ p : List Op, packedTape p ∈ A ↔ result p (g (encode p)) = true := by
  obtain ⟨M, r, hM⟩ := hg
  let q := X + C (pushBound M.tm) * r
  let U := Runner.verifier.proposed ((X+3)^2) q g
  let extract := Unpad.dropHeader ∘ Unpad.dropHeader
  have hu : InP U := Runner.verifier.inP_proposed _ _ ⟨M,r,hM⟩
  refine ⟨{x | extract x ∈ U}, Reduces.inP
    ⟨extract, Unpad.poly.comp Unpad.poly, fun _ => Iff.rfl⟩ hu, fun p => ?_⟩
  simp only [Set.mem_ofPred_eq, extract, Function.comp_apply, packedTape, Unpad.drop_pack,
    U, Verifier.proposed, Verifier.atWord, q, eval_add, eval_X, eval_C, eval_mul,
    eval_pow, eval_ofNat, Runner.accepts_iff]
  exact and_iff_right (hM.length_le (encode p))


/-- For every fixed finite pool, all sufficiently deep collisions on
standard tapes defeat every proposal for the positive tape. The proposal
functions see the raw program bits, and may return arbitrarily long words.
The conclusion also supplies an accepting witness of at most one bit
per instruction. No equality of input lengths is needed. -/
theorem tape_avoids_pool {ι : Type} [Fintype ι] (f : ι → Word → Word)
    (hf : ∀ i, PolyTime (f i)) :
    ∃ K, ∀ k ≥ K, ∀ p q : List Op,
      packedTape p ∈ FixedClocks.language fixed →
      packedTape q ∉ FixedClocks.language fixed →
      profile fixed k (packedTape p) = profile fixed k (packedTape q) →
      (∃ w : Word, w.length ≤ p.length ∧ result p w = true) ∧
      ∀ i, result p (f i (encode p)) = false := by
  choose A hA he using fun i => proposed_result (hf i)
  obtain ⟨K, hK⟩ := profile_agrees_inP (inP_any Finset.univ A hA)
  refine ⟨K, fun k hk p q hp hq h => ⟨?_,fun i => ?_⟩⟩
  · obtain ⟨w, hw⟩ := (packedTape_any_iff p).mp hp
    exact ⟨w.take p.length, by simp, (result_take p w p.length le_rfl).trans hw⟩
  · apply (Bool.not_eq_true _).mp
    intro hi
    obtain ⟨j, _, hj⟩ := (hK k hk _ _ h).mp
      ⟨i, Finset.mem_univ i, (he i p).mpr hi⟩
    exact hq ((packedTape_any_iff q).mpr ⟨_, (he j q).mp hj⟩)

/-- The same result holds if each proposal sees the full padded input,
including both encoded resource bounds. -/
theorem packedTape_avoids_pool {ι : Type} [Fintype ι] (f : ι → Word → Word)
    (hf : ∀ i, PolyTime (f i)) :
    ∃ K, ∀ k ≥ K, ∀ p q : List Op,
      packedTape p ∈ FixedClocks.language fixed →
      packedTape q ∉ FixedClocks.language fixed →
      profile fixed k (packedTape p) = profile fixed k (packedTape q) →
      (∃ w : Word, w.length ≤ p.length ∧ result p w = true) ∧
      ∀ i, result p (f i (packedTape p)) = false := by
  let pad (x : Word) := Padding.pack x ((x.length+3)^2) x.length
  have hpad : PolyTime pad := by
    convert Padding.compute ((X+3)^2) X using 1
    funext x
    simp [pad]
  exact tape_avoids_pool (fun i => f i ∘ pad) (fun i => (hf i).comp hpad)

end PvsNP.Universal
