import PvsNP.SliceDepth

/-!
# A finite bound for the original challenge

Bound both word lengths by N and allow the first N attempts to refute
each observer. A window of 2^k+1 successful slices supplies such a
certificate with N equal to the last length in the window. Comparing
all raw answer vectors avoids any noncomputable certification cutoff.
-/

namespace PvsNP.FiniteChallenge
open PairSearch UniformDiagonal Universal Universal.Slice

def bounded (e k N : ℕ) : Bool :=
  (witnesses N).any fun x =>
    (witnesses N).any fun y => check e k (Encodable.encode ((x,y),N))

theorem bounded_iff_check (e k N : ℕ) :
    bounded e k N = true ↔ ∃ x y : Word, x.length ≤ N ∧ y.length ≤ N ∧
      check e k (Encodable.encode ((x,y),N)) = true := by
  simp only [bounded, List.any_eq_true, mem_witnesses]
  constructor
  · exact fun ⟨x,hx,y,hy,he⟩ => ⟨x,y,hx,hy,he⟩
  · exact fun ⟨x,y,hx,hy,he⟩ => ⟨x,hx,y,hy,he⟩

private theorem raise_budget {e k r N : ℕ} (h : check e k r = true)
    (hx : (proposal r).1.1.length ≤ N) (hy : (proposal r).1.2.length ≤ N)
    (ht : (proposal r).2 ≤ N) : bounded e k N = true := by
  refine (bounded_iff_check _ _ _).mpr ⟨_, _, hx, hy, ?_⟩
  obtain ⟨hi, ha, hb, he, hr⟩ := of_decide_eq_true h
  rw [check, decide_eq_true_eq, Good, proposal_encode]
  refine ⟨hi, ha, hb, he, fun j => ?_⟩
  exact (hr j).imp_right fun ⟨t, hbad⟩ => ⟨Fin.castLE ht t, hbad⟩

theorem bounded_mono {e k n m : ℕ} (h : bounded e k n = true) (hle : n ≤ m) :
    bounded e k m = true := by
  obtain ⟨x, y, hx, hy, hc⟩ := (bounded_iff_check _ _ _).mp h
  apply raise_budget hc
  · simpa only [proposal_encode] using hx.trans hle
  · simpa only [proposal_encode] using hy.trans hle
  · simpa only [proposal_encode] using hle

theorem solved_iff_bounded (e k : ℕ) : Solved e k ↔ ∃ n, bounded e k n = true := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨max (max (proposal r).1.1.length (proposal r).1.2.length) (proposal r).2,
      raise_budget hr ?_ ?_ ?_⟩ <;> omega
  · rintro ⟨n, hn⟩
    obtain ⟨_, _, _, _, hc⟩ := (bounded_iff_check _ _ _).mp hn
    exact ⟨_, hc⟩

private theorem slice_words {k d m : ℕ} (h : hit k d m = true) :
    ∃ x y : Word, x.length = m ∧ y.length = m ∧
      (scheme fixed).candidate 0 x = true ∧ (scheme fixed).candidate 0 y = false ∧
      Agree k m x y := by
  obtain ⟨x, y, he, _, ht, hx, hy, ha⟩ := (hit_iff _ _ _).mp h
  have ht' : (timed y).length ≤ m := by simpa only [timed_length, he] using ht
  exact ⟨_, _, length_word ht, length_word ht', (label_iff _ _).mp hx,
    (Bool.not_eq_true _).mp fun h' => Bool.false_ne_true (hy.symm.trans ((label_iff _ _).mpr h')),
    ha⟩

/-- Use the earlier yes word and later no word. The two yes words
agree on all k raw tests, and every later refutation fits the bound. -/
theorem bounded_of_window {k n : ℕ} (hn : k ≤ n)
    (hh : ∀ i ≤ 2^k, hit k k (n+i) = true) : bounded fixed k (n+2^k) = true := by
  let I := Fin (2^k+1)
  choose x y hx hy ha hb hc using fun i : I => slice_words (hh i (Nat.le_of_lt_succ i.isLt))
  let color := fun i : I => fun j : Fin k => (scheme 0).test j (x i)
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simp [I])
  have pair (i j : I) (hlt : i < j) (heq : color i = color j) :
      bounded fixed k (n+2^k) = true := by
    have hj : n+j.val ≤ n+2^k := Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) n
    have hij : n+i.val < n+j.val := Nat.add_lt_add_left hlt n
    refine (bounded_iff_check _ _ _).mpr ⟨x i,y j,by rw [hx]; omega,by rw [hy]; omega,?_⟩
    rw [check, decide_eq_true_eq, Good, proposal_encode]
    refine ⟨Nat.zero_le _, ha i, hb j, ?_, fun a => ?_⟩
    · exact decide_eq_true (by rw [hx,hy]; omega)
    · rcases hc j a with e | ⟨t,ht⟩
      · exact Or.inl ((congrFun heq a).trans e)
      · exact Or.inr ⟨Fin.castLE hj t,ht⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact pair i j hlt he
  · exact pair j i hlt he.symm

end PvsNP.FiniteChallenge

#print axioms PvsNP.FiniteChallenge.solved_iff_bounded
#print axioms PvsNP.FiniteChallenge.bounded_of_window
