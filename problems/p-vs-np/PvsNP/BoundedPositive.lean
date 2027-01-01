import PvsNP.PositiveDepth

/-!
# Exhaustive search for bounded positive certificates

Use depth-first enumeration of lists over the twelve instructions,
then of witnesses over the two possible bits. Each test stops at the
first success. The search is finite without a claim of efficiency.
-/

namespace PvsNP.Universal.Positive

/-- Every possible instruction, including all payloads of push and guard. -/
def instructions : List Op :=
  [.action .guess, .action (.push (some true)), .action (.push (some false)),
    .action (.push none), .action .pop, .action .skip, .action .home,
    .guard none, .guard (some false), .guard (some true), .alt, .close]

theorem complete_ops (o : Op) : o ∈ instructions := by
  rcases o with (a | (_ | (_ | _)) | _ | _)
  · rcases a with ((_ | (_ | _)) | _ | _ | _ | _) <;> decide
  all_goals decide

/-- Try all lists up to the bound without materializing the full collection. -/
def anyList {α : Type} (alphabet : List α) : ℕ → (List α → Bool) → Bool
  | 0, p => p []
  | n+1, p => p [] || alphabet.any fun a => anyList alphabet n (fun s => p (a :: s))

theorem anyList_iff {α : Type} {alphabet : List α} (ha : ∀ a, a ∈ alphabet)
    (n : ℕ) (p : List α → Bool) :
    anyList alphabet n p = true ↔ ∃ s : List α, s.length ≤ n ∧ p s = true := by
  induction n generalizing p with
  | zero => simp [anyList]
  | succ n ih =>
    rw [anyList, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (hp | ⟨a,_,h⟩)
      · exact ⟨[], Nat.zero_le _, hp⟩
      obtain ⟨s,hs,he⟩ := (ih _).mp h
      exact ⟨a::s, Nat.succ_le_succ hs, he⟩
    · rintro ⟨(_ | ⟨a,s⟩),hs,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨a,ha a,(ih _).mpr ⟨s,Nat.le_of_succ_le_succ hs,he⟩⟩

/-- Search up to N instructions, with at most one witness bit per instruction. -/
def success (k N : ℕ) : Bool :=
  decide (k ≤ N) && anyList instructions N fun t =>
    decide (k ≤ t.length) && anyList [true,false] t.length (miss k t)

theorem success_iff (k N : ℕ) :
    success k N = true ↔ ∃ (t : List Op) (w : Word), t.length ≤ N ∧ miss k t w = true := by
  have bits : ∀ a : Bool, a ∈ [true,false] := by decide
  simp only [success, Bool.and_eq_true, decide_eq_true_eq, anyList_iff complete_ops,
    anyList_iff bits]
  constructor
  · rintro ⟨_,t,ht,_,w,_,h⟩
    exact ⟨t,w,ht,h⟩
  · rintro ⟨t,w,ht,h⟩
    obtain ⟨hk, hw, _⟩ := (miss_iff _ _ _).mp h
    exact ⟨hk.trans ht,t,ht,hk,w,hw,h⟩

theorem success_mono {k N M : ℕ} (hNM : N ≤ M) (h : success k N = true) :
    success k M = true := by
  obtain ⟨t,w,ht,hw⟩ := (success_iff _ _).mp h
  exact (success_iff _ _).mpr ⟨t,w,ht.trans hNM,hw⟩

theorem success_downward {i k N : ℕ} (hi : i ≤ k) (h : success k N = true) :
    success i N = true := by
  obtain ⟨t,w,ht,hw⟩ := (success_iff _ _).mp h
  exact (success_iff _ _).mpr ⟨t,w,ht,downward hi hw⟩

theorem success_le {k N : ℕ} (h : success k N = true) : k ≤ N := by
  obtain ⟨t,w,ht,hw⟩ := (success_iff _ _).mp h
  exact ((miss_iff _ _ _).mp hw).1.trans ht

/-- Largest positive depth reached by a certificate with at most N instructions,
or zero when no positive depth is reached. -/
def high (N : ℕ) : ℕ := Nat.findGreatest (fun k => success k N = true) N

theorem le_high {k N : ℕ} (hk : 0 < k) : k ≤ high N ↔ success k N = true := by
  constructor
  · intro h
    have hi : high N ≠ 0 := by omega
    have he : success (high N) N = true :=
      (Nat.findGreatest_eq_iff (P := fun j => success j N = true) (k := N)
        (m := high N) |>.mp rfl).2.1 hi
    exact success_downward h he
  · intro h
    exact Nat.le_findGreatest (success_le h) h

theorem high_le (N : ℕ) : high N ≤ N :=
  Nat.findGreatest_le (P := fun k => success k N = true) N

theorem high_mono : Monotone high := by
  intro M N h
  rcases Nat.eq_zero_or_pos (high M) with hz | hp
  · rw [hz]
    exact Nat.zero_le _
  · exact (le_high hp).mpr (success_mono h ((le_high hp).mp le_rfl))

theorem high_iff : (∀ K : ℕ, ∃ N, K < high N) ↔ PNeNP := by
  constructor
  · intro h
    apply every_depth_iff.mp
    apply every_depth.mpr
    intro k
    obtain ⟨N,hN⟩ := h k
    obtain ⟨t,w,_,ht⟩ := (success_iff _ _).mp ((le_high (Nat.succ_pos k)).mp hN)
    exact ⟨t,w,downward (Nat.le_succ _) ht⟩
  · intro h K
    obtain ⟨t,w,_,ht⟩ := late h (K+1) 0
    exact ⟨t.length, (le_high (Nat.succ_pos K)).mpr
      ((success_iff _ _).mpr ⟨t,w,le_rfl,ht⟩)⟩

theorem high_tendsto_iff : Filter.Tendsto high Filter.atTop Filter.atTop ↔ PNeNP := by
  rw [← high_iff]
  constructor
  · intro h K
    exact (Filter.tendsto_atTop.mp h (K+1)).exists
  · intro h
    exact high_mono.tendsto_atTop_atTop fun K =>
      (h K).imp fun _ hk => hk.le

/-- Equality of the two classes would force the score to stabilize,
although no effective bound on the stabilization point is given. -/
theorem high_stable_iff : (∃ K N : ℕ, ∀ m ≥ N, high m = K) ↔ P = NP := by
  classical
  constructor
  · rintro ⟨K,N,h⟩
    by_contra hne
    obtain ⟨m,hm⟩ := high_iff.mpr hne K
    exact hm.not_ge ((high_mono (le_max_left m N)).trans (h _ (le_max_right m N)).le)
  · intro he
    have bound : ¬ ∀ K : ℕ, ∃ N, K < high N := fun h => high_iff.mp h he
    push Not at bound
    obtain ⟨B,hB⟩ := bound
    let P := fun k => ∃ N, high N = k
    let K := Nat.findGreatest P B
    obtain ⟨N,hN⟩ : P K := Nat.findGreatest_spec (P := P) (hB 0) ⟨0,rfl⟩
    exact ⟨K,N,fun m hm => le_antisymm
      (Nat.le_findGreatest (P := P) (hB m) ⟨m,rfl⟩)
      (hN.ge.trans (high_mono hm))⟩

end PvsNP.Universal.Positive
