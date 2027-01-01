import PvsNP.FiniteChallenge

/-!
# Finite challenges against observers that use bounded prefixes

For each finite family, take the maximum of the prefix lengths required
by the certified members. A pair of opposite answers with a sufficiently
long common prefix then satisfies the finite challenge.
-/

namespace PvsNP.FiniteChallenge

open PairSearch ProgramSound UniformDiagonal Filter

def PrefixPairs (e : ℕ) : Prop :=
  ∀ N : ℕ, ∃ x y : Word, N ≤ x.length ∧ x.length < y.length ∧ x.take N = y.take N ∧
    x ∈ FixedClocks.language e ∧ y ∉ FixedClocks.language e

theorem solved_of_visible {e k : ℕ} (h : PrefixPairs e)
    (hv : ∀ j < k, Certified (scheme e) j →
      ∃ n, Visible {x | (scheme e).test j x = true} n) : Solved e k := by
  have hcut (j : Fin k) : ∀ᶠ N in atTop, Certified (scheme e) j →
      Visible {x | (scheme e).test j x = true} N := by
    by_cases hc : Certified (scheme e) j
    · obtain ⟨n, hn⟩ := hv _ j.isLt hc
      exact (eventually_ge_atTop n).mono fun _ hN _ => hn.mono hN
    · exact Eventually.of_forall fun _ h' => absurd h' hc
  obtain ⟨N, hN, ht⟩ := ((eventually_ge_atTop k).and (eventually_all.mpr hcut)).exists
  obtain ⟨x, y, hx, hy, hxy, ha, hb⟩ := h N
  have h₁ : (scheme e).candidate 0 x = true := ha
  have h₂ : (scheme e).candidate 0 y = false := (Bool.not_eq_true _).mp hb
  have he : ∀ j < k, Certified (scheme e) j → (scheme e).test j x = (scheme e).test j y := by
    intro j hj hc
    have hu := ht ⟨j,hj⟩ hc
    apply Bool.eq_iff_iff.mpr
    exact (hu x).trans (hxy ▸ (hu y).symm)
  obtain ⟨r,hr⟩ := exists_first (Nat.zero_le k) h₁ h₂
    (decide_eq_true ⟨hN.trans hx,hy⟩) he
  exact ⟨r,decide_eq_true hr.1⟩

/-- Certification and the observer test do not depend on the candidate. -/
def BeyondPrefixes (j : ℕ) : Prop :=
  Certified (scheme 0) j ∧ ¬ ∃ n, Visible {x | (scheme 0).test j x = true} n

private theorem exists_beyond : ∃ j, BeyondPrefixes j := by
  let L : Lang := {x | strip x = []}
  have hempty : Visible {([] : Word)} 1 := by
    intro x
    cases x <;> simp
  obtain ⟨M,hM⟩ := hempty.oneStep
  have hp : InP L := Reduces.inP ⟨strip, polyTime_strip, fun _ => Iff.rfl⟩ ⟨M,1,hM⟩
  obtain ⟨d, hd, hv⟩ := ProgramSound.complete hp
  refine ⟨Encodable.encode d,
    (certified_iff ValidAt _).mpr ⟨d,Encodable.encodek d,hv⟩, ?_⟩
  have he : {x | (scheme 0).test (Encodable.encode d) x = true} = L := by
    rw [← hd]
    ext x
    exact iff_of_eq (congrArg (· = true) (dispatch_encode testD d x))
  rw [he]
  rintro ⟨n, hn⟩
  have htake (x : Word) : (header n x).take n = List.replicate n false := by
    rw [header, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have h₁ := hn (header n [])
  have h₂ := hn (header n [true])
  rw [htake] at h₁ h₂
  have he := h₁.trans h₂.symm
  simp [L] at he

open scoped Classical in
noncomputable def firstBeyond : ℕ := Nat.find exists_beyond

theorem beyond_first : BeyondPrefixes firstBeyond := by
  classical
  exact Nat.find_spec exists_beyond

theorem solved_through_first {e k : ℕ} (h : PrefixPairs e) (hk : k ≤ firstBeyond) :
    Solved e k := by
  classical
  apply solved_of_visible h
  intro j hj hc
  by_contra hu
  exact Nat.find_min exists_beyond (hj.trans_le hk) ⟨hc, hu⟩

/-! ## A numerical lower bound for this enumeration

The automatically derived code of a program has one constructor tag
and eight fields. Each requires a nonempty node of the derived code tree.
The lower bound below concerns indices in this particular enumeration.
It does not give a running-time bound or a count of distinct observers.
-/

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  have h₁ : StrictMono fun i => Nat.pair i b := fun _ _ hij => Nat.pair_lt_pair_left b hij
  have h₂ : StrictMono (Nat.pair c) := fun _ _ hij => Nat.pair_lt_pair_right c hij
  exact (h₁.monotone h).trans (h₂.monotone h')

private theorem decode_bound {α β : Type} (e : α ≃ ℕ)
    (f : α → Option β) (n : ℕ) (b : β) (h : (some (e.symm n)).bind f = some b)
    (m : ℕ) (hf : ∀ a, f a = some b → m ≤ e a) : m ≤ n := by
  simpa using hf _ h

private def minCode : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.pair 1 (minCode n)

private theorem program_bound (j : ℕ) (d : Program) (h : Encodable.decode j = some d) :
    minCode 9 ≤ j := by
  unfold Encodable.decode at h
  simp only [instEncodableProgram, Encodable.ofLeftInjection] at h
  refine decode_bound _ _ j d h _ ?_
  intro s hs
  cases s with
  | nat => contradiction
  | cons tag s =>
    cases tag with
    | cons => contradiction
    | nat t =>
      cases t with
      | succ => contradiction
      | zero =>
        change Nat.pair 1 (minCode 8) ≤ Nat.pair 1 (Encodable.encode s)
        refine pair_mono le_rfl ?_
        iterate 8
          cases s
          · contradiction
          rename_i a s
          rw [minCode]
          change _ ≤ Nat.pair (Encodable.encode a + 1) (Encodable.encode s)
          refine pair_mono (Nat.succ_pos _) ?_
          cases a
          case cons => contradiction
        exact Nat.zero_le _

private def zeroProgram : Program :=
  ⟨[],0,0,0,0,0,((false,[]),(false,[])),((false,[]),(false,[]))⟩

private theorem zero_index : Encodable.encode zeroProgram = minCode 9 := by rfl

private theorem zero_test (x : Word) (c : Clock) : testD (zeroProgram,c) x = false := by
  unfold testD Program.accepts
  cases ticks c x.length with
  | zero => rfl
  | succ n =>
    cases n <;> cases x with
    | nil => rfl
    | cons b x => cases b <;> rfl

/-- The first index at which a program other than the all-zero one
could occur, allowing arbitrary clocks for the zero program. -/
def prefixBound : ℕ := Nat.pair (minCode 9 + 1) 0

theorem prefixBound_large : 10^181 < prefixBound := by decide

theorem small_test_false {j : ℕ} (hj : j < prefixBound) (x : Word) :
    (scheme 0).test j x = false := by
  change dispatch testD j x = false
  unfold dispatch
  cases he : Encodable.decode (α := DCode) j with
  | none => rfl
  | some d =>
    obtain ⟨p,c⟩ := d
    rw [Encodable.decode_prod_val] at he
    obtain ⟨u, hu, hm⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨v, _, hh⟩ := Option.map_eq_some_iff.mp hm
    cases hh
    have hi : j.unpair.1 = minCode 9 := by
      refine le_antisymm ?_ (program_bound _ _ hu)
      by_contra! h
      exact not_le.mpr hj ((pair_mono h (Nat.zero_le _)).trans (Nat.pair_unpair j).le)
    rw [hi, ← zero_index, Encodable.encodek] at hu
    cases Option.some.inj hu
    exact zero_test _ _

theorem prefixBound_le_first : prefixBound ≤ firstBeyond := by
  by_contra! h
  apply beyond_first.2
  refine ⟨0, fun x => ?_⟩
  exact iff_of_eq (congrArg (· = true)
    ((small_test_false h x).trans (small_test_false h _).symm))

theorem solved_of_small {e k : ℕ} (h : PrefixPairs e) (hk : k ≤ prefixBound) : Solved e k :=
  solved_through_first h (hk.trans prefixBound_le_first)

end PvsNP.FiniteChallenge
