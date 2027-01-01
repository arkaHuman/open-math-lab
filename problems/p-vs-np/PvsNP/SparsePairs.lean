import PvsNP.Buckets
import PvsNP.InfiniteCell
import PvsNP.PairCriterion

/-!
# A single sparse collection of tests for P versus NP

Reserve at most one word at each length. Reservation j is served on
each unbounded test in a computable list. Include all finite patterns of
deterministic answers together with each candidate's answer in that list.
This lets a task use two private reservations for opposite answers.

Every nontrivial pair uses two lengths used nowhere else among the
nontrivial pairs. The reservation bit gives a decidable target on those
words. It is outside NP and coNP. All P predictors score exactly half on
each sufficiently late nontrivial pair. P ≠ NP holds iff some NP predictor
is perfect on infinitely many of those pairs.
-/

namespace PvsNP.SparsePairs

open UniformDiagonal ProgramSound PairSearch Filter

abbrev Request := ℕ × Bool × Word × List ℕ

def accepts (r : Request) (x : Word) : Bool :=
  (challenges r.1 x == r.2.1) &&
    r.2.2.2.all (fun j => dispatch testD j x == dispatch testD j r.2.2.1)

def tests : ℕ → Word → Bool := dispatch accepts

def tag (k i : ℕ) (v : Bool) : ℕ := Nat.pair (Nat.pair k i) v.toNat

def slot (x : Word) : Option ℕ := Buckets.bucket tests x

def bit (x : Word) : Bool :=
  match slot x with
  | none => false
  | some j => j.unpair.2 == 1

def sample : Lang := {x | (slot x).isSome = true}

def target : Lang := {x | bit x = true}

theorem at_most_one {x y : Word} (hx : x ∈ sample) (hy : y ∈ sample)
    (he : x.length = y.length) : x = y := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hy
  exact Buckets.unique hi hj he

theorem target_subset : target ⊆ sample := by
  intro x hx
  change bit x = true at hx
  change (slot x).isSome = true
  unfold bit at hx
  cases e : slot x <;> simp_all

def allowed (k i : ℕ) (x y : Word) : Bool :=
  (slot x == some (tag k i true)) && (slot y == some (tag k i false))

def search : Scheme := {setup ValidAt with allowed := allowed}

def inputs := pair search

/-- A failed search produces two copies of the empty word. -/
def Active (n : ℕ) := (inputs n).1 ≠ (inputs n).2

def Predicts (L : Lang) (n : ℕ) :=
  (inputs n).1 ∈ L ∧ (inputs n).2 ∉ L

def Matches (L : Lang) (n : ℕ) : Prop :=
  ((inputs n).1 ∈ L ↔ (inputs n).1 ∈ target) ∧
  ((inputs n).2 ∈ L ↔ (inputs n).2 ∈ target)

theorem observers : ∀ j, Certified search j → InP {x | search.test j x = true} :=
  observers_inP (valid := ValidAt) (fun _ ht => sound ht)

theorem same {L : Lang} (h : InP L) :
    ∀ᶠ n in atTop, ((inputs n).1 ∈ L ↔ (inputs n).2 ∈ L) := by
  obtain ⟨d, rfl, hd⟩ := complete h
  have hc : Certified search (Encodable.encode d) :=
    (certified_iff ValidAt _).mpr ⟨d, Encodable.encodek d, hd⟩
  filter_upwards [eventually_equal hc] with n hn
  change dispatch testD _ (inputs n).1 = dispatch testD _ (inputs n).2 at hn
  rw [dispatch_encode, dispatch_encode] at hn
  exact iff_of_eq (congrArg (· = true) hn)

variable {L : Lang} {i k : ℕ}

/-- For any finite depth k and either answer v, find a word in a
specified cell, with the requested answer, on its own reserved length. -/
theorem reserved {z : Word}
    (hi : ∀ x, challenges i x = true ↔ x ∈ L) (v : Bool)
    (hz : ∀ b : ℕ, ∃ x : Word, b ≤ x.length ∧ (x ∈ L ↔ v = true) ∧
      ∀ j < k, Certified search j → search.test j x = search.test j z) :
    ∃ x, challenges i x = v ∧ slot x = some (tag k i v) ∧
      ∀ j < k, Certified search j → search.test j x = search.test j z := by
  classical
  let S := (Finset.range k).filter (Certified search)
  let req : Request := (i, v, z, S.toList)
  have e (x : Word) : tests (Encodable.encode req) x = true ↔
      challenges i x = v ∧ ∀ j < k, Certified search j → search.test j x = search.test j z := by
    rw [tests, dispatch_encode]
    simp [req, accepts, S, search, setup]
    intro _
    exact ⟨fun h j hj hc => h j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc⟩),
      fun h j hj => h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2⟩
  have h : ∀ b : ℕ, ∃ x : Word, b ≤ x.length ∧ tests (Encodable.encode req) x = true := by
    intro b
    obtain ⟨x, hb, hx, he⟩ := hz b
    exact ⟨x, hb, (e x).mpr ⟨Bool.eq_iff_iff.mpr ((hi x).trans hx), he⟩⟩
  obtain ⟨x, hx, hs⟩ := Buckets.hits h (tag k i v)
  exact ⟨x, ((e x).mp hx).1, hs, ((e x).mp hx).2⟩

theorem witnesses_at_depth (h : ¬ InP L) (hi : ∀ x, challenges i x = true ↔ x ∈ L) :
    ∀ k : ℕ, ∃ x y, search.candidate i x = true ∧ search.candidate i y = false ∧
      search.allowed k i x y = true ∧
      ∀ j < k, Certified search j → search.test j x = search.test j y := by
    intro k
    obtain ⟨z, hz⟩ := infinite_cell h observers k
    obtain ⟨x, hx, sx, ex⟩ := reserved hi true (fun b => hz b true)
    obtain ⟨y, hy, sy, ey⟩ := reserved hi false (fun b => hz b false)
    refine ⟨x, y, hx, hy, ?_, fun j hj hc => (ex j hj hc).trans (ey j hj hc).symm⟩
    change allowed _ _ _ _ = _
    simp [allowed, sx, sy]

theorem predicts_frequently (h : ¬ InP L) (hi : ∀ x, challenges i x = true ↔ x ∈ L) :
    ∃ᶠ n in atTop, Predicts L n := by
  apply (frequently_opposite (witnesses_at_depth h hi)).mono
  exact fun _ hh => ⟨(hi _).mp hh.1, fun hy => Bool.false_ne_true (hh.2.symm.trans ((hi _).mpr hy))⟩

def endpoint (n : ℕ) (v : Bool) := if v then (inputs n).1 else (inputs n).2

theorem live {n : ℕ} (hn : Active n) :
    First search n.unpair.1.unpair.1 n.unpair.1.unpair.2 n.unpair.2 := by
  by_contra hf
  exact hn (by simp [inputs, pair, PairSearch.emit, hf])

theorem endpoint_slot {n : ℕ} (hn : Active n) (v : Bool) :
    slot (endpoint n v) = some (Nat.pair n.unpair.1 v.toNat) := by
  have h := live hn
  have ha := h.1.2.2.2.1
  change allowed _ _ _ _ = true at ha
  simp only [allowed, Bool.and_eq_true, beq_iff_eq, tag, Nat.pair_unpair] at ha
  cases v <;> simp [endpoint, inputs, pair, PairSearch.emit, h, ha]

theorem endpoint_mem {n : ℕ} (hn : Active n) (v : Bool) : endpoint n v ∈ sample := by
  simp [sample, endpoint_slot hn]

/-- No two different active endpoints have the same length, even when
they belong to different tasks. -/
theorem fresh {n m : ℕ} (hn : Active n) (hm : Active m) (v w : Bool)
    (he : (endpoint n v).length = (endpoint m w).length) : n = m ∧ v = w := by
  have heq := at_most_one (endpoint_mem hn v) (endpoint_mem hm w) he
  have ht := endpoint_slot hn v
  rw [heq, endpoint_slot hm w, Option.some.injEq, Nat.pair_eq_pair] at ht
  have hm' := live hm
  rw [ht.1] at hm'
  have er := first_unique (live hn) hm'
  have e : n = m := by
    calc
      _ = Nat.pair n.unpair.1 n.unpair.2 := (Nat.pair_unpair n).symm
      _ = Nat.pair m.unpair.1 m.unpair.2 := by rw [ht.1, er]
      _ = _ := Nat.pair_unpair m
  exact ⟨e, by cases v <;> cases w <;> simp_all⟩

theorem labeled {n : ℕ} (hn : Active n) : Predicts target n := by
  have hl (v : Bool) : bit (endpoint n v) = v := by
    rw [bit, endpoint_slot hn v]
    cases v <;> simp
  exact ⟨hl true, fun he => Bool.false_ne_true ((hl false).symm.trans he)⟩

theorem active_of_predicts {n : ℕ} (h : Predicts L n) : Active n :=
  fun he => h.2 (he ▸ h.1)

theorem perfect_iff (L : Lang) (n : ℕ) : Active n ∧ Matches L n ↔ Predicts L n := by
  constructor
  · rintro ⟨hn, h1, h2⟩
    exact ⟨h1.mpr (labeled hn).1, mt h2.mp (labeled hn).2⟩
  · intro h
    have ha := active_of_predicts h
    exact ⟨ha, iff_of_true h.1 (labeled ha).1, iff_of_false h.2 (labeled ha).2⟩

theorem active_often : ∃ᶠ n in atTop, Active n :=
  (predicts_frequently (i := 0) det_not_inP (fun _ => Iff.rfl)).mono
    fun _ h => active_of_predicts h

private theorem half_logic {p q a b : Prop} (he : p ↔ q) (h1 : a) (h2 : ¬ b) :
    (p ↔ a) ↔ ¬ (q ↔ b) := by tauto

theorem p_half (h : InP L) :
    ∀ᶠ n in atTop, Active n →
      (((inputs n).1 ∈ L ↔ (inputs n).1 ∈ target) ↔
        ¬ ((inputs n).2 ∈ L ↔ (inputs n).2 ∈ target)) := by
  filter_upwards [same h] with n he
  intro hn
  obtain ⟨h1, h2⟩ := labeled hn
  exact half_logic he h1 h2

/-- One fixed NP language must get both labels right infinitely often.
For a P language an active pair eventually always gives exactly one hit. -/
theorem perfect_often_iff (h : InNP L) :
    (∃ᶠ n in atTop, Active n ∧ Matches L n) ↔ ¬ InP L := by
  constructor
  · intro hf hp
    obtain ⟨n, hpair, he⟩ := (hf.and_eventually (same hp)).exists
    have hh := (perfect_iff L n).mp hpair
    exact hh.2 (he.mp hh.1)
  · intro hnp
    obtain ⟨i, hi⟩ := covers_NP ValidAt h
    exact (predicts_frequently (i := i) hnp hi).mono fun n hn => (perfect_iff L n).mpr hn

theorem separation_iff : PNeNP ↔ ∃ L, InNP L ∧ ∃ᶠ n in atTop, Active n ∧ Matches L n := by
  rw [pNeNP_iff]
  exact ⟨fun ⟨L, h, hn⟩ => ⟨L, h, (perfect_often_iff h).mpr hn⟩,
    fun ⟨L, h, hd⟩ => ⟨L, h, (perfect_often_iff h).mp hd⟩⟩

/-- The target splits every infinite NP or coNP language. The finite
pattern of deterministic answers can be empty for this part. -/
theorem every_slot_type (h : L ∈ NP ∪ coNP) (hu : ∀ b : ℕ, ∃ x ∈ L, b ≤ List.length x)
    (b t : ℕ) : ∃ x ∈ L, b ≤ List.length x ∧ slot x = some (Nat.pair b t) := by
  obtain ⟨i, hi⟩ := covers_signed h
  let req : Request := (i, true, [], [])
  have e (x : Word) : tests (Encodable.encode req) x = true ↔ x ∈ L := by
    rw [tests, dispatch_encode]
    simpa [req, accepts] using hi x
  have hall : ∀ m : ℕ, ∃ x : Word, m ≤ x.length ∧ tests (Encodable.encode req) x = true := by
    intro m
    obtain ⟨x, hx, hm⟩ := hu m
    exact ⟨x, hm, (e x).mpr hx⟩
  obtain ⟨x, hx, ht, hs⟩ := Buckets.hits_bound hall (Nat.pair b t)
  exact ⟨x, (e x).mp ht, (Nat.left_le_pair _ _).trans ((Nat.right_le_pair _ _).trans hx), hs⟩

theorem both_labels (h : L ∈ NP ∪ coNP) (hu : ∀ b : ℕ, ∃ x ∈ L, b ≤ List.length x)
    (b : ℕ) (v : Bool) : ∃ x ∈ L, b ≤ List.length x ∧ x ∈ sample ∧ bit x = v := by
  obtain ⟨x, hx, hb, he⟩ := every_slot_type h hu b v.toNat
  refine ⟨x, hx, hb, by simp [sample, he], ?_⟩
  rw [bit, he]
  cases v <;> simp

theorem many_targets (b : ℕ) (v : Bool) : ∃ x : Word, b ≤ x.length ∧ bit x = v := by
  obtain ⟨x, _, hx, _, he⟩ := both_labels (L := Set.univ) (Or.inl inNP_univ)
    (fun m => ⟨List.replicate m false, trivial, le_of_eq List.length_replicate.symm⟩) b v
  exact ⟨x, hx, he⟩

theorem target_outside : target ∉ NP ∪ coNP := by
  intro h
  have hu : ∀ b : ℕ, ∃ x ∈ target, b ≤ List.length x := by
    intro b
    obtain ⟨x, hx, he⟩ := many_targets b true
    exact ⟨x, he, hx⟩
  obtain ⟨x, hx, _, _, he⟩ := both_labels h hu 0 false
  exact Bool.false_ne_true (he.symm.trans hx)

/-- Even though the sample has at most one word per length, matching an
NP language on its tail by one fixed P language puts the NP language in P. -/
theorem agreement_on_sample_iff (h : InNP L) : InP L ↔
    ∃ A : Lang, InP A ∧ ∃ b, ∀ x ∈ sample, b ≤ List.length x → (x ∈ L ↔ x ∈ A) := by
  constructor
  · exact fun hp => ⟨L, hp, 0, fun _ _ _ => Iff.rfl⟩
  · rintro ⟨A, ha, b, he⟩
    by_contra hnp
    have high (v : Bool) : ∀ᶠ n in atTop, Active n → b ≤ (endpoint n v).length := by
      have hs (d : Fin b) : ∀ᶠ n in atTop, Active n → (endpoint n v).length ≠ d.val := by
        by_cases hex : ∃ m, Active m ∧ (endpoint m v).length = d.val
        · obtain ⟨m, hm, hmd⟩ := hex
          filter_upwards [eventually_gt_atTop m] with n hn
          exact fun hn' heq => hn.ne (fresh hm hn' v v (hmd.trans heq.symm)).1
        · exact Eventually.of_forall fun n hn hn' => hex ⟨n, hn, hn'⟩
      filter_upwards [eventually_all.mpr hs] with n hn
      exact fun ha' => le_of_not_gt fun hlt => hn ⟨_, hlt⟩ ha' rfl
    have hf := (perfect_often_iff h).mpr hnp
    obtain ⟨n, hp, hs, ht, hf'⟩ := (hf.and_eventually
      ((same ha).and ((high true).and (high false)))).exists
    have hx := he _ (endpoint_mem hp.1 true) (ht hp.1)
    have hy := he _ (endpoint_mem hp.1 false) (hf' hp.1)
    have hit := (perfect_iff L n).mp hp
    exact hit.2 (hy.mpr (hs.mp (hx.mp hit.1)))

end PvsNP.SparsePairs
