import PvsNP.AdviceMenu

/-!
# Executable collisions for one fixed interpreter

At length m, try payloads x and y of the same length s. Both words
start with the same unary time and witness budgets. Only the last s bits
can differ, and s^d must be at most m. For a given k the check allows m
attempts to refute an observer's certification.

Everything in hit is a finite computation. In particular the check uses
the concrete interpreter, without evaluating the classical compiler
which selected the fixed index.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge PairSearch UniformDiagonal Filter

def clock (m s : ℕ) := m - (2*s+2)

def word (m : ℕ) (x : Word) :=
  Padding.pack x (clock m x.length) x.length

def label (m : ℕ) (x : Word) : Bool :=
  (witnesses x.length).any fun w =>
    VerifierCode.accepts Runner.verifier x w (clock m x.length)

def Agree (k m : ℕ) (u v : Word) : Prop :=
  ∀ j : Fin k, (scheme 0).test j u = (scheme 0).test j v ∨
    ∃ t : Fin m, (scheme 0).check j t = false

instance (k m : ℕ) (u v : Word) : Decidable (Agree k m u v) := by
  unfold Agree
  infer_instance

def Pair (k d m : ℕ) (x y : Word) : Prop :=
  x.length = y.length ∧ x.length^d ≤ m ∧ (timed x).length ≤ m ∧
  label m x = true ∧ label m y = false ∧ Agree k m (word m x) (word m y)

instance (k d m : ℕ) (x y : Word) : Decidable (Pair k d m x y) := by
  unfold Pair
  infer_instance

/-- Enumerate only the payload, never all m-bit padded words. -/
def limit (d m : ℕ) : ℕ :=
  Nat.findGreatest (fun s => s^d ≤ m ∧ (s+3)^2+s+s+2 ≤ m) m

def hit (k d m : ℕ) : Bool :=
  (witnesses (limit d m)).any fun x =>
    label m x && (witnesses x.length).any fun y => decide (Pair k d m x y)

theorem timed_length (x : Word) :
    (timed x).length = (x.length+3)^2 + x.length + x.length + 2 :=
  Padding.length_pack _ _ _

theorem hit_iff (k d m : ℕ) : hit k d m = true ↔ ∃ x y, Pair k d m x y := by
  simp only [hit,List.any_eq_true,mem_witnesses,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun ⟨x,_,_,y,_,hp⟩ => ⟨x,y,hp⟩
  · rintro ⟨x,y,hp⟩
    have ht := hp.2.2.1
    rw [timed_length] at ht
    exact ⟨x,Nat.le_findGreatest (by omega) ⟨hp.2.1,ht⟩,hp.2.2.2.1,y,hp.1.ge,hp⟩

theorem label_iff (m : ℕ) (x : Word) :
    label m x = true ↔ word m x ∈ FixedClocks.language fixed := by
  simp only [label,word,fixed,FixedClocks.at_packed,List.any_eq_true,mem_witnesses,
    VerifierCode.accepts_iff]

theorem as_padded {m : ℕ} {x : Word} (h : (timed x).length ≤ m) :
    word m x = List.replicate (m-(timed x).length) true ++ timed x := by
  have eq : clock m x.length = m - (timed x).length + (x.length+3)^2 := by
    rw [timed_length] at h ⊢
    unfold clock
    omega
  rw [word,eq]
  simp only [timed,Padding.pack,List.replicate_add,List.append_assoc]

theorem length_word {m : ℕ} {x : Word} (h : (timed x).length ≤ m) :
    (word m x).length = m := by
  rw [as_padded h,List.length_append,List.length_replicate]
  omega

theorem Agree.sound {k m : ℕ} {u v : Word} (h : Agree k m u v) :
    profile fixed k u = profile fixed k v := by
  funext j
  rcases h j.val with he | ⟨t,ht⟩
  · exact he
  · exact (Bool.false_ne_true (ht.symm.trans (j.property t))).elim

/-- For this finite set of observers, the bounded validity check
eventually recognizes every failure. No effective bound is needed. -/
theorem stable (k : ℕ) :
    ∃ b, ∀ m ≥ b, ∀ u v : Word, profile fixed k u = profile fixed k v → Agree k m u v := by
  have h (j : Fin k) : ∀ᶠ m : ℕ in atTop, Certified (scheme fixed) j ∨
      ∃ t : Fin m, (scheme 0).check j t = false := by
    by_cases hj : Certified (scheme fixed) j
    · exact Eventually.of_forall (fun _ => Or.inl hj)
    · obtain ⟨t,ht⟩ := not_forall.mp hj
      filter_upwards [eventually_gt_atTop t] with m hm
      exact Or.inr ⟨⟨t,hm⟩,(Bool.not_eq_true _).mp ht⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_all.mpr h)
  refine ⟨b,fun m hm u v hprof j => ?_⟩
  exact (hb m hm j).imp_left (fun hc => congrFun hprof ⟨j,hc⟩)

theorem mixed {k d m : ℕ} (h : hit k d m = true) : Mixed fixed k m := by
  obtain ⟨x,y,hxy,_,ht,hx,hy,ha⟩ := (hit_iff _ _ _).mp h
  have ht' : (timed y).length ≤ m := by
    simpa only [timed_length,hxy] using ht
  exact ⟨word m x,word m y,length_word ht,length_word ht',(label_iff _ _).mp hx,
    fun h => Bool.false_ne_true (hy.symm.trans ((label_iff _ _).mpr h)),ha.sound⟩

theorem common_prefix {k d m : ℕ} (h : hit k d m = true) :
    ∃ (z x y : Word), x.length = y.length ∧ x.length^d ≤ m ∧ (z ++ x).length = m ∧
      z ++ x ∈ FixedClocks.language fixed ∧ z ++ y ∉ FixedClocks.language fixed ∧
      profile fixed k (z ++ x) = profile fixed k (z ++ y) := by
  obtain ⟨x,y,hxy,hs,ht,hx,hy,ha⟩ := (hit_iff _ _ _).mp h
  let z := List.replicate (clock m x.length) true ++ [false] ++
    List.replicate x.length true ++ [false]
  have e : word m y = z ++ y := by unfold word; rw [← hxy]; rfl
  refine ⟨z,x,y,hxy,hs,length_word ht,(label_iff _ _).mp hx,?_,?_⟩
  · rw [← e]
    exact fun h => Bool.false_ne_true (hy.symm.trans ((label_iff _ _).mpr h))
  · rw [← e]
    exact ha.sound

end PvsNP.Universal.Slice
