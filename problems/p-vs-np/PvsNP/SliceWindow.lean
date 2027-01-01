import PvsNP.FiniteSlice
import PvsNP.HintCollapse
import PvsNP.ObserverWitness

/-!
# A finite test for the fixed program and long intervals of success

A single successful length per depth would suffice. Conversely, if
separation holds, every fixed depth and suffix exponent succeed on
arbitrarily large intervals [n, p(n)] for every polynomial p.

If every such interval has a failure, use its location as a short
hint. Enlarge the time field of the compiled tape to land exactly there.
All questions of a common length share the same hint and the same
table of observer answers. The witness algorithm can try all of them.
-/

namespace PvsNP.Universal.Slice
open Advice FiniteChallenge PairSearch Padding.Unary

theorem table_inP (k : ℕ) (t : (ValidIndex fixed k → Bool) → Bool) :
    InP {x | t (profile fixed k x) = true} := by
  classical
  have hp : ∀ i : ValidIndex fixed k, InP {x | (scheme fixed).test i.val x = true} :=
    fun i => observers_inP (valid := ProgramSound.ValidAt)
      (fun _ hv => ProgramSound.sound hv) i.val i.property
  apply inP_of_finite_tests _ hp
  intro x hx y he
  have eq : profile fixed k x = profile fixed k y := funext he
  change t (profile fixed k y) = true
  rw [← eq]
  exact hx

theorem bound_of_poly {f : Word → Word} (hf : PolyTime f) :
    ∃ q : Polynomial ℕ, ∀ x : Word, (f x).length ≤ q.eval x.length := by
  obtain ⟨M,p,h⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (pushBound M.tm) * p,fun x => ?_⟩
  simpa only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
    Polynomial.eval_C] using h.length_le x

theorem hints_of_gaps {k d b : ℕ} {p : Polynomial ℕ}
    (h : ∀ n ≥ b, ∃ m, n ≤ m ∧ m ≤ p.eval n ∧ hit k d m = false)
    (L : Lang) (hL : InNP L) : Hints L := by
  classical
  obtain ⟨f,hf,hl,hr⟩ := payload_map hL
  let g := fun w : Word => List.replicate (cut w).1 true ++ timed (f (cut w).2)
  have hg : PolyTime g := extend_poly ((timed_poly.comp hf).comp cut_poly)
  let I := (ValidIndex fixed k → Bool) → Bool
  let D := fun j : I => {w | j (profile fixed k (g w)) = true}
  have hd (j : I) : InP (D j) := Reduces.inP ⟨g,hg,fun _ => Iff.rfl⟩ (table_inP k j)
  obtain ⟨cutoff,hcut⟩ := stable k
  obtain ⟨q,hq⟩ := bound_of_poly hf
  obtain ⟨r,hr'⟩ := bound_of_poly (timed_poly.comp hf)
  let big := r + q^d + Polynomial.C b + Polynomial.C cutoff
  refine ⟨I,inferInstance,D,p.comp big,hd,fun n => ?_⟩
  have large : big.eval n = r.eval n + (q.eval n)^d + b + cutoff := by
    simp [big]
  obtain ⟨m,hm,hb,he⟩ := h (big.eval n) (by omega)
  let z := List.replicate n false
  have hz : z.length = n := List.length_replicate
  let i := m-(timed (f z)).length
  have short (x : Word) (hx : x.length = n) : (f x).length^d ≤ m := by
    have hx' := Nat.pow_le_pow_left (hq x) d
    rw [hx] at hx'
    omega
  have fit (x : Word) (hx : x.length = n) : (timed (f x)).length ≤ m := by
    have hx' : (timed (f x)).length ≤ r.eval x.length := hr' x
    rw [hx] at hx'
    omega
  have equal (x : Word) (hx : x.length = n) :
      word m (f x) = g (block i x) := by
    have hlen : (timed (f x)).length = (timed (f z)).length := by
      rw [timed_length,timed_length,hl x z (hx.trans hz.symm)]
    rw [as_padded (fit x hx),hlen]
    simp only [g,cut_block,i]
  have yes (x : Word) (hx : x.length = n) : label m (f x) = true ↔ x ∈ L := by
    rw [label_iff,equal x hx]
    simpa only [g,cut_block] using hr x i
  let t : I := fun a =>
    decide (∃ y : Word, y.length = n ∧ y ∈ L ∧ profile fixed k (g (block i y)) = a)
  refine ⟨t,i,?_,fun x hx => ?_⟩
  · rw [Polynomial.eval_comp]
    exact (Nat.sub_le _ _).trans hb
  · change t (profile fixed k (g (block i x))) = true ↔ _
    unfold t
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,ha,hey⟩
      by_contra hno
      have hag : Agree k m (word m (f y)) (word m (f x)) := by
        rw [equal y hy,equal x hx]
        exact hcut m (by omega) _ _ hey
      have hh : Pair k d m (f y) (f x) :=
        ⟨hl y x (hy.trans hx.symm),short y hy,fit y hy,(yes y hy).mpr ha,
          (Bool.not_eq_true _).mp (mt (yes x hx).mp hno),hag⟩
      exact Bool.false_ne_true (he.symm.trans ((hit_iff _ _ _).mpr ⟨_,_,hh⟩))
    · exact fun hx' => ⟨x,hx,hx',rfl⟩

theorem long_windows (hne : PNeNP) (k d b : ℕ) (p : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n → hit k d m = true := by
  by_contra! hh
  apply hne
  apply Hints.collapse
  apply hints_of_gaps (k := k) (d := d) (b := b) (p := p)
  intro n hn
  obtain ⟨m,hl,hu,hf⟩ := hh n hn
  exact ⟨m,hl,hu,by simpa using hf⟩

theorem bounded_of_equal (h : P = NP) :
    ∃ K, ∀ k ≥ K, ∀ d m, hit k d m = false := by
  obtain ⟨K,hK⟩ := profile_agrees_inP (p_eq_np_iff.mp h _ fixed_complete.1)
  refine ⟨K,fun k hk d m => (Bool.not_eq_true _).mp fun hc => ?_⟩
  obtain ⟨x,y,_,_,hx,hy,he⟩ := mixed hc
  exact hy ((hK k hk x y he).mp hx)

/-- The depth itself can serve as the suffix exponent. -/
theorem one_length_iff : (∀ k, ∃ m, hit k k m = true) ↔ PNeNP := by
  constructor
  · intro hw he
    obtain ⟨K,hK⟩ := bounded_of_equal he
    obtain ⟨m,hm⟩ := hw K
    exact Bool.false_ne_true ((hK K le_rfl K m).symm.trans hm)
  · intro h k
    obtain ⟨n,_,hn⟩ := long_windows h k k k Polynomial.X
    exact ⟨n,hn n le_rfl (by simp)⟩

theorem windows_of_one (h : ∀ k, ∃ m, hit k k m = true) (k d b : ℕ) (p : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n → hit k d m = true :=
  long_windows (one_length_iff.mp h) k d b p

end PvsNP.Universal.Slice
