import PvsNP.CubeWords
import PvsNP.CubeParity
import PvsNP.ObserverLimit

/-!
# The fixed verifier against state summaries and algebraic tests together

On each length, an observer gets a summary compatible with concatenation.
It can also test arbitrary polynomials over the two-element field. Even
the collection of polynomials may depend on the particular accepted
input to be certified. The only requirement is that equal observations
force the same answer as on that input, including on negative inputs.

Cheap certificates of this form leave a nontrivial collision at that
length. This will apply to vectors of arbitrary finite depth.
-/

namespace PvsNP.Universal.Cube
open PvsNP.Cube FiniteChallenge PairSearch Filter

/-- A finite quotient of words. Both automata and monoid homomorphisms
supply such summaries. -/
def Compatible {T : Type} (key : Word → T) : Prop :=
  ∀ {x y z w : Word}, key x = key y → key z = key w → key (x ++ z) = key (y ++ w)

def bits (m : ℕ) (x : Word) : Point m := fun i => x[i.val]?.getD false

/-- A certificate for the value of an entire observer vector at x.
The probe list may be different at every x. A path of an adaptive
decision tree is one possible source of such a list. -/
def Cheap {α T : Type} (obs : Word → α) (key : Word → T) (B m : ℕ) (x : Word) : Prop :=
  ∃ (r : ℕ) (f : Fin r → Point m → Bool) (d : Fin r → ℕ),
    (∀ i, Degree (f i) (d i)) ∧ 15 * (((∑ i, d i) + 1) * B) + 8 ≤ m ∧
    ∀ y : Word, y.length = m → key x = key y →
      (∀ i, f i (bits m x) = f i (bits m y)) → obs x = obs y

def Budget {α : Type} (obs : Word → α) (m : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (key : Word → T) (B : ℕ),
    Compatible key ∧ Fintype.card T < 2^B ∧
    ∀ x : Word, x.length = m → x ∈ FixedClocks.language fixed → Cheap obs key B m x

private theorem blocks {T : Type} [Fintype T] (key : Word → T)
    (B : ℕ) (hb : Fintype.card T < 2^B) :
    ∃ a b : Word, a.length = B ∧ b.length = B ∧ a ≠ b ∧ key (block a) = key (block b) := by
  have h : Fintype.card T < Fintype.card (Fin B → Bool) := by simpa using hb
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin B → Bool => key (block (List.ofFn x))) h
  exact ⟨_,_,List.length_ofFn,List.length_ofFn,fun e => huv (List.ofFn_injective e),he⟩

private theorem linear {a b : Word} {B n m : ℕ}
    (ha : a.length = B) (hb : b.length = B) (z w : Word) (i : Fin m) :
    Degree (fun x : Point n => bits m (z ++ (left a b x ++ w)) i) 1 := by
  by_cases hz : i.val < z.length
  · apply Degree.one
    exact ⟨z[i.val]?.getD false,fun x => by rw [bits,List.getElem?_append_left hz]⟩
  have h := Nat.le_of_not_gt hz
  by_cases hi : i.val - z.length < 4 * (n * B)
  · obtain ⟨j,g,hg⟩ := coordinate (n := n) ha hb (i.val - z.length) hi
    apply Degree.unary
    refine ⟨j,g, fun x => ?_⟩
    rw [bits,List.getElem?_append_right h,List.getElem?_append_left
      (by rw [length_left ha hb]; exact hi),hg]
    rfl
  · apply Degree.one
    refine ⟨w[i.val - z.length - 4*(n*B)]?.getD false, fun x => ?_⟩
    rw [bits,List.getElem?_append_right h,List.getElem?_append_right
      (by rw [length_left ha hb]; omega),length_left ha hb]


/-- The collision can be chosen with no witness bits. Retaining the
packing condition lets us check the obstruction for the real enumeration. -/
theorem packed_collision {α : Type} {obs : Word → α} {m : ℕ}
    (hm : 8 ≤ m) (h : Budget obs m) :
    ∃ (x y : Word) (t : ℕ), (Padding.pack x t 0).length = m ∧
      (Padding.pack y t 0).length = m ∧
      Padding.pack x t 0 ∈ FixedClocks.language fixed ∧
      Padding.pack y t 0 ∉ FixedClocks.language fixed ∧
      obs (Padding.pack x t 0) = obs (Padding.pack y t 0) := by
  obtain ⟨T,hT,key,B,hc,hs,hobs⟩ := h
  have hB : 0 < B := by
    by_contra! h0
    have : Nonempty T := ⟨key []⟩
    rw [show B = 0 by omega,pow_zero] at hs
    exact (Fintype.card_pos (α := T)).not_ge (by omega)
  obtain ⟨a,b,ha,hb,hab,hkey⟩ := blocks key B hs
  let n := (m-8)/15/B
  have hn : n*B ≤ (m-8)/15 := Nat.div_mul_le_self _ _
  have hn' : n*B*15 ≤ m-8 := (Nat.le_div_iff_mul_le (by decide : 0 < 15)).mp hn
  let t := m - (12*(n*B) + 6)
  have ht : 3 * (n*B)+2 ≤ t := by unfold t; omega
  let tape := fun x : Point n => left a b x ++ right a n
  let W := fun x : Point n => Padding.pack (tape x) t 0
  have len (x : Point n) : (W x).length = m := by
    rw [show W x = Padding.pack (left a b x ++ right a n) t 0 from rfl,
      Padding.length_pack,List.length_append,length_left ha hb,length_right ha]
    unfold t
    omega
  let u : Point n := fun _ => false
  have yes (x : Point n) : W x ∈ FixedClocks.language fixed ↔ x = u := by
    unfold W tape
    rw [fixed,FixedClocks.at_packed]
    exact ⟨fun ⟨w,_,hw⟩ => (accepts ha hb hab x w t ht).mp hw,
      fun hx => ⟨[],le_rfl,(accepts ha hb hab x [] t ht).mpr hx⟩⟩
  have hu := (yes u).mpr rfl
  obtain ⟨r,f,d,hf,hd,cert⟩ := hobs (W u) (len u) hu
  have hd' : ∑ i, d i < n := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 15)).mpr
    change ((∑ i, d i) + 1) * B * 15 ≤ m - 8
    omega
  let z := List.replicate t true ++ [false] ++ List.replicate 0 true ++ [false]
  let g := fun x : Point n => bits m (W x)
  have hg (i : Fin m) : Degree (fun x => g x i) 1 := linear ha hb z (right a n) i
  obtain ⟨v,hvu,he⟩ := PvsNP.Cube.collision
    (fun i x => f i (g x)) d (fun i => (hf i).subst g hg) hd' u
  refine ⟨tape u,tape v,t,len u,len v,hu,mt (yes v).mp hvu,cert (W v) (len v) ?_ he⟩
  have hh := substitute (fun x y => key x = key y) (fun _ => rfl)
    (fun e => e.symm) hc hkey u v
  exact hc (x := z) rfl (hc hh (z := right a n) rfl)

/-- The statement is independent of the enumeration. The summary
and all probes can change with the length. -/
theorem all_depths (k : ℕ) (obs : Word → Fin k → Bool)
    (h : ∃ᶠ m in atTop, Budget obs m) (b : ℕ) :
    ∃ x y : Word, max b k ≤ x.length ∧ x.length < y.length ∧
      x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed ∧ obs x = obs y := by
  classical
  let a := max (max b k) 8
  have plenty (c : ℕ) : ∃ m, c ≤ m ∧ Budget obs m :=
    (h.and_eventually (eventually_ge_atTop c)).exists.imp fun _ e => e.symm
  choose m hm hb using plenty
  let p : ℕ → ℕ := Nat.rec (m a) (fun _ prev => m (prev+1))
  have inc : StrictMono p := strictMono_nat_of_lt_succ fun i => hm (p i+1)
  have bound (i : ℕ) : a ≤ p i := (hm a).trans (inc.monotone (Nat.zero_le i))
  have bud (i : ℕ) : Budget obs (p i) := by
    cases i with
    | zero => exact hb a
    | succ i => exact hb (p i+1)
  have pairs (i : Fin (2^k+1)) := packed_collision
    ((le_max_right (max b k) 8).trans (bound i)) (bud i)
  choose x y t hx hy hx' hy' he using pairs
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => obs (Padding.pack (x i) (t i) 0)) (by simp)
  have aux (i j : Fin (2^k+1)) (lt : i < j)
      (e : obs (Padding.pack (x i) (t i) 0) = obs (Padding.pack (x j) (t j) 0)) :
      ∃ x y : Word, max b k ≤ x.length ∧ x.length < y.length ∧
        x ∈ FixedClocks.language fixed ∧ y ∉ FixedClocks.language fixed ∧ obs x = obs y :=
    ⟨_,_,by rw [hx]; exact (le_max_left _ _).trans (bound i),
      by rw [hx,hy]; exact inc lt,hx' i,hy' j,e.trans (he j)⟩
  rcases lt_or_gt_of_ne hij with lt|lt
  · exact aux i j lt eq
  · exact aux j i lt eq.symm


/-- A certified P observer spoils the budget at every length where
the comparison construction could work, regardless of the summary. -/
theorem budget_limit :
    ∃ K, ∀ k ≥ K, ∀ m ≥ 8, ¬ Budget (profile fixed k) m := by
  obtain ⟨j,hj,_,hj'⟩ := certified_short 0
  refine ⟨j+1,fun k hk m hm h => ?_⟩
  obtain ⟨x,y,t,_,_,hx,hy,he⟩ := packed_collision hm h
  let i : ValidIndex fixed k := ⟨⟨j,hk⟩,hj⟩
  apply hy
  apply (hj' y t 0 le_rfl).mp
  have eq : (scheme fixed).test j (Padding.pack x t 0) =
      (scheme fixed).test j (Padding.pack y t 0) := congrFun he i
  exact eq ▸ (hj' x t 0 le_rfl).mpr hx

end PvsNP.Universal.Cube
