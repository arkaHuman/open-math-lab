import PvsNP.TaggedWindow
import PvsNP.ForbiddenPairs

/-!
# Large rectangles of successes for the one program

Fix a depth, a suffix exponent, and any two polynomials. If the
program passes every depth, then on arbitrarily late intervals
[n,p(n)] each length m supplies r(m)+1 different yes words and
r(m)+1 different no words. Every cross pair works. Consequently even
arbitrary lists of polynomially many forbidden partners at each endpoint
cannot cover all successes on these lengths.

Here the tag is only a device for the proof. The conclusions refer
to the ordinary finite test with its original observers.
-/

namespace PvsNP.Universal.Slice
open FiniteChallenge Polynomial

/-- The two sides are indexed separately. Injectivity concerns the
full padded words on which the observers run. -/
def Rectangle (k d m t : ℕ) : Prop :=
  ∃ x y : Fin t → Word,
    Function.Injective (fun i => word m (x i)) ∧
    Function.Injective (fun j => word m (y j)) ∧
    ∀ i j, Pair k d m (x i) (y j)

private theorem inject {m ℓ : ℕ} (a : (Fin ℓ → Bool) → Word) :
    Function.Injective (fun i => word m (tag (List.ofFn i) ++ a i)) := by
  have read (i : Fin ℓ → Bool) :
      readTag (8*ℓ) (word m (tag (List.ofFn i) ++ a i)) = tag (List.ofFn i) := by
    simpa only [tag_length,List.length_ofFn] using readTag_word m (tag (List.ofFn i)) (a i)
  intro i j h
  exact List.ofFn_injective (tag_injective ((read i).symm.trans
    ((congrArg (readTag (8*ℓ)) h).trans (read j))))

theorem rectangle_of_tags {k d m ℓ t : ℕ}
    (h : ∀ v : Word, v.length = ℓ → Tagged k d m (tag v))
    (hc : (m+1) * 2^k * t < 2^ℓ) :
    Rectangle k d m (t+1) := by
  classical
  let I := Fin ℓ → Bool
  choose a b hp using fun i : I => h (List.ofFn i) List.length_ofFn
  let x := fun i : I => tag (List.ofFn i) ++ a i
  let y := fun i : I => tag (List.ofFn i) ++ b i
  have len (i : I) : (x i).length < m+1 := by
    have ht : (timed (x i)).length ≤ m := (hp i).2.2.1
    rw [timed_length] at ht
    omega
  let C := Fin (m+1) × (Fin k → Bool)
  let c : I → C := fun i : I => (⟨(x i).length,len i⟩, fun j : Fin k => (scheme 0).test j (word m (x i)))
  have hlt : Fintype.card C * t < Fintype.card I := by
    simpa only [C,I,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool] using hc
  obtain ⟨v,hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c hlt
  let S := Finset.univ.filter fun i : I => c i = v
  have hS : t+1 ≤ Fintype.card S := by rw [Fintype.card_coe]; exact hv
  let e := (Fintype.equivFin S).symm.toEmbedding
  let g : Fin (t+1) → I := fun i => (e (Fin.castLE hS i)).val
  have hg : Function.Injective g := fun _ _ he =>
    Fin.ext (congrArg (@Fin.val (Fintype.card S)) (e.injective (Subtype.ext he)))
  have same (i : Fin (t+1)) : c (g i) = v :=
    (Finset.mem_filter.mp (e (Fin.castLE hS i)).property).2
  refine ⟨x ∘ g,y ∘ g,(inject a).comp hg,(inject b).comp hg,fun i j => ?_⟩
  have he := (same i).trans (same j).symm
  have hlen : (x (g i)).length = (x (g j)).length := congrArg (fun z : C => z.1.val) he
  obtain ⟨_,hs,ht,hx,_,_⟩ := hp (g i)
  obtain ⟨hl,_,_,_,hy,ha⟩ := hp (g j)
  refine ⟨hlen.trans hl,hs,ht,hx,hy,fun u => ?_⟩
  exact (ha u).imp_left fun eq => (congrArg (fun z : C => z.2 u) he).trans eq

theorem rectangle_windows (hne : PNeNP) (k d b : ℕ) (p r : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n → Rectangle k d m (r.eval m + 1) := by
  let q := (X+1) * C (2^k) * r
  obtain ⟨n,hn,hw⟩ := tagged_windows hne k d b p q
  refine ⟨n,hn,fun m hm hp => rectangle_of_tags (hw m hm hp) ?_⟩
  simpa only [q,eval_mul,eval_C,eval_add,eval_one,eval_X] using many_tags q m

/-- No efficiency, regularity or consistency across lengths is
required from the two lists of forbidden partners. -/
def Escape (k d m r : ℕ) : Prop :=
  ∀ F G : Word → Finset Word, (∀ x, (F x).card ≤ r) → (∀ y, (G y).card ≤ r) →
    ∃ x y, Pair k d m x y ∧ word m y ∉ F (word m x) ∧ word m x ∉ G (word m y)

theorem escape_of_rectangle {k d m t r : ℕ} (h : Rectangle k d m t)
    (ht : 2*r+1 < t) : Escape k d m r := by
  obtain ⟨x,y,hx,hy,hp⟩ := h
  intro F G hF hG
  obtain ⟨i,j,_,hf,hg⟩ := avoiding_cross _ _ (fun _ : Fin t => ()) F G hx hy hF hG
    (by simpa using ht)
  exact ⟨_,_,hp i j,hf,hg⟩

theorem escape_windows (hne : PNeNP) (k d b : ℕ) (p r : Polynomial ℕ) :
    ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n → Escape k d m (r.eval m) := by
  obtain ⟨n,hn,hw⟩ := rectangle_windows hne k d b p (2*r+1)
  refine ⟨n,hn,fun m hm hp => escape_of_rectangle (hw m hm hp) ?_⟩
  simp

/-- The strong list conclusion and the original fixed-program
question are equivalent, including the quantifier order. -/
theorem fixed_escape_iff :
    (∀ k, Solved fixed k) ↔
    ∀ (k d b : ℕ) (p r : Polynomial ℕ), ∃ n ≥ b, ∀ m, n ≤ m → m ≤ p.eval n →
      Escape k d m (r.eval m) := by
  refine ⟨fun hs => escape_windows (every_depth_iff.mp hs),fun h => fixed_iff.mpr ?_⟩
  intro k
  obtain ⟨n,_,hn⟩ := h k k 0 X 0
  obtain ⟨x,y,hp,_,_⟩ := hn n le_rfl (by simp) (fun _ => ∅) (fun _ => ∅)
    (fun _ => by simp) (fun _ => by simp)
  exact ⟨n,(hit_iff _ _ _).mpr ⟨x,y,hp⟩⟩

end PvsNP.Universal.Slice
