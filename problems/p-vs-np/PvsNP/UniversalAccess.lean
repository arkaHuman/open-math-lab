import PvsNP.UniversalStacks
import PvsNP.UniversalTree

/-!
# Access to simulated stacks by a finite instruction tree

A code identifies a symbol up to the observations made by one program.
The continuation of a read may depend on an observation but cannot
distinguish two symbols given the same code.
-/

namespace PvsNP.Universal.Layout

variable {K : Type} {Γ : K → Type} [DecidableEq K] (L : Layout Γ)

theorem write (k : K) (a : Γ k) :
    ∃ t : Tree, ∀ S : Store Γ, ∀ w,
      t.eval (L.data S w) = L.data (Function.update S k (a :: S k)) w := by
  obtain ⟨s,hs⟩ := L.access k
  refine ⟨.seq s (.seq (pushWord (L.bits k a)) (.action .home)), fun S w => ?_⟩
  obtain ⟨A,B,h,h'⟩ := hs S w
  simp only [Tree.eval,h,eval_pushWord]
  simpa only [segment, List.flatMap_cons, List.map_append, List.append_assoc] using h' (a :: S k)

def remaining (S : Store Γ) (k : K) (remove : Bool) : Store Γ :=
  if remove then Function.update S k (S k).tail else S

theorem read {α : Type} (k : K) (remove : Bool) (f : Option (Γ k) → α)
    (hcong : ∀ a b, L.bits k a = L.bits k b → f (some a) = f (some b)) (cont : α → Tree) :
    ∃ t : Tree, ∀ S : Store Γ, ∀ w,
      t.eval (L.data S w) =
        (cont (f (S k).head?)).eval (L.data (remaining S k remove) w) := by
  classical
  obtain ⟨s,hs⟩ := L.access k
  let R := Set.range (L.bits k)
  let c : R → Word := Subtype.val
  have hi : Function.Injective c := Subtype.val_injective
  have hlen (v : R) : (c v).length = L.width k := by
    obtain ⟨a,ha⟩ := v.property
    exact (congrArg List.length ha.symm).trans (L.length k a)
  let rep (v : R) := Classical.choose v.property
  let finish := fun y : α => Tree.seq (.action .home) (cont y)
  let go := fun v : R => Tree.seq (if remove then Tree.nil else pushWord (c v))
    (finish (f (some (rep v))))
  refine ⟨.seq s (.branch none (finish (f none)) (readCode c (L.width k) go)),
    fun S w => ?_⟩
  obtain ⟨A,B,h,h'⟩ := hs S w
  simp only [Tree.eval,h]
  cases he : S k with
  | nil =>
    have hc := h' []
    rw [← he, Function.update_eq_self, he] at hc
    have hr : remaining S k remove = S := by
      unfold remaining
      rw [he,List.tail_nil]
      have hu : Function.update S k [] = S := by rw [← he, Function.update_eq_self]
      simp [hu]
    rw [hr]
    change (finish (f none)).eval ⟨segment ([].flatMap (L.bits k)) ++ A,B,w⟩ = _
    simp only [finish, Tree.eval, hc, List.head?_nil]
  | cons a as =>
    let v : R := ⟨L.bits k a, a, rfl⟩
    let d : Data := ⟨segment (as.flatMap (L.bits k)) ++ A,B,w⟩
    have heq : segment ((a :: as).flatMap (L.bits k)) ++ A =
        (c v).map some ++ d.left := by
      simp only [c, v, d, segment, List.flatMap_cons, List.map_append, List.append_assoc]
    have ht : top {d with left := (c v).map some ++ d.left} ≠ none := by
      have hp : 0 < (c v).length := (hlen v).symm ▸ L.positive k
      cases ee : c v with
      | nil => rw [ee] at hp; contradiction
      | cons b bs => simp [top]
    have hr : f (some (rep v)) = f (some a) := hcong _ _ (Classical.choose_spec v.property)
    rw [heq]
    change (if top {d with left := (c v).map some ++ d.left} = none then _ else
      (readCode c (L.width k) go).eval {d with left := (c v).map some ++ d.left}) = _
    rw [ite_eq_right ht,eval_readCode c _ go hi hlen v d]
    simp only [go, finish, Tree.eval, hr, List.head?_cons]
    cases remove with
    | true =>
      simp only [ite_true, Tree.eval, remaining, he, List.tail_cons]
      exact congrArg (cont (f (some a))).eval (h' as)
    | false =>
      have hh := h' (a :: as)
      rw [heq] at hh
      have hu : Function.update S k (a :: as) = S := by rw [← he, Function.update_eq_self]
      rw [hu] at hh
      simp only [Bool.false_eq_true, ite_false, eval_pushWord, remaining]
      exact congrArg (cont (f (some a))).eval hh

end PvsNP.Universal.Layout
