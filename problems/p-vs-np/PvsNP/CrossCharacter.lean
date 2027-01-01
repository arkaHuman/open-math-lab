import PvsNP.CrossChallenge

/-!
# Which Boolean tests satisfy the crossing rule?

At a fixed length, if changing the first bit ever changes the answer,
the crossing rule forces the same behavior on every tail. Otherwise we
may remove the first bit and apply the argument to the shorter inputs.
The chosen position may be outside the word for a constant slice.
-/

namespace PvsNP.Universal.Slice

private theorem bool_unique {a b c : Bool} (ha : a ≠ b) (hc : c ≠ b) : c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem split_head {n : ℕ} (x : Word) (h : x.length = n+1) :
    ∃ b : Bool, ∃ z : Word, x = b :: z ∧ z.length = n := by
  cases x with
  | nil => simp at h
  | cons b z => exact ⟨b, z, rfl, Nat.succ.inj h⟩

private theorem one_bit (f : Word → Bool) (h : Crosses f) (n : ℕ) :
    ∃ i : ℕ, ∀ x y : Word, x.length = n → y.length = n → x[i]? = y[i]? → f x = f y := by
  induction n generalizing f with
  | zero =>
    refine ⟨0, fun x y hx hy _ => ?_⟩
    rw [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hy]
  | succ n ih =>
    by_cases hs : ∃ z : Word, z.length = n ∧ f (false::z) ≠ f (true::z)
    · obtain ⟨z, hz, hd⟩ := hs
      have fix (b : Bool) (x : Word) (hx : x.length = n) : f (b::x) = f (b::z) := by
        have hb : f (b::z) ≠ f ((!b)::z) := by cases b; exact hd; exact hd.symm
        apply bool_unique hb
        intro he
        have eq : f (b::x) = f (b::z) :=
          h [b] [!b] x z rfl (hx.trans hz.symm) he
        exact hb (eq.symm.trans he)
      refine ⟨0, fun x y hx0 hy0 he => ?_⟩
      obtain ⟨b, x, rfl, hx⟩ := split_head x hx0
      obtain ⟨c, y, rfl, hy⟩ := split_head y hy0
      have hbc : b = c := Option.some.inj he
      subst c
      exact (fix b x hx).trans (fix b y hy).symm
    · have fix (b : Bool) (x : Word) (hx : x.length = n) : f (b::x) = f (false::x) := by
        cases b
        · rfl
        · exact Eq.symm (by by_contra hd; exact hs ⟨x,hx,hd⟩)
      have hc : Crosses (fun x => f (false::x)) :=
        fun u v x y hu hx he => h (false::u) (false::v) x y (congrArg Nat.succ hu) hx he
      obtain ⟨i, hi⟩ := ih _ hc
      refine ⟨i+1, fun x y hx0 hy0 he => ?_⟩
      obtain ⟨b, x, rfl, hx⟩ := split_head x hx0
      obtain ⟨c, y, rfl, hy⟩ := split_head y hy0
      exact (fix b x hx).trans ((hi x y hx hy he).trans (fix c y hy).symm)

/-- A test satisfies the crossing rule exactly when at every length it
depends on at most one input bit. The position may change with length. -/
theorem cross_iff (f : Word → Bool) :
    Crosses f ↔ ∀ n : ℕ, ∃ i : ℕ, ∀ x y : Word,
      x.length = n → y.length = n → x[i]? = y[i]? → f x = f y := by
  refine ⟨one_bit f, ?_⟩
  intro h u v x y hu hx he
  obtain ⟨i, hi⟩ := h (u.length + x.length)
  have hy : (u ++ y).length = u.length + x.length := by rw [List.length_append, hx]
  by_cases e : i < u.length
  · exact hi _ _ List.length_append hy (by rw [List.getElem?_append_left e,
      List.getElem?_append_left e])
  · refine he.trans (hi _ _ (by rw [List.length_append, hu, hx]) hy ?_)
    rw [List.getElem?_append_right (by omega : v.length ≤ i),
      List.getElem?_append_right (by omega : u.length ≤ i), hu]

end PvsNP.Universal.Slice

#print axioms PvsNP.Universal.Slice.cross_iff
