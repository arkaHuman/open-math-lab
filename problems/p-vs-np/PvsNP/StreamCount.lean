import PvsNP.ObserverCost

/-!
# Counting delayed outputs of a one-pass witness generator

The first part of the input depends on y, the second part on x. The
first 2n output bits must be x followed by y. A procedure may emit
arbitrary prefixes and retain one of S states at the boundary.

If it has already emitted n bits, y and the procedure index determine
x. Otherwise the state, x, the index and the exact number of emitted
bits determine y. A union of too few such procedures misses a pair.
-/

namespace PvsNP.Universal.Stream

private theorem earlier {n : ℕ} (x y : Bits n) (u v : Word)
    (h : (u ++ v).take (2*n) = List.ofFn x ++ List.ofFn y) (hu : n ≤ u.length) :
    u.take n = List.ofFn x := by
  have a := congrArg (List.take n) h
  rw [List.take_take,min_eq_left (by omega : n ≤ 2*n),
    List.take_append_of_le_length hu,List.take_append_of_le_length (by simp),
    List.take_of_length_le (show (List.ofFn x).length ≤ n by simp)] at a
  exact a

private theorem later {n : ℕ} (x y : Bits n) (u v : Word)
    (h : (u ++ v).take (2*n) = List.ofFn x ++ List.ofFn y) (hu : u.length < n) :
    (v.drop (n-u.length)).take n = List.ofFn y := by
  have a := congrArg (List.drop n) h
  rw [List.drop_take,show 2*n-n=n by omega,List.drop_append,
    List.drop_eq_nil_of_le hu.le,List.nil_append,List.drop_append,
    List.drop_eq_nil_of_le (show (List.ofFn x).length ≤ n by simp),List.length_ofFn,Nat.sub_self,List.drop_zero,
    List.nil_append] at a
  exact a

theorem count {I S : Type} [Fintype I] [Fintype S] {n : ℕ}
    (emit : I → Bits n → Word) (save : I → Bits n → S) (finish : I → S → Bits n → Word)
    (cover : ∀ x y : Bits n, ∃ i : I,
      (emit i y ++ finish i (save i y) x).take (2*n) = List.ofFn x ++ List.ofFn y) :
    2^n ≤ Fintype.card I * (1 + n * Fintype.card S) := by
  classical
  let readBack : Word → Bits n := Function.invFun (List.ofFn : Bits n → Word)
  have read (x : Bits n) : readBack (List.ofFn x) = x :=
    Function.leftInverse_invFun List.ofFn_injective x
  let Code := (I × Bits n) ⊕ (I × S × Fin n × Bits n)
  let decode : Code → Bits n × Bits n := fun
    | .inl (i,y) => (readBack ((emit i y).take n), y)
    | .inr (i,s,l,x) => (x,readBack (((finish i s x).drop (n-l.val)).take n))
  have sur : Function.Surjective decode := by
    rintro ⟨x,y⟩
    obtain ⟨i,hi⟩ := cover x y
    by_cases h : n ≤ (emit i y).length
    · refine ⟨.inl (i,y),?_⟩
      simp only [decode,earlier x y _ _ hi h,read]
    · refine ⟨.inr (i,save i y,⟨_,lt_of_not_ge h⟩,x),?_⟩
      simp only [decode,later x y _ _ hi (lt_of_not_ge h),read]
  have hc := Fintype.card_le_of_surjective decode sur
  simp only [Code,Bits,Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at hc
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^n)
  exact hc.trans_eq (by ring)

end PvsNP.Universal.Stream
