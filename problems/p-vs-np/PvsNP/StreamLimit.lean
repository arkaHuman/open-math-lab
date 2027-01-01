import PvsNP.StreamBound
import PvsNP.ExtractOps

/-!
# Why the streaming bound does not extend to every transducer in P

A single polynomial-time transducer reads the tape and pushes each
tested bit onto its output stack. This reverses the tests. Its output
is the required witness on every reversal tape, including the empty
block case. A small append-only summary cannot implement this function.
-/

namespace PvsNP.Universal.Stream

theorem stack_solver :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ n, ∃ left right : Bits n → List Op,
        (∀ y, (left y).length = 4*n) ∧ (∀ x, (right x).length = 8*n+1) ∧
        (∀ x y w, result (left y ++ right x) w = true ↔
          w.take (2*n) = List.ofFn x ++ List.ofFn y) ∧
        ∀ x y, result (left y ++ right x) (f (encode (left y ++ right x))) = true) ∧
      ∀ n (S : Type) [Fintype S], SplitAt S n (fun _ : Unit => f) →
        2^n ≤ 1 + n * Fintype.card S := by
  obtain ⟨f,hf,he⟩ := extract_ops guardBit
  have fam (n : ℕ) : ∃ left right : Bits n → List Op,
      (∀ y, (left y).length = 4*n) ∧ (∀ x, (right x).length = 8*n+1) ∧
      (∀ x y w, result (left y ++ right x) w = true ↔
        w.take (2*n) = List.ofFn x ++ List.ofFn y) ∧
      ∀ x y, f (encode (left y ++ right x)) = List.ofFn x ++ List.ofFn y := by
    obtain ⟨l,r,hl,hr,ht,hb⟩ := reversal_tapes' n
    exact ⟨l,r,hl,hr,ht,fun x y => (he _).trans (hb x y)⟩
  refine ⟨f,hf,?_,?_⟩
  · intro n
    obtain ⟨l,r,hl,hr,ht,hb⟩ := fam n
    refine ⟨l,r,hl,hr,ht,fun x y => ?_⟩
    rw [ht,hb,List.take_of_length_le (by simp; omega)]
  · intro n S _ hs
    obtain ⟨emit,save,finish,hs⟩ := hs
    obtain ⟨l,r,hl,hr,_,hb⟩ := fam n
    have hc := count (fun i y => emit i (encode (l y))) (fun i y => save i (encode (l y)))
      (fun i s x => finish i s (encode (r x))) (by
        intro x y
        use ()
        have ht := hb x y
        rw [encode_append] at ht
        have hh := hs () (encode (l y)) (encode (r x))
          (by rw [length_encode,hl]; omega) (by rw [length_encode,hr]; omega)
        have ho := hh.symm.trans ht
        rw [ho,List.take_of_length_le (by simp; omega)])
    simpa using hc

end PvsNP.Universal.Stream
