import PvsNP.AdviceSearch

/-!
# An executable proposal from a Boolean reply function

The recursion asks exactly one question for each bit of a witness code.
All questions have one length. The polynomial-time proof simulates the
recursion by a length-preserving transducer and removes the code header.
-/

namespace PvsNP.Advice

open UniformDiagonal

/-- The replies are collected in reverse order to build the suffix of
a witness code. -/
def replySuffix (reply : Word → Bool) (x : Word) : ℕ → Word
  | 0 => []
  | i+1 =>
    let p := replySuffix reply x i
    reply (query x p) :: p

@[simp] theorem replySuffix_length (reply : Word → Bool) (x : Word) (i : ℕ) :
    (replySuffix reply x i).length = i := by
  induction i <;> simp_all [replySuffix]

def seek (reply : Word → Bool) (x : Word) : Word :=
  strip (replySuffix reply x (x.length+1))

/-- Extra transducer iterations leave a complete query unchanged. -/
private theorem iterate_reply (reply : Word → Bool) (x : Word) (g : Word → Word)
    (hstep : ∀ p : Word, p.length < x.length+1 →
      g (query x p) = query x (reply (query x p) :: p))
    (hdone : ∀ p : Word, p.length = x.length+1 → g (query x p) = query x p)
    (i : ℕ) :
    g^[i] (query x []) = query x (replySuffix reply x (min i (x.length+1))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hi : i < x.length+1
    · rw [min_eq_left hi.le, min_eq_left hi]
      exact hstep _ (by rw [replySuffix_length]; exact hi)
    · rw [min_eq_right (by omega : x.length+1 ≤ i),
        min_eq_right (by omega : x.length+1 ≤ i+1)]
      exact hdone _ (replySuffix_length _ _ _)

theorem seek_poly (reply : Word → Bool) (h : InP {y | reply y = true}) :
    PolyTime (seek reply) := by
  obtain ⟨g, hg, hlen, hstep, hdone⟩ := make_step reply h
  obtain ⟨out, hout, hend⟩ := finish_query
  convert hout.comp ((hg.iterate_length hlen).comp start_query) using 1
  funext x
  change seek reply x = out (g^[(query x []).length] (query x []))
  rw [iterate_reply reply x g (hstep x) (hdone x), query_length x [] (by simp),
    min_eq_right (by omega : x.length+1 ≤ 3*x.length+4), hend x _ (replySuffix_length _ _ _)]
  rfl

/-- Accurate replies ensure that every constructed suffix admits an
accepting completion as long as the initial query has a witness. -/
theorem seek_correct (V : Verifier) (reply : Word → Bool) (x : Word)
    (hpred : ∀ p : Word, p.length ≤ x.length →
      (reply (query x p) = true ↔ Extends V x p))
    (hx : ∃ w : Word, w.length ≤ x.length ∧ V.AcceptsInTime x w (2*x.length)) :
    V.AcceptsInTime x (seek reply x) (2*x.length) := by
  obtain ⟨w, hw, ha⟩ := hx
  have feasible (i : ℕ) (hi : i ≤ x.length+1) : Feasible V x (replySuffix reply x i) := by
    induction i with
    | zero => exact initial hw ha
    | succ i ih =>
      have hp : (replySuffix reply x i).length ≤ x.length := by rw [replySuffix_length]; omega
      exact feasible_next (ih (by omega)) hp _ (hpred _ hp)
  exact feasible_end (replySuffix_length reply x (x.length+1)) (feasible _ le_rfl)

/-- Even an incorrect reply function produces a bounded candidate. -/
theorem seek_length (reply : Word → Bool) (x : Word) :
    (seek reply x).length ≤ x.length := by
  have drop (p : Word) : (strip p).length ≤ p.length - 1 := by
    induction p with
    | nil => exact le_rfl
    | cons a p ih =>
      cases a
      · change (strip p).length ≤ p.length + 1 - 1
        omega
      · exact le_rfl
  simpa only [seek, replySuffix_length, Nat.add_sub_cancel] using
    drop (replySuffix reply x (x.length+1))

theorem seek_false (x : Word) : seek (fun _ => false) x = [] := by
  have he (i : ℕ) : replySuffix (fun _ => false) x i = List.replicate i false := by
    induction i with
    | zero => rfl
    | succ i ih => rw [replySuffix, List.replicate_succ, ih]
  rw [seek, he]
  simpa only [List.append_nil, show strip [] = [] by rfl] using strip_zeros (x.length+1) []


/-- Only replies on suffixes of length at most the original input
length can affect the search. -/
theorem seek_agree_of (f g : Word → Bool) (x y : Word) (hl : x.length = y.length)
    (h : ∀ p : Word, p.length ≤ x.length → f (query x p) = g (query y p)) :
    seek f x = seek g y := by
  have he (i : ℕ) (hi : i ≤ x.length+1) : replySuffix f x i = replySuffix g y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hp : (replySuffix g y i).length ≤ x.length := by rw [replySuffix_length]; omega
      simp only [replySuffix, ih (by omega), h _ hp]
  rw [seek, seek, ← hl, he _ le_rfl]

theorem seek_agree (reply : Word → Bool) (x y : Word) (hl : x.length = y.length)
    (h : ∀ p : Word, p.length ≤ x.length → reply (query x p) = reply (query y p)) :
    seek reply x = seek reply y :=
  seek_agree_of reply reply x y hl h

/-- Agreement on the single query length suffices for identical proposals. -/
theorem seek_congr {f g : Word → Bool} (x : Word)
    (h : ∀ y : Word, y.length = 3*x.length+4 → f y = g y) : seek f x = seek g x :=
  seek_agree_of f g x x rfl (fun p hp => h _ (query_length x p (by omega)))

end PvsNP.Advice
