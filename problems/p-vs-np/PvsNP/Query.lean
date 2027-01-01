import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# P ≠ NP in the query model

In the query (decision tree) model an algorithm may only learn its input by asking for one
bit at a time, and cost is the number of bits asked. Here the analogue of `P ≠ NP` is a
theorem: the OR of `n` bits

* has a certificate of size one whenever it is true (`or_certificate`), and
* needs `n` queries from any deterministic algorithm (`or_needs_all_queries`).

This gap is the engine behind the Baker–Gill–Solovay oracle relative to which `P ≠ NP`. It
does not settle the real question, because a Turing machine sees its whole input and is not
limited to black-box queries; the same authors give another oracle relative to which
`P = NP`, so no argument that works for every oracle can settle it.
-/

namespace PvsNP

/-- A deterministic query algorithm on `n` input bits. -/
inductive DTree (n : ℕ)
  /-- answer without further queries -/
  | leaf : Bool → DTree n
  /-- query bit `i`; continue with the first subtree on `false`, the second on `true` -/
  | query : Fin n → DTree n → DTree n → DTree n

namespace DTree

variable {n : ℕ}

/-- The answer the algorithm gives on input `x`. -/
def eval : DTree n → (Fin n → Bool) → Bool
  | leaf b, _ => b
  | query i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- Worst-case number of queries. -/
def depth : DTree n → ℕ
  | leaf _ => 0
  | query _ t₀ t₁ => max t₀.depth t₁.depth + 1

end DTree

/-- The OR of `n` bits. -/
def orFn (n : ℕ) (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)

/-- The input with a single `true`, at position `i`. -/
def spike {n : ℕ} (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

/-- Adversary argument: answer `false` to every query. If the bits already known (`Q`) plus
the queries still available do not cover all positions, some position `i` is never asked, so
the algorithm cannot tell the all-`false` input from the one with a `true` at `i`. -/
theorem DTree.exists_unqueried {n : ℕ} (t : DTree n) (Q : Finset (Fin n))
    (h : Q.card + t.depth < n) :
    ∃ i, i ∉ Q ∧ t.eval (fun _ => false) = t.eval (spike i) := by
  induction t generalizing Q with
  | leaf b =>
    have hlt : Q.card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      simp only [DTree.depth] at h
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, hi, rfl⟩
  | query j t₀ t₁ ih₀ _ =>
    have hcard : (insert j Q).card + t₀.depth < n := by
      have h1 := Finset.card_insert_le j Q
      have h2 : t₀.depth ≤ max t₀.depth t₁.depth := le_max_left _ _
      simp only [DTree.depth] at h
      omega
    obtain ⟨i, hi, heq⟩ := ih₀ (insert j Q) hcard
    rw [Finset.mem_insert, not_or] at hi
    refine ⟨i, hi.2, ?_⟩
    have hji : j ≠ i := fun e => hi.1 e.symm
    simp [DTree.eval, spike, hji, heq]

/-- Deterministic lower bound: any query algorithm computing OR on `n` bits makes `n` queries
on some input. -/
theorem or_needs_all_queries {n : ℕ} (t : DTree n) (ht : t.eval = orFn n) : n ≤ t.depth := by
  by_contra hlt
  obtain ⟨i, -, heq⟩ := t.exists_unqueried ∅ (by simpa using Nat.lt_of_not_le hlt)
  rw [ht] at heq
  have h0 : orFn n (fun _ => false) = false := by simp [orFn]
  have h1 : orFn n (spike i) = true := by
    simp only [orFn, decide_eq_true_eq]
    exact ⟨i, by simp [spike]⟩
  rw [h0, h1] at heq
  cases heq

/-- Nondeterministic upper bound: whenever OR is true, one bit of the input proves it. -/
theorem or_certificate {n : ℕ} (x : Fin n → Bool) (hx : orFn n x = true) :
    ∃ i, ∀ y : Fin n → Bool, y i = x i → orFn n y = true := by
  simp only [orFn, decide_eq_true_eq] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, fun y hy => ?_⟩
  simp only [orFn, decide_eq_true_eq]
  exact ⟨i, hy.trans hi⟩

end PvsNP
