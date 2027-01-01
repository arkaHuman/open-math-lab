import Mathlib.Computability.NFA
import Mathlib.Tactic

/-!
# Nondeterminism versus determinism for finite automata

For finite automata the analogue of "P ≠ NP" is a theorem about the number of states. Let
`kthLast k` be the words whose symbol `k` places before the last is `true`.

* A nondeterministic automaton with `k + 2` states accepts it (`kthNFA_accepts`): it guesses
  which `true` is the one that matters and counts `k` more symbols.
* Every deterministic automaton accepting it has at least `2 ^ (k + 1)` states
  (`dfa_lower_bound`): it has to remember the last `k + 1` symbols.

So removing nondeterminism costs exponentially many states, and here that is provable. The
argument is a counting of distinguishable prefixes, which does not transfer to machines with
unbounded memory.
-/

namespace PvsNP.Automata

/-- The words whose symbol `k` places before the last one is `true`. -/
def kthLast (k : ℕ) : Language Bool :=
  {w | k < w.length ∧ w[w.length - 1 - k]? = some true}

theorem mem_kthLast {k : ℕ} {w : List Bool} :
    w ∈ kthLast k ↔ k < w.length ∧ w[w.length - 1 - k]? = some true := Iff.rfl

/-! ## The deterministic lower bound -/

/-- A word of length `k + 1` followed by `j` further symbols is in the language iff its
`j`-th symbol is `true`. -/
theorem ofFn_append_mem (k : ℕ) (a : Fin (k + 1) → Bool) (j : Fin (k + 1)) :
    List.ofFn a ++ List.replicate (j : ℕ) false ∈ kthLast k ↔ a j = true := by
  rw [mem_kthLast]
  have hj := j.isLt
  have hlen : (List.ofFn a ++ List.replicate (j : ℕ) false).length = k + 1 + j := by
    simp
    omega
  have hidx : k + 1 + (j : ℕ) - 1 - k = j := by omega
  have hjl : (j : ℕ) < (List.ofFn a).length := by
    simp
    omega
  rw [hlen, hidx, List.getElem?_append_left hjl, List.getElem?_ofFn]
  simp only [hj, ↓reduceDIte, Fin.eta, Option.some.injEq]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- **Every DFA for `kthLast k` has at least `2 ^ (k + 1)` states.** Two different words of
length `k + 1` must lead to different states, because some continuation tells them apart. -/
theorem dfa_lower_bound {σ : Type} [Fintype σ] (k : ℕ) (M : DFA Bool σ)
    (hM : M.accepts = kthLast k) : 2 ^ (k + 1) ≤ Fintype.card σ := by
  classical
  have hinj : Function.Injective fun a : Fin (k + 1) → Bool => M.eval (List.ofFn a) := by
    intro a b hab
    have hab' : M.eval (List.ofFn a) = M.eval (List.ofFn b) := hab
    funext j
    have h : ∀ c : Fin (k + 1) → Bool,
        (c j = true ↔
          M.evalFrom (M.eval (List.ofFn c)) (List.replicate (j : ℕ) false) ∈ M.accept) := by
      intro c
      rw [← ofFn_append_mem k c j, ← hM, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    have hiff : a j = true ↔ b j = true := by
      rw [h a, h b, hab']
    cases ha : a j <;> cases hb : b j <;> simp_all
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

/-! ## The nondeterministic upper bound -/

/-- State `0` loops on every symbol and may move to state `1` on `true`. States `1, …, k`
move one up on every symbol. State `k + 1` accepts and has no successor. -/
def kthNFA (k : ℕ) : NFA Bool (Fin (k + 2)) where
  step s a := {t | (s = 0 ∧ t = 0) ∨ (s = 0 ∧ a = true ∧ t.val = 1) ∨
    (s.val ≠ 0 ∧ t.val = s.val + 1)}
  start := {0}
  accept := {Fin.last (k + 1)}

/-- The states reachable after reading `w`: state `0`, and state `i + 1` exactly when the
symbol `i` places before the last is `true`. -/
theorem mem_eval_kthNFA (k : ℕ) (w : List Bool) (t : Fin (k + 2)) :
    t ∈ (kthNFA k).eval w ↔
      t = 0 ∨ ∃ i, t.val = i + 1 ∧ i < w.length ∧ w[w.length - 1 - i]? = some true := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    change t ∈ ({0} : Set (Fin (k + 2))) ↔ _
    simp
  | append_singleton w a ih =>
    rw [NFA.eval_append_singleton, NFA.mem_stepSet]
    constructor
    · rintro ⟨s, hs, hstep⟩
      rcases hstep with ⟨-, rfl⟩ | ⟨-, ha, ht⟩ | ⟨hs0, ht⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨0, ht, by simp, ?_⟩
        have hidx : (w ++ [a]).length - 1 - 0 = w.length := by simp
        rw [hidx, List.getElem?_concat_length, ha]
      · rcases (ih s).mp hs with rfl | ⟨i, hsi, hi, hget⟩
        · exact absurd rfl hs0
        · refine Or.inr ⟨i + 1, by omega, by simp; omega, ?_⟩
          have hidx : (w ++ [a]).length - 1 - (i + 1) = w.length - 1 - i := by
            simp
            omega
          rw [hidx, List.getElem?_append_left (by omega)]
          exact hget
    · rintro (rfl | ⟨i, hti, hi, hget⟩)
      · exact ⟨0, (ih 0).mpr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
      · cases i with
        | zero =>
          have hidx : (w ++ [a]).length - 1 - 0 = w.length := by simp
          rw [hidx, List.getElem?_concat_length] at hget
          have ha : a = true := Option.some.inj hget
          exact ⟨0, (ih 0).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, ha, hti⟩)⟩
        | succ i =>
          have hlt : i + 1 < k + 2 := by
            have := t.isLt
            omega
          have hi' : i < w.length := by
            simp at hi
            omega
          have hidx : (w ++ [a]).length - 1 - (i + 1) = w.length - 1 - i := by
            simp
            omega
          rw [hidx, List.getElem?_append_left (by omega)] at hget
          refine ⟨⟨i + 1, hlt⟩, (ih _).mpr (Or.inr ⟨i, rfl, hi', hget⟩), Or.inr (Or.inr ⟨?_, ?_⟩)⟩
          · simp
          · simpa using hti

/-- **An NFA with `k + 2` states accepts `kthLast k`.** -/
theorem kthNFA_accepts (k : ℕ) : (kthNFA k).accepts = kthLast k := by
  ext w
  rw [mem_kthLast]
  change (∃ S ∈ ({Fin.last (k + 1)} : Set (Fin (k + 2))), S ∈ (kthNFA k).eval w) ↔ _
  constructor
  · rintro ⟨S, hS, hmem⟩
    have hS' : S = Fin.last (k + 1) := hS
    subst hS'
    rcases (mem_eval_kthNFA k w _).mp hmem with h0 | ⟨i, hi, hlt, hget⟩
    · have := congrArg Fin.val h0
      simp at this
    · have hik : i = k := by
        simp at hi
        omega
      subst hik
      exact ⟨hlt, hget⟩
  · rintro ⟨hlt, hget⟩
    exact ⟨Fin.last (k + 1), rfl, (mem_eval_kthNFA k w _).mpr (Or.inr ⟨k, by simp, hlt, hget⟩)⟩

/-- **The exponential gap.** `kthLast k` has a nondeterministic automaton with `k + 2` states,
and every deterministic automaton for it has at least `2 ^ (k + 1)` states. -/
theorem nfa_dfa_gap (k : ℕ) :
    (∃ M : NFA Bool (Fin (k + 2)), M.accepts = kthLast k) ∧
      ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ),
        M.accepts = kthLast k → 2 ^ (k + 1) ≤ Fintype.card σ :=
  ⟨⟨kthNFA k, kthNFA_accepts k⟩, fun _ _ M hM => dfa_lower_bound k M hM⟩

end PvsNP.Automata
