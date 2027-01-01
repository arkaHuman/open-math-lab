import Mathlib
import PvsNP.Discrepancy
import PvsNP.MultipartyGIP

/-!
# A symmetric gate over small ANDs cannot compute the generalized inner product

A `SYM ∘ AND` circuit has depth two. At the bottom there are AND gates over input bits and
negated input bits. At the top there is one symmetric gate: a gate whose output depends only on
the *number* of AND gates that are true. Parity, majority, threshold and `MOD m` gates are
symmetric.

The input is `x : Fin k → V n`, that is `k` blocks of `n` bits. Following Håstad and Goldmann,
this file proves that a `SYM ∘ AND` circuit in which every AND gate reads fewer than `k` of the
`k` blocks (in particular, in which every AND gate has fewer than `k` inputs) needs at least
`2 ^ (n / (k 4 ^ (k - 1))) - 1` AND gates to compute the generalized inner product
`gip x = ∑ j, ∏ i, x i j` of `PvsNP.MultipartyGIP`. The proof turns the circuit into a
number-on-the-forehead protocol and applies the Babai–Nisan–Szegedy bound proved there.

## Definitions and results

* `announce`, with `announce_eval`, `announce_cost`, `announce_leaves`: in a protocol with
  numbers on the forehead, a player announces a number below `m` that he can compute. This
  costs `⌈log₂ m⌉` bits and multiplies the number of leaves by at most `m`.
* `Lit`, `Gate`, `holds`, `blocks`, `Circuit`, `trueGates`, `Circuit.eval`: the circuits. The
  AND gates are indexed by a finite type `ι`; the size is `s = Fintype.card ι`.
* **Part 1, simulation.** `Circuit.prot`, `Circuit.exists_prot`: if every AND gate reads fewer
  than `k` blocks, the circuit is computed by a protocol for `k` players of cost at most
  `k * ⌈log₂ (s + 1)⌉`, with at most `(s + 1) ^ k` leaves. Each gate is given to a player
  who has a block that the gate does not read on his forehead, and who therefore sees all
  inputs of the gate; one after the other the players announce how many of their gates are
  true, and the top gate is applied to the total.
* **Part 2, lower bound.** `gip_size`, `gip_size_of_fanin`: such a circuit computing `gip`
  has `2 ^ n ≤ (s + 1) ^ (k 4 ^ (k - 1))`, so `s + 1 ≥ 2 ^ (n / (k 4 ^ (k - 1)))`, and
  `n ≤ 4 ^ (k - 1) * k * ⌈log₂ (s + 1)⌉`. `gip_size_sharp` keeps the factor
  `(1 - 2 ^ (-(k - 1))) ^ n` of the discrepancy bound.
* `gip_size_threshold`, `gip_size_majority`, `gip_size_mod`: the same when the top gate is a
  threshold gate, a majority gate or a `MOD m` gate (`gip_size_of_pred` for any property of the
  number of true AND gates).
* `gip_size_of_three_quarters`: the same, with `2 (s + 1) ^ k` in place of `(s + 1) ^ k`, for
  circuits that agree with `gip` on three quarters of the inputs.
* **Part 3, sanity.** `gipCircuit`, `gipCircuit_eval`: with AND gates of `k` inputs, one from
  each block, `n` gates and a parity gate compute `gip`. So "fewer than `k` blocks" cannot be
  relaxed to "at most `k` blocks".
* `exists_circuit_fanin_one`, `gip_size_gap`: every function, in particular `gip`, has a
  `SYM ∘ AND` circuit with `2 ^ (k n) - 1` AND gates of one input each. So for `k ≥ 2` the
  hypotheses of the lower bound can be met, and the least size is between
  `2 ^ (n / (k 4 ^ (k - 1))) - 1` and `2 ^ (k n) - 1`.

## What is not proved here

* Context, not formalized: by theorems of Yao and of Beigel and Tarui, every function in `ACC⁰`
  is computed by `SYM ∘ AND` circuits of quasi-polynomial size whose AND gates have
  polylogarithmically many inputs. So a lower bound of the above kind that allowed AND gates
  with more than polylogarithmically many inputs would separate an explicit function from
  `ACC⁰`. The bound of this file is trivial as soon as `k 4 ^ (k - 1) > n`: it only covers AND
  gates with fewer than about `(log₂ n) / 2` inputs, because the Babai–Nisan–Szegedy bound is
  trivial for more than `log₂ n` players; no lower bound for an explicit function is known for
  more players than that. Nothing in this file separates anything from `ACC⁰`.
* Top gates with weights (general threshold gates over the AND gates) are not symmetric and
  are not covered; neither are the consequences that Håstad and Goldmann draw for threshold
  circuits of depth three.
* This is a lower bound for depth-two `SYM ∘ AND` circuits with bottom fan-in below `k`, for
  one function. It says nothing about `ACC⁰` itself, about general circuits, or about P versus
  NP.
-/

namespace PvsNP.SymAnd

open PvsNP.Discrepancy PvsNP.NOF

/-! ## Announcing a number -/

section Announce

variable {k : ℕ} {X Z : Type}

theorem blind_decide_le {i : Fin k} {v : (Fin k → X) → ℕ} (hv : Blind i v) (c : ℕ) :
    Blind i fun x => decide (c ≤ v x) := by
  intro x a
  show decide (c ≤ v (Function.update x i a)) = decide (c ≤ v x)
  rw [hv x a]

/-- Binary search by player `i` for the number `v x`, which is known to lie in the interval
`[lo, lo + 2 ^ b)` and below `m`: player `i` announces whether `v x` is in the upper half, unless
the upper half lies entirely above `m`. At the end the players run `cont (v x)`. -/
def search (i : Fin k) (v : (Fin k → X) → ℕ) (hv : Blind i v) (m : ℕ) (cont : ℕ → Prot k X Z) :
    ℕ → ℕ → Prot k X Z
  | 0, lo => cont lo
  | b + 1, lo =>
    if lo + 2 ^ b < m then
      Prot.node i (fun x => decide (lo + 2 ^ b ≤ v x)) (blind_decide_le hv _)
        (search i v hv m cont b lo) (search i v hv m cont b (lo + 2 ^ b))
    else search i v hv m cont b lo

theorem search_eval (i : Fin k) (v : (Fin k → X) → ℕ) (hv : Blind i v) (m : ℕ)
    (cont : ℕ → Prot k X Z) (x : Fin k → X) (hm : v x < m) :
    ∀ b lo : ℕ, lo ≤ v x → v x < lo + 2 ^ b →
      (search i v hv m cont b lo).eval x = (cont (v x)).eval x
  | 0, lo, h1, h2 => by
    have h : v x = lo := by
      rw [pow_zero] at h2
      omega
    rw [search, h]
  | b + 1, lo, h1, h2 => by
    rw [pow_succ] at h2
    rw [search]
    split_ifs with hlt
    · by_cases hc : lo + 2 ^ b ≤ v x
      · simp only [Prot.eval, hc, decide_true, ite_true]
        exact search_eval i v hv m cont x hm b (lo + 2 ^ b) hc (by omega)
      · simp only [Prot.eval, hc, decide_false, Bool.false_eq_true, ite_false]
        exact search_eval i v hv m cont x hm b lo h1 (by omega)
    · exact search_eval i v hv m cont x hm b lo h1 (by omega)

theorem search_cost (i : Fin k) (v : (Fin k → X) → ℕ) (hv : Blind i v) (m : ℕ)
    (cont : ℕ → Prot k X Z) (M : ℕ) (hM : ∀ c, (cont c).cost ≤ M) :
    ∀ b lo : ℕ, (search i v hv m cont b lo).cost ≤ b + M
  | 0, lo => by
    rw [search]
    simpa using hM lo
  | b + 1, lo => by
    have h1 := search_cost i v hv m cont M hM b lo
    have h2 := search_cost i v hv m cont M hM b (lo + 2 ^ b)
    rw [search]
    split_ifs
    · simp only [Prot.cost]
      omega
    · omega

theorem search_leaves_le_pow (i : Fin k) (v : (Fin k → X) → ℕ) (hv : Blind i v) (m : ℕ)
    (cont : ℕ → Prot k X Z) (L : ℕ) (hL : ∀ c, (cont c).leaves ≤ L) :
    ∀ b lo : ℕ, (search i v hv m cont b lo).leaves ≤ 2 ^ b * L
  | 0, lo => by
    rw [search]
    simpa using hL lo
  | b + 1, lo => by
    have h1 := search_leaves_le_pow i v hv m cont L hL b lo
    have h2 := search_leaves_le_pow i v hv m cont L hL b (lo + 2 ^ b)
    have e : 2 ^ (b + 1) * L = 2 ^ b * L + 2 ^ b * L := by ring
    rw [search]
    split_ifs
    · simp only [Prot.leaves]
      omega
    · omega

theorem search_leaves (i : Fin k) (v : (Fin k → X) → ℕ) (hv : Blind i v) (m : ℕ)
    (cont : ℕ → Prot k X Z) (L : ℕ) (hL : ∀ c, (cont c).leaves ≤ L) :
    ∀ b lo : ℕ, lo < m → (search i v hv m cont b lo).leaves ≤ (m - lo) * L
  | 0, lo, hlo => by
    rw [search]
    calc (cont lo).leaves ≤ L := hL lo
      _ = 1 * L := (one_mul L).symm
      _ ≤ (m - lo) * L := Nat.mul_le_mul_right _ (by omega)
  | b + 1, lo, hlo => by
    rw [search]
    split_ifs with hlt
    · have h1 := search_leaves_le_pow i v hv m cont L hL b lo
      have h2 := search_leaves i v hv m cont L hL b (lo + 2 ^ b) hlt
      have e : (m - lo) * L = 2 ^ b * L + (m - (lo + 2 ^ b)) * L := by
        rw [← Nat.add_mul]
        congr 1
        omega
      simp only [Prot.leaves]
      omega
    · exact search_leaves i v hv m cont L hL b lo hlo

/-- **Announcing a number.** Player `i` announces the number `v x`, which he can compute and
which is known to be less than `m`, in at most `Nat.clog 2 m` bits; then the players run the
protocol `cont (v x)`. -/
def announce (i : Fin k) (m : ℕ) (v : (Fin k → X) → ℕ) (hv : Blind i v)
    (cont : ℕ → Prot k X Z) : Prot k X Z :=
  search i v hv m cont (Nat.clog 2 m) 0

theorem announce_eval (i : Fin k) (m : ℕ) (v : (Fin k → X) → ℕ) (hv : Blind i v)
    (cont : ℕ → Prot k X Z) (x : Fin k → X) (hm : v x < m) :
    (announce i m v hv cont).eval x = (cont (v x)).eval x :=
  search_eval i v hv m cont x hm _ 0 (Nat.zero_le _) (by
    rw [zero_add]
    exact lt_of_lt_of_le hm (Nat.le_pow_clog (by norm_num) m))

/-- The announcement costs `Nat.clog 2 m` bits on top of what follows. -/
theorem announce_cost (i : Fin k) (m : ℕ) (v : (Fin k → X) → ℕ) (hv : Blind i v)
    (cont : ℕ → Prot k X Z) (M : ℕ) (hM : ∀ c, (cont c).cost ≤ M) :
    (announce i m v hv cont).cost ≤ Nat.clog 2 m + M :=
  search_cost i v hv m cont M hM _ 0

/-- The announcement multiplies the number of leaves by at most `m`. -/
theorem announce_leaves (i : Fin k) (m : ℕ) (v : (Fin k → X) → ℕ) (hv : Blind i v)
    (cont : ℕ → Prot k X Z) (hm : 0 < m) (L : ℕ) (hL : ∀ c, (cont c).leaves ≤ L) :
    (announce i m v hv cont).leaves ≤ m * L := by
  have h := search_leaves i v hv m cont L hL (Nat.clog 2 m) 0 hm
  rw [Nat.sub_zero] at h
  exact h

end Announce

/-! ## Circuits: a symmetric gate over AND gates -/

section Circuit

variable {k n : ℕ}

/-- A literal: the input bit `(i, j)`, bit `j` of block `i`, together with the value it is
required to have (`1` for the bit itself, `0` for its negation). -/
abbrev Lit (k n : ℕ) : Type := (Fin k × Fin n) × ZMod 2

/-- An AND gate: a set of literals. -/
abbrev Gate (k n : ℕ) : Type := Finset (Lit k n)

/-- The AND gate `g` is true on the input `x`: all its literals hold. -/
def holds (g : Gate k n) (x : Fin k → V n) : Prop := ∀ l ∈ g, x l.1.1 l.1.2 = l.2

instance (g : Gate k n) (x : Fin k → V n) : Decidable (holds g x) := by
  unfold holds
  infer_instance

/-- The blocks that the AND gate `g` reads. -/
def blocks (g : Gate k n) : Finset (Fin k) := g.image fun l => l.1.1

/-- A gate reads at most as many blocks as it has literals. -/
theorem card_blocks_le (g : Gate k n) : (blocks g).card ≤ g.card := Finset.card_image_le

/-- A gate that reads fewer than `k` blocks misses one. -/
theorem exists_notMem_blocks (g : Gate k n) (h : (blocks g).card < k) : ∃ i, i ∉ blocks g := by
  by_contra hcon
  have hall : ∀ i, i ∈ blocks g := fun i => by_contra fun hi => hcon ⟨i, hi⟩
  rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

/-- A gate does not depend on a block it does not read: the player with that block on the
forehead can evaluate it. -/
theorem holds_update {g : Gate k n} {i : Fin k} (hi : i ∉ blocks g) (x : Fin k → V n)
    (w : V n) : holds g (Function.update x i w) ↔ holds g x := by
  unfold holds
  refine forall₂_congr fun l hl => ?_
  have hne : l.1.1 ≠ i := fun h => hi (Finset.mem_image.mpr ⟨l, hl, h⟩)
  rw [Function.update_of_ne hne]

/-- A depth-two circuit `SYM ∘ AND`: the symmetric gate `out` applied to the number of true
gates among the AND gates `gate g`, `g : ι`. The size is `Fintype.card ι`. -/
structure Circuit (k n : ℕ) (ι : Type) where
  /-- the AND gates -/
  gate : ι → Gate k n
  /-- the symmetric gate, as a function of the number of true AND gates -/
  out : ℕ → ZMod 2

variable {ι : Type} [Fintype ι]

/-- The number of AND gates of the family `gate` that are true on `x`. -/
def trueGates (gate : ι → Gate k n) (x : Fin k → V n) : ℕ :=
  (Finset.univ.filter fun g => holds (gate g) x).card

namespace Circuit

/-- The value of the circuit on `x`: the symmetric gate applied to the number of true AND
gates. -/
def eval (C : Circuit k n ι) (x : Fin k → V n) : ZMod 2 := C.out (trueGates C.gate x)

/-- The number of true AND gates among those assigned to player `i` by `a`. -/
def part (C : Circuit k n ι) (a : ι → Fin k) (i : Fin k) (x : Fin k → V n) : ℕ :=
  (Finset.univ.filter fun g => holds (C.gate g) x ∧ a g = i).card

theorem part_lt (C : Circuit k n ι) (a : ι → Fin k) (i : Fin k) (x : Fin k → V n) :
    C.part a i x < Fintype.card ι + 1 :=
  Nat.lt_succ_of_le (Finset.card_le_univ _)

/-- If every gate is assigned to a player whose block it does not read, then each player can
count his true gates. -/
theorem blind_part (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g))
    (i : Fin k) : Blind i (C.part a i) := by
  intro x w
  unfold part
  congr 1
  refine Finset.filter_congr fun g _ => ?_
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨(holds_update (ha g) x w).mp h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(holds_update (ha g) x w).mpr h, rfl⟩

theorem sum_part (C : Circuit k n ι) (a : ι → Fin k) (x : Fin k → V n) :
    ∑ i, C.part a i x = trueGates C.gate x := by
  unfold part trueGates
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun g => holds (C.gate g) x)
    (f := a) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]

/-- The players in the list announce, one after the other, their numbers of true gates; `acc`
is the number of true gates counted before. At the end the answer is `out` of the total. -/
def run (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    List (Fin k) → ℕ → Prot k (V n) (ZMod 2)
  | [], acc => Prot.leaf (C.out acc)
  | i :: l, acc =>
    announce i (Fintype.card ι + 1) (C.part a i) (C.blind_part a ha i) fun c =>
      run C a ha l (acc + c)

theorem run_eval (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g))
    (x : Fin k → V n) : ∀ (l : List (Fin k)) (acc : ℕ),
    (C.run a ha l acc).eval x = C.out (acc + (l.map fun i => C.part a i x).sum)
  | [], acc => by simp [run, Prot.eval]
  | i :: l, acc => by
    rw [run, announce_eval _ _ _ _ _ x (C.part_lt a i x), run_eval C a ha x l]
    simp [add_assoc]

theorem run_cost (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    ∀ (l : List (Fin k)) (acc : ℕ),
    (C.run a ha l acc).cost ≤ l.length * Nat.clog 2 (Fintype.card ι + 1)
  | [], acc => by simp [run, Prot.cost]
  | i :: l, acc => by
    rw [run]
    refine (announce_cost _ _ _ _ _ _ fun c => run_cost C a ha l (acc + c)).trans ?_
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem run_leaves (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    ∀ (l : List (Fin k)) (acc : ℕ),
    (C.run a ha l acc).leaves ≤ (Fintype.card ι + 1) ^ l.length
  | [], acc => by simp [run, Prot.leaves]
  | i :: l, acc => by
    rw [run]
    refine (announce_leaves _ _ _ _ _ (Nat.succ_pos _) _ fun c =>
      run_leaves C a ha l (acc + c)).trans ?_
    rw [List.length_cons, pow_succ, Nat.mul_comm]

/-- **The protocol of a circuit.** Every AND gate is assigned by `a` to a player whose block it
does not read. One after the other the players announce how many of their gates are true. -/
def prot (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    Prot k (V n) (ZMod 2) :=
  C.run a ha (List.finRange k) 0

theorem prot_eval (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    (C.prot a ha).eval = C.eval := by
  funext x
  rw [prot, run_eval, zero_add, ← Fin.sum_univ_def, sum_part, eval]

theorem prot_cost (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    (C.prot a ha).cost ≤ k * Nat.clog 2 (Fintype.card ι + 1) := by
  simpa [prot] using C.run_cost a ha (List.finRange k) 0

theorem prot_leaves (C : Circuit k n ι) (a : ι → Fin k) (ha : ∀ g, a g ∉ blocks (C.gate g)) :
    (C.prot a ha).leaves ≤ (Fintype.card ι + 1) ^ k := by
  simpa [prot] using C.run_leaves a ha (List.finRange k) 0

/-- **Simulation (Håstad–Goldmann).** A `SYM ∘ AND` circuit with `s` AND gates, each reading
fewer than `k` of the `k` blocks, is computed by a number-on-the-forehead protocol for `k`
players of cost at most `k * ⌈log₂ (s + 1)⌉`, with at most `(s + 1) ^ k` leaves. -/
theorem exists_prot (C : Circuit k n ι) (hC : ∀ g, (blocks (C.gate g)).card < k) :
    ∃ p : Prot k (V n) (ZMod 2), p.eval = C.eval ∧
      p.cost ≤ k * Nat.clog 2 (Fintype.card ι + 1) ∧ p.leaves ≤ (Fintype.card ι + 1) ^ k := by
  choose a ha using fun g => exists_notMem_blocks (C.gate g) (hC g)
  exact ⟨C.prot a ha, C.prot_eval a ha, C.prot_cost a ha, C.prot_leaves a ha⟩

/-- The simulation in terms of the bottom fan-in: AND gates with fewer than `k` inputs. -/
theorem exists_prot_of_fanin (C : Circuit k n ι) (hC : ∀ g, (C.gate g).card < k) :
    ∃ p : Prot k (V n) (ZMod 2), p.eval = C.eval ∧
      p.cost ≤ k * Nat.clog 2 (Fintype.card ι + 1) ∧ p.leaves ≤ (Fintype.card ι + 1) ^ k :=
  C.exists_prot fun g => lt_of_le_of_lt (card_blocks_le _) (hC g)

end Circuit

end Circuit

/-! ## The lower bound -/

section Lower

variable {k n : ℕ} {ι : Type} [Fintype ι]

/-- **Lower bound, sharp form.** If a `SYM ∘ AND` circuit with `s` AND gates, each reading fewer
than `k` of the `k` blocks, computes the generalized inner product of `k` vectors of `n` bits,
then `2 ^ ((k - 1) n) ≤ (s + 1) ^ (k 2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n`. -/
theorem gip_size_sharp (hk : 0 < k) (C : Circuit k n ι)
    (hC : ∀ g, (blocks (C.gate g)).card < k) (h : C.eval = gip) :
    2 ^ ((k - 1) * n) ≤ (Fintype.card ι + 1) ^ (k * 2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n := by
  obtain ⟨p, hp, -, hl⟩ := C.exists_prot hC
  have h1 := (gip_cost_of_pos k hk p (hp.trans h)).1
  calc 2 ^ ((k - 1) * n) ≤ p.leaves ^ (2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n := h1
    _ ≤ ((Fintype.card ι + 1) ^ k) ^ (2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)
    _ = (Fintype.card ι + 1) ^ (k * 2 ^ (k - 1)) * (2 ^ (k - 1) - 1) ^ n := by rw [← pow_mul]

/-- **Lower bound for `SYM ∘ AND` circuits (Håstad–Goldmann).** If a `SYM ∘ AND` circuit with
`s` AND gates, each reading fewer than `k` of the `k` blocks, computes the generalized inner
product of `k` vectors of `n` bits, then `2 ^ n ≤ (s + 1) ^ (k 4 ^ (k - 1))`, that is
`s + 1 ≥ 2 ^ (n / (k 4 ^ (k - 1)))`; and `n ≤ 4 ^ (k - 1) * k * ⌈log₂ (s + 1)⌉`. -/
theorem gip_size (hk : 0 < k) (C : Circuit k n ι) (hC : ∀ g, (blocks (C.gate g)).card < k)
    (h : C.eval = gip) :
    2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) ∧
      2 ^ (n / (k * 4 ^ (k - 1))) ≤ Fintype.card ι + 1 ∧
      n ≤ 4 ^ (k - 1) * (k * Nat.clog 2 (Fintype.card ι + 1)) := by
  obtain ⟨p, hp, hc, hl⟩ := C.exists_prot hC
  obtain ⟨-, h2, h3⟩ := gip_cost_of_pos k hk p (hp.trans h)
  have hmain : 2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) := by
    calc 2 ^ n ≤ p.leaves ^ (4 ^ (k - 1)) := h2
      _ ≤ ((Fintype.card ι + 1) ^ k) ^ (4 ^ (k - 1)) := Nat.pow_le_pow_left hl _
      _ = (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) := by rw [← pow_mul]
  refine ⟨hmain, ?_, h3.trans (Nat.mul_le_mul_left _ hc)⟩
  have he : k * 4 ^ (k - 1) ≠ 0 := Nat.mul_ne_zero hk.ne' (by positivity)
  have hq : (2 ^ (n / (k * 4 ^ (k - 1)))) ^ (k * 4 ^ (k - 1)) ≤
      (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)).trans hmain
  exact (Nat.pow_le_pow_iff_left he).mp hq

/-- **Lower bound in terms of the bottom fan-in.** A `SYM ∘ AND` circuit whose AND gates have
fewer than `k` inputs each, computing the generalized inner product of `k` vectors of `n` bits,
has at least `2 ^ (n / (k 4 ^ (k - 1))) - 1` AND gates. -/
theorem gip_size_of_fanin (hk : 0 < k) (C : Circuit k n ι) (hC : ∀ g, (C.gate g).card < k)
    (h : C.eval = gip) :
    2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) ∧
      2 ^ (n / (k * 4 ^ (k - 1))) ≤ Fintype.card ι + 1 ∧
      n ≤ 4 ^ (k - 1) * (k * Nat.clog 2 (Fintype.card ι + 1)) :=
  gip_size hk C (fun g => lt_of_le_of_lt (card_blocks_le _) (hC g)) h

/-! ### Particular symmetric gates -/

/-- The circuit over the AND gates `gate` whose top gate outputs `1` exactly when the number of
true AND gates has the property `P`. -/
def ofPred (gate : ι → Gate k n) (P : ℕ → Prop) [DecidablePred P] : Circuit k n ι :=
  ⟨gate, fun c => if P c then 1 else 0⟩

theorem ofPred_eval_eq_gip (gate : ι → Gate k n) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x, gip x = 1 ↔ P (trueGates gate x)) : (ofPred gate P).eval = gip := by
  funext x
  have h01 : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
  show (if P (trueGates gate x) then (1 : ZMod 2) else 0) = gip x
  split_ifs with hP
  · exact ((h x).mpr hP).symm
  · exact (h01 _ fun h1 => hP ((h x).mp h1)).symm

/-- The lower bound when the generalized inner product is `1` exactly on the inputs where the
number of true AND gates has a given property `P`. -/
theorem gip_size_of_pred (hk : 0 < k) (gate : ι → Gate k n)
    (hC : ∀ g, (blocks (gate g)).card < k) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x, gip x = 1 ↔ P (trueGates gate x)) :
    2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) :=
  (gip_size hk (ofPred gate P) hC (ofPred_eval_eq_gip gate P h)).1

/-- **Threshold gate on top.** The generalized inner product is not "at least `θ` of the AND
gates are true" for fewer than `2 ^ (n / (k 4 ^ (k - 1))) - 1` AND gates, each reading fewer
than `k` blocks. -/
theorem gip_size_threshold (hk : 0 < k) (gate : ι → Gate k n)
    (hC : ∀ g, (blocks (gate g)).card < k) (θ : ℕ)
    (h : ∀ x, gip x = 1 ↔ θ ≤ trueGates gate x) :
    2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) :=
  gip_size_of_pred hk gate hC (fun c => θ ≤ c) h

/-- **Majority gate on top.** -/
theorem gip_size_majority (hk : 0 < k) (gate : ι → Gate k n)
    (hC : ∀ g, (blocks (gate g)).card < k)
    (h : ∀ x, gip x = 1 ↔ Fintype.card ι ≤ 2 * trueGates gate x) :
    2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) :=
  gip_size_of_pred hk gate hC (fun c => Fintype.card ι ≤ 2 * c) h

/-- **`MOD m` gate on top.** The gate outputs `1` when the number of true AND gates is not
divisible by `m`. -/
theorem gip_size_mod (hk : 0 < k) (gate : ι → Gate k n)
    (hC : ∀ g, (blocks (gate g)).card < k) (m : ℕ)
    (h : ∀ x, gip x = 1 ↔ ¬ m ∣ trueGates gate x) :
    2 ^ n ≤ (Fintype.card ι + 1) ^ (k * 4 ^ (k - 1)) :=
  gip_size_of_pred hk gate hC (fun c => ¬ m ∣ c) h

/-! ### Circuits that are right on most inputs -/

/-- **Lower bound for approximation.** If a `SYM ∘ AND` circuit with `s` AND gates, each
reading fewer than `k` blocks, agrees with the generalized inner product on at least three
quarters of the inputs, then `2 ^ n ≤ (2 (s + 1) ^ k) ^ (4 ^ (k - 1))`. -/
theorem gip_size_of_three_quarters (hk : 0 < k) (C : Circuit k n ι)
    (hC : ∀ g, (blocks (C.gate g)).card < k)
    (h : 3 * (2 ^ n) ^ k ≤ 4 * (Finset.univ.filter fun x => C.eval x = gip x).card) :
    2 ^ n ≤ (2 * (Fintype.card ι + 1) ^ k) ^ (4 ^ (k - 1)) ∧
      n ≤ 4 ^ (k - 1) * (k * Nat.clog 2 (Fintype.card ι + 1) + 1) := by
  obtain ⟨p, hp, hc, hl⟩ := C.exists_prot hC
  cases k with
  | zero => omega
  | succ k =>
    have hagree : 3 * (2 ^ n) ^ (k + 1) ≤ 4 * NOF.agree p := by
      rw [NOF.agree, hp]
      exact h
    obtain ⟨h1, h2⟩ := gip_cost_of_three_quarters k p hagree
    simp only [Nat.add_sub_cancel]
    exact ⟨h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) _),
      h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))⟩

end Lower

/-! ## Sanity: what circuits of this kind can do -/

section Upper

variable {k n : ℕ}

/-- The generalized inner product as a `SYM ∘ AND` circuit: for each coordinate `j` the AND of
the `k` bits `x i j`, and the parity gate on top. -/
def gipCircuit (k n : ℕ) : Circuit k n (Fin n) where
  gate j := Finset.univ.image fun i : Fin k => ((i, j), (1 : ZMod 2))
  out c := (c : ZMod 2)

theorem prod_eq_ite (f : Fin k → ZMod 2) : ∏ i, f i = if ∀ i, f i = 1 then 1 else 0 := by
  have h01 : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => h i
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h01 _ hi)

theorem holds_gipCircuit (j : Fin n) (x : Fin k → V n) :
    holds ((gipCircuit k n).gate j) x ↔ ∀ i, x i j = 1 := by
  simp [holds, gipCircuit]

/-- **The fan-in bound cannot be relaxed.** With AND gates of `k` inputs, one from each block,
`n` gates suffice for the generalized inner product. -/
theorem gipCircuit_eval (k n : ℕ) : (gipCircuit k n).eval = gip := by
  funext x
  show ((trueGates (gipCircuit k n).gate x : ℕ) : ZMod 2) = gip x
  unfold gip trueGates
  simp only [prod_eq_ite, holds_gipCircuit, Finset.sum_boole]

/-- Each AND gate of `gipCircuit` has `k` inputs. -/
theorem card_gate_gipCircuit (j : Fin n) : ((gipCircuit k n).gate j).card = k := by
  have hinj : Function.Injective fun i : Fin k => ((i, j), (1 : ZMod 2)) := fun a b h => by
    simpa using h
  simp [gipCircuit, Finset.card_image_of_injective _ hinj]

/-- Each AND gate of `gipCircuit` reads all `k` blocks. -/
theorem blocks_gipCircuit (j : Fin n) : blocks ((gipCircuit k n).gate j) = Finset.univ := by
  ext i
  simp [blocks, gipCircuit]

/-! ### Every function has a large circuit with AND gates of one input -/

/-- The number whose binary digits are the `k * n` input bits. -/
def enc (x : Fin k → V n) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin (k * n) =>
    x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = 1), 2 ^ (q : ℕ)

theorem enc_injective : Function.Injective (enc : (Fin k → V n) → ℕ) := by
  intro x y hxy
  have h01 : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
  have key : ∀ z : Fin k → V n, enc z = ∑ r ∈ (Finset.univ.filter fun q : Fin (k * n) =>
      z (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = 1).map Fin.valEmbedding,
        2 ^ r := fun z => by
    rw [Finset.sum_map]
    rfl
  rw [key x, key y] at hxy
  have hfilter := Finset.map_injective _ (Finset.geomSum_injective le_rfl hxy)
  funext i j
  have hq := Finset.ext_iff.mp hfilter (finProdFinEquiv (i, j))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hq
  exact h01 _ _ hq

/-- A circuit for an arbitrary function `f`: the input bit number `q` is repeated `2 ^ q`
times, as an AND gate with one input. The number of true gates then determines the input. -/
noncomputable def universal (f : (Fin k → V n) → ZMod 2) :
    Circuit k n (Σ q : Fin (k * n), Fin (2 ^ (q : ℕ))) where
  gate g := {(finProdFinEquiv.symm g.1, 1)}
  out c := if h : ∃ x, enc x = c then f h.choose else 0

theorem trueGates_universal (f : (Fin k → V n) → ZMod 2) (x : Fin k → V n) :
    trueGates (universal f).gate x = enc x := by
  unfold trueGates enc
  have hs : (Finset.univ.filter fun g : (Σ q : Fin (k * n), Fin (2 ^ (q : ℕ))) =>
      holds ((universal f).gate g) x) =
        (Finset.univ.filter fun q : Fin (k * n) =>
          x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = 1).sigma
          fun _ => Finset.univ := by
    ext ⟨q, t⟩
    simp [holds, universal]
  rw [hs, Finset.card_sigma]
  simp

theorem universal_eval (f : (Fin k → V n) → ZMod 2) : (universal f).eval = f := by
  funext x
  have hex : ∃ y, enc y = enc x := ⟨x, rfl⟩
  show (universal f).out (trueGates (universal f).gate x) = f x
  rw [trueGates_universal]
  show (if h : ∃ y, enc y = enc x then f h.choose else 0) = f x
  split_ifs
  exact congrArg f (enc_injective hex.choose_spec)

theorem card_universal_index (N : ℕ) :
    Fintype.card (Σ q : Fin N, Fin (2 ^ (q : ℕ))) + 1 = 2 ^ N := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun q => 2 ^ q) N, Nat.geomSum_eq le_rfl N]
  have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  simp only [Nat.add_one_sub_one, Nat.div_one]
  omega

/-- **Every function has a circuit of this kind.** Every function of `k` vectors of `n` bits is
computed by a `SYM ∘ AND` circuit with `2 ^ (k n) - 1` AND gates of one input each. -/
theorem exists_circuit_fanin_one (f : (Fin k → V n) → ZMod 2) :
    ∃ (ι : Type) (_ : Fintype ι) (C : Circuit k n ι),
      (∀ g, (C.gate g).card = 1) ∧ C.eval = f ∧ Fintype.card ι + 1 = 2 ^ (k * n) :=
  ⟨_, inferInstance, universal f, fun _ => Finset.card_singleton _, universal_eval f,
    card_universal_index (k * n)⟩

/-- **The gap that the lower bound leaves.** For `k ≥ 2` blocks of `n` bits, the generalized
inner product has a `SYM ∘ AND` circuit with AND gates of fewer than `k` inputs and
`2 ^ (k n) - 1` gates, and every such circuit has at least `2 ^ (n / (k 4 ^ (k - 1))) - 1`
gates. -/
theorem gip_size_gap (hk : 2 ≤ k) (n : ℕ) :
    (∃ (ι : Type) (_ : Fintype ι) (C : Circuit k n ι),
        (∀ g, (C.gate g).card < k) ∧ C.eval = gip ∧ Fintype.card ι + 1 = 2 ^ (k * n)) ∧
      ∀ (ι : Type) [Fintype ι] (C : Circuit k n ι), (∀ g, (C.gate g).card < k) →
        C.eval = gip → 2 ^ (n / (k * 4 ^ (k - 1))) ≤ Fintype.card ι + 1 := by
  constructor
  · obtain ⟨ι, hι, C, hC, hev, hcard⟩ := exists_circuit_fanin_one (gip : (Fin k → V n) → ZMod 2)
    exact ⟨ι, hι, C, fun g => by rw [hC g]; omega, hev, hcard⟩
  · intro ι _ C hC h
    exact (gip_size_of_fanin (by omega) C hC h).2.1

/-- A numerical instance: a `SYM ∘ AND` circuit with AND gates of at most two inputs that
computes the generalized inner product of three vectors of `4800` bits has at least
`2 ^ 100 - 1` gates. -/
example {ι : Type} [Fintype ι] (C : Circuit 3 4800 ι) (hC : ∀ g, (C.gate g).card < 3)
    (h : C.eval = gip) : 2 ^ 100 ≤ Fintype.card ι + 1 :=
  (gip_size_of_fanin (by norm_num) C hC h).2.1

end Upper

end PvsNP.SymAnd
