import Mathlib

/-!
# The Goldreich–Micali–Wigderson protocol for graph isomorphism, as counting statements

Graphs live on a vertex type `V`, and `relabel π G` is the graph `G` with every vertex `v`
renamed to `π v`. Two graphs on `V` are isomorphic exactly when one is a relabelling of the
other (`iso_iff_exists_relabel`).

One round of the protocol for the claim "`G₀` and `G₁` are isomorphic", where the prover knows
a permutation `φ` with `relabel φ G₀ = G₁`:

1. the prover picks a uniformly random permutation `π` and sends `H = relabel π G₁`;
2. the verifier sends a uniformly random bit `b`;
3. the prover answers `σ = π` if `b = 1` and `σ = π * φ` if `b = 0` (`answer φ π b`);
4. the verifier accepts iff `relabel σ G_b = H` (`Accepts`).

A transcript is a triple `(H, b, σ)` (`Transcript V`). The bit `1` is `true`.

## What is proved

* **Relabelling.** `relabel_one`, `relabel_mul` (a left action of `Equiv.Perm V`),
  `relabelIso` (`G ≃g relabel π G`), `iso_iff_exists_relabel`.
* **Completeness.** `completeness`: if `relabel φ G₀ = G₁` the honest prover is accepted for
  every `π` and `b`; `completeness_rounds` for `t` rounds.
* **Soundness `1/2`.** `iso_of_both_answers`: if one first message `H` is answered for both
  challenges then `G₀ ≃g G₁`. Hence for non-isomorphic graphs `soundness_round`: at most one of
  the two challenges is accepted, and `soundness_round_prob`: acceptance probability `≤ 1/2`.
* **Soundness `2 ^ (-t)`.** A `Prover` is an arbitrary adaptive strategy: its first message is
  a function of the earlier challenges, its answer a function of those and of the current
  challenge. `soundness_rounds`: for non-isomorphic graphs it is accepted in all `t` rounds on
  at most one challenge string `Fin t → Bool`; `soundness_rounds_prob`: the fraction is at most
  `(1/2) ^ t`; `soundness_rounds_tight`: a prover that guesses the challenges attains this.
  (A randomized prover is a mixture of such strategies, so the bound holds for it too; that
  averaging step is not stated.)
* **Perfect zero knowledge, honest verifier.** The real `view` maps coins `(π, b)` to
  `(relabel π G₁, b, answer φ π b)`; the simulator `sim`, which does not use `φ`, maps coins
  `(σ, b)` to `(relabel σ G_b, b, σ)`. `view_eq_sim_comp`: `view = sim ∘ coinEquiv φ` for the
  bijection `coinEquiv φ (π, b) = (answer φ π b, b)` of the coin space. Hence `hvzk_multiset`
  (the two maps give the same multiset of transcripts) and `hvzk_card` (every transcript has
  equally many preimages under both). Both coin spaces are the same finite set with the uniform
  distribution, so equal counts are equal probabilities.
* **Perfect zero knowledge, arbitrary verifier.** A cheating verifier computes its challenge
  from the first message by an arbitrary function `ch : SimpleGraph V → Bool`; the real view
  is `realView`, a function of the prover's coin `π` alone. The simulator draws `(σ, b)`,
  and its attempt succeeds (`SimSuccess`) when `ch (relabel σ G_b) = b`. Then
  `sim_success_card`: exactly `|Perm V|` of the `2 * |Perm V|` coins succeed
  (`sim_success_prob`: probability exactly `1/2`); `zk_card`: for every transcript `τ`,
  `#{(σ, b) | success ∧ sim (σ, b) = τ} = #{π | realView π = τ}`; `zk_multiset`, `zk_prob`:
  conditioned on success the simulator's output is distributed exactly as the real view.
  `firstMessage_multiset` is the reason: the first message is distributed identically
  whichever of the two graphs is relabelled. (A randomized verifier is a mixture of such
  functions `ch`; the statements hold for each fixed choice of its coins.)
* **Bounded number of attempts.** `simRetry` runs the simulator on a list of `k` coin pairs
  and outputs the transcript of the first successful attempt, or `none`. `simRetry_fail_prob`:
  it gives up with probability exactly `(1/2) ^ k`; `simRetry_output_prob`: it outputs each
  transcript `τ` with probability exactly `1 - (1/2) ^ k` times the real probability of `τ`
  (counting forms: `simRetry_card_none`, `simRetry_card_some`).
* **Sequential rounds, adaptive verifier.** The verifier's challenge may depend on all earlier
  round transcripts (`realRun`, `simRun`, `SimRunSuccess`). `seq_sim_success_card`: the
  simulator succeeds in all `t` rounds on exactly `|Perm V| ^ t` coin vectors; `seq_zk_card`,
  `seq_zk_prob`: conditioned on that, its output list equals the real interaction in
  distribution. The single-round statements hold for every `ch`, in particular for the
  verifier's challenge function after any fixed history, which is what a simulator that
  retries each round separately uses.
* **Sanity.** `not_iso_bot_top`: non-isomorphic graphs exist, so the soundness hypotheses are
  satisfiable; `sim_success_card_bot_top`: without an isomorphism the success count of the
  simulator can be `2 * |Perm V|` instead of `|Perm V|`; `ex_relabel`, `ex_ne`: an explicit
  pair of different isomorphic graphs with its `φ`.

## Ideas of the proofs

Soundness: `relabel σ₀ G₀ = H = relabel σ₁ G₁` gives `relabel (σ₁⁻¹ * σ₀) G₀ = G₁`. For `t`
rounds, two accepted challenge strings agree at every round by strong induction: if they agree
before round `n`, the prover sent the same first message in round `n`, so they agree there.
Zero knowledge: `relabel (answer φ π b) G_b = relabel π G₁` (`relabel_answer`), so the
simulator on coins `(answer φ π b, b)` outputs the real transcript of `(π, b)`. Against a
cheating verifier, `π ↦ (answer φ π b, b)` with `b = ch (relabel π G₁)` is an injection of the
prover's coins onto the successful simulator coins (`filter_simSuccess`).

## What is not proved

These are exact counting statements about the protocol's transcripts; probabilities appear
only as ratios of counts over uniformly distributed finite coin spaces. The complexity classes
IP and ZK, interactive Turing machines, polynomial-time (or expected polynomial-time)
simulators and verifiers are not formalized: the simulator here is a plain function, nothing
is said about its running time, and its retry loop is modelled only with a fixed bound on the
number of attempts (and, for sequential rounds, only through the distribution conditioned on
success). The consequence "graph isomorphism is unlikely to be NP-complete" is not formalized
either. Nothing in this file says anything about P versus NP.

The counting statements about sets of transcripts take an instance
`[DecidableEq (SimpleGraph V)]`, used only to form the filtered finsets; they hold for every
such instance (for example the classical one). The multiset forms need no such instance.
-/

namespace PvsNP.ZKGI

open Finset

/-! ## Relabelling a graph by a permutation of its vertices -/

section Relabel

variable {V : Type*}

/-- `relabel π G` is the graph `G` with every vertex `v` renamed to `π v`:
`π a` and `π b` are adjacent in `relabel π G` exactly when `a` and `b` are adjacent in `G`. -/
def relabel (π : Equiv.Perm V) (G : SimpleGraph V) : SimpleGraph V :=
  G.comap π.symm

/-- Adjacency in the relabelled graph. -/
@[simp]
theorem relabel_adj (π : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (relabel π G).Adj a b ↔ G.Adj (π.symm a) (π.symm b) :=
  Iff.rfl

/-- Adjacency in the relabelled graph, read at the renamed vertices. -/
theorem relabel_adj_apply (π : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (relabel π G).Adj (π a) (π b) ↔ G.Adj a b := by
  simp

/-- Relabelling by the identity permutation does nothing. -/
@[simp]
theorem relabel_one (G : SimpleGraph V) : relabel 1 G = G := by
  ext a b
  exact Iff.rfl

/-- Relabelling by a product is relabelling twice: `relabel` is a left action. -/
theorem relabel_mul (π σ : Equiv.Perm V) (G : SimpleGraph V) :
    relabel (π * σ) G = relabel π (relabel σ G) := by
  ext a b
  simp [Equiv.Perm.mul_def]

/-- Relabelling by `π⁻¹` undoes relabelling by `π`. -/
@[simp]
theorem relabel_inv_relabel (π : Equiv.Perm V) (G : SimpleGraph V) :
    relabel π⁻¹ (relabel π G) = G := by
  rw [← relabel_mul, inv_mul_cancel, relabel_one]

/-- Relabelling by `π` undoes relabelling by `π⁻¹`. -/
@[simp]
theorem relabel_relabel_inv (π : Equiv.Perm V) (G : SimpleGraph V) :
    relabel π (relabel π⁻¹ G) = G := by
  rw [← relabel_mul, mul_inv_cancel, relabel_one]

/-- Relabelling by a fixed permutation is injective on graphs. -/
theorem relabel_injective (π : Equiv.Perm V) : Function.Injective (relabel π) := by
  intro G H h
  rw [← relabel_inv_relabel π G, h, relabel_inv_relabel]

/-- The permutation `π` itself is an isomorphism from `G` onto `relabel π G`. -/
def relabelIso (π : Equiv.Perm V) (G : SimpleGraph V) : G ≃g relabel π G where
  toEquiv := π
  map_rel_iff' := by
    intro a b
    simp

/-- The isomorphism `relabelIso π G` acts on vertices as `π`. -/
@[simp]
theorem relabelIso_apply (π : Equiv.Perm V) (G : SimpleGraph V) (v : V) :
    relabelIso π G v = π v :=
  rfl

/-- Two graphs on the same vertex set are isomorphic exactly when one is a relabelling of the
other. -/
theorem iso_iff_exists_relabel (G H : SimpleGraph V) :
    Nonempty (G ≃g H) ↔ ∃ π : Equiv.Perm V, relabel π G = H := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, ?_⟩
    ext a b
    rw [relabel_adj]
    exact e.symm.map_rel_iff
  · rintro ⟨π, rfl⟩
    exact ⟨relabelIso π G⟩

/-- Relabelling the empty graph gives the empty graph. -/
@[simp]
theorem relabel_bot (π : Equiv.Perm V) : relabel π (⊥ : SimpleGraph V) = ⊥ := by
  ext a b
  simp

/-- Relabelling the complete graph gives the complete graph. -/
@[simp]
theorem relabel_top (π : Equiv.Perm V) : relabel π (⊤ : SimpleGraph V) = ⊤ := by
  ext a b
  simp

end Relabel

/-! ## The protocol -/

section Protocol

variable {V : Type*}

/-- A transcript of one round: the prover's first message `H`, the verifier's challenge bit
`b`, and the prover's answer `σ`. -/
abbrev Transcript (V : Type*) := SimpleGraph V × Bool × Equiv.Perm V

/-- The graph `G_b` that the challenge `b` points at: `G₁` for `b = true` (the bit `1`) and
`G₀` for `b = false` (the bit `0`). -/
def pick (G₀ G₁ : SimpleGraph V) (b : Bool) : SimpleGraph V :=
  if b then G₁ else G₀

/-- The challenge `1` points at `G₁`. -/
@[simp]
theorem pick_true (G₀ G₁ : SimpleGraph V) : pick G₀ G₁ true = G₁ :=
  rfl

/-- The challenge `0` points at `G₀`. -/
@[simp]
theorem pick_false (G₀ G₁ : SimpleGraph V) : pick G₀ G₁ false = G₀ :=
  rfl

/-- The honest prover's answer to challenge `b`, when its secret is `φ` and its coin is `π`:
`π` itself for `b = 1`, and `π * φ` for `b = 0`. -/
def answer (φ π : Equiv.Perm V) (b : Bool) : Equiv.Perm V :=
  if b then π else π * φ

/-- To the challenge `1` the honest prover answers with its coin `π`. -/
@[simp]
theorem answer_true (φ π : Equiv.Perm V) : answer φ π true = π :=
  rfl

/-- To the challenge `0` the honest prover answers with `π * φ`. -/
@[simp]
theorem answer_false (φ π : Equiv.Perm V) : answer φ π false = π * φ :=
  rfl

/-- The verifier's test on a transcript `(H, b, σ)`: accept iff `relabel σ G_b = H`. -/
def Accepts (G₀ G₁ : SimpleGraph V) (τ : Transcript V) : Prop :=
  relabel τ.2.2 (pick G₀ G₁ τ.2.1) = τ.1

/-- The verifier's test is decidable once equality of graphs is. -/
instance Accepts.decidablePred [DecidableEq (SimpleGraph V)] (G₀ G₁ : SimpleGraph V) :
    DecidablePred (Accepts G₀ G₁) :=
  fun τ => inferInstanceAs (Decidable (relabel τ.2.2 (pick G₀ G₁ τ.2.1) = τ.1))

/-! ### Part 1: completeness -/

/-- The key identity behind the honest prover: if `relabel φ G₀ = G₁`, the answer `σ` to
challenge `b` relabels `G_b` to the first message `relabel π G₁`. -/
theorem relabel_answer {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (π : Equiv.Perm V) (b : Bool) :
    relabel (answer φ π b) (pick G₀ G₁ b) = relabel π G₁ := by
  cases b
  · rw [answer_false, pick_false, relabel_mul, hφ]
  · rfl

/-- **Completeness.** If `relabel φ G₀ = G₁`, the honest prover is accepted for every coin
`π` and every challenge `b`. -/
theorem completeness {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (π : Equiv.Perm V) (b : Bool) :
    Accepts G₀ G₁ (relabel π G₁, b, answer φ π b) :=
  relabel_answer hφ π b

/-! ### Part 2: soundness, one round -/

/-- If one first message `H` can be answered for both challenges, the two graphs are
isomorphic. -/
theorem iso_of_both_answers {G₀ G₁ H : SimpleGraph V} {σ₀ σ₁ : Equiv.Perm V}
    (h₀ : relabel σ₀ G₀ = H) (h₁ : relabel σ₁ G₁ = H) : Nonempty (G₀ ≃g G₁) := by
  rw [iso_iff_exists_relabel]
  refine ⟨σ₁⁻¹ * σ₀, ?_⟩
  rw [relabel_mul, h₀, ← h₁, relabel_inv_relabel]

/-- **Soundness, one round.** If the graphs are not isomorphic then, whatever first message
`H` and whatever answers `ans b` a prover uses, the two challenges are not both accepted. -/
theorem not_both_accepted {G₀ G₁ : SimpleGraph V} (hni : ¬ Nonempty (G₀ ≃g G₁))
    (H : SimpleGraph V) (ans : Bool → Equiv.Perm V) :
    ¬ (Accepts G₀ G₁ (H, false, ans false) ∧ Accepts G₀ G₁ (H, true, ans true)) :=
  fun h => hni (iso_of_both_answers h.1 h.2)

/-- **Soundness, one round, counting form.** If the graphs are not isomorphic, at most one of
the two challenges is accepted. -/
theorem soundness_round [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    (hni : ¬ Nonempty (G₀ ≃g G₁)) (H : SimpleGraph V) (ans : Bool → Equiv.Perm V) :
    #{b : Bool | Accepts G₀ G₁ (H, b, ans b)} ≤ 1 := by
  rw [Finset.card_le_one]
  intro b hb b' hb'
  rw [Finset.mem_filter] at hb hb'
  by_contra hne
  apply not_both_accepted hni H ans
  cases b <;> cases b' <;> simp_all

/-- **Soundness, one round, as a probability.** A prover for non-isomorphic graphs is accepted
on at most half of the challenges. -/
theorem soundness_round_prob [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    (hni : ¬ Nonempty (G₀ ≃g G₁)) (H : SimpleGraph V) (ans : Bool → Equiv.Perm V) :
    (#{b : Bool | Accepts G₀ G₁ (H, b, ans b)} : ℚ) / Fintype.card Bool ≤ 1 / 2 := by
  have h := soundness_round hni H ans
  have h' : (#{b : Bool | Accepts G₀ G₁ (H, b, ans b)} : ℚ) ≤ 1 := by exact_mod_cast h
  rw [Fintype.card_bool]
  push_cast
  linarith

end Protocol

/-! ### Part 2, continued: `t` sequential rounds against an adaptive prover -/

section Rounds

variable {V : Type*}

/-- An arbitrary (possibly cheating, adaptive) prover for sequential repetition of the
protocol. In each round it chooses its first message as a function of the challenges of the
earlier rounds, and its answer as a function of those and of the current challenge. -/
structure Prover (V : Type*) where
  /-- The first message of the next round, given the list of challenges seen so far. -/
  commit : List Bool → SimpleGraph V
  /-- The answer in the current round, given the earlier challenges and the current one. -/
  respond : List Bool → Bool → Equiv.Perm V

/-- The challenges of the rounds before round `i`, in order. -/
def history {t : ℕ} (c : Fin t → Bool) (i : Fin t) : List Bool :=
  List.ofFn fun j : Fin i => c (Fin.castLE i.isLt.le j)

/-- Before round `i` exactly `i` challenges have been seen. -/
@[simp]
theorem history_length {t : ℕ} (c : Fin t → Bool) (i : Fin t) : (history c i).length = i := by
  simp [history]

/-- Two challenge strings that agree before round `i` have the same history at round `i`. -/
theorem history_congr {t : ℕ} {c c' : Fin t → Bool} {i : Fin t}
    (h : ∀ j : Fin t, j < i → c j = c' j) : history c i = history c' i := by
  unfold history
  congr 1
  funext j
  exact h _ (by simp [Fin.lt_def])

/-- The transcript of round `i` when the prover `P` meets the challenge string `c`. -/
def Prover.transcript (P : Prover V) {t : ℕ} (c : Fin t → Bool) (i : Fin t) : Transcript V :=
  (P.commit (history c i), c i, P.respond (history c i) (c i))

/-- The verifier accepts in every one of the `t` rounds. -/
def Prover.AllAccept (P : Prover V) (G₀ G₁ : SimpleGraph V) {t : ℕ} (c : Fin t → Bool) :
    Prop :=
  ∀ i, Accepts G₀ G₁ (P.transcript c i)

/-- Acceptance in all rounds is decidable once equality of graphs is. -/
instance Prover.AllAccept.decidablePred [DecidableEq (SimpleGraph V)] (P : Prover V)
    (G₀ G₁ : SimpleGraph V) (t : ℕ) : DecidablePred (P.AllAccept G₀ G₁ (t := t)) :=
  fun c => inferInstanceAs (Decidable (∀ i, Accepts G₀ G₁ (P.transcript c i)))

/-- If the graphs are not isomorphic, two challenge strings on which the same prover is
accepted in every round are equal: at the first round where they differ the prover has sent
the same first message and answered both challenges. -/
theorem allAccept_unique {G₀ G₁ : SimpleGraph V} (hni : ¬ Nonempty (G₀ ≃g G₁)) (P : Prover V)
    {t : ℕ} {c c' : Fin t → Bool} (hc : P.AllAccept G₀ G₁ c) (hc' : P.AllAccept G₀ G₁ c') :
    c = c' := by
  have key : ∀ n (h : n < t), c ⟨n, h⟩ = c' ⟨n, h⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h
      have hh : history c ⟨n, h⟩ = history c' ⟨n, h⟩ :=
        history_congr fun j hj => ih j hj j.isLt
      have h1 : relabel (P.respond (history c ⟨n, h⟩) (c ⟨n, h⟩)) (pick G₀ G₁ (c ⟨n, h⟩)) =
          P.commit (history c ⟨n, h⟩) := hc ⟨n, h⟩
      have h2 : relabel (P.respond (history c' ⟨n, h⟩) (c' ⟨n, h⟩)) (pick G₀ G₁ (c' ⟨n, h⟩)) =
          P.commit (history c' ⟨n, h⟩) := hc' ⟨n, h⟩
      rw [← hh] at h2
      by_contra hne
      cases hb : c ⟨n, h⟩ <;> cases hb' : c' ⟨n, h⟩
      · exact hne (hb.trans hb'.symm)
      · rw [hb, pick_false] at h1
        rw [hb', pick_true] at h2
        exact hni (iso_of_both_answers h1 h2)
      · rw [hb, pick_true] at h1
        rw [hb', pick_false] at h2
        exact hni (iso_of_both_answers h2 h1)
      · exact hne (hb.trans hb'.symm)
  funext i
  exact key i i.isLt

/-- **Soundness, `t` rounds, counting form.** If the graphs are not isomorphic, every adaptive
prover is accepted in all `t` rounds on at most one of the `2 ^ t` challenge strings. -/
theorem soundness_rounds [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    (hni : ¬ Nonempty (G₀ ≃g G₁)) (P : Prover V) (t : ℕ) :
    #{c : Fin t → Bool | P.AllAccept G₀ G₁ c} ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc c' hc'
  rw [Finset.mem_filter] at hc hc'
  exact allAccept_unique hni P hc.2 hc'.2

/-- **Soundness, `t` rounds, as a probability.** If the graphs are not isomorphic, every
adaptive prover is accepted in all `t` rounds with probability at most `2 ^ (-t)` over a
uniformly random challenge string. -/
theorem soundness_rounds_prob [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    (hni : ¬ Nonempty (G₀ ≃g G₁)) (P : Prover V) (t : ℕ) :
    (#{c : Fin t → Bool | P.AllAccept G₀ G₁ c} : ℚ) / Fintype.card (Fin t → Bool) ≤
      (1 / 2) ^ t := by
  have h : (#{c : Fin t → Bool | P.AllAccept G₀ G₁ c} : ℚ) ≤ 1 := by
    exact_mod_cast soundness_rounds hni P t
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_div_pow]
  push_cast
  gcongr

/-- The honest prover, written as a `Prover`: in round `n` it uses the coin `πs n`. -/
def honestProver (G₁ : SimpleGraph V) (φ : Equiv.Perm V) (πs : ℕ → Equiv.Perm V) :
    Prover V where
  commit h := relabel (πs h.length) G₁
  respond h b := answer φ (πs h.length) b

/-- **Completeness, `t` rounds.** If `relabel φ G₀ = G₁`, the honest prover is accepted in all
rounds, for every choice of its coins and every challenge string. -/
theorem completeness_rounds {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (πs : ℕ → Equiv.Perm V) {t : ℕ} (c : Fin t → Bool) :
    (honestProver G₁ φ πs).AllAccept G₀ G₁ c :=
  fun _ => completeness hφ _ _

/-- A cheating prover that bets on the challenges `g 0, g 1, …`: in round `n` it sends
`G_{g n}` itself and answers with the identity permutation. -/
def guessProver (G₀ G₁ : SimpleGraph V) (g : ℕ → Bool) : Prover V where
  commit h := pick G₀ G₁ (g h.length)
  respond _ _ := 1

/-- The guessing prover is accepted in every round when its bet is right. -/
theorem guessProver_allAccept (G₀ G₁ : SimpleGraph V) (g : ℕ → Bool) (t : ℕ) :
    (guessProver G₀ G₁ g).AllAccept G₀ G₁ (fun i : Fin t => g i) := by
  intro i
  show relabel 1 (pick G₀ G₁ (g i)) = pick G₀ G₁ (g (history (fun i : Fin t => g i) i).length)
  rw [relabel_one, history_length]

/-- **The bound `2 ^ (-t)` is attained.** For non-isomorphic graphs the guessing prover is
accepted on exactly one challenge string. -/
theorem soundness_rounds_tight [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    (hni : ¬ Nonempty (G₀ ≃g G₁)) (g : ℕ → Bool) (t : ℕ) :
    #{c : Fin t → Bool | (guessProver G₀ G₁ g).AllAccept G₀ G₁ c} = 1 := by
  apply le_antisymm (soundness_rounds hni _ t)
  rw [Nat.succ_le_iff, Finset.card_pos]
  exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, guessProver_allAccept G₀ G₁ g t⟩⟩

end Rounds

/-! ## Zero knowledge -/

section ZeroKnowledge

variable {V : Type*}

/-- The honest-verifier view of one round, as a function of the prover's coin `π` and the
verifier's coin `b`: the transcript `(relabel π G₁, b, answer)`. -/
def view (G₁ : SimpleGraph V) (φ : Equiv.Perm V) (p : Equiv.Perm V × Bool) : Transcript V :=
  (relabel p.1 G₁, p.2, answer φ p.1 p.2)

/-- The simulator. It does not know `φ`: from coins `(σ, b)` it outputs the transcript
`(relabel σ G_b, b, σ)`. -/
def sim (G₀ G₁ : SimpleGraph V) (p : Equiv.Perm V × Bool) : Transcript V :=
  (relabel p.1 (pick G₀ G₁ p.2), p.2, p.1)

/-- The bijection of coins `(π, b) ↦ (answer φ π b, b)` that turns the real view into the
simulator's output. -/
def coinEquiv (φ : Equiv.Perm V) : Equiv.Perm V × Bool ≃ Equiv.Perm V × Bool where
  toFun p := (answer φ p.1 p.2, p.2)
  invFun p := (answer φ⁻¹ p.1 p.2, p.2)
  left_inv := by
    rintro ⟨π, b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨π, b⟩
    cases b <;> simp

/-- The coin bijection, applied. -/
@[simp]
theorem coinEquiv_apply (φ : Equiv.Perm V) (p : Equiv.Perm V × Bool) :
    coinEquiv φ p = (answer φ p.1 p.2, p.2) :=
  rfl

/-- The inverse of the coin bijection uses `φ⁻¹` in place of `φ`. -/
@[simp]
theorem coinEquiv_symm_apply (φ : Equiv.Perm V) (p : Equiv.Perm V × Bool) :
    (coinEquiv φ).symm p = (answer φ⁻¹ p.1 p.2, p.2) :=
  rfl

/-- Every transcript the simulator outputs is an accepting one. -/
theorem accepts_sim (G₀ G₁ : SimpleGraph V) (p : Equiv.Perm V × Bool) :
    Accepts G₀ G₁ (sim G₀ G₁ p) :=
  rfl

/-- The simulator run on the coins `coinEquiv φ p` outputs the real view on the coins `p`. -/
theorem sim_coinEquiv {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (p : Equiv.Perm V × Bool) : sim G₀ G₁ (coinEquiv φ p) = view G₁ φ p := by
  simp only [sim, view, coinEquiv_apply, relabel_answer hφ]

/-- **Perfect honest-verifier zero knowledge, bijection form.** If `relabel φ G₀ = G₁`, the
real view is the simulator composed with a bijection of the coin space. -/
theorem view_eq_sim_comp {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) : view G₁ φ = sim G₀ G₁ ∘ coinEquiv φ :=
  funext fun p => (sim_coinEquiv hφ p).symm

variable [Fintype V] [DecidableEq V]

/-- **Perfect honest-verifier zero knowledge, multiset form.** If `relabel φ G₀ = G₁`, listing
the real view over all coins and listing the simulator's output over all coins give the same
multiset of transcripts. -/
theorem hvzk_multiset {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁) :
    (Finset.univ : Finset (Equiv.Perm V × Bool)).val.map (view G₁ φ) =
      (Finset.univ : Finset (Equiv.Perm V × Bool)).val.map (sim G₀ G₁) := by
  rw [view_eq_sim_comp hφ, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **Perfect honest-verifier zero knowledge, counting form.** If `relabel φ G₀ = G₁`, every
transcript `τ` is produced by the real interaction on exactly as many coins as by the
simulator. -/
theorem hvzk_card [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (τ : Transcript V) :
    #{p : Equiv.Perm V × Bool | view G₁ φ p = τ} =
      #{p : Equiv.Perm V × Bool | sim G₀ G₁ p = τ} := by
  apply Finset.card_equiv (coinEquiv φ)
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sim_coinEquiv hφ]

end ZeroKnowledge

/-! ### Part 4: perfect zero knowledge against an arbitrary verifier -/

section Cheating

variable {V : Type*}

/-- The real view of one round against a cheating verifier, which computes its challenge from
the first message by an arbitrary function `ch`. The only coin is the prover's `π`. -/
def realView (G₁ : SimpleGraph V) (φ : Equiv.Perm V) (ch : SimpleGraph V → Bool)
    (π : Equiv.Perm V) : Transcript V :=
  view G₁ φ (π, ch (relabel π G₁))

/-- In the real view the challenge is the verifier's function of the first message. -/
theorem realView_challenge (G₁ : SimpleGraph V) (φ : Equiv.Perm V) (ch : SimpleGraph V → Bool)
    (π : Equiv.Perm V) : (realView G₁ φ ch π).2.1 = ch (realView G₁ φ ch π).1 :=
  rfl

/-- The real view against any verifier is an accepting transcript. -/
theorem accepts_realView {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) (π : Equiv.Perm V) : Accepts G₀ G₁ (realView G₁ φ ch π) :=
  completeness hφ π _

/-- The simulator's attempt on coins `(σ, b)` succeeds against the verifier `ch` when the
verifier, shown the simulated first message `relabel σ G_b`, asks exactly the challenge `b`
that the simulator prepared for. On failure the simulator discards the attempt and retries. -/
def SimSuccess (G₀ G₁ : SimpleGraph V) (ch : SimpleGraph V → Bool)
    (p : Equiv.Perm V × Bool) : Prop :=
  ch (relabel p.1 (pick G₀ G₁ p.2)) = p.2

/-- Success of an attempt is decidable: it is an equation between two bits. -/
instance SimSuccess.decidablePred (G₀ G₁ : SimpleGraph V) (ch : SimpleGraph V → Bool) :
    DecidablePred (SimSuccess G₀ G₁ ch) :=
  fun p => inferInstanceAs (Decidable (ch (relabel p.1 (pick G₀ G₁ p.2)) = p.2))

/-- On a successful attempt the simulator's output has the challenge the verifier would ask. -/
theorem sim_challenge_of_success {G₀ G₁ : SimpleGraph V} {ch : SimpleGraph V → Bool}
    {p : Equiv.Perm V × Bool} (hp : SimSuccess G₀ G₁ ch p) :
    (sim G₀ G₁ p).2.1 = ch (sim G₀ G₁ p).1 :=
  hp.symm

/-- The simulator coins that reproduce the real interaction with prover coin `π`. -/
def simCoin (G₁ : SimpleGraph V) (φ : Equiv.Perm V) (ch : SimpleGraph V → Bool)
    (π : Equiv.Perm V) : Equiv.Perm V × Bool :=
  coinEquiv φ (π, ch (relabel π G₁))

/-- On the coins `simCoin π` the simulator outputs the real view with prover coin `π`. -/
theorem sim_simCoin {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) (π : Equiv.Perm V) :
    sim G₀ G₁ (simCoin G₁ φ ch π) = realView G₁ φ ch π :=
  sim_coinEquiv hφ _

/-- Success of the simulator, read through the coin bijection: the coins `coinEquiv φ (π, b)`
succeed exactly when the verifier's challenge on `relabel π G₁` is `b`. -/
theorem simSuccess_coinEquiv {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (π : Equiv.Perm V) (b : Bool) :
    SimSuccess G₀ G₁ ch (coinEquiv φ (π, b)) ↔ ch (relabel π G₁) = b := by
  unfold SimSuccess
  simp only [coinEquiv_apply]
  rw [relabel_answer hφ]

/-- The simulator succeeds on the coins `simCoin π`. -/
theorem simSuccess_simCoin {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (π : Equiv.Perm V) :
    SimSuccess G₀ G₁ ch (simCoin G₁ φ ch π) :=
  (simSuccess_coinEquiv hφ ch π _).mpr rfl

/-- Different prover coins correspond to different simulator coins. -/
theorem simCoin_injective (G₁ : SimpleGraph V) (φ : Equiv.Perm V) (ch : SimpleGraph V → Bool) :
    Function.Injective (simCoin G₁ φ ch) := by
  intro π π' h
  exact congrArg Prod.fst ((coinEquiv φ).injective h)

/-- The successful simulator coins are exactly the coins `simCoin π`. -/
theorem simSuccess_iff_exists_simCoin {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (p : Equiv.Perm V × Bool) :
    SimSuccess G₀ G₁ ch p ↔ ∃ π, simCoin G₁ φ ch π = p := by
  constructor
  · intro hp
    obtain ⟨⟨π, b⟩, rfl⟩ := (coinEquiv φ).surjective p
    rw [simSuccess_coinEquiv hφ] at hp
    exact ⟨π, by rw [simCoin, hp]⟩
  · rintro ⟨π, rfl⟩
    exact simSuccess_simCoin hφ ch π

variable [Fintype V] [DecidableEq V]

/-- **The first message hides which graph was relabelled.** If `relabel φ G₀ = G₁`, relabelling
`G₁` by all permutations and relabelling `G₀` by all permutations give the same multiset of
graphs: `σ ↦ σ * φ` matches `relabel σ G₁` with `relabel (σ * φ) G₀`. -/
theorem firstMessage_multiset {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) :
    (Finset.univ : Finset (Equiv.Perm V)).val.map (fun σ => relabel σ G₁) =
      (Finset.univ : Finset (Equiv.Perm V)).val.map (fun σ => relabel σ G₀) := by
  have h : (fun σ => relabel σ G₁) = (fun σ => relabel σ G₀) ∘ Equiv.mulRight φ := by
    funext σ
    simp [relabel_mul, hφ]
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The set of successful simulator coins is the injective image of the prover's coin space
under `simCoin`. -/
theorem filter_simSuccess {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) :
    ({p | SimSuccess G₀ G₁ ch p} : Finset (Equiv.Perm V × Bool)) =
      Finset.univ.map ⟨simCoin G₁ φ ch, simCoin_injective G₁ φ ch⟩ := by
  ext p
  simp [simSuccess_iff_exists_simCoin hφ]

/-- **The simulator succeeds on exactly half of its coins.** If `relabel φ G₀ = G₁` then,
whatever the verifier's challenge function, the number of successful coins `(σ, b)` is the
number of permutations, i.e. half of all coins. -/
theorem sim_success_card {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) :
    #{p : Equiv.Perm V × Bool | SimSuccess G₀ G₁ ch p} = Fintype.card (Equiv.Perm V) := by
  rw [filter_simSuccess hφ, Finset.card_map, Finset.card_univ]

/-- **The simulator's success probability is exactly `1 / 2`.** -/
theorem sim_success_prob {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) :
    (#{p : Equiv.Perm V × Bool | SimSuccess G₀ G₁ ch p} : ℚ) /
      Fintype.card (Equiv.Perm V × Bool) = 1 / 2 := by
  have hpos : (0 : ℚ) < Fintype.card (Equiv.Perm V) := by exact_mod_cast Fintype.card_pos
  rw [sim_success_card hφ, Fintype.card_prod, Fintype.card_bool]
  push_cast
  field_simp

/-- **Perfect zero knowledge against an arbitrary verifier, multiset form.** If
`relabel φ G₀ = G₁`, listing the simulator's output over its successful coins gives the same
multiset of transcripts as listing the real view over the prover's coins. -/
theorem zk_multiset {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) :
    ({p | SimSuccess G₀ G₁ ch p} : Finset (Equiv.Perm V × Bool)).val.map (sim G₀ G₁) =
      (Finset.univ : Finset (Equiv.Perm V)).val.map (realView G₁ φ ch) := by
  rw [filter_simSuccess hφ, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun π _ => sim_simCoin hφ ch π

/-- **Perfect zero knowledge against an arbitrary verifier, counting form.** If
`relabel φ G₀ = G₁`, every transcript `τ` is output by the simulator on exactly as many
successful coins as there are prover coins on which the real interaction produces `τ`. -/
theorem zk_card [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (τ : Transcript V) :
    #{p : Equiv.Perm V × Bool | SimSuccess G₀ G₁ ch p ∧ sim G₀ G₁ p = τ} =
      #{π : Equiv.Perm V | realView G₁ φ ch π = τ} := by
  rw [← Finset.filter_filter, filter_simSuccess hφ, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro π _
  simp [sim_simCoin hφ]

/-- **Perfect zero knowledge against an arbitrary verifier, as probabilities.** Conditioned on
success, the simulator outputs each transcript `τ` with exactly the probability with which
the real interaction produces `τ`. -/
theorem zk_prob [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (τ : Transcript V) :
    (#{p : Equiv.Perm V × Bool | SimSuccess G₀ G₁ ch p ∧ sim G₀ G₁ p = τ} : ℚ) /
        #{p : Equiv.Perm V × Bool | SimSuccess G₀ G₁ ch p} =
      (#{π : Equiv.Perm V | realView G₁ φ ch π = τ} : ℚ) / Fintype.card (Equiv.Perm V) := by
  rw [zk_card hφ, sim_success_card hφ]

end Cheating

/-! ### Part 4, continued: the simulator with a bounded number of attempts -/

section Retry

/-- Scan a list for its first element satisfying `S` and return the image of that element
under `f`, or `none` if no element satisfies `S`. With the list read as a sequence of
independent attempts this is rejection sampling with a bounded number of attempts. -/
def firstHit {α β : Type*} (S : α → Prop) [DecidablePred S] (f : α → β) : List α → Option β
  | [] => none
  | a :: as => if S a then some (f a) else firstHit S f as

/-- `firstHit` fails exactly when no attempt satisfies `S`. -/
theorem firstHit_eq_none_iff {α β : Type*} (S : α → Prop) [DecidablePred S] (f : α → β)
    (l : List α) : firstHit S f l = none ↔ ∀ a ∈ l, ¬ S a := by
  induction l with
  | nil => simp [firstHit]
  | cons a as ih =>
    by_cases h : S a
    · simp [firstHit, h]
    · simp [firstHit, h, ih]

/-- The number of attempt vectors of length `k` on which `firstHit` fails. -/
theorem card_firstHit_none {α β : Type*} [Fintype α] (S : α → Prop) [DecidablePred S]
    (f : α → β) (k : ℕ) :
    #{v : Fin k → α | firstHit S f (List.ofFn v) = none} = #{a : α | ¬ S a} ^ k := by
  have h : ({v : Fin k → α | firstHit S f (List.ofFn v) = none} : Finset (Fin k → α)) =
      Fintype.piFinset fun _ : Fin k => ({a : α | ¬ S a} : Finset α) := by
    ext v
    simp [firstHit_eq_none_iff, List.mem_ofFn]
  rw [h, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Recurrence for the number of attempt vectors on which `firstHit` returns `y`: either the
first attempt satisfies `S` and has image `y`, or it fails `S` and the remaining attempts
return `y`. -/
theorem card_firstHit_some_succ {α β : Type*} [Fintype α] [DecidableEq β] (S : α → Prop)
    [DecidablePred S] (f : α → β) (y : β) (k : ℕ) :
    #{v : Fin (k + 1) → α | firstHit S f (List.ofFn v) = some y} =
      #{a : α | S a ∧ f a = y} * Fintype.card α ^ k +
        #{a : α | ¬ S a} * #{v : Fin k → α | firstHit S f (List.ofFn v) = some y} := by
  classical
  have h1 : #{v : Fin (k + 1) → α | firstHit S f (List.ofFn v) = some y} =
      #{q : α × (Fin k → α) | firstHit S f (q.1 :: List.ofFn q.2) = some y} := by
    symm
    apply Finset.card_equiv (Fin.consEquiv fun _ : Fin (k + 1) => α)
    intro q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.consEquiv_apply,
      List.ofFn_cons]
  have h2 : ({q : α × (Fin k → α) | firstHit S f (q.1 :: List.ofFn q.2) = some y} :
        Finset (α × (Fin k → α))) =
      (({a : α | S a ∧ f a = y} : Finset α) ×ˢ (Finset.univ : Finset (Fin k → α))) ∪
        (({a : α | ¬ S a} : Finset α) ×ˢ
          ({v : Fin k → α | firstHit S f (List.ofFn v) = some y} : Finset (Fin k → α))) := by
    ext ⟨a, w⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union,
      Finset.mem_product, firstHit]
    by_cases h : S a <;> simp [h]
  have h3 : Disjoint
      (({a : α | S a ∧ f a = y} : Finset α) ×ˢ (Finset.univ : Finset (Fin k → α)))
      (({a : α | ¬ S a} : Finset α) ×ˢ
        ({v : Fin k → α | firstHit S f (List.ofFn v) = some y} : Finset (Fin k → α))) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, w⟩ ha hb
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      at ha hb
    exact hb.1 ha.1
  rw [h1, h2, Finset.card_union_of_disjoint h3, Finset.card_product, Finset.card_product,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

variable {V : Type*}

/-- The simulator with a bounded number of attempts: it tries the coins in the list one after
the other, outputs the transcript of the first successful attempt, and outputs `none` (it
gives up) if every attempt fails. -/
def simRetry (G₀ G₁ : SimpleGraph V) (ch : SimpleGraph V → Bool)
    (ps : List (Equiv.Perm V × Bool)) : Option (Transcript V) :=
  firstHit (SimSuccess G₀ G₁ ch) (sim G₀ G₁) ps

variable [Fintype V] [DecidableEq V]

/-- The simulator's attempt fails on exactly half of its coins. -/
theorem sim_fail_card {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : SimpleGraph V → Bool) :
    #{p : Equiv.Perm V × Bool | ¬ SimSuccess G₀ G₁ ch p} = Fintype.card (Equiv.Perm V) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm V × Bool))) (SimSuccess G₀ G₁ ch)
  rw [sim_success_card hφ, Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h
  omega

/-- **The bounded simulator gives up on exactly `|Perm V| ^ k` of its `(2 * |Perm V|) ^ k`
coin vectors**, when it is allowed `k` attempts. -/
theorem simRetry_card_none {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (k : ℕ) :
    #{v : Fin k → Equiv.Perm V × Bool | simRetry G₀ G₁ ch (List.ofFn v) = none} =
      Fintype.card (Equiv.Perm V) ^ k := by
  unfold simRetry
  rw [card_firstHit_none, sim_fail_card hφ]

/-- **Output count of the bounded simulator.** With `a` the number of coin vectors on which
the `k`-attempt simulator outputs `τ`, `N` the number of prover coins on which the real
interaction produces `τ`, and `m = |Perm V|`: `a * m + N * m ^ k = N * (2 * m) ^ k`. -/
theorem simRetry_card_some [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool)
    (τ : Transcript V) (k : ℕ) :
    #{v : Fin k → Equiv.Perm V × Bool | simRetry G₀ G₁ ch (List.ofFn v) = some τ} *
        Fintype.card (Equiv.Perm V) +
      #{π : Equiv.Perm V | realView G₁ φ ch π = τ} * Fintype.card (Equiv.Perm V) ^ k =
      #{π : Equiv.Perm V | realView G₁ φ ch π = τ} * (2 * Fintype.card (Equiv.Perm V)) ^ k := by
  induction k with
  | zero => simp [simRetry, firstHit]
  | succ k ih =>
    unfold simRetry at ih ⊢
    rw [card_firstHit_some_succ, zk_card hφ, sim_fail_card hφ, Fintype.card_prod,
      Fintype.card_bool]
    obtain ⟨a, ha⟩ : ∃ a, a = #{v : Fin k → Equiv.Perm V × Bool |
      firstHit (SimSuccess G₀ G₁ ch) (sim G₀ G₁) (List.ofFn v) = some τ} := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = #{π : Equiv.Perm V | realView G₁ φ ch π = τ} := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = Fintype.card (Equiv.Perm V) := ⟨_, rfl⟩
    rw [← ha, ← hN, ← hm] at ih ⊢
    calc (N * (m * 2) ^ k + m * a) * m + N * m ^ (k + 1)
        = N * (2 * m) ^ k * m + m * (a * m + N * m ^ k) := by ring
      _ = N * (2 * m) ^ (k + 1) := by rw [ih]; ring

/-- **The bounded simulator gives up with probability exactly `2 ^ (-k)`.** -/
theorem simRetry_fail_prob {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool) (k : ℕ) :
    (#{v : Fin k → Equiv.Perm V × Bool | simRetry G₀ G₁ ch (List.ofFn v) = none} : ℚ) /
      Fintype.card (Fin k → Equiv.Perm V × Bool) = (1 / 2) ^ k := by
  have hpos : (0 : ℚ) < Fintype.card (Equiv.Perm V) := by exact_mod_cast Fintype.card_pos
  rw [simRetry_card_none hφ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  rw [mul_pow, one_div_pow]
  field_simp

/-- **Perfect zero knowledge with a bounded number of attempts.** The `k`-attempt simulator
outputs each transcript `τ` with probability exactly `1 - 2 ^ (-k)` times the probability
with which the real interaction produces `τ`. -/
theorem simRetry_output_prob [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V}
    {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁) (ch : SimpleGraph V → Bool)
    (τ : Transcript V) (k : ℕ) :
    (#{v : Fin k → Equiv.Perm V × Bool | simRetry G₀ G₁ ch (List.ofFn v) = some τ} : ℚ) /
        Fintype.card (Fin k → Equiv.Perm V × Bool) =
      (1 - (1 / 2) ^ k) *
        ((#{π : Equiv.Perm V | realView G₁ φ ch π = τ} : ℚ) /
          Fintype.card (Equiv.Perm V)) := by
  have hpos : (0 : ℚ) < Fintype.card (Equiv.Perm V) := by exact_mod_cast Fintype.card_pos
  have h : (#{v : Fin k → Equiv.Perm V × Bool | simRetry G₀ G₁ ch (List.ofFn v) = some τ} : ℚ) *
        Fintype.card (Equiv.Perm V) +
      #{π : Equiv.Perm V | realView G₁ φ ch π = τ} * (Fintype.card (Equiv.Perm V) : ℚ) ^ k =
      #{π : Equiv.Perm V | realView G₁ φ ch π = τ} *
        (2 * (Fintype.card (Equiv.Perm V) : ℚ)) ^ k := by
    exact_mod_cast simRetry_card_some hφ ch τ k
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [mul_pow, one_div_pow]
  rw [mul_pow] at h
  field_simp
  linear_combination h

end Retry

/-! ### Part 4, continued: sequential rounds against an adaptive verifier

Lists of rounds are written with the most recent round first, so that one more round is one
more `::`. -/

section Sequential

variable {V : Type*}

/-- The real interaction over several sequential rounds with an adaptive cheating verifier.
The verifier computes each challenge by `ch` from the transcripts of the earlier rounds (most
recent first) and the current first message. The input is the list of the prover's coins and
the output the list of round transcripts, both with the most recent round first. -/
def realRun (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) :
    List (Equiv.Perm V) → List (Transcript V)
  | [] => []
  | π :: πs => realView G₁ φ (ch (realRun G₁ φ ch πs)) π :: realRun G₁ φ ch πs

/-- The simulator's output over several rounds: it applies `sim` to the coins of each round. -/
def simRun (G₀ G₁ : SimpleGraph V) (ps : List (Equiv.Perm V × Bool)) : List (Transcript V) :=
  ps.map (sim G₀ G₁)

/-- The simulator's attempt succeeds in every round: in each round the verifier, given the
simulated transcripts of the earlier rounds and the simulated first message, asks the
challenge the simulator prepared for. -/
def SimRunSuccess (G₀ G₁ : SimpleGraph V) (ch : List (Transcript V) → SimpleGraph V → Bool) :
    List (Equiv.Perm V × Bool) → Prop
  | [] => True
  | p :: ps => SimSuccess G₀ G₁ (ch (simRun G₀ G₁ ps)) p ∧ SimRunSuccess G₀ G₁ ch ps

/-- Success in every round is decidable. -/
instance SimRunSuccess.decidable (G₀ G₁ : SimpleGraph V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) :
    DecidablePred (SimRunSuccess G₀ G₁ ch)
  | [] => isTrue trivial
  | p :: ps =>
    haveI := SimRunSuccess.decidable G₀ G₁ ch ps
    inferInstanceAs (Decidable
      (SimSuccess G₀ G₁ (ch (simRun G₀ G₁ ps)) p ∧ SimRunSuccess G₀ G₁ ch ps))

/-- With one round the sequential interaction is the single-round real view. -/
theorem realRun_singleton (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) (π : Equiv.Perm V) :
    realRun G₁ φ ch [π] = [realView G₁ φ (ch []) π] :=
  rfl

/-- Every round of the real sequential interaction is an accepting transcript. -/
theorem accepts_of_mem_realRun {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool)
    (πs : List (Equiv.Perm V)) {τ : Transcript V} (hτ : τ ∈ realRun G₁ φ ch πs) :
    Accepts G₀ G₁ τ := by
  induction πs with
  | nil => simp [realRun] at hτ
  | cons π πs ih =>
    rw [realRun, List.mem_cons] at hτ
    rcases hτ with rfl | hτ
    · exact accepts_realView hφ _ π
    · exact ih hτ

/-- The simulator coins that reproduce the real interaction with the prover coins `πs`. -/
def simCoins (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) :
    List (Equiv.Perm V) → List (Equiv.Perm V × Bool)
  | [] => []
  | π :: πs => simCoin G₁ φ (ch (realRun G₁ φ ch πs)) π :: simCoins G₁ φ ch πs

/-- The real interaction produces one transcript per round. -/
@[simp]
theorem length_realRun (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) (πs : List (Equiv.Perm V)) :
    (realRun G₁ φ ch πs).length = πs.length := by
  induction πs with
  | nil => rfl
  | cons π πs ih => simp [realRun, ih]

/-- `simCoins` keeps the number of rounds. -/
@[simp]
theorem length_simCoins (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) (πs : List (Equiv.Perm V)) :
    (simCoins G₁ φ ch πs).length = πs.length := by
  induction πs with
  | nil => rfl
  | cons π πs ih => simp [simCoins, ih]

/-- On the coins `simCoins πs` the simulator outputs the real interaction with coins `πs`. -/
theorem simRun_simCoins {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V} (hφ : relabel φ G₀ = G₁)
    (ch : List (Transcript V) → SimpleGraph V → Bool) (πs : List (Equiv.Perm V)) :
    simRun G₀ G₁ (simCoins G₁ φ ch πs) = realRun G₁ φ ch πs := by
  induction πs with
  | nil => rfl
  | cons π πs ih =>
    show sim G₀ G₁ (simCoin G₁ φ (ch (realRun G₁ φ ch πs)) π) ::
        simRun G₀ G₁ (simCoins G₁ φ ch πs) =
      realView G₁ φ (ch (realRun G₁ φ ch πs)) π :: realRun G₁ φ ch πs
    rw [ih, sim_simCoin hφ]

/-- The simulator succeeds in every round on the coins `simCoins πs`. -/
theorem simRunSuccess_simCoins {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool)
    (πs : List (Equiv.Perm V)) : SimRunSuccess G₀ G₁ ch (simCoins G₁ φ ch πs) := by
  induction πs with
  | nil => trivial
  | cons π πs ih =>
    show SimSuccess G₀ G₁ (ch (simRun G₀ G₁ (simCoins G₁ φ ch πs)))
        (simCoin G₁ φ (ch (realRun G₁ φ ch πs)) π) ∧
      SimRunSuccess G₀ G₁ ch (simCoins G₁ φ ch πs)
    rw [simRun_simCoins hφ]
    exact ⟨simSuccess_simCoin hφ _ π, ih⟩

/-- Different lists of prover coins correspond to different lists of simulator coins. -/
theorem simCoins_injective (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) :
    Function.Injective (simCoins G₁ φ ch) := by
  intro πs
  induction πs with
  | nil =>
    intro πs' h
    cases πs' with
    | nil => rfl
    | cons π' πs' => simp [simCoins] at h
  | cons π πs ih =>
    intro πs' h
    cases πs' with
    | nil => simp [simCoins] at h
    | cons π' πs' =>
      simp only [simCoins, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hs : πs = πs' := ih h2
      subst hs
      rw [simCoin_injective _ _ _ h1]

/-- The lists of simulator coins that succeed in every round are exactly the lists
`simCoins πs`. -/
theorem simRunSuccess_iff_exists_simCoins {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool)
    (ps : List (Equiv.Perm V × Bool)) :
    SimRunSuccess G₀ G₁ ch ps ↔ ∃ πs, simCoins G₁ φ ch πs = ps := by
  constructor
  · intro h
    induction ps with
    | nil => exact ⟨[], rfl⟩
    | cons p ps ih =>
      obtain ⟨hp, hps⟩ := h
      obtain ⟨πs, rfl⟩ := ih hps
      rw [simRun_simCoins hφ] at hp
      obtain ⟨π, rfl⟩ := (simSuccess_iff_exists_simCoin hφ _ p).mp hp
      exact ⟨π :: πs, rfl⟩
  · rintro ⟨πs, rfl⟩
    exact simRunSuccess_simCoins hφ ch πs

/-- `simCoins` on coin vectors of a fixed number `t` of rounds. -/
def simCoinsVec (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) {t : ℕ}
    (πs : List.Vector (Equiv.Perm V) t) : List.Vector (Equiv.Perm V × Bool) t :=
  ⟨simCoins G₁ φ ch πs.toList, by rw [length_simCoins, πs.toList_length]⟩

/-- `simCoinsVec` is injective. -/
theorem simCoinsVec_injective (G₁ : SimpleGraph V) (φ : Equiv.Perm V)
    (ch : List (Transcript V) → SimpleGraph V → Bool) (t : ℕ) :
    Function.Injective (simCoinsVec G₁ φ ch (t := t)) := by
  intro a b h
  exact List.Vector.toList_injective (simCoins_injective G₁ φ ch (congrArg List.Vector.toList h))

variable [Fintype V] [DecidableEq V]

/-- The coin vectors on which the simulator succeeds in all `t` rounds form the injective image
of the prover's coin vectors under `simCoinsVec`. -/
theorem filter_simRunSuccess {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool) (t : ℕ) :
    ({ps | SimRunSuccess G₀ G₁ ch ps.toList} : Finset (List.Vector (Equiv.Perm V × Bool) t)) =
      Finset.univ.map ⟨simCoinsVec G₁ φ ch, simCoinsVec_injective G₁ φ ch t⟩ := by
  ext ps
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  rw [simRunSuccess_iff_exists_simCoins hφ]
  constructor
  · rintro ⟨πs, h⟩
    refine ⟨⟨πs, ?_⟩, ?_⟩
    · rw [← length_simCoins G₁ φ ch πs, h, ps.toList_length]
    · exact List.Vector.toList_injective h
  · rintro ⟨πs, rfl⟩
    exact ⟨πs.toList, rfl⟩

/-- **Success count over `t` rounds.** If `relabel φ G₀ = G₁`, the simulator succeeds in all
`t` rounds at once on exactly `|Perm V| ^ t` of its `(2 * |Perm V|) ^ t` coin vectors. -/
theorem seq_sim_success_card {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool) (t : ℕ) :
    #{ps : List.Vector (Equiv.Perm V × Bool) t | SimRunSuccess G₀ G₁ ch ps.toList} =
      Fintype.card (Equiv.Perm V) ^ t := by
  rw [filter_simRunSuccess hφ, Finset.card_map, Finset.card_univ, card_vector]

/-- **Perfect zero knowledge over `t` sequential rounds, counting form.** If
`relabel φ G₀ = G₁` then, against every adaptive verifier, each list `τ` of round transcripts
is output by the simulator on exactly as many all-successful coin vectors as there are prover
coin vectors on which the real interaction produces `τ`. -/
theorem seq_zk_card [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool) (t : ℕ)
    (τ : List (Transcript V)) :
    #{ps : List.Vector (Equiv.Perm V × Bool) t |
        SimRunSuccess G₀ G₁ ch ps.toList ∧ simRun G₀ G₁ ps.toList = τ} =
      #{πs : List.Vector (Equiv.Perm V) t | realRun G₁ φ ch πs.toList = τ} := by
  rw [← Finset.filter_filter, filter_simRunSuccess hφ, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro πs _
  show simRun G₀ G₁ (simCoins G₁ φ ch πs.toList) = τ ↔ realRun G₁ φ ch πs.toList = τ
  rw [simRun_simCoins hφ]

/-- **Perfect zero knowledge over `t` sequential rounds, as probabilities.** Conditioned on
success in all rounds, the simulator outputs each list `τ` of round transcripts with exactly
the probability with which the real interaction produces `τ`. -/
theorem seq_zk_prob [DecidableEq (SimpleGraph V)] {G₀ G₁ : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : relabel φ G₀ = G₁) (ch : List (Transcript V) → SimpleGraph V → Bool) (t : ℕ)
    (τ : List (Transcript V)) :
    (#{ps : List.Vector (Equiv.Perm V × Bool) t |
        SimRunSuccess G₀ G₁ ch ps.toList ∧ simRun G₀ G₁ ps.toList = τ} : ℚ) /
        #{ps : List.Vector (Equiv.Perm V × Bool) t | SimRunSuccess G₀ G₁ ch ps.toList} =
      (#{πs : List.Vector (Equiv.Perm V) t | realRun G₁ φ ch πs.toList = τ} : ℚ) /
        Fintype.card (List.Vector (Equiv.Perm V) t) := by
  rw [seq_zk_card hφ, seq_sim_success_card hφ, card_vector]

end Sequential

/-! ## Sanity checks -/

section Sanity

/-- On a vertex set with at least two elements the empty graph and the complete graph are not
isomorphic, so the hypothesis of the soundness theorems can be met. -/
theorem not_iso_bot_top {V : Type*} [Nontrivial V] :
    ¬ Nonempty ((⊥ : SimpleGraph V) ≃g (⊤ : SimpleGraph V)) := by
  rw [iso_iff_exists_relabel]
  rintro ⟨π, h⟩
  rw [relabel_bot] at h
  exact bot_ne_top h

/-- For non-isomorphic graphs the simulator of Part 4 need not succeed on half of its coins:
against the verifier that asks `1` exactly when it is shown the complete graph, with `G₀` the
empty and `G₁` the complete graph, every coin succeeds. -/
theorem simSuccess_bot_top {V : Type*} [Nontrivial V] [DecidableEq (SimpleGraph V)]
    (p : Equiv.Perm V × Bool) :
    SimSuccess (⊥ : SimpleGraph V) ⊤ (fun H => decide (H = ⊤)) p := by
  rcases p with ⟨σ, b⟩
  cases b <;> simp [SimSuccess]

/-- So the count of Part 4 (i) fails without the isomorphism: here it is `2 * |Perm V|`, not
`|Perm V|`. -/
theorem sim_success_card_bot_top {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    [DecidableEq (SimpleGraph V)] :
    #{p : Equiv.Perm V × Bool |
        SimSuccess (⊥ : SimpleGraph V) ⊤ (fun H => decide (H = ⊤)) p} =
      2 * Fintype.card (Equiv.Perm V) := by
  rw [Finset.filter_true_of_mem fun p _ => simSuccess_bot_top p, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- Example: the graph on three vertices with the single edge `0 — 1`. -/
def exG₀ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}

/-- Example: the graph on three vertices with the single edge `0 — 2`. -/
def exG₁ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 2)}

/-- Example: the secret isomorphism, the transposition of `1` and `2`. -/
def exφ : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The example is a genuine instance: `exφ` relabels `exG₀` to `exG₁`. -/
theorem ex_relabel : relabel exφ exG₀ = exG₁ := by
  ext a b
  simp only [relabel_adj, exG₀, exG₁, exφ, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- The two example graphs are different graphs. -/
theorem ex_ne : exG₀ ≠ exG₁ := by
  intro h
  have h01 : exG₀.Adj 0 1 := by simp [exG₀]
  rw [h] at h01
  revert h01
  simp [exG₁]

open Classical in
/-- The counting form of perfect zero knowledge against an arbitrary verifier, instantiated on
the example (with the classical decidable equality on graphs). -/
example (ch : SimpleGraph (Fin 3) → Bool) (τ : Transcript (Fin 3)) :
    #{p : Equiv.Perm (Fin 3) × Bool | SimSuccess exG₀ exG₁ ch p ∧ sim exG₀ exG₁ p = τ} =
      #{π : Equiv.Perm (Fin 3) | realView exG₁ exφ ch π = τ} :=
  zk_card ex_relabel ch τ

open Classical in
/-- The `t`-round soundness bound, instantiated on a non-isomorphic pair. -/
example (P : Prover (Fin 2)) (t : ℕ) :
    #{c : Fin t → Bool | P.AllAccept (⊥ : SimpleGraph (Fin 2)) ⊤ c} ≤ 1 :=
  soundness_rounds not_iso_bot_top P t

end Sanity

end PvsNP.ZKGI
