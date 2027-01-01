import Mathlib
import PvsNP.Query

/-!
# Håstad's switching lemma (Razborov's encoding proof)

A *restriction* `ρ : Fin n → Option Bool` sets some of the `n` variables and leaves the others
free ("stars"); `R n ℓ` is the set of restrictions with exactly `ℓ` free variables. A *`k`-DNF*
is a disjunction of terms, each term a conjunction of at most `k` literals on distinct
variables. `depth F ρ` is the depth of the *canonical decision tree* of the DNF `F` restricted
by `ρ`: go to the first term that `ρ` does not falsify; if `ρ` satisfies it, stop; otherwise
query all its free variables and, unless the term became true, go on in the same way with the
remaining terms.

## Main results

* `card_depth_ge_le` (switching lemma, counting form): for a `k`-DNF `F`, the number of
  restrictions `ρ ∈ R n ℓ` with `s ≤ depth F ρ` is at most `#(R n (ℓ - s)) * (4 * k) ^ s`.
* `exists_dtree`: `depth F ρ` is really a decision tree depth. Some decision tree
  (`PvsNP.DTree` from `PvsNP.Query`) of depth at most `depth F ρ` computes `F` on all inputs
  that agree with `ρ`. `card_le_of_no_shallow_tree` combines the two statements, so that the
  ad hoc definition of `depth` disappears from the conclusion.
* `switching_lemma` and `switching_lemma_prob` (probability form): as
  `#(R n ℓ) = n.choose ℓ * 2 ^ (n - ℓ)` (`card_R`), a uniformly random restriction with
  exactly `ℓ` free variables has `s ≤ depth F ρ` with probability at most
  `(8 * k * ℓ / (n - ℓ)) ^ s`.

## Idea of the proof (Razborov)

A restriction `ρ` with `1 ≤ s ≤ depth F ρ` is encoded (`enc`) by a restriction `ρ'` that sets
`s` more variables, together with a code of `s` letters from an alphabet of size `4 * k`.
Follow a long path of the canonical tree. At the first term `T` not falsified by `ρ`, with
free part `A`, the path answers the queries of `A` by some `π`. The encoding instead sets `A`
so that `T` becomes true, and the code records for each literal of `A` its position inside
`T` (at most `k` choices), a bit marking the end of `A`, and a bit telling whether `π` differs
from the satisfying value. It then continues with `ρ ∪ π` and the remaining terms, until `s`
variables are set (the last stage is cut short). To decode, note that `T` is the first term
that `ρ'` does not falsify; the code tells which variables of `T` form `A` and what `π` was;
put `π` on `A` and continue. Hence the encoding is injective (`enc_injective`), and the count
is the number of possible values of the encoding. All definitions and proofs go by structural
recursion on the list of terms.

## What is not proved

This file contains the switching lemma only. Its use for lower bounds against constant-depth
circuits (for example, that parity is not in AC⁰) needs a repeated application to the layers
of a circuit; that is not derived here. By itself the lemma says nothing about P versus NP.
-/

namespace PvsNP.Switching

open Finset

variable {n : ℕ}

/-! ## Restrictions, terms and the canonical decision tree depth -/

/-- A restriction: every variable is set to a bit, or left free (`none`, a "star"). -/
abbrev Restr (n : ℕ) := Fin n → Option Bool

/-- The set of free variables ("stars") of a restriction. -/
def stars (ρ : Restr n) : Finset (Fin n) := {i | ρ i = none}

/-- The restrictions of `n` variables with exactly `ℓ` free variables. -/
def R (n ℓ : ℕ) : Finset (Restr n) := {ρ | #(stars ρ) = ℓ}

/-- A term: the conjunction of the literals `(v, b)`, read as "variable `v` has value `b`". -/
abbrev Term (n : ℕ) := List (Fin n × Bool)

/-- The variables of a list of literals. -/
def vars (A : Term n) : List (Fin n) := A.map Prod.fst

/-- `ρ` falsifies the term `T`: some literal of `T` is set to the wrong value. -/
def Falsifies (ρ : Restr n) (T : Term n) : Prop := ∃ l ∈ T, ρ l.1 = some (!l.2)

/-- `ρ` satisfies the term `T`: every literal of `T` is set to the right value. -/
def Satisfies (ρ : Restr n) (T : Term n) : Prop := ∀ l ∈ T, ρ l.1 = some l.2

instance (ρ : Restr n) (T : Term n) : Decidable (Falsifies ρ T) := by
  unfold Falsifies; infer_instance

instance (ρ : Restr n) (T : Term n) : Decidable (Satisfies ρ T) := by
  unfold Satisfies; infer_instance

/-- The free part of `T` under `ρ`: the literals of `T` whose variable is not set by `ρ`. -/
def free (ρ : Restr n) (T : Term n) : Term n := T.filter fun l => ρ l.1 = none

/-- `fill ρ A π` sets the variables of the literals in `A` to their values under `π`, and
agrees with `ρ` elsewhere. -/
def fill (ρ : Restr n) (A : Term n) (π : Fin n → Bool) : Restr n :=
  fun i => if i ∈ vars A then some (π i) else ρ i

/-- The depth of the canonical decision tree of the DNF `F` under the restriction `ρ`: skip
the falsified terms; stop if the first remaining term is satisfied; otherwise query all its
free variables, and continue with the remaining terms unless the term became true. -/
def depth : List (Term n) → Restr n → ℕ
  | [], _ => 0
  | T :: F, ρ =>
    if Falsifies ρ T then depth F ρ
    else if Satisfies ρ T then 0
    else (free ρ T).length + Finset.univ.sup fun π : Fin n → Bool =>
      if Satisfies (fill ρ (free ρ T) π) T then 0 else depth F (fill ρ (free ρ T) π)

/-- The value of a term on a total assignment. -/
def evalTerm (T : Term n) (x : Fin n → Bool) : Bool := T.all fun l => x l.1 == l.2

/-- The value of a DNF (a disjunction of terms) on a total assignment. -/
def evalDNF (F : List (Term n)) (x : Fin n → Bool) : Bool := F.any fun T => evalTerm T x

/-- The total assignment `x` agrees with `ρ` on the variables that `ρ` sets. -/
def Agrees (ρ : Restr n) (x : Fin n → Bool) : Prop := ∀ i b, ρ i = some b → x i = b

/-- A DNF is true on `x` exactly when all literals of one of its terms are true on `x`. -/
theorem evalDNF_eq_true_iff (F : List (Term n)) (x : Fin n → Bool) :
    evalDNF F x = true ↔ ∃ T ∈ F, ∀ l ∈ T, x l.1 = l.2 := by
  simp [evalDNF, evalTerm]

theorem mem_free {ρ : Restr n} {T : Term n} {l : Fin n × Bool} :
    l ∈ free ρ T ↔ l ∈ T ∧ ρ l.1 = none := by
  simp [free]

theorem mem_vars {A : Term n} {i : Fin n} : i ∈ vars A ↔ ∃ l ∈ A, l.1 = i := by
  simp [vars]

theorem fst_mem_vars {A : Term n} {l : Fin n × Bool} (h : l ∈ A) : l.1 ∈ vars A :=
  mem_vars.2 ⟨l, h, rfl⟩

theorem fill_of_mem {ρ : Restr n} {A : Term n} {π : Fin n → Bool} {i : Fin n}
    (h : i ∈ vars A) : fill ρ A π i = some (π i) := by
  simp [fill, h]

theorem fill_of_notMem {ρ : Restr n} {A : Term n} {π : Fin n → Bool} {i : Fin n}
    (h : i ∉ vars A) : fill ρ A π i = ρ i := by
  simp [fill, h]

/-- After all free variables of `T` are set, `T` is either satisfied or falsified. -/
theorem falsifies_fill_of_not_satisfies {ρ : Restr n} {T : Term n} {π : Fin n → Bool}
    (h : ¬ Satisfies (fill ρ (free ρ T) π) T) : Falsifies (fill ρ (free ρ T) π) T := by
  unfold Satisfies at h
  push Not at h
  obtain ⟨l, hl, hne⟩ := h
  refine ⟨l, hl, ?_⟩
  by_cases hf : ρ l.1 = none
  · have hm : l.1 ∈ vars (free ρ T) := fst_mem_vars (mem_free.2 ⟨hl, hf⟩)
    rw [fill_of_mem hm] at hne ⊢
    cases hπ : π l.1 <;> cases h2 : l.2 <;> simp_all
  · by_cases hm : l.1 ∈ vars (free ρ T)
    · rw [fill_of_mem hm] at hne ⊢
      cases hπ : π l.1 <;> cases h2 : l.2 <;> simp_all
    · rw [fill_of_notMem hm] at hne ⊢
      cases hρ : ρ l.1 with
      | none => exact absurd hρ hf
      | some c => cases c <;> cases h2 : l.2 <;> simp_all

theorem evalTerm_of_falsifies {ρ : Restr n} {T : Term n} {x : Fin n → Bool}
    (hx : Agrees ρ x) (h : Falsifies ρ T) : evalTerm T x = false := by
  obtain ⟨l, hl, hρ⟩ := h
  have := hx _ _ hρ
  simp only [evalTerm, List.all_eq_false]
  exact ⟨l, hl, by simp [this]⟩

theorem evalTerm_of_satisfies {ρ : Restr n} {T : Term n} {x : Fin n → Bool}
    (hx : Agrees ρ x) (h : Satisfies ρ T) : evalTerm T x = true := by
  simp only [evalTerm, List.all_eq_true]
  intro l hl
  simp [hx _ _ (h l hl)]

theorem agrees_fill {ρ : Restr n} {A : Term n} {π x : Fin n → Bool} (hx : Agrees ρ x)
    (hπ : ∀ i ∈ vars A, π i = x i) : Agrees (fill ρ A π) x := by
  intro i b hb
  by_cases hm : i ∈ vars A
  · rw [fill_of_mem hm] at hb
    rw [← hπ i hm]
    exact Option.some.inj hb
  · rw [fill_of_notMem hm] at hb
    exact hx i b hb

/-! ## The canonical depth is a decision tree depth -/

/-- Query all variables of a list `V`, then continue with a tree that may depend on the
answers. -/
theorem exists_query_all (V : List (Fin n)) (g : (Fin n → Bool) → DTree n) (d : ℕ)
    (hg : ∀ π, (g π).depth ≤ d) :
    ∃ t : DTree n, t.depth ≤ V.length + d ∧
      ∀ x, ∃ π : Fin n → Bool, (∀ i ∈ V, π i = x i) ∧ t.eval x = (g π).eval x := by
  induction V generalizing g with
  | nil => exact ⟨g fun _ => false, by simpa using hg _, fun x => ⟨_, by simp, rfl⟩⟩
  | cons v V ih =>
    obtain ⟨t₀, h₀, e₀⟩ := ih (fun π => g (Function.update π v false)) fun π => hg _
    obtain ⟨t₁, h₁, e₁⟩ := ih (fun π => g (Function.update π v true)) fun π => hg _
    refine ⟨DTree.query v t₀ t₁, ?_, fun x => ?_⟩
    · simp only [DTree.depth, List.length_cons]
      omega
    · cases hv : x v with
      | false =>
        obtain ⟨π, hπ, e⟩ := e₀ x
        refine ⟨Function.update π v false, ?_, by simp [DTree.eval, hv, e]⟩
        intro i hi
        by_cases hiv : i = v
        · simp [hiv, hv]
        · rw [Function.update_of_ne hiv]
          exact hπ i (by simpa [hiv] using hi)
      | true =>
        obtain ⟨π, hπ, e⟩ := e₁ x
        refine ⟨Function.update π v true, ?_, by simp [DTree.eval, hv, e]⟩
        intro i hi
        by_cases hiv : i = v
        · simp [hiv, hv]
        · rw [Function.update_of_ne hiv]
          exact hπ i (by simpa [hiv] using hi)

/-- **The canonical depth is a decision tree depth.** For every DNF `F` and restriction `ρ`
there is a decision tree of depth at most `depth F ρ` that computes `F` on every total
assignment agreeing with `ρ`. -/
theorem exists_dtree (F : List (Term n)) (ρ : Restr n) :
    ∃ t : DTree n, t.depth ≤ depth F ρ ∧ ∀ x, Agrees ρ x → t.eval x = evalDNF F x := by
  induction F generalizing ρ with
  | nil =>
    exact ⟨DTree.leaf false, by simp [DTree.depth], fun x _ => by simp [DTree.eval, evalDNF]⟩
  | cons T F ih =>
    by_cases hf : Falsifies ρ T
    · obtain ⟨t, ht, e⟩ := ih ρ
      refine ⟨t, by simpa [depth, hf] using ht, fun x hx => ?_⟩
      rw [e x hx]
      simp [evalDNF, evalTerm_of_falsifies hx hf]
    by_cases hs : Satisfies ρ T
    · refine ⟨DTree.leaf true, by simp [DTree.depth], fun x hx => ?_⟩
      simp [evalDNF, evalTerm_of_satisfies hx hs, DTree.eval]
    choose g hg using fun π : Fin n → Bool => ih (fill ρ (free ρ T) π)
    set d := Finset.univ.sup fun π : Fin n → Bool =>
      if Satisfies (fill ρ (free ρ T) π) T then 0 else depth F (fill ρ (free ρ T) π) with hd
    obtain ⟨t, ht, e⟩ := exists_query_all (vars (free ρ T))
      (fun π => if Satisfies (fill ρ (free ρ T) π) T then DTree.leaf true else g π) d (by
        intro π
        have hle : (if Satisfies (fill ρ (free ρ T) π) T then 0
            else depth F (fill ρ (free ρ T) π)) ≤ d :=
          Finset.le_sup (f := fun π : Fin n → Bool =>
            if Satisfies (fill ρ (free ρ T) π) T then 0 else depth F (fill ρ (free ρ T) π))
            (Finset.mem_univ π)
        split_ifs with h
        · simp [DTree.depth]
        · simp only [h, ↓reduceIte] at hle
          exact (hg π).1.trans hle)
    refine ⟨t, ?_, fun x hx => ?_⟩
    · have : (vars (free ρ T)).length = (free ρ T).length := by simp [vars]
      simp only [depth, hf, hs, ↓reduceIte]
      omega
    · obtain ⟨π, hπ, e'⟩ := e x
      rw [e']
      have hx' : Agrees (fill ρ (free ρ T) π) x := agrees_fill hx hπ
      split_ifs with h
      · simp [evalDNF, evalTerm_of_satisfies hx' h, DTree.eval]
      · rw [(hg π).2 x hx']
        simp [evalDNF, evalTerm_of_falsifies hx' (falsifies_fill_of_not_satisfies h)]

/-! ## Basic facts used by the encoding -/

theorem depth_cons_falsified {F : List (Term n)} {T : Term n} {ρ : Restr n}
    (hf : Falsifies ρ T) : depth (T :: F) ρ = depth F ρ := by
  simp only [depth, hf, ↓reduceIte]

theorem depth_cons_satisfied {F : List (Term n)} {T : Term n} {ρ : Restr n}
    (hf : ¬ Falsifies ρ T) (hs : Satisfies ρ T) : depth (T :: F) ρ = 0 := by
  simp only [depth, hf, hs, ↓reduceIte]

theorem free_unset {ρ : Restr n} {T : Term n} {i : Fin n} (h : i ∈ vars (free ρ T)) :
    ρ i = none := by
  obtain ⟨l, hl, rfl⟩ := mem_vars.1 h
  exact (mem_free.1 hl).2

theorem vars_take_subset {A : Term n} {s : ℕ} {i : Fin n} (h : i ∈ vars (A.take s)) :
    i ∈ vars A := by
  obtain ⟨l, hl, rfl⟩ := mem_vars.1 h
  exact fst_mem_vars (List.mem_of_mem_take hl)

theorem nodup_vars_free {ρ : Restr n} {T : Term n} (hT : (vars T).Nodup) :
    (vars (free ρ T)).Nodup :=
  hT.sublist (List.filter_sublist.map _)

theorem nodup_vars_take {A : Term n} (hA : (vars A).Nodup) (s : ℕ) :
    (vars (A.take s)).Nodup :=
  hA.sublist ((List.take_sublist s A).map _)

/-- A term that is neither falsified nor satisfied has a free literal. -/
theorem free_ne_nil {ρ : Restr n} {T : Term n} (hf : ¬ Falsifies ρ T) (hs : ¬ Satisfies ρ T) :
    free ρ T ≠ [] := by
  unfold Satisfies at hs
  push Not at hs
  obtain ⟨l, hl, hne⟩ := hs
  have hmem : l ∈ free ρ T := by
    rw [mem_free]
    refine ⟨hl, ?_⟩
    cases hρ : ρ l.1 with
    | none => rfl
    | some c =>
      exfalso
      rw [hρ] at hne
      apply hf
      refine ⟨l, hl, ?_⟩
      rw [hρ]
      cases c <;> cases h2 : l.2 <;> simp_all
  exact List.ne_nil_of_mem hmem

/-- Setting `|A|` distinct free variables removes exactly `|A|` stars. -/
theorem card_stars_fill {ρ ρ₂ : Restr n} {A : Term n} (hA : (vars A).Nodup)
    (hfree : ∀ i ∈ vars A, ρ i = none) (hset : ∀ i ∈ vars A, ρ₂ i ≠ none)
    (hout : ∀ i, i ∉ vars A → ρ₂ i = ρ i) : #(stars ρ₂) + A.length = #(stars ρ) := by
  have h1 : stars ρ = stars ρ₂ ∪ (vars A).toFinset := by
    ext i
    simp only [stars, mem_filter, mem_univ, true_and, mem_union, List.mem_toFinset]
    by_cases hi : i ∈ vars A
    · simp [hi, hfree i hi]
    · simp [hi, hout i hi]
  have h2 : Disjoint (stars ρ₂) (vars A).toFinset := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [stars, mem_filter, mem_univ, true_and] at hi
    exact hset i (List.mem_toFinset.1 hi') hi
  rw [h1, Finset.card_union_of_disjoint h2, List.toFinset_card_of_nodup hA]
  simp [vars]

/-- Two restrictions that are free on the variables of `A` and agree after filling `A`
are equal. -/
theorem fill_inj_left {ρ₁ ρ₂ : Restr n} {A : Term n} {π₁ π₂ : Fin n → Bool}
    (h : fill ρ₁ A π₁ = fill ρ₂ A π₂) (h₁ : ∀ i ∈ vars A, ρ₁ i = none)
    (h₂ : ∀ i ∈ vars A, ρ₂ i = none) : ρ₁ = ρ₂ := by
  funext i
  by_cases hi : i ∈ vars A
  · rw [h₁ i hi, h₂ i hi]
  · have := congrFun h i
    rwa [fill_of_notMem hi, fill_of_notMem hi] at this

/-- The assignment making every literal of `T` true (if the variables of `T` are distinct). -/
def sat (T : Term n) : Fin n → Bool := fun i => decide ((i, true) ∈ T)

theorem sat_eq {T : Term n} (hT : (vars T).Nodup) {l : Fin n × Bool} (hl : l ∈ T) :
    sat T l.1 = l.2 := by
  obtain ⟨v, b⟩ := l
  cases b
  · simp only [sat, decide_eq_false_iff_not]
    intro h
    have := List.inj_on_of_nodup_map hT hl h rfl
    simp at this
  · simp [sat, hl]

/-! ## The code of one stage -/

/-- The code of one stage: for every element of the list its position `p`, a marker bit that
is `true` exactly on the last element, and an extra bit `f`. -/
def stage {α β : Type*} (p : α → β) (f : α → Bool) : List α → List (β × Bool × Bool)
  | [] => []
  | [a] => [(p a, true, f a)]
  | a :: b :: A => (p a, false, f a) :: stage p f (b :: A)

theorem length_stage {α β : Type*} (p : α → β) (f : α → Bool) (A : List α) :
    (stage p f A).length = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases A with
    | nil => rfl
    | cons b A => simpa [stage] using ih

/-- A stage can be read off from the front of a code: the marker bit shows where it ends. -/
theorem stage_inj {α β : Type*} {p : α → β} {f₁ f₂ : α → Bool} :
    ∀ {A₁ A₂ : List α} {c₁ c₂ : List (β × Bool × Bool)},
      (∀ a ∈ A₁, ∀ b ∈ A₂, p a = p b → a = b) → A₁ ≠ [] → A₂ ≠ [] →
      stage p f₁ A₁ ++ c₁ = stage p f₂ A₂ ++ c₂ →
      A₁ = A₂ ∧ c₁ = c₂ ∧ ∀ a ∈ A₁, f₁ a = f₂ a := by
  intro A₁
  induction A₁ with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons a A₁ ih =>
    intro A₂ c₁ c₂ hp _ h₂ h
    cases A₂ with
    | nil => exact absurd rfl h₂
    | cons b A₂ =>
      have hab : p a = p b → a = b := hp a (by simp) b (by simp)
      cases A₁ with
      | nil =>
        cases A₂ with
        | nil =>
          simp only [stage, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
            true_and] at h
          obtain ⟨⟨hpab, hf⟩, hc⟩ := h
          have e := hab hpab
          subst e
          exact ⟨rfl, hc, by simpa using hf⟩
        | cons b' A₂ => simp [stage] at h
      | cons a' A₁ =>
        cases A₂ with
        | nil => simp [stage] at h
        | cons b' A₂ =>
          simp only [stage, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
          obtain ⟨⟨hpab, hf⟩, hrest⟩ := h
          have e := hab hpab
          subst e
          obtain ⟨hA, hc, hfs⟩ := ih (A₂ := b' :: A₂)
            (fun x hx y hy => hp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
            (by simp) (by simp) hrest
          refine ⟨by rw [hA], hc, ?_⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hf
          · exact hfs x hx

/-- The position of a literal inside a term, as an element of `Fin k`. -/
def pos (k : ℕ) [NeZero k] (T : Term n) (l : Fin n × Bool) : Fin k := Fin.ofNat k (T.idxOf l)

theorem pos_inj {k : ℕ} [NeZero k] {T : Term n} (hk : T.length ≤ k) {a b : Fin n × Bool}
    (ha : a ∈ T) (hb : b ∈ T) (h : pos k T a = pos k T b) : a = b := by
  have h1 := List.idxOf_lt_length_of_mem ha
  have h2 := List.idxOf_lt_length_of_mem hb
  have h3 := congrArg Fin.val h
  simp only [pos, Fin.val_ofNat] at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact (List.idxOf_inj ha).1 h3

/-! ## Razborov's encoding of a bad restriction -/

/-- Answers `π` to the queries of the free part of `T` under which `T` is not satisfied and
the canonical tree of the remaining terms still has depth at least `s - |A|`. Such answers
exist when `|A| < s ≤ depth (T :: F) ρ` (`pick_spec`). -/
noncomputable def pick (F : List (Term n)) (T : Term n) (ρ : Restr n) (s : ℕ) : Fin n → Bool :=
  if h : ∃ π : Fin n → Bool, ¬ Satisfies (fill ρ (free ρ T) π) T ∧
      s - (free ρ T).length ≤ depth F (fill ρ (free ρ T) π) then h.choose else fun _ => false

theorem pick_spec {F : List (Term n)} {T : Term n} {ρ : Restr n} {s : ℕ}
    (hf : ¬ Falsifies ρ T) (hlt : (free ρ T).length < s) (hs : s ≤ depth (T :: F) ρ) :
    ¬ Satisfies (fill ρ (free ρ T) (pick F T ρ s)) T ∧
      s - (free ρ T).length ≤ depth F (fill ρ (free ρ T) (pick F T ρ s)) := by
  have hex : ∃ π : Fin n → Bool, ¬ Satisfies (fill ρ (free ρ T) π) T ∧
      s - (free ρ T).length ≤ depth F (fill ρ (free ρ T) π) := by
    have hns : ¬ Satisfies ρ T := by
      intro h
      rw [depth_cons_satisfied hf h] at hs
      omega
    simp only [depth, hf, hns, ↓reduceIte] at hs
    obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun π : Fin n → Bool =>
        if Satisfies (fill ρ (free ρ T) π) T then 0 else depth F (fill ρ (free ρ T) π))
    rw [hπ] at hs
    refine ⟨π, ?_, ?_⟩
    · intro h
      simp only [h, ↓reduceIte] at hs
      omega
    · split_ifs at hs with h <;> omega
  unfold pick
  split_ifs
  exact hex.choose_spec

/-- Razborov's encoding. For a restriction `ρ` with `s ≤ depth F ρ` it returns a restriction
that extends `ρ` on `s` more variables, and a code of length `s` over an alphabet of size
`4 * k`, from which `ρ` can be recovered. -/
noncomputable def enc (k : ℕ) [NeZero k] :
    List (Term n) → Restr n → ℕ → Restr n × List (Fin k × Bool × Bool)
  | [], ρ, _ => (ρ, [])
  | T :: F, ρ, s =>
    if Falsifies ρ T then enc k F ρ s
    else if s ≤ (free ρ T).length then
      (fill ρ ((free ρ T).take s) (sat T),
        stage (pos k T) (fun _ => false) ((free ρ T).take s))
    else
      (fill (enc k F (fill ρ (free ρ T) (pick F T ρ s)) (s - (free ρ T).length)).1
          (free ρ T) (sat T),
        stage (pos k T) (fun l => pick F T ρ s l.1 != l.2) (free ρ T) ++
          (enc k F (fill ρ (free ρ T) (pick F T ρ s)) (s - (free ρ T).length)).2)

section Enc

variable (k : ℕ) [NeZero k]

theorem enc_cons_falsified {F : List (Term n)} {T : Term n} {ρ : Restr n} (s : ℕ)
    (hf : Falsifies ρ T) : enc k (T :: F) ρ s = enc k F ρ s := by
  simp only [enc, hf, ↓reduceIte]

theorem enc_cons_final {F : List (Term n)} {T : Term n} {ρ : Restr n} {s : ℕ}
    (hf : ¬ Falsifies ρ T) (hs : s ≤ (free ρ T).length) :
    enc k (T :: F) ρ s = (fill ρ ((free ρ T).take s) (sat T),
      stage (pos k T) (fun _ => false) ((free ρ T).take s)) := by
  simp only [enc, hf, hs, ↓reduceIte]

theorem enc_cons_step {F : List (Term n)} {T : Term n} {ρ : Restr n} {s : ℕ}
    (hf : ¬ Falsifies ρ T) (hs : (free ρ T).length < s) :
    enc k (T :: F) ρ s =
      (fill (enc k F (fill ρ (free ρ T) (pick F T ρ s)) (s - (free ρ T).length)).1
          (free ρ T) (sat T),
        stage (pos k T) (fun l => pick F T ρ s l.1 != l.2) (free ρ T) ++
          (enc k F (fill ρ (free ρ T) (pick F T ρ s)) (s - (free ρ T).length)).2) := by
  have hs' : ¬ s ≤ (free ρ T).length := not_le.2 hs
  simp only [enc, hf, hs', ↓reduceIte]

/-- The encoded restriction extends the original one. -/
theorem enc_extends (F : List (Term n)) :
    ∀ (ρ : Restr n) (s : ℕ) (i : Fin n), ρ i ≠ none → (enc k F ρ s).1 i = ρ i := by
  induction F with
  | nil => intro ρ s i _; rfl
  | cons T F ih =>
    intro ρ s i hi
    have hm : i ∉ vars (free ρ T) := fun h => hi (free_unset h)
    by_cases hf : Falsifies ρ T
    · rw [enc_cons_falsified k s hf]
      exact ih ρ s i hi
    by_cases hs : s ≤ (free ρ T).length
    · rw [enc_cons_final k hf hs]
      exact fill_of_notMem fun h => hm (vars_take_subset h)
    · rw [enc_cons_step k hf (not_le.1 hs)]
      show fill _ _ _ i = _
      rw [fill_of_notMem hm, ih _ _ _ (by rw [fill_of_notMem hm]; exact hi), fill_of_notMem hm]

/-- The encoded restriction has exactly `s` fewer stars. -/
theorem card_stars_enc (F : List (Term n)) (hnd : ∀ T ∈ F, (vars T).Nodup) :
    ∀ (ρ : Restr n) (s : ℕ), 1 ≤ s → s ≤ depth F ρ →
      #(stars (enc k F ρ s).1) + s = #(stars ρ) := by
  induction F with
  | nil => intro ρ s h1 hs; simp only [depth] at hs; omega
  | cons T F ih =>
    intro ρ s h1 hs
    have hT : (vars T).Nodup := hnd T (by simp)
    have ih' := ih fun T' h => hnd T' (List.mem_cons_of_mem _ h)
    by_cases hf : Falsifies ρ T
    · rw [enc_cons_falsified k s hf]
      rw [depth_cons_falsified hf] at hs
      exact ih' ρ s h1 hs
    by_cases hle : s ≤ (free ρ T).length
    · rw [enc_cons_final k hf hle]
      have := card_stars_fill (ρ := ρ) (ρ₂ := fill ρ ((free ρ T).take s) (sat T))
        (nodup_vars_take (nodup_vars_free hT) s)
        (fun i hi => free_unset (vars_take_subset hi))
        (fun i hi => by rw [fill_of_mem hi]; simp)
        (fun i hi => fill_of_notMem hi)
      rw [List.length_take, min_eq_left hle] at this
      exact this
    · have hlt := not_le.1 hle
      obtain ⟨-, hπ⟩ := pick_spec hf hlt hs
      rw [enc_cons_step k hf hlt]
      have e1 := ih' (fill ρ (free ρ T) (pick F T ρ s)) (s - (free ρ T).length) (by omega) hπ
      have e2 : #(stars (fill ρ (free ρ T) (pick F T ρ s))) + (free ρ T).length = #(stars ρ) :=
        card_stars_fill (nodup_vars_free hT) (fun i hi => free_unset hi)
          (fun i hi => by rw [fill_of_mem hi]; simp) (fun i hi => fill_of_notMem hi)
      have e3 : stars (fill (enc k F (fill ρ (free ρ T) (pick F T ρ s))
          (s - (free ρ T).length)).1 (free ρ T) (sat T)) =
          stars (enc k F (fill ρ (free ρ T) (pick F T ρ s)) (s - (free ρ T).length)).1 := by
        ext i
        simp only [stars, mem_filter, mem_univ, true_and]
        by_cases hi : i ∈ vars (free ρ T)
        · rw [fill_of_mem hi, enc_extends k F _ _ i (by rw [fill_of_mem hi]; simp),
            fill_of_mem hi]
          simp
        · rw [fill_of_notMem hi]
      show #(stars (fill _ _ _)) + s = _
      rw [e3]
      omega

/-- The code of a bad restriction has length `s`. -/
theorem length_enc (F : List (Term n)) :
    ∀ (ρ : Restr n) (s : ℕ), 1 ≤ s → s ≤ depth F ρ → (enc k F ρ s).2.length = s := by
  induction F with
  | nil => intro ρ s h1 hs; simp only [depth] at hs; omega
  | cons T F ih =>
    intro ρ s h1 hs
    by_cases hf : Falsifies ρ T
    · rw [enc_cons_falsified k s hf]
      rw [depth_cons_falsified hf] at hs
      exact ih ρ s h1 hs
    by_cases hle : s ≤ (free ρ T).length
    · rw [enc_cons_final k hf hle]
      show (stage _ _ _).length = s
      rw [length_stage, List.length_take, min_eq_left hle]
    · have hlt := not_le.1 hle
      obtain ⟨-, hπ⟩ := pick_spec hf hlt hs
      rw [enc_cons_step k hf hlt]
      show (stage _ _ _ ++ _).length = s
      rw [List.length_append, length_stage, ih _ _ (by omega) hπ]
      omega

theorem falsifies_enc {F : List (Term n)} {T : Term n} {ρ : Restr n} (s : ℕ)
    (hf : Falsifies ρ T) : Falsifies (enc k (T :: F) ρ s).1 T := by
  obtain ⟨l, hl, h⟩ := hf
  exact ⟨l, hl, by rw [enc_extends k _ _ _ _ (by rw [h]; simp), h]⟩

/-- If `ρ` does not falsify the first term, neither does the encoded restriction: this is
how the decoder recognizes the term at which the encoding acted. -/
theorem not_falsifies_enc {F : List (Term n)} {T : Term n} (hT : (vars T).Nodup)
    {ρ : Restr n} (s : ℕ) (hf : ¬ Falsifies ρ T) : ¬ Falsifies (enc k (T :: F) ρ s).1 T := by
  rintro ⟨l, hl, h⟩
  have hρl : ρ l.1 ≠ some (!l.2) := fun h' => hf ⟨l, hl, h'⟩
  have hbad : some (l.2) ≠ some (!l.2) := by cases l.2 <;> simp
  by_cases hle : s ≤ (free ρ T).length
  · rw [enc_cons_final k hf hle] at h
    change fill ρ ((free ρ T).take s) (sat T) l.1 = _ at h
    by_cases hm : l.1 ∈ vars ((free ρ T).take s)
    · rw [fill_of_mem hm, sat_eq hT hl] at h
      exact hbad h
    · rw [fill_of_notMem hm] at h
      exact hρl h
  · rw [enc_cons_step k hf (not_le.1 hle)] at h
    change fill _ (free ρ T) (sat T) l.1 = _ at h
    by_cases hm : l.1 ∈ vars (free ρ T)
    · rw [fill_of_mem hm, sat_eq hT hl] at h
      exact hbad h
    · rw [fill_of_notMem hm] at h
      have hne : ρ l.1 ≠ none := fun h0 => hm (fst_mem_vars (mem_free.2 ⟨hl, h0⟩))
      rw [enc_extends k _ _ _ _ (by rw [fill_of_notMem hm]; exact hne), fill_of_notMem hm] at h
      exact hρl h

/-- A final stage and a non-final stage never give the same code. -/
theorem enc_final_ne_step {F : List (Term n)} {T : Term n} (hkT : T.length ≤ k)
    {ρ₁ ρ₂ : Restr n} {s : ℕ} (hf₁ : ¬ Falsifies ρ₁ T) (hf₂ : ¬ Falsifies ρ₂ T)
    (hne₂ : free ρ₂ T ≠ []) (h1 : 1 ≤ s)
    (hle : s ≤ (free ρ₁ T).length) (hlt : (free ρ₂ T).length < s) :
    enc k (T :: F) ρ₁ s ≠ enc k (T :: F) ρ₂ s := by
  intro he
  rw [enc_cons_final k hf₁ hle, enc_cons_step k hf₂ hlt] at he
  have h2 := congrArg Prod.snd he
  simp only at h2
  have hne : (free ρ₁ T).take s ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_take, min_eq_left hle] at this
    simp at this
    omega
  obtain ⟨hA, -, -⟩ := stage_inj (c₁ := [])
    (fun a ha b hb => pos_inj hkT (mem_free.1 (List.mem_of_mem_take ha)).1 (mem_free.1 hb).1)
    hne hne₂ (by rw [List.append_nil]; exact h2)
  have := congrArg List.length hA
  rw [List.length_take, min_eq_left hle] at this
  omega

/-- **Injectivity of the encoding** on bad restrictions. -/
theorem enc_injective (F : List (Term n)) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) :
    ∀ (ρ₁ ρ₂ : Restr n) (s : ℕ), 1 ≤ s → s ≤ depth F ρ₁ → s ≤ depth F ρ₂ →
      enc k F ρ₁ s = enc k F ρ₂ s → ρ₁ = ρ₂ := by
  induction F with
  | nil => intro ρ₁ ρ₂ s h1 hs; simp only [depth] at hs; omega
  | cons T F ih =>
    intro ρ₁ ρ₂ s h1 hs₁ hs₂ he
    have hT : (vars T).Nodup := hnd T (by simp)
    have hkT : T.length ≤ k := hk T (by simp)
    have ih' := ih (fun T' h => hk T' (List.mem_cons_of_mem _ h))
      (fun T' h => hnd T' (List.mem_cons_of_mem _ h))
    by_cases hf₁ : Falsifies ρ₁ T <;> by_cases hf₂ : Falsifies ρ₂ T
    · rw [enc_cons_falsified k s hf₁, enc_cons_falsified k s hf₂] at he
      rw [depth_cons_falsified hf₁] at hs₁
      rw [depth_cons_falsified hf₂] at hs₂
      exact ih' ρ₁ ρ₂ s h1 hs₁ hs₂ he
    · exact absurd (he ▸ falsifies_enc k s hf₁) (not_falsifies_enc k hT s hf₂)
    · exact absurd (he ▸ falsifies_enc k s hf₂) (not_falsifies_enc k hT s hf₁)
    · have hns₁ : ¬ Satisfies ρ₁ T := by
        intro h
        rw [depth_cons_satisfied hf₁ h] at hs₁
        omega
      have hns₂ : ¬ Satisfies ρ₂ T := by
        intro h
        rw [depth_cons_satisfied hf₂ h] at hs₂
        omega
      have hne₁ := free_ne_nil hf₁ hns₁
      have hne₂ := free_ne_nil hf₂ hns₂
      by_cases hle₁ : s ≤ (free ρ₁ T).length <;> by_cases hle₂ : s ≤ (free ρ₂ T).length
      · -- both stages are final
        have hne : ∀ ρ : Restr n, s ≤ (free ρ T).length → (free ρ T).take s ≠ [] := by
          intro ρ hle h0
          have := congrArg List.length h0
          rw [List.length_take, min_eq_left hle] at this
          simp at this
          omega
        rw [enc_cons_final k hf₁ hle₁, enc_cons_final k hf₂ hle₂] at he
        have he1 := congrArg Prod.fst he
        have he2 := congrArg Prod.snd he
        simp only at he1 he2
        obtain ⟨hA, -, -⟩ := stage_inj (c₁ := []) (c₂ := [])
          (fun a ha b hb => pos_inj hkT (mem_free.1 (List.mem_of_mem_take ha)).1
            (mem_free.1 (List.mem_of_mem_take hb)).1)
          (hne ρ₁ hle₁) (hne ρ₂ hle₂) (by rw [List.append_nil, List.append_nil]; exact he2)
        rw [← hA] at he1
        exact fill_inj_left he1 (fun i hi => free_unset (vars_take_subset hi))
          (fun i hi => free_unset (vars_take_subset (hA ▸ hi)))
      · exact absurd he (enc_final_ne_step k hkT hf₁ hf₂ hne₂ h1 hle₁ (not_le.1 hle₂))
      · exact absurd he.symm (enc_final_ne_step k hkT hf₂ hf₁ hne₁ h1 hle₂ (not_le.1 hle₁))
      · -- both stages are followed by further stages
        have hlt₁ := not_le.1 hle₁
        have hlt₂ := not_le.1 hle₂
        obtain ⟨-, hπ₁⟩ := pick_spec hf₁ hlt₁ hs₁
        obtain ⟨-, hπ₂⟩ := pick_spec hf₂ hlt₂ hs₂
        rw [enc_cons_step k hf₁ hlt₁, enc_cons_step k hf₂ hlt₂] at he
        have he1 := congrArg Prod.fst he
        have he2 := congrArg Prod.snd he
        simp only at he1 he2
        obtain ⟨hA, hc, hflip⟩ := stage_inj
          (fun a ha b hb => pos_inj hkT (mem_free.1 ha).1 (mem_free.1 hb).1) hne₁ hne₂ he2
        rw [← hA] at he1 hc hπ₂
        -- the answers recorded in the code agree on the queried variables
        have hπ : ∀ i ∈ vars (free ρ₁ T), pick F T ρ₁ s i = pick F T ρ₂ s i := by
          intro i hi
          obtain ⟨l, hl, rfl⟩ := mem_vars.1 hi
          have := hflip l hl
          revert this
          cases pick F T ρ₁ s l.1 <;> cases pick F T ρ₂ s l.1 <;> cases l.2 <;> simp
        -- hence the inner encodings agree
        have hinner : enc k F (fill ρ₁ (free ρ₁ T) (pick F T ρ₁ s)) (s - (free ρ₁ T).length) =
            enc k F (fill ρ₂ (free ρ₁ T) (pick F T ρ₂ s)) (s - (free ρ₁ T).length) := by
          refine Prod.ext ?_ hc
          funext i
          by_cases hi : i ∈ vars (free ρ₁ T)
          · rw [enc_extends k F _ _ i (by rw [fill_of_mem hi]; simp),
              enc_extends k F _ _ i (by rw [fill_of_mem hi]; simp), fill_of_mem hi,
              fill_of_mem hi, hπ i hi]
          · have := congrFun he1 i
            rwa [fill_of_notMem hi, fill_of_notMem hi] at this
        have hfill := ih' _ _ _ (by omega) hπ₁ hπ₂ hinner
        exact fill_inj_left hfill (fun i hi => free_unset hi)
          (fun i hi => free_unset (hA ▸ hi))

end Enc

/-- A DNF whose terms are all empty has canonical depth `0`. -/
theorem depth_eq_zero_of_width_zero (F : List (Term n)) (hk : ∀ T ∈ F, T.length ≤ 0)
    (ρ : Restr n) : depth F ρ = 0 := by
  cases F with
  | nil => rfl
  | cons T F =>
    have hT : T = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (hk T (by simp)))
    subst hT
    exact depth_cons_satisfied (by simp [Falsifies]) (by simp [Satisfies])

theorem mem_R {ℓ : ℕ} {ρ : Restr n} : ρ ∈ R n ℓ ↔ #(stars ρ) = ℓ := by
  simp [R]

/-- **Håstad's switching lemma, counting form.** Let `F` be a DNF whose terms have at most `k`
literals, on distinct variables. Among the restrictions with exactly `ℓ` free variables, the
number of those for which the canonical decision tree of `F` has depth at least `s` is at
most `(4k)^s` times the number of restrictions with `ℓ - s` free variables. (The subtraction
is truncated; if `ℓ < s` there is no such restriction at all, by `depth_le_card_stars`.) -/
theorem card_depth_ge_le (F : List (Term n)) (k : ℕ) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) (ℓ s : ℕ) :
    #{ρ ∈ R n ℓ | s ≤ depth F ρ} ≤ #(R n (ℓ - s)) * (4 * k) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : ({ρ ∈ R n ℓ | s ≤ depth F ρ} : Finset (Restr n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ _
      rw [depth_eq_zero_of_width_zero F hk ρ]
      omega
    simp [h0]
  have : NeZero k := ⟨hk0.ne'⟩
  let C : Finset (List (Fin k × Bool × Bool)) :=
    (Finset.univ : Finset (List.Vector (Fin k × Bool × Bool) s)).image List.Vector.toList
  have hC : #C ≤ (4 * k) ^ s := by
    calc #C ≤ #(Finset.univ : Finset (List.Vector (Fin k × Bool × Bool) s)) :=
          Finset.card_image_le
      _ = (4 * k) ^ s := by
          rw [Finset.card_univ, card_vector]
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          ring
  calc #{ρ ∈ R n ℓ | s ≤ depth F ρ} ≤ #(R n (ℓ - s) ×ˢ C) := by
        apply Finset.card_le_card_of_injOn (fun ρ => enc k F ρ s)
        · intro ρ hρ
          rw [Finset.mem_coe, Finset.mem_filter, mem_R] at hρ
          rw [Finset.mem_coe, Finset.mem_product, mem_R]
          beta_reduce
          have := card_stars_enc k F hnd ρ s hs hρ.2
          refine ⟨by omega, ?_⟩
          exact Finset.mem_image.2 ⟨⟨_, length_enc k F ρ s hs hρ.2⟩, Finset.mem_univ _, rfl⟩
        · intro ρ₁ h₁ ρ₂ h₂ he
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          exact enc_injective k F hk hnd ρ₁ ρ₂ s hs h₁.2 h₂.2 he
    _ = #(R n (ℓ - s)) * #C := Finset.card_product _ _
    _ ≤ #(R n (ℓ - s)) * (4 * k) ^ s := Nat.mul_le_mul_left _ hC

/-- The canonical depth is at most the number of free variables. -/
theorem depth_le_card_stars (F : List (Term n)) (hnd : ∀ T ∈ F, (vars T).Nodup)
    (ρ : Restr n) : depth F ρ ≤ #(stars ρ) := by
  rcases Nat.eq_zero_or_pos (depth F ρ) with h | h
  · omega
  · have := card_stars_enc 1 F hnd ρ (depth F ρ) h le_rfl
    omega

/-- **Switching lemma, decision tree form.** Let `F` be a DNF whose terms have at most `k`
literals, on distinct variables, and let `S` be a set of restrictions with exactly `ℓ` free
variables, such that for no `ρ ∈ S` the restricted function is computed by a decision tree
of depth less than `s`. Then `S` has at most `#(R n (ℓ - s)) * (4k)^s` elements. -/
theorem card_le_of_no_shallow_tree (F : List (Term n)) (k : ℕ) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) (ℓ s : ℕ) (S : Finset (Restr n)) (hS : S ⊆ R n ℓ)
    (hbad : ∀ ρ ∈ S, ∀ t : DTree n, (∀ x, Agrees ρ x → t.eval x = evalDNF F x) → s ≤ t.depth) :
    #S ≤ #(R n (ℓ - s)) * (4 * k) ^ s := by
  refine (Finset.card_le_card fun ρ hρ => ?_).trans (card_depth_ge_le F k hk hnd ℓ s)
  obtain ⟨t, ht, e⟩ := exists_dtree F ρ
  exact Finset.mem_filter.2 ⟨hS hρ, (hbad ρ hρ t e).trans ht⟩

/-! ## The probability form -/

/-- The number of restrictions with a prescribed set `S` of free variables. -/
theorem card_stars_eq (S : Finset (Fin n)) : #{ρ : Restr n | stars ρ = S} = 2 ^ (n - #S) := by
  have h : ({ρ : Restr n | stars ρ = S} : Finset (Restr n)) =
      Fintype.piFinset fun i => if i ∈ S then {none} else {some false, some true} := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : ρ i = none
      · have : i ∈ stars ρ := by simp [stars, hi]
        simp [this, hi]
      · have : i ∉ stars ρ := by simp [stars, hi]
        simp only [this, ↓reduceIte]
        cases h : ρ i with
        | none => exact absurd h hi
        | some b => cases b <;> simp
    · intro h
      ext i
      have := h i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, mem_singleton] at this
        simp [stars, this, hi]
      · simp only [hi, ↓reduceIte, mem_insert, mem_singleton] at this
        simp only [stars, mem_filter, mem_univ, true_and, hi, iff_false]
        rcases this with h | h <;> simp [h]
  have hc : ∀ i : Fin n, #(if i ∈ S then ({none} : Finset (Option Bool))
      else {some false, some true}) = if i ∈ S then 1 else 2 := by
    intro i
    split_ifs <;> rfl
  have hcompl : ({i | i ∉ S} : Finset (Fin n)) = Sᶜ := by
    ext i
    simp
  rw [h, Fintype.card_piFinset]
  simp only [hc]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcompl,
    Finset.card_compl, Fintype.card_fin]

/-- The number of restrictions of `n` variables with exactly `ℓ` free variables. -/
theorem card_R (n ℓ : ℕ) : #(R n ℓ) = n.choose ℓ * 2 ^ (n - ℓ) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := R n ℓ)
    (t := powersetCard ℓ (univ : Finset (Fin n))) (f := stars)
    (fun ρ hρ => by
      rw [Finset.mem_coe, mem_powersetCard]
      exact ⟨subset_univ _, mem_R.1 hρ⟩)
  have h2 : ∀ S ∈ powersetCard ℓ (univ : Finset (Fin n)),
      #{ρ ∈ R n ℓ | stars ρ = S} = 2 ^ (n - ℓ) := by
    intro S hS
    have hS' := (mem_powersetCard.1 hS).2
    have e : ({ρ ∈ R n ℓ | stars ρ = S} : Finset (Restr n)) =
        ({ρ : Restr n | stars ρ = S} : Finset (Restr n)) := by
      ext ρ
      simp only [mem_filter, mem_univ, true_and, mem_R]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h, hS'], h⟩⟩
    rw [e, card_stars_eq, hS']
  rw [h, Finset.sum_congr rfl h2, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

theorem choose_sub_mul_pow_le (n ℓ s : ℕ) (hs : s ≤ ℓ) :
    n.choose (ℓ - s) * (n - ℓ) ^ s ≤ n.choose ℓ * ℓ ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := ih (by omega)
    have h1 : n.choose (ℓ - (s + 1)) * (n - ℓ) ≤ n.choose (ℓ - s) * ℓ := by
      have e : ℓ - s = ℓ - (s + 1) + 1 := by omega
      rw [e]
      calc n.choose (ℓ - (s + 1)) * (n - ℓ)
          ≤ n.choose (ℓ - (s + 1)) * (n - (ℓ - (s + 1))) := Nat.mul_le_mul_left _ (by omega)
        _ = n.choose (ℓ - (s + 1) + 1) * (ℓ - (s + 1) + 1) :=
          (Nat.choose_succ_right_eq n (ℓ - (s + 1))).symm
        _ ≤ n.choose (ℓ - (s + 1) + 1) * ℓ := Nat.mul_le_mul_left _ (by omega)
    calc n.choose (ℓ - (s + 1)) * (n - ℓ) ^ (s + 1)
        = n.choose (ℓ - (s + 1)) * (n - ℓ) * (n - ℓ) ^ s := by ring
      _ ≤ n.choose (ℓ - s) * ℓ * (n - ℓ) ^ s := Nat.mul_le_mul_right _ h1
      _ = n.choose (ℓ - s) * (n - ℓ) ^ s * ℓ := by ring
      _ ≤ n.choose ℓ * ℓ ^ s * ℓ := Nat.mul_le_mul_right _ ih'
      _ = n.choose ℓ * ℓ ^ (s + 1) := by ring

/-- Restrictions with `ℓ - s` stars compared with restrictions with `ℓ` stars. -/
theorem card_R_sub_mul_le (n ℓ s : ℕ) (hs : s ≤ ℓ) :
    #(R n (ℓ - s)) * (n - ℓ) ^ s ≤ #(R n ℓ) * (2 * ℓ) ^ s := by
  rw [card_R, card_R]
  by_cases hℓ : ℓ ≤ n
  · have e : n - (ℓ - s) = n - ℓ + s := by omega
    rw [e, pow_add, mul_pow]
    calc n.choose (ℓ - s) * (2 ^ (n - ℓ) * 2 ^ s) * (n - ℓ) ^ s
        = n.choose (ℓ - s) * (n - ℓ) ^ s * (2 ^ (n - ℓ) * 2 ^ s) := by ring
      _ ≤ n.choose ℓ * ℓ ^ s * (2 ^ (n - ℓ) * 2 ^ s) :=
        Nat.mul_le_mul_right _ (choose_sub_mul_pow_le n ℓ s hs)
      _ = n.choose ℓ * 2 ^ (n - ℓ) * (2 ^ s * ℓ ^ s) := by ring
  · have h0 : n - ℓ = 0 := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    · rw [h0, zero_pow hs0.ne']
      simp

/-- **Håstad's switching lemma, probability form** (cleared of denominators). Among the
restrictions leaving exactly `ℓ` variables free, the fraction of those for which the
canonical decision tree of a `k`-DNF has depth at least `s` is at most
`(8 k ℓ / (n - ℓ)) ^ s`. -/
theorem switching_lemma (F : List (Term n)) (k : ℕ) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) (ℓ s : ℕ) :
    #{ρ ∈ R n ℓ | s ≤ depth F ρ} * (n - ℓ) ^ s ≤ #(R n ℓ) * (8 * k * ℓ) ^ s := by
  by_cases hs : s ≤ ℓ
  · calc #{ρ ∈ R n ℓ | s ≤ depth F ρ} * (n - ℓ) ^ s
        ≤ #(R n (ℓ - s)) * (4 * k) ^ s * (n - ℓ) ^ s :=
          Nat.mul_le_mul_right _ (card_depth_ge_le F k hk hnd ℓ s)
      _ = #(R n (ℓ - s)) * (n - ℓ) ^ s * (4 * k) ^ s := by ring
      _ ≤ #(R n ℓ) * (2 * ℓ) ^ s * (4 * k) ^ s :=
          Nat.mul_le_mul_right _ (card_R_sub_mul_le n ℓ s hs)
      _ = #(R n ℓ) * (8 * k * ℓ) ^ s := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          ring
  · have h0 : ({ρ ∈ R n ℓ | s ≤ depth F ρ} : Finset (Restr n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ hρ
      have := depth_le_card_stars F hnd ρ
      rw [mem_R.1 hρ] at this
      omega
    simp [h0]

/-- The same statement as a bound on the probability, for `ℓ < n`. -/
theorem switching_lemma_prob (F : List (Term n)) (k : ℕ) (hk : ∀ T ∈ F, T.length ≤ k)
    (hnd : ∀ T ∈ F, (vars T).Nodup) (ℓ s : ℕ) (hℓ : ℓ < n) :
    (#{ρ ∈ R n ℓ | s ≤ depth F ρ} : ℚ) / #(R n ℓ) ≤ ((8 * k * ℓ : ℚ) / (n - ℓ)) ^ s := by
  have hR : (0 : ℚ) < #(R n ℓ) := by
    rw [card_R]
    have := Nat.choose_pos hℓ.le
    positivity
  have hn : (0 : ℚ) < (n : ℚ) - ℓ := by
    have : (ℓ : ℚ) < n := by exact_mod_cast hℓ
    linarith
  rw [div_pow, div_le_div_iff₀ hR (pow_pos hn s)]
  have h := switching_lemma F k hk hnd ℓ s
  have h' : ((#{ρ ∈ R n ℓ | s ≤ depth F ρ} * (n - ℓ) ^ s : ℕ) : ℚ) ≤
      ((#(R n ℓ) * (8 * k * ℓ) ^ s : ℕ) : ℚ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hℓ.le] at h'
  linarith

/-! ## Sanity checks -/

/-- The OR of two variables, under the restriction that leaves both free, has canonical
depth `2`. -/
example : depth (n := 2) [[(0, true)], [(1, true)]] (fun _ => none) = 2 := by decide

/-- Setting the first variable to `true` satisfies the first term: depth `0`. -/
example : depth (n := 2) [[(0, true)], [(1, true)]] ![some true, none] = 0 := by decide

/-- The hypotheses of the switching lemma hold for this DNF, with `k = 1`. -/
example (ℓ s : ℕ) :
    #{ρ ∈ R 2 ℓ | s ≤ depth [[(0, true)], [(1, true)]] ρ} ≤ #(R 2 (ℓ - s)) * (4 * 1) ^ s :=
  card_depth_ge_le _ 1 (by simp) (by simp [vars]) ℓ s

end PvsNP.Switching
