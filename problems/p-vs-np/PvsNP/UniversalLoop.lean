import PvsNP.UniversalInput
import PvsNP.UniversalTree

/-!
# Iterating a compiled transition on the universal tape

A one-step simulation suffices for any number of transitions.
The unused witness suffix and enclosing guard stack are preserved.
-/

namespace PvsNP.Universal

theorem Tree.run_replicate (tick : Tree) {α : Type} (showState : α → Word → Data)
    (advance : α → α) (ht : ∀ c z, tick.eval (showState c z) = showState (advance c) z)
    (n : ℕ) (c : α) (z saved : Word) :
    runOps (List.replicate n tick.emit).flatten ⟨showState c z, true, saved⟩ =
      ⟨showState ((advance^[n]) c) z, true, saved⟩ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, run_append, Tree.run_emit, ht,
      ih, Function.iterate_succ_apply]

/-- Initialize the simulated machine with the loaded witness prefix, run one
transition per input bit, and read the final Boolean verdict. -/
theorem tape_sim (aux : ℕ) (pre tick post : Tree) {α : Type}
    (showState : α → Word → Data) (initState : Word → Word → α)
    (advance : α → α) (verdict : α → Bool)
    (hp : ∀ x w z : Word, pre.eval ⟨w.map some ++ [none] ++ x.map some ++
      List.replicate (aux+1) none, [], z⟩ = showState (initState x w) z)
    (ht : ∀ c z, tick.eval (showState c z) = showState (advance c) z)
    (hf : ∀ c z, (top (post.eval (showState c z))).getD false = verdict c)
    (x w : Word) :
    result (tape aux pre.emit tick.emit post.emit x) w =
      verdict ((advance^[x.length]) (initState x (w.take x.length).reverse)) := by
  rw [result, tape_run, run_append, run_append, Tree.run_emit, hp,
    Tree.run_replicate tick showState advance ht, Tree.run_emit]
  exact hf _ _

end PvsNP.Universal
