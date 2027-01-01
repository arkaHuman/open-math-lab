import PvsNP.FiniteSlice
import PvsNP.TagLength

/-!
# Avoiding forbidden words by choosing a fresh tag

Strip the two unary fields and keep a fixed-width prefix. Each forbidden
word can exclude at most one tag, even when different tagged pairs use
different payload lengths. The fresh tag works for both endpoints.
-/

namespace PvsNP.Universal.Slice
open Padding.Unary

/-- A common raw prefix of the two payloads, before the clocks are added. -/
def Tagged (k d m : ℕ) (z : Word) : Prop :=
  ∃ x y : Word, Pair k d m (z ++ x) (z ++ y)

/-- Read the first `w` payload bits of a padded word. -/
def readTag (w : ℕ) (x : Word) : Word := (cut (cut x).2).2.take w

theorem readTag_word (m : ℕ) (z x : Word) :
    readTag z.length (word m (z ++ x)) = z := by
  have hw (u : Word) : word m u =
      block (clock m u.length) (block u.length u) := by
    simp [word, Padding.pack, block]
  rw [readTag, hw, cut_block]
  simp only [cut_block, List.take_left]

/-- A single tag avoids the set for every suffix and every padding
length. Only the fixed width and injectivity of the tags matter. -/
theorem free_tag {ℓ : ℕ} (tag : Word → Word) (hi : Function.Injective tag)
    (hl : ∀ v, (tag v).length = 8*v.length)
    (S : Finset Word) (hs : S.card < 2^ℓ) :
    ∃ v : Word, v.length = ℓ ∧ ∀ m x, word m (tag v ++ x) ∉ S := by
  let used := S.image (readTag (8*ℓ))
  have hlt : used.card < 2^ℓ := lt_of_le_of_lt Finset.card_image_le hs
  have hex : ∃ u : Fin ℓ → Bool, tag (List.ofFn u) ∉ used := by
    by_contra! h
    let f : (Fin ℓ → Bool) → used := fun u => ⟨tag (List.ofFn u), h u⟩
    have hf : Function.Injective f := fun _ _ e =>
      List.ofFn_injective (hi (congrArg Subtype.val e))
    exact hlt.not_ge (by simpa using Fintype.card_le_of_injective f hf)
  obtain ⟨u, hu⟩ := hex
  refine ⟨List.ofFn u, List.length_ofFn, fun m x hx => hu ?_⟩
  refine Finset.mem_image.mpr ⟨_, hx, ?_⟩
  simpa only [hl, List.length_ofFn] using readTag_word m (tag (List.ofFn u)) x

theorem avoid_of_lt {k d m ℓ : ℕ} (tag : Word → Word) (hi : Function.Injective tag)
    (hl : ∀ v, (tag v).length = 8*v.length)
    (h : ∀ v : Word, v.length = ℓ → Tagged k d m (tag v))
    (S : Finset Word) (hs : S.card < 2^ℓ) :
    ∃ x y : Word, Pair k d m x y ∧ word m x ∉ S ∧ word m y ∉ S := by
  obtain ⟨v, hv, hf⟩ := free_tag tag hi hl S hs
  obtain ⟨x, y, hp⟩ := h v hv
  exact ⟨_, _, hp, hf m x, hf m y⟩

/-- A polynomial-size forbidden set cannot block all binary tags of
the prescribed length. There is no computability assumption on the set. -/
theorem avoid {k d m : ℕ} {r : Polynomial ℕ} (tag : Word → Word)
    (hi : Function.Injective tag) (hl : ∀ v, (tag v).length = 8*v.length)
    (h : ∀ v : Word, v.length = tagLength r m → Tagged k d m (tag v))
    (S : Finset Word) (hs : S.card ≤ r.eval m) :
    ∃ x y : Word, Pair k d m x y ∧ word m x ∉ S ∧ word m y ∉ S :=
  avoid_of_lt tag hi hl h S (hs.trans_lt (many_tags r m))

end PvsNP.Universal.Slice
