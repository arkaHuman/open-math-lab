import PvsNP.UniversalCore

/-!
# A fixed list of simulated stacks in two physical stacks

Each simulated stack occupies one delimited segment. The alphabet of each
stack is encoded by words of fixed positive width. Distinct symbols may
have the same code when the machine cannot distinguish them.
-/

namespace PvsNP.Universal

def segment (bits : Word) : Tape := bits.map some ++ [none]

theorem slide_segment (bits : Word) (xs ys : Tape) :
    slide (segment bits ++ xs) ys = (xs, (segment bits).reverse ++ ys) := by
  induction bits generalizing ys with
  | nil => rfl
  | cons b bits ih =>
    change slide (segment bits ++ xs) (some b :: ys) = _
    rw [ih]
    simp [segment]

def seek : ℕ → Tree
  | 0 => .nil
  | n+1 => .seq (.action .skip) (seek n)

variable {K : Type} {Γ : K → Type}

structure Layout (Γ : K → Type) where
  keys : List K
  nodup : keys.Nodup
  all : ∀ k, k ∈ keys
  bits : ∀ k, Γ k → Word
  width : K → ℕ
  length : ∀ k a, (bits k a).length = width k
  positive : ∀ k, 0 < width k

abbrev Store (Γ : K → Type) := ∀ k, List (Γ k)

namespace Layout

variable (L : Layout Γ)

def parts (S : Store Γ) (ks : List K) : Tape :=
  ks.flatMap fun k => segment ((S k).flatMap (L.bits k))

def data (S : Store Γ) (w : Word) : Data := ⟨L.parts S L.keys, [], w⟩

theorem seek_parts (S : Store Γ) (ks : List K) (xs ys : Tape) (w : Word) :
    (seek ks.length).eval ⟨L.parts S ks ++ xs, ys, w⟩ =
      ⟨xs, (L.parts S ks).reverse ++ ys, w⟩ := by
  induction ks generalizing ys with
  | nil => rfl
  | cons k ks ih =>
    have h : L.parts S (k :: ks) = segment ((S k).flatMap (L.bits k)) ++ L.parts S ks := rfl
    simp only [List.length_cons, seek, Tree.eval, act, h, List.append_assoc, slide_segment,
      List.reverse_append]
    simpa only [List.append_assoc] using ih ((segment ((S k).flatMap (L.bits k))).reverse ++ ys)

variable [DecidableEq K]

theorem parts_update (S : Store Γ) (k : K) (v : List (Γ k)) (ks : List K) (hk : k ∉ ks) :
    L.parts (Function.update S k v) ks = L.parts S ks := by
  apply List.flatMap_congr
  intro j hj
  rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ k)]

/-- A pair of macros brings the chosen stack to the front, then goes
home after its prefix has been replaced. -/
theorem access (k : K) :
    ∃ t : Tree, ∀ (S : Store Γ) (w : Word), ∃ A B : Tape,
      t.eval (L.data S w) =
        ⟨segment ((S k).flatMap (L.bits k)) ++ A,B,w⟩ ∧
      ∀ v : List (Γ k), act ⟨segment (v.flatMap (L.bits k)) ++ A,B,w⟩ .home =
        L.data (Function.update S k v) w := by
  obtain ⟨ks,js,h⟩ := List.append_of_mem (L.all k)
  have hn := L.nodup
  rw [h,List.nodup_append] at hn
  have h₁ : k ∉ ks := fun hk => hn.2.2 k hk k (by simp) rfl
  have h₂ : k ∉ js := (List.nodup_cons.mp hn.2.1).1
  refine ⟨seek ks.length, fun S w => ⟨L.parts S js, (L.parts S ks).reverse, ?_, ?_⟩⟩
  · unfold data
    rw [h]
    have ha : L.parts S (ks ++ k :: js) = L.parts S ks ++
        (segment ((S k).flatMap (L.bits k)) ++ L.parts S js) := by
      simp only [parts, List.flatMap_append, List.flatMap_cons]
    rw [ha,seek_parts,List.append_nil]
  · intro v
    unfold data
    rw [h]
    have ht (R : Store Γ) : L.parts R (ks ++ k :: js) = L.parts R ks ++
        (segment ((R k).flatMap (L.bits k)) ++ L.parts R js) := by
      simp only [parts, List.flatMap_append, List.flatMap_cons]
    rw [ht, parts_update L S k v ks h₁, parts_update L S k v js h₂,
      Function.update_self]
    simp only [act, List.reverse_reverse]

end Layout
end PvsNP.Universal
