import PvsNP.PrefixChallenge

/-!
# Bounds on the input tables of deterministic descriptions

The derived code of a program contains one tag and eight fields.
Bounding the index of the seventh field bounds the tables available
to input reads. Distinct lists of empty rows still return the same row
at every index. Their Boolean output flags can already differ.
-/

namespace PvsNP.FiniteChallenge
open UniformDiagonal

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  have h₁ : StrictMono fun i => Nat.pair i b := fun _ _ hij => Nat.pair_lt_pair_left b hij
  have h₂ : StrictMono (Nat.pair c) := fun _ _ hij => Nat.pair_lt_pair_right c hij
  exact (h₁.monotone h).trans (h₂.monotone h')

private theorem decode_bound {α β : Type} (e : α ≃ ℕ)
    (f : α → Option β) (n : ℕ) (b : β) (h : (some (e.symm n)).bind f = some b)
    (m : ℕ) (hf : ∀ a, f a = some b → m ≤ e a) : m ≤ n := by
  simpa using hf _ h

private def surround : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => Nat.pair 1 (surround k n)

/-- Seven nested nodes precede the input bits. The final witness field
contributes a further node, whose smallest possible code is two. -/
private def threshold (r : ℕ) := surround 7 (Nat.pair (Nat.pair 0 r + 1) 2)

private theorem program_bound (j r : ℕ) (d : Program) (h : Encodable.decode j = some d)
    (bad : ∀ i, Encodable.decode i = some d.inputBits → r ≤ i) : threshold r ≤ j := by
  unfold Encodable.decode at h
  simp only [instEncodableProgram, Encodable.ofLeftInjection] at h
  refine decode_bound _ _ j d h _ ?_
  intro s hs
  cases s with
  | nat => contradiction
  | cons tag s =>
    cases tag with
    | cons => contradiction
    | nat t =>
      cases t with
      | succ => contradiction
      | zero =>
        rw [threshold, surround]
        change _ ≤ Nat.pair 1 (Encodable.encode s)
        refine pair_mono le_rfl ?_
        iterate 6
          cases s
          · contradiction
          rename_i a s
          rw [surround]
          change _ ≤ Nat.pair (Encodable.encode a + 1) (Encodable.encode s)
          refine pair_mono (Nat.succ_pos _) ?_
          cases a
          case cons => contradiction
        cases s
        · contradiction
        rename_i a s
        cases a
        case cons => contradiction
        rename_i i
        cases s
        · contradiction
        rename_i b s
        cases b
        case cons => contradiction
        cases s
        case cons => contradiction
        rename_i m t
        cases t
        case succ => contradiction
        rename_i c n v u w k
        change (match Encodable.decode c, Encodable.decode n, Encodable.decode v,
          Encodable.decode u, Encodable.decode w, Encodable.decode k,
          Encodable.decode i, Encodable.decode m with
          | some cs, some l, some t, some x, some y, some z, some a, some b =>
            some (Program.mk cs l t x y z a b)
          | _, _, _, _, _, _, _, _ => none) = some d at hs
        split at hs
        · rename_i hi _
          cases Option.some.inj hs
          have hri := bad i hi
          change Nat.pair (Nat.pair 0 r + 1) (Nat.pair 1 0) ≤
            Nat.pair (Nat.pair 0 i + 1) (Nat.pair (Nat.pair 0 m + 1) 0)
          exact pair_mono (Nat.succ_le_succ (pair_mono le_rfl hri))
            (pair_mono (Nat.succ_pos _) le_rfl)
        · contradiction

private theorem decode_pair {α β : Type} [Encodable α] [Encodable β]
    {i : ℕ} {a : α} {b : β} (h : Encodable.decode i = some (a,b)) :
    Encodable.decode i.unpair.1 = some a ∧ Encodable.decode i.unpair.2 = some b := by
  rw [Encodable.decode_prod_val] at h
  obtain ⟨u,hu,hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,hh⟩ := Option.map_eq_some_iff.mp hm
  cases hh
  exact ⟨hu,hv⟩

private theorem rows_empty {n : ℕ} (hn : n < 3) {l : List (List ℕ)}
    (h : Encodable.decode n = some l) (i : ℕ) : lookup l i [] = [] := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · have he := Encodable.encodek ([] : List (List ℕ))
    rw [show 0 = Encodable.encode ([] : List (List ℕ)) by rfl, he] at h
    cases Option.some.inj h
    simp [lookup]
  · have he := Encodable.encodek ([[]] : List (List ℕ))
    rw [show 1 = Encodable.encode ([[]] : List (List ℕ)) by rfl, he] at h
    cases Option.some.inj h
    cases i <;> simp [lookup]
  · have he := Encodable.encodek ([[],[]] : List (List ℕ))
    rw [show 2 = Encodable.encode ([[],[]] : List (List ℕ)) by rfl, he] at h
    cases Option.some.inj h
    rcases i with (_|_|i) <;> simp [lookup]

private theorem cell_empty {n : ℕ} {a : Cell} (hn : n < 9)
    (h : Encodable.decode n = some a) (i : ℕ) : lookup a.2 i [] = [] := by
  apply rows_empty _ (decode_pair (a := a.1) (b := a.2) h).2
  by_contra! hge
  exact hn.not_ge ((pair_mono (Nat.zero_le _) hge).trans (Nat.pair_unpair n).le)

/-- For input-pair codes below 81 each cell has a code below 9.
Its table has index below 3, so the only possibilities are [], [[]]
and [[],[]]. The output flag is independent of that table. -/
def fieldBound : ℕ := Nat.pair (threshold 81) 0

theorem field_bound {j : ℕ} (hj : j < fieldBound) {d : DCode}
    (h : Encodable.decode j = some d) :
    ∀ i, lookup d.1.inputBits.1.2 i [] = lookup d.1.inputBits.2.2 i [] := by
  have hp := (decode_pair (a := d.1) (b := d.2) h).1
  have low : ∃ n < 81, Encodable.decode n = some d.1.inputBits := by
    by_contra! hbad
    have hi := program_bound _ 81 _ hp fun i hd => by
      by_contra! hu
      exact hbad i hu hd
    exact hj.not_ge ((pair_mono hi (Nat.zero_le _)).trans (Nat.pair_unpair j).le)
  obtain ⟨n,hn,he⟩ := low
  have ha : n.unpair.1 < 9 := by
    by_contra! hge
    have h₁ : 81 ≤ Nat.pair 9 0 := by decide
    exact hn.not_ge (h₁.trans ((pair_mono hge (Nat.zero_le _)).trans (Nat.pair_unpair n).le))
  have hb : n.unpair.2 < 9 := by
    by_contra! hge
    exact hn.not_ge ((pair_mono (Nat.zero_le _) hge).trans (Nat.pair_unpair n).le)
  obtain ⟨h₁,h₂⟩ := decode_pair (a := d.1.inputBits.1) (b := d.1.inputBits.2) he
  intro i
  exact (cell_empty ha h₁ i).trans (cell_empty hb h₂ i).symm

/-- No instructions are needed to test whether the first input bit is false. -/
def bitCode : DCode :=
  (⟨[],0,0,0,0,0,((true,[]),(false,[])),((false,[]),(false,[]))⟩,[1])

theorem prefixBound_lt_bit : prefixBound < Encodable.encode bitCode := by decide

theorem bit_below : Encodable.encode bitCode < fieldBound := by decide

set_option exponentiation.threshold 2000 in
theorem fieldBound_large : 10^1954 < fieldBound := by decide

/-- Sharpness is for the raw row condition alone. The extra row
contains zero, so reading its first entry still gives the default. -/
theorem fieldBound_sharp :
    ∃ d : DCode, Encodable.decode fieldBound = some d ∧
      lookup d.1.inputBits.1.2 0 [] ≠ lookup d.1.inputBits.2.2 0 [] := by
  let d : DCode :=
    (⟨[],0,0,0,0,0,((false,[]),(false,[[0]])),((false,[]),(false,[]))⟩,[])
  have hd : Encodable.encode d = fieldBound := by rfl
  exact ⟨d, hd ▸ Encodable.encodek d, by decide⟩

/-- Structural equality of row lists already fails below the bit test.
An explicit empty row and an absent row give identical lookups. -/
theorem unequal_tables_below_bit :
    ∃ d : DCode, Encodable.encode d < Encodable.encode bitCode ∧
      d.1.inputBits.1.2 ≠ d.1.inputBits.2.2 := by
  let d : DCode :=
    (⟨[],0,0,0,0,0,((false,[]),(false,[[]])),((false,[]),(false,[]))⟩,[1])
  exact ⟨d, by decide, by decide⟩

end PvsNP.FiniteChallenge
