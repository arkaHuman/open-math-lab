import PvsNP.AdviceOutput
import PvsNP.PolyAppend
import PvsNP.RepeatTape

/-!
# Recovering an indexed answer from a witness-search query

Remove the initial padding. Read the length of the marked suffix on
one pass, and skip that suffix to recover the original input on another.
The index is the number of replies already collected.
-/

namespace PvsNP.Advice
open Padding.Unary UniformDiagonal

namespace QueryIndex

/-- Skip each true marker and its payload, then the false separator.
Malformed inputs without a separator return the empty word. -/
def skip : Word → Word
  | [] | [true] => []
  | false :: y => y
  | true :: _ :: y => skip y

theorem skip_join (p x : Word) : skip (joinWords p x) = x := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

def program : OneStmt :=
  .pop () (fun _ o => o)
    (.branch (fun o => o.getD false)
      (.pop () (fun _ _ => none) (.goto fun _ => ()))
      (.load (fun _ => none) .halt))

theorem run_skip (z : Word) :
    ∃ t ≤ z.length + 1, runP (fun _ => program) ⟨some (), none, fun _ => z⟩ t =
      some ⟨none, none, fun _ => skip z⟩ := by
  induction z using skip.induct with
  | case1 => exact ⟨1, le_rfl, rfl⟩
  | case2 => exact ⟨2, le_rfl, rfl⟩
  | case3 y => exact ⟨1, by omega, rfl⟩
  | case4 a y ih =>
    obtain ⟨t, ht, hr⟩ := ih
    refine ⟨t+1, by simp; omega, ?_⟩
    rw [runP_succ']
    exact hr

theorem skip_poly : PolyTime skip := by
  refine ⟨transducer program, Polynomial.X+1, fun z => ?_⟩
  obtain ⟨t, ht, hr⟩ := run_skip z
  refine ⟨t, by simpa using ht, ⟨none,none,fun _ => skip z⟩, ?_, rfl, (List.map_id _).symm⟩
  rw [transducer_init, run_eq_runP]
  exact hr

theorem unary_poly : PolyTime (fun p : Word => List.replicate p.length true) := by
  have h := repeatTape [] [] [] [] [] [] (fun _ => [true])
  have he (p : Word) : (p.flatMap fun _ => [true]) = List.replicate p.length true := by
    induction p <;> simp_all [List.replicate_succ]
  simpa [he] using h

def indexed (f : Word → Word) (z : Word) : Word :=
  block (Extract.parse (cut z).2).length (f (skip (cut z).2))

theorem indexed_poly {f : Word → Word} (hf : PolyTime f) : PolyTime (indexed f) :=
  (unary_poly.comp (Extract.poly.comp cut_poly)).append
    ((polyTime_prepend [false]).comp (hf.comp (skip_poly.comp cut_poly)))

theorem indexed_query (f : Word → Word) (x p : Word) :
    indexed f (query x p) = block p.length (f x) := by
  have he : query x p = block (2*(x.length+1-p.length)) (joinWords p x) := by
    simp [query, block]
  rw [indexed, he, cut_block]
  simp only [Extract.parse_join, skip_join]

end QueryIndex

/-- The identity holds for every pair of words, including a suffix
that is longer than the search would ever produce. -/
theorem place {f : Word → Word} (hf : PolyTime f) :
    ∃ g : Word → Word, PolyTime g ∧
      ∀ x p : Word, g (query x p) = Padding.Unary.block p.length (f x) :=
  ⟨QueryIndex.indexed f, QueryIndex.indexed_poly hf, QueryIndex.indexed_query f⟩

end PvsNP.Advice
