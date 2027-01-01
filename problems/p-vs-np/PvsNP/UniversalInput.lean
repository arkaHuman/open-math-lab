import PvsNP.UniversalCore
import PvsNP.RepeatTape

/-!
# Loading input and witness words for the universal instruction tape

The input is pushed in reverse order, then a delimiter is placed above it.
Each guess consumes one available witness bit, stopping at the first empty
read or the input length. The remaining witness is left untouched.
-/

namespace PvsNP.Universal

def tape (aux : ℕ) (pre tick post : List Op) (x : Word) : List Op :=
  List.replicate (aux+1) (.action (.push none)) ++
    x.reverse.map (fun b => .action (.push (some b))) ++ [.action (.push none)] ++
    List.replicate x.length (.action .guess) ++ pre ++ (List.replicate x.length tick).flatten ++ post

private theorem encode_ticks (tick : List Op) (n : ℕ) :
    encode (List.replicate n tick).flatten = (List.replicate n (encode tick)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.flatten_cons, encode_append, ih]

theorem tape_poly (aux : ℕ) (pre tick post : List Op) :
    PolyTime (fun x => encode (tape aux pre tick post x)) := by
  have h := repeatTape (encode (List.replicate (aux+1) (.action (.push none))))
    (Op.action (.push none)).bits (Op.action .guess).bits (encode pre) (encode tick)
    (encode post) (fun b => (Op.action (.push (some b))).bits)
  simp only [tape, encode_append, encode_ticks]
  simpa only [encode, List.flatMap_map, List.flatMap_singleton, List.flatMap_replicate] using h

theorem tape_long (aux : ℕ) (pre tick post : List Op) (x : Word) :
    x.length ≤ (encode (tape aux pre tick post x)).length := by
  simp only [length_encode, tape, List.length_append, List.length_replicate]
  omega

private theorem push_delimiters (n : ℕ) (l : Tape) (w : Word) :
    runOps (List.replicate n (.action (.push none))) ⟨⟨l, [], w⟩, true, []⟩ =
      ⟨⟨List.replicate n none ++ l, [], w⟩, true, []⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_add, List.append_assoc]
    exact ih (none :: l)

private theorem push_input (x : Word) (l : Tape) (w : Word) :
    runOps (x.map (fun b => .action (.push (some b)))) ⟨⟨l, [], w⟩, true, []⟩ =
      ⟨⟨x.reverse.map some ++ l, [], w⟩, true, []⟩ := by
  induction x generalizing l with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.map_append, List.append_assoc]
    exact ih (some b :: l)

private theorem load_witness (n : ℕ) (l : Tape) (w : Word) :
    runOps (List.replicate n (.action .guess)) ⟨⟨l, [], w⟩, true, []⟩ =
      ⟨⟨(w.take n).reverse.map some ++ l, [], w.drop n⟩, true, []⟩ := by
  induction n generalizing l w with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    cases w with
    | nil => simpa [runOps, step, act] using ih l []
    | cons b w =>
      rw [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.map_append,
        List.append_assoc]
      exact ih (some b :: l) w

theorem tape_run (aux : ℕ) (pre tick post : List Op) (x w : Word) :
    runOps (tape aux pre tick post x) (init w) =
      runOps (pre ++ (List.replicate x.length tick).flatten ++ post)
        ⟨⟨((w.take x.length).reverse.map some) ++ [none] ++ x.map some ++
          List.replicate (aux+1) none, [], w.drop x.length⟩, true, []⟩ := by
  simp only [tape, run_append, init, start, push_delimiters, List.append_nil, push_input,
    List.reverse_reverse, List.append_assoc]
  exact congrArg (fun s => runOps post (runOps (List.replicate x.length tick).flatten
    (runOps pre s))) (load_witness x.length (none :: (x.map some ++ List.replicate (aux+1) none)) w)

end PvsNP.Universal
