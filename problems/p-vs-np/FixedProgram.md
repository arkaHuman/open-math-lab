# Can one fixed program pass every depth?

**The unrestricted claim is still open.** Lean has checked that a
particular code suffices if any code works. It has also checked an
equivalent question about a single computable sequence of integers.

## What stays fixed

`Universal.fixed` is the index of a verifier for binary instruction
tapes, with both clocks fixed to the input length. The tape is data.
At different depths the data and witnesses may change. The verifier
and the enumeration of deterministic tests stay fixed.

The [compiler and completeness proof](PvsNP/UniversalComplete.lean)
give two implications.

* If some fixed program passes every depth, this one does.
* This program passes every depth exactly if P ≠ NP.

Finding a separate program for each finite depth is already possible,
even using a language containing one word. That construction changes
the program index.

## A test with one positive example

The [positive test](PvsNP/PositiveDepth.lean) asks for a tape of t
instructions, with t ≥ k, and an accepting witness of at most t bits.
The first k deterministic searches must all return unsuccessful
witnesses on this tape. One supplied certificate can be checked by
running the tape on the submitted witness and the k proposals.

Why does this suffice? If P = NP, the question of whether a partial
witness can be completed is in P. One of the search rules answers
all these questions correctly. It recovers a witness on every
positive tape. Conversely, if finitely many searches cover every
positive tape, checking their proposals decides the complete language
on encoded tapes. Finitely many shorter tape lengths can be handled
separately. [FiniteTransfer](PvsNP/FiniteTransfer.lean) also relates
individual certificates in the two formulations, with a change of depth.

## The missing step

Let H(N) be the largest positive k passing the positive test on some
tape with at most N instructions. Use zero when there is no such k.
[Lean proves](PvsNP/BoundedPositive.lean) that H is computable,
nondecreasing and bounded above by N.

The exact open statement in [RecordBarrier](PvsNP/RecordBarrier.lean) is

> For every B there is N ≥ B with H(N−1) < H(N).

At each such record a tape attaining H(N) within the budget must have
exactly N instructions. For every fixed polynomial r, at sufficiently
late records **every** accepting witness u on any such tape satisfies
2^(|u|+1) > r(N). Otherwise the list of short guesses contains a
successful proposal. [GuessComplete](PvsNP/GuessComplete.lean) proves
that one fixed rule can capture every success of any efficiently
indexed list of polynomial size.

## Why the initial segment gives no induction

Repeat the definition of H with a four-bit limit on the submitted
witness. Call this score S. [ShortScore](PvsNP/ShortScore.lean) proves

* S(N) = H(N) = N for every N up to a cutoff greater than 10^3908.
* S eventually becomes constant. One rule can try all 31 allowed
  witnesses.

The huge cutoff comes from the encoding of the search rules. It differs
from the cutoff for the [original pair test](PvsNP/FieldChallenge.lean),
where the fixed program provably works through more than 10^1954 depths.
The proof of initial growth applies to both H and a sequence known
to stabilize. Extending it needs an argument that uses some feature
of unrestricted witnesses.

## Where specific attempts fail

| Construction | Verified limit |
| --- | --- |
| Compare two blocks after preserving finite-state and low-degree answers | A P observer decides these comparisons with the empty witness. [CubeChallenge](PvsNP/CubeChallenge.lean) |
| Force the witness to alternate between one and zero | A linear-time rule reads the unary query length modulo four, with one exception. [PeriodicLimit](PvsNP/PeriodicLimit.lean) |
| Add independent witness bits to defeat all fixed finite families of regular replies | One stack-based rule reads the guard bits in reverse order. [FreeWitness](PvsNP/FreeWitness.lean) |

The [research notes](Research.md) contain the remaining constructions
and the exact quantifiers. Run `lake build` and then
`lake env lean experiments/check_positive.lean` to check the small
examples. The large cutoffs come from symbolic proofs.
