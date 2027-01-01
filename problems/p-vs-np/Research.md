# Searching for a separating language

**P ≠ NP remains unproved.** The uniform argument now specifies one
NP-complete program, `Universal.fixed`, independently of the depth.
The missing lower bound is about that program alone. A separate
circuit argument would prove the stronger assertion NP ⊈ P/poly if its
missing growth bound could be established.

## One fixed program

[FiniteChallenge](PvsNP/FiniteChallenge.lean) defines one finite Boolean
test `check e k r`. A program e has both its time and witness budgets set
to the input length. At depth k a proposal r contains two words x and y
and a bound for checking invalid descriptions.

* The lengths must satisfy k ≤ |x| < |y|.
* Program e must accept x and reject y, with acceptance interpreted
  existentially over witnesses.
* Each deterministic description numbered below k must answer alike on x
  and y, or the proposal must allow the search to find a finite failure
  of that description's validity check. Every P language has a description
  that can never fail this check.

Lean proves the following statements, with all variables ranging over
natural numbers.

| Statement | Status |
| --- | --- |
| ∀ k, ∃ e, ∀ j ≤ k, ∃ r, check(e,j,r) | Proved by `finite_success`, even for e recognizing a singleton |
| ∃ e, ∀ k, ∃ r, check(e,k,r) | Equivalent to P ≠ NP by `separation_iff` |
| ∃ B, ∀ k, ∃ e ≤ B, ∃ r, check(e,k,r) | Equivalent to P ≠ NP by `bounded_iff` |
| ∀ k, ∃ r, check(Universal.fixed,k,r) | Equivalent to P ≠ NP by [`every_depth_iff`](PvsNP/UniversalComplete.lean) |

The last three statements remain open. For any fixed program the depths it
can pass form an initial segment. A fixed program in P eventually encounters
its own deterministic description, so no later proposal can work. A program
outside P passes at every depth by the [finite partition argument](PvsNP/InfiniteCell.lean).
Each proposal can be checked in finite time. Failure to find a proposal
by any particular search limit does not prove that no proposal exists.

The shortest statement of the remaining task using only positive
examples is [Positive.every_depth](PvsNP/PositiveDepth.lean). For each
k, exhibit a tape t and a witness w passing the executable test
`miss k t w`. The same search rules are used at every depth. Details of
the test and the size of the certificates are below.

### Why this code is sufficient

[UniversalMachine](PvsNP/UniversalMachine.lean) defines a single verifier
for four-bit instructions. Programs can read a witness, manipulate two
work stacks and execute nested conditionals. The verifier decides an
encoded program with a given witness in at most (n+3)² steps, where n
is the bit length of the program. Each instruction can increase the
total number of work cells by at most one.

The [compiler](PvsNP/UniversalCompiler.lean) translates every statement
of a source verifier into a finite tree of instructions. Its
[layout](PvsNP/UniversalLayout.lean) represents a stack symbol by the
answers to all reads the source program can make, together with the
output test where necessary. This covers the possibly infinite internal
alphabet types of the project's machines. The
[reduction](PvsNP/UniversalComplete.lean) first enforces the source
clocks, then emits one copy of the transition tree per padded input
symbol. On a padded input x the outer tape loads `(w.take x.length).reverse`.
The inner verifier checks the original witness bound. A halted
configuration stays put and a timeout cannot report acceptance.

The resulting instruction language and the fixed code for its padded
interpreter are both NP-complete. The latter uses exactly the linear
resource limits of the original challenge. `fixed_of_any` proves that
any proof of a program working at every depth transfers to this code.
The index uses a classical choice of finite numbering. The Boolean test
below runs the concrete interpreter directly.

### One length at a time

[FiniteSlice](PvsNP/FiniteSlice.lean) defines the computable predicate
`Universal.Slice.hit k d m`. It searches for two inputs of length m
with the same unary budgets and payloads of equal length s. The words
can differ only in their final s bits. It requires sᵈ ≤ m and enough
time for the interpreter. The first payload must accept some witness
and the second must reject every allowed witness. Each observer below
k must agree or fail a validity test at an index below m.

For the original challenge a yes input must be shorter than the no
input. [PatternCollision](PvsNP/PatternCollision.lean) proves that
collisions at more distinct lengths ≥ k than there are answer patterns
supply such a pair. At two lengths the same pattern must repeat, so one
can use the yes word from the earlier length and the no word from the
later length.

[SliceDepth](PvsNP/SliceDepth.lean) proves the following equivalent conditions.

* The fixed program passes every original depth.
* For every k there is at least one m with `hit k k m = true`.
* The computable integer `depth m`, the largest successful positive
  depth at m or zero if there is none, is unbounded.
* P ≠ NP.

If these hold, then for each fixed k and d and every polynomial p, there
are arbitrarily large n with a hit at **every** m between n and p(n).
The proof in [SliceWindow](PvsNP/SliceWindow.lean) goes by contradiction.
Suppose each sufficiently late interval contains a miss. After all invalid
observers below k have been refuted, a miss gives a table for each
eligible payload length. On that slice the certified answers determine
membership. The table can vary between payload lengths. There are only
finitely many possible tables for fixed k.

The [padded reduction](PvsNP/UniversalPadding.lean) has one output length
per input length. Adding leading ones increases its time budget without
changing its answer. Choose the interval start large enough to fit the
payload and its d-th power. The location of a miss and the correct table
then determine one reliable decider for the entire source length. The
location has a polynomial bound, even if locating a miss is expensive.

[HintCollapse](PvsNP/HintCollapse.lean) removes that length-dependent
information by trying every candidate. At padded input length r a possible
witness of length at most r is encoded in exactly r+1 bits by a unary
header. The [search](PvsNP/AdviceInvariant.lean) constructs the code
from the end, asking whether a true bit can be prepended while retaining
an accepting completion. Each question uses exactly 3r+4 bits, so one
choice of hint works throughout. The original verifier checks each
proposed witness, preventing false positives from incorrect hints.
[PolyIterate](PvsNP/PolyIterate.lean) and
[UnarySearch](PvsNP/UnarySearch.lean) implement these loops on the actual
stack machines.

### How many collisions would have to exist

The [rectangle theorem](PvsNP/RichPairs.lean) is conditional on the
fixed program passing every depth. Fix k, d and polynomials p and r
with natural coefficients. On arbitrarily late intervals [n,p(n)],
each length m has r(m)+1 distinct yes words and r(m)+1 distinct no
words. **Every combination of a yes word and a no word works** in the
same finite test at k,d,m. For a nonempty interval take p(n) ≥ n,
for example p(n) = n².

Each endpoint may even list r(m) forbidden partners. The lists may
depend arbitrarily on the endpoint, with no computability requirement.
Use the theorem with a rectangle of side s = 2r(m)+2. The two sets
of lists together can rule out at most 2s r(m) of the s² combinations.
This leaves a pair outside both lists. The universal version of this
conclusion is equivalent to the original question by `fixed_escape_iff`.

The proof adds a [binary tag](PvsNP/TagTape.lean) to the start of
an arbitrary instruction tape. A push and an immediate pop encode
one bit and leave the machine and its unread witness unchanged.
For a polynomial q, use ⌊log₂(q(m)+1)⌋+1 tag bits. This gives more
than q(m) disjoint prefixes. If a tag has no hit, it supplies one
extra hint along with the time padding. Both have polynomially bounded
unary descriptions. [DoubleHints](PvsNP/DoubleHints.lean) combines
them, so [TaggedWindow](PvsNP/TaggedWindow.lean) forces simultaneous
hits on every tag under the all-depth hypothesis. Group the pairs
by payload length and the k raw answers on their yes word. There
are at most (m+1)2ᵏ groups. With q(m) = (m+1)2ᵏr(m) one group gives
the claimed rectangle.

### What the finite experiments measure

Run `lake env lean experiments/check_slice.lean` after building. For
example, `hit 3 3 m` first succeeds at m = 64 and `hit 4 4 m` at m = 256.
[SliceInitial](PvsNP/SliceInitial.lean) proves the exact threshold
max(59, 4ᵈ) for every k up to `prefixBound`, which exceeds 10¹⁸¹.
The [encoding proof](PvsNP/PrefixChallenge.lean) shows why this number
has little significance. Every raw observer below that bound returns
false. The examples use a single four-bit push instruction.

[FieldChallenge](PvsNP/FieldChallenge.lean) extends the proof of success
to every k ≤ `fieldBound`, which exceeds 10^1954. This interval includes
a [certified test](PvsNP/BitObserver.lean) for whether the first bit
is false. Its size still reflects the encoding. Below the bound, both
input symbols give the same table lookups during execution, although
the output flags can differ. [FieldBound](PvsNP/FieldBound.lean) gives
the first exception to this lookup condition. The argument gives no
failure of the challenge at that index.

The [execution proof](PvsNP/CrossInput.lean) follows three runs on
u ++ x, v ++ y and u ++ y for equal-length u,v and equal-length x,y.
Whenever the first two answers agree the third agrees as well.
[CrossCharacter](PvsNP/CrossCharacter.lean) proves this is equivalent
to depending on at most one bit at each length. The position can vary
with the length. On the 2^(k+1) accepting comparisons of a (k+1)-bit
string with itself, two have the same k answers. Swapping the second
halves gives a rejecting comparison with those same answers. Thus
[`hit_cross`](PvsNP/CrossChallenge.lean) gives a sufficient length
max(sᵈ, (s+3)² + 2s + 2) with s = 12(k+1)+4. This is an upper bound
on the first hit, with no minimality claim.

For any fixed polynomial r, [SliceBarrier](PvsNP/SliceBarrier.lean)
proves that at sufficiently high depth every accepting witness w in a
successful pair satisfies 2^(|w|+1) > r(m). An observer can enumerate
all shorter witnesses. Combining this fact with sᵏ ≤ m gives a length
lower bound of (c k ⌊log₂ k⌋)ᵏ for every fixed positive integer c once
k is large enough. This rules out hits at smaller m at such depths.
It gives no upper bound on the length of the first success.

[SliceRegular](PvsNP/SliceRegular.lean) proves an unconditional restricted
result. For every k and **any** k regular languages as observers, the
same fixed program has a pair of opposite answers with increasing lengths
above any requested bound. All k observers agree. For fixed d the same
two payloads can also be reused at every sufficiently large common
length. With the full list of observers the
[`no_fixed_payloads`](PvsNP/SliceBarrier.lean) theorem rules out this
reuse beyond a fixed depth, since a sufficiently long time field lets
one observer enumerate every short witness. The equality construction gives an
[NFA state bound](PvsNP/UniversalRegular.lean) of 2^⌊(m−8)/15⌋ for an
automaton correct on every input at a single length m ≥ 8.
The [communication criterion](PvsNP/ObserverCost.lean)
extends the original challenge result to observers using sublinear
communication at a specified split. A [palindrome observer](PvsNP/HardObserver.lean)
is in P and violates that criterion. More directly, a certified observer
can solve every packed example with a fixed constant witness budget,
including the equality examples. See [ObserverLimit](PvsNP/ObserverLimit.lean).

### Combining finite-state and algebraic tests

[CubeMixed](PvsNP/CubeMixed.lean) proves success at **every depth**
for any finite family of regular tests together with any finite family
of Boolean tests of sublinear exact degree over the two-element field.
Here XOR takes the maximum of the degree bounds and AND adds them.
The polynomials can change with the length. There are opposite labels
with identical answers at each sufficiently large length, and also
with increasing lengths above any specified cutoff.

Two equal-width data blocks induce identical state transformations
on every automaton. Repeat a choice between them n times and compare
the result with the all-first-block choice. Each input bit becomes
constant or a function of one of those n choices. The comparison accepts
exactly one assignment. If the total degree of the algebraic tests
is less than n, the indicator of each answer class has degree less
than n. [CubeParity](PvsNP/CubeParity.lean) proves each such class
has even size by taking successive Boolean differences. A second
assignment therefore has all the answers of the accepting one.

[CubeChallenge](PvsNP/CubeChallenge.lean) allows even the list of
polynomial tests to depend on the accepted word, provided its answers
and the finite summary certify the whole observer vector. With fewer
than 2ᴮ summary values and degree sum D, the sufficient size inequality
is 15(D+1)B+8 ≤ m. The examples use no witness bits. The theorem
`budget_limit` proves that beyond a fixed depth the actual profile
fails this hypothesis for every m ≥ 8.

### Why a fast rule for producing pairs fails

[TransformationBarrier](PvsNP/TransformationBarrier.lean) proves an
unconditional restriction on **equal-length** pairs. Fix any
polynomial-time function f. There is a depth K depending on f such
that for every successful pair of full words x and y at depth k ≥ K,
both f(x) ≠ y and f(y) ≠ x. In particular, a fixed polynomial-time
generator given only the length in unary eventually cannot output
either member. This also holds for a fixed finite collection of rules,
with a threshold depending on the collection.

To see why, replace f by the identity wherever it changes length. At
the first differing bit i between x and f(x), assign x the integer
2i plus the bit of x there. Give a fixed point the value 2|x|. Adjacent
distinct words get different values, even if the next edge changes the
same bit. One Boolean observer follows strict decreases of the value
and returns the parity of the number of steps. The second follows strict
increases. At least one parity changes across every nontrivial edge.
Both walks stop after at most 2|x| steps, and Lean checks that both
observers are in P. At large enough depth both observers are present.
This argument does not require the original challenge's words of
different lengths to satisfy the restriction.

### A positive witness alone would suffice

[`fixed_search_iff`](PvsNP/TapeSearch.lean) gives another target.
For each polynomial-time function f, find a finite tape t and a word w
of at most one bit per instruction such that

```text
result t w              = true
result t (f (encode t)) = false
```

Checking these two runs avoids a universal rejection claim. If P = NP,
the search procedure gives one polynomial-time witness finder that
never misses. If P ≠ NP, even polynomially many proposals must all miss
together on arbitrarily large tapes when a single polynomial-time
algorithm gets the tape preceded by a unary index i ≤ r(|encode t|).
Here r can be any fixed polynomial.

[StreamBound](PvsNP/StreamBound.lean) proves a restriction of this goal.
The input supplies the second block of a required witness before the
first block. If A one-pass generators each retain at most S states at
the cut and together cover all such inputs, then A(1+nS) ≥ 2ⁿ for
blocks of n bits. The proof allows any output delay.
[StreamLimit](PvsNP/StreamLimit.lean) gives a linear-time stack machine
that recovers the witness on every one of these tapes by pushing the
tested bits onto the output stack. Extending the bound to the full model
would require a different family or a different argument.

### A finite test of positive certificates

[PositiveDepth](PvsNP/PositiveDepth.lean) defines a second executable
predicate. Run `lake env lean experiments/check_positive.lean` for
small checks. A tape is a list of instructions, and a witness is a bit
string. To pass `miss k t w` all three conditions must hold.

1. The tape has at least k instructions and w has at most one bit per
   instruction.
2. Executing t on w returns true.
3. For each j < k, executing t on `guess j (encode t)` returns false.

Even indices inspect individual bits of search questions. Odd indices
use [TotalTest](PvsNP/TotalTest.lean), an enumeration that represents
exactly P. A malformed description still gives a total polynomial-time
language. Each [search](PvsNP/DirectSearch.lean) asks one question per
bit of a fixed-length witness code. Incorrect answers still produce
a proposal. Checking a supplied certificate requires no negative
instance, validity search or exhaustive enumeration of other witnesses.
The running time is polynomial for each fixed k. The proof supplies
no uniform polynomial in k.

[GuessComplete](PvsNP/GuessComplete.lean) shows why the enumeration
matters. Every polynomial-time function f has a fixed index j that
returns f(x) truncated to |x|. On a tape encoding this preserves every
bit the tape can inspect. Even an efficiently indexed polynomial list
of guesses is covered by a single index. Search the list, check the
proposals, and record a successful one if present. Consequently **any**
certificate at high enough depth defeats that entire list. Each
list has its own threshold.

The two directions can be proved locally without assuming that
certificates exist at unbounded depths.

* [PairToMiss](PvsNP/PairToMiss.lean) supplies one compiler T and
  constants a,b. To defeat the first j proposals, take a sufficiently
  deep original pair with yes word x. T(x) has a|x|+b instructions
  and accepts the reverse of the original witness. One P observer
  checks whether any of the j proposals works on T(x). It fails on
  the no word, so it must fail on x.
* [MissToPair](PvsNP/MissToPair.lean) fixes an original target k.
  For a sufficiently deep positive certificate, a polynomial of its
  encoded tape length gives n ≥ k. Every length from n to n+2ᵏ
  has a hit at depth k. A missing hit would give short hints to a
  search that should have failed. This argument also supplies the
  large rectangles above for any prescribed polynomials.

[FiniteTransfer](PvsNP/FiniteTransfer.lean) compares the two bounded
searches. In the forward direction the affine length bound is independent
of depth. In the reverse direction the polynomial can depend on k.
These bounds concern certificate sizes. They give neither an effective
bound on the change of depth nor a method for finding a certificate
at that higher depth.

### A restricted construction and two counterexamples to extending it

After fixing the tape, suppose a shared set S of positions determines
all replies to its possible partial witness questions. In successive
questions, [only two positions can change](PvsNP/QueryChange.lean).
For disjoint pairs of successive replies these positions are disjoint.
Producing n alternating pairs of witness bits requires |S| ≥ n.
[QuerySupport](PvsNP/QuerySupport.lean) uses a tape of 12n+1 instructions
to force such a prefix. This works for the initial range of the actual
positive test given by `Positive.initial`. It also works simultaneously
against any number of rules satisfying the position restriction.

A [linear-time reply](PvsNP/PeriodicLimit.lean) defeats the alternating
family simply by counting the leading ones of the question modulo four
and handling the count two specially. [FreeWitness](PvsNP/FreeWitness.lean)
adds arbitrary witness bits after the alternating pairs. A choice of
these bits defeats any finite family of regular replies together with
all rules using too few fixed positions. The number of possible outputs
at one length is bounded for the regular rules because a finite
automaton can summarize the input suffix by a state transformation.
But one unrestricted polynomial-time rule reads the guards backwards
and obtains the exact answer on every tape constructed here.
`free_witness_limit` proves that no choice of a different witness for
these tapes can evade it. The open step is to defeat the full set of
rules at every depth on a single positive tape per depth.

### Why even perfect early growth is inconclusive

[BoundedPositive](PvsNP/BoundedPositive.lean) searches all twelve
instructions and both witness bits. Let `high N` be the largest
positive k for which some tape of at most N instructions passes
`miss k`, or zero if none does. This score is computable, monotone
and bounded above by N. It tends to infinity exactly if P ≠ NP.
It eventually becomes constant exactly if P = NP.

[ShortScore](PvsNP/ShortScore.lean) gives a control experiment.
`shortHigh N` has exactly the same definition with the additional
condition |w| ≤ 4. Lean proves both statements below.

* `initial_scores` gives `shortHigh N = high N = N` for every
  N ≤ `initialBound`, where `initialBound` exceeds 10^3908.
* `short_stable` proves unconditionally that `shortHigh` eventually
  becomes constant. A fixed list can try all 31 strings of length
  at most four. One search index captures every success of this list.

The first 24 positive lengths use a single guess instruction and
leading pops. From length 25 onwards, leading pops extend a tape
that forces the four-bit prefix 1010. Both constructions rely on
the enumeration. In the original pair test and the positive test,
the index cutoffs are different. The large numbers in these results
are symbolic bounds proved from the encoding. The executable
[positive experiment](experiments/check_positive.lean) checks the
two scores directly for N = 0 through 5.

[RecordBarrier](PvsNP/RecordBarrier.lean) calls N a record if
`high (N-1) < high N`. The remaining task is exactly to prove the
existence of arbitrarily late records. At a record, every tape
attaining the new score within the budget must have length exactly N.
For each fixed polynomial r, at all sufficiently late records **every**
accepting witness u for any such tape satisfies 2^(|u|+1) > r(N).
One indexed list tries all shorter witnesses. If the score stabilizes,
the eventual restriction holds vacuously.

## A uniform deadline for all the candidate verifiers

[NPReduction](PvsNP/NPReduction.lean) proves
`PNeNP ↔ ∃ V, ¬ InP (Padding.language V)`. For **every** V the verifier
for this language has deadline 2n and witness limit n, where n is the
length of its input. This is the first step in the reduction to the
single complete program above.

Given a verifier with time polynomial p and witness polynomial q, the
reduction maps x of length r to the word

> 1ᵖ⁽ʳ⁾ 0 1ᑫ⁽ʳ⁾ 0 x.

[UnaryPadding](PvsNP/UnaryPadding.lean) constructs this deterministic
transducer by Horner induction on both polynomials. The
[parser](PvsNP/ClockParse.lean) loads a clock, rejects oversized witnesses,
and restores legal witnesses. The [simulator](PvsNP/ClockRun.lean)
consumes one clock symbol per original step. For unary block lengths a and
b the parser takes at most a + 2b + 3 steps. The simulation needs at most
a more for an acceptance. The padded length is a + b + r + 2.

[LinearVerifier.checked_iff](PvsNP/LinearVerifier.lean) proves that **every**
deadline at least 2a + 2b + 3 yields precisely the original bounded
acceptance condition, including the witness length check. This detail makes
the closure proof work. A reduction that supplied extra time to a verifier
without enforcing the original deadline could turn a late acceptance into
a false positive. [VerifierPrecomp](PvsNP/VerifierPrecomp.lean) passes the
witness through an arbitrary polynomial-time transducer. The resulting
theorems `Reduces.inNP` and `Reduces.inCoNP` establish closure under
polynomial-time many-one reductions.

### Removing the polynomial clocks from the search

[DoubleStep](PvsNP/DoubleStep.lean) groups any fixed number of original
steps into one finite statement. This uses the project's step convention,
where each of a machine's finitely many statements has fixed size. It
preserves earlier halts. [FixedClocks](PvsNP/FixedClocks.lean) groups
four steps, leaving room for the compiled verifier's extra output step.
Even the shortest legal padded input has two delimiter bits.

Each code now contains a finite program and a finite-control size bound.
The code contains no time or witness polynomials. On length r the verifier
gets **r steps and at most r witness bits**. Every code defines an NP
language and every NP language reduces to some code's language. The
reduction is important. This family need not contain every NP language
literally, since a zero-step verifier cannot accept the empty input.

On batch n, `FixedClocks.cutoff n` checks codes 0 through n. It returns
the first one beating half, or n+1 if none wins. Lean proves that P ≠ NP
iff there is a fixed B such that arbitrarily late batches have cutoff at
most B. This bounds the number of codes inspected after generating a
batch. Generating that batch and testing all witnesses can still be
extremely expensive.

## A single numerical sequence

[VerifierCode](PvsNP/VerifierCode.lean) enumerates finite verifier descriptions
by natural numbers. Every index denotes an NP language and every NP language
has an index. [Threshold](PvsNP/Threshold.lean) defines `winner n` as the least
index whose language gets strictly more than half the labels right on batch n.
Every finite prefix has a perfect classifier in P, so this minimum always exists.

Lean checks both equivalences below.

* `Threshold.escape_iff` states that `winner n` tends to infinity iff P = NP.
* `Threshold.separation_iff_bounded_subsequence` states that P ≠ NP iff
  **there exists a fixed B such that for every N, some n ≥ N has winner n ≤ B**.

The second condition remains open. The code numbers include clocks and
witness bounds. They depend on the encoding, but recurrence below some fixed
bound is equivalent to the existence of one code that wins infinitely often.

### Why finite fitting fails

Let `prefixWinner n` be the least index that wins **every** batch from 0
through n. [PrefixLimit](PvsNP/PrefixLimit.lean) proves that this second
sequence tends to infinity unconditionally. Every fixed verifier loses or
ties infinitely often. A P classifier eventually gets exactly half, and a
hypothetical NP classifier outside P would get both 100% and 0% infinitely
often because both polarities occur in the construction. The inequality
`winner n ≤ prefixWinner n` gives no fixed bound on `winner`.

## A fixed sequence of tests

Each batch contains pairs of binary words. The first word has label 1 and the
second has label 0. Only the word is supplied to a classifier. The batch index,
position and generation data are withheld.

The sequence is the same for all classifiers. Its batch sizes tend to infinity.
No input length occurs twice, even in different batches. The labels also come
from one fixed decidable language, `SparsePairs.target`.

| Claim | Checked result |
| --- | --- |
| Every level has a valid batch | [BatchTest.nonempty](PvsNP/BatchTest.lean) |
| No two different examples have the same length | [BatchTest.different_lengths](PvsNP/BatchTest.lean) and [Batch.Valid.unique](PvsNP/BatchTest.lean) |
| The enumeration is a bijection and levels tend to infinity | [BatchTest.stream and grows](PvsNP/BatchStream.lean) |
| Every P language gets exactly half correct on every sufficiently late batch | [BatchTest.eventually_half](PvsNP/BatchStream.lean) |
| If an NP language is outside P, it scores 100% infinitely often | [BatchTest.often_perfect](PvsNP/BatchStream.lean) |
| An NP language is in P iff its cumulative number of hits minus misses stays bounded in absolute value | [BatchTest.bounded_lead_iff](PvsNP/BatchStream.lean) |

Thus **P ≠ NP iff one fixed NP language gets strictly more than half
correct on infinitely many batches**. This says nothing about a positive limiting
fraction of successful batches. A single perfect batch of size 2m increases the
cumulative hits minus misses by 2m. Arbitrarily large such jumps cannot occur in
a bounded sequence.

### How the tests are constructed

1. [UniformDiagonal](PvsNP/UniformDiagonal.lean) represents the concrete stack
   machines from [Basic](PvsNP/Basic.lean) by finite tables. An internal alphabet
   may be infinite. A symbol is represented by its responses to the finitely many
   reads the program can perform, plus an output bit.
2. [ProgramSound](PvsNP/ProgramSound.lean) gives an executable per-input check.
   The codes passing it on all words represent exactly P. We never decide validity
   on infinitely many inputs. If two proposed words disagree on a test, a finite
   failure of its check can excuse the discrepancy. A valid P test cannot be
   excused this way.
3. At depth k the certified tests with code numbers below k partition the words by their answer
   vectors. [Intersection](PvsNP/Intersection.lean) and
   [FiniteObservers](PvsNP/FiniteObservers.lean) prove closure under finite
   Boolean combinations. If a language is outside P, some cell contains arbitrarily
   long yes and no words. Otherwise the language would be a finite modification
   of a union of cells. See [InfiniteCell](PvsNP/InfiniteCell.lean).
4. [Buckets](PvsNP/Buckets.lean) reserves at most one word per length. Requests
   specify a candidate's answer and a finite pattern of other answers.
   A request admitting arbitrarily long words eventually obtains a word for
   every requested bucket. Each earlier task can use only one length.
5. [PairSearch](PvsNP/PairSearch.lean) takes the first successful proposal per
   task. [SparsePairs](PvsNP/SparsePairs.lean) gives each endpoint a different
   reservation. A uniform P test eventually has to give identical answers on
   the two words. A candidate outside P has a successful proposal at every
   sufficiently large depth. An extra diagonal candidate ensures nontrivial
   pairs exist even if P = NP.
6. At level k, [BatchTest](PvsNP/BatchTest.lean) groups k+1 comparisons for
   the same candidate. An injective pairing of k and the position supplies
   distinct depths, all at least k. [BatchStream](PvsNP/BatchStream.lean)
   enumerates the valid batches, skipping failed proposals. There are at most
   k+1 valid batches at level k, so each bounded set of levels eventually ends.

Everything in this construction can be extremely slow. The enumeration is
specified by executable Lean definitions and termination proofs. There is no
claim of a polynomial generation bound or efficient sampling distribution.

## Attempts to get the missing NP predictor

[PairLimits](PvsNP/PairLimits.lean) proves three limitations in the same model.

* **Certifying the origin of a word fails.** Any NP or coNP language contained in
  the set of actual endpoints is finite. The reservation procedure sends
  arbitrarily long members of every infinite NP or coNP language to unused slots.
  A witness that merely certifies an input came from the positive side cannot
  suffice. An NP language successful infinitely often would also make false
  positive and false negative predictions on other arbitrarily long reserved words.
* **One bit per length would solve every comparison.** The corresponding
  language has circuits of at most three NAND gates, yet it is outside NP and
  coNP. The bit is nonuniform advice. No uniform efficient way of computing it
  was obtained.
* **Finite success is cheap.** Every finite set of examples can be fit by one
  deterministic step. The finite statement executed in that step grows with the
  set. This does not supply a fixed algorithm for an unbounded sequence.

[WitnessLimits](PvsNP/WitnessLimits.lean) proves that any constant witness
limit gives a language in P, even with a polynomial time limit. It uses
[ClockHalts](PvsNP/ClockHalts.lean) to force termination on the padded
inputs, and [FixWitness](PvsNP/FixWitness.lean) to hardwire a witness.
If a verifier's language is outside P, then for each fixed b, at every
sufficiently large level there is a perfect batch on which **all** its
positive examples require witnesses longer than b.

[WitnessPredictor](PvsNP/WitnessPredictor.lean) also allows a different
proposal on each input. [PolyPair](PvsNP/PolyPair.lean) joins two
polynomial-time transducer outputs. [ReadPair](PvsNP/ReadPair.lean)
uses those outputs to run the verifier on a proposed witness and a padded
word. Consequently the inputs on which a fixed polynomial-time proposal
succeeds form a P subset of the language.

If an NP language lies outside P, one fixed candidate index specifies
a perfect batch at each sufficiently large level. For any polynomial-time
decoder d and constant b, eventually **none** of the positive examples
has an accepting witness of the form d(c,x) for a bit string c of length
at most b. The decoder sees the whole input x. The level after which the
claim holds can depend on d and b. There is no lower bound here against
hints of growing length.

A related construction in [PriorityBalance](PvsNP/PriorityBalance.lean) uses
*all* words of a fixed length. It gives a decidable target for which the
absolute difference between hits and misses of each fixed P language is
eventually bounded by a constant depending on that language. Unbounded excess
for one NP language would suffice there. The converse is proved for the batch
sequence only.

## A different route through circuit size

[GateBudget](PvsNP/GateBudget.lean), [StackLayer](PvsNP/StackLayer.lean) and
[CircuitSimulation](PvsNP/CircuitSimulation.lean) simulate a time-T machine
with at most a machine-dependent quadratic in T+1 NAND gates. Halted machines
retain their verdict. For verifiers the circuit receives the witness bits as
additional inputs. This establishes the standard P ⊆ P/poly direction for the
project's exact definitions. [AdviceSeparation](PvsNP/AdviceSeparation.lean)
proves the containment is strict.

[CountingGap](PvsNP/CountingGap.lean) chooses the first truth table missed by
every circuit with at most ⌊(2ⁿ−1)/(2n+1)⌋ gates. The search is executable.
[QuantitativeGap](PvsNP/QuantitativeGap.lean) proves that for every deterministic
decider M of this one language there is a positive constant K depending only on M
such that every worst-case time bound T satisfies

> 2ⁿ ≤ K (T(n)+1)² (2n+1) for every n ≥ 1.

There is no NP upper bound for this language here. [WitnessBound](PvsNP/WitnessBound.lean)
shows that a proposed polynomial-time verifier would need nearly n-bit witness
descriptions on exponentially many yes instances. The decoder may depend on
the input length and receives only the code, with no separate input word.
The difficult set of instances may depend on the decoder.
NP allows such witness lengths. [Correlation](PvsNP/Correlation.lean) constructs
another language with negligible correlation against polynomial-size circuits.

## How much does eliminating witness bits cost?

For a NAND circuit C with n visible bits x, m additional bits w, and s
gates, its projection accepts x if some w makes C(x,w) true. For s ≥ 2,
[ProjectionMaximum](PvsNP/ProjectionMaximum.lean) defines M(s) as the least
gate budget sufficient to compute every such projection deterministically
for every circuit of at most s gates. Both n and m are unrestricted.

The definition uses a finite search. At most 2s distinct wires occur as
operands. Including the output gives at most 2s + 1 wire indices, including
the zero-gate case. [CircuitSupport](PvsNP/CircuitSupport.lean) compresses
the visible and hidden variables separately, preserving repeated references.
The exact minimum theorem is `Projection.exact_maximum`. The definition
reserves a minimum budget of two gates at s = 0 and s = 1.

Lean checks the following equivalences.

* M is polynomially bounded.
* Every NP language has polynomial-size deterministic circuits.
* One fixed [instruction tape language](PvsNP/TapeVerifier.lean) has
  polynomial-size deterministic circuits.
* The languages with polynomial-size existential circuits are exactly
  the languages with polynomial-size deterministic circuits.

The [compiler](PvsNP/TapeCompiler.lean) turns any circuit into a sequence
of three-bit instructions. The tape verifier reads one instruction per
step and takes one extra step to report the answer. Hardwiring the fixed
suffix of each query gives circuits for the projection. In the reverse
direction [NPPoly](PvsNP/NPPoly.lean) projects a verifier circuit for every
possible witness length, then ORs the answers. This preserves the
distinction between a short witness and a longer one padded with zeros.

An [essential-input argument](PvsNP/EssentialInputs.lean) gives the
lower bound below. A [split by input type](PvsNP/ProjectionSplit.lean)
gives the upper bound.

> s ≤ M(s) ≤ 2 + ⌊√(5(s+5) · 2^(s+1))⌋.

Trace the output wire backwards. Each used gate replaces one wire by at
most two, leaving at most s+1 relevant input bits. If a are visible and b
are witness bits, the projected function can be computed using the
smaller of two deterministic circuits. A truth table on the visible bits
costs at most 5 · 2ᵃ + 2 gates. Trying every relevant witness costs at
most (s+5) · 2ᵇ + 1 gates. Multiplying the bounds after subtracting two
and using a+b ≤ s+1 gives the displayed square root.

The open lower bound on this route is that **for every d there exists s
with M(s) > (s+2)^d**. This would imply P ≠ NP. The converse is unproved.
With a single witness bit, the upper bound improves to 2(s+3)+1, so a
fixed witness length cannot yield the required growth.

### A four-bit experiment

The table with mask `0xdf19` accepts indices 0, 3, 4, 8, 9, 10, 11, 12,
14 and 15. Input zero is the least significant bit.
[FourBits](PvsNP/FourBits.lean) proves that an eight-gate circuit with
one existential bit and a nine-gate deterministic circuit compute this
table. The [standalone C++ checker](experiments/nand_gap.cpp) found no
deterministic implementation through eight gates. It checked all
900,414,950 connected, topologically numbered eight-gate circuits with
unordered operands, along with the smaller sizes. The source explains why
unused gates and unwritten wires do not invalidate the search.

This **computational lower bound** is separate from the Lean proofs.
It gives evidence for M(8) ≥ 9. It does not give an upper bound on M(8).

```sh
mkdir -p .lake
c++ -std=c++20 -O3 -Wall -Wextra -pedantic experiments/nand_gap.cpp -o .lake/nand_gap
.lake/nand_gap
```

### Where counting stops

The original `CountingGap.hardLanguage` has an exponential deterministic
lower bound. For any s-gate existential circuit computing its length-n
table, [ProjectionSplit](PvsNP/ProjectionSplit.lean) proves

> 2^(2n) ≤ 14 (s+6) (2n+1)² · 2ˢ.

In particular, **s > 2n − 3⌊log₂ n⌋ − 13** for n ≥ 1. This is unconditional
and permits any number of witness bits. It is a linear lower bound, which
leaves the possibility of polynomial-size existential circuits open.

[ProjectionGap](PvsNP/ProjectionGap.lean) shows that finding existential
circuits for the original `CountingGap.hardLanguage` with (s+2)^d < 2ⁿ
at arbitrarily large lengths for each d would imply P ≠ NP. Even
nonuniform choices of the circuits would work. No such upper bound is known
from this argument.

[NondetCounting](PvsNP/NondetCounting.lean) changes the enumeration to exclude
the projections themselves and their complements. For n ≥ 5, the resulting
table avoids all of them through ⌊(2ⁿ−2)/(2n+1)⌋ gates, regardless of
witness length. Every NP language has polynomial-size existential circuits,
so this **second** counting language is provably outside both NP and coNP.
It cannot witness P ≠ NP.

[OracleDiagonal](PvsNP/OracleDiagonal.lean) concerns a separate query model.
Its unrestricted separation uses a noncomputable oracle. It cannot be applied
as a lower bound for the unrelativized machines in Basic.

## Verification

From the project directory run `~/.elan/bin/lake build PvsNP.Research` or
`~/.elan/bin/lake build`. To replay the compiled project declarations in
Lean's kernel, run `~/.elan/bin/lake env leanchecker -v PvsNP` after the
full build. [Research.lean](PvsNP/Research.lean) prints the
axiom dependencies of the main claims. The conjecture itself is the proposition
`PvsNP.PNeNP`. Printing the axioms of a definition alone does not prove it.

For background, the [Clay problem statement](https://www.claymath.org/millennium/p-vs-np/)
explains the open question. The [Duke-hosted circuit complexity notes](https://users.cs.duke.edu/~jr12/courses/complectures/Arora/lec5.pdf)
describe the classical circuit simulation. No claim of novelty is made for the
mathematical statements in this note.
