# Problem index

[Lab home](README.md) · [Failed approaches](ATTEMPTS.md) · [How to contribute](CONTRIBUTING.md)

Each status describes this repository's progress. A candidate still needs external review. The source link gives the original question or list.

| Problem | Status | Next investigation |
| --- | --- | --- |
| [A371823 · Deleting entries from greedy permutations](problems/a371823/README.md) | Partial result | Can a later rotation expose a pair that started at opposite ends? Can distance-three pairs be excluded under the greedy rule? |
| [A402716 · All minimizing graphs](problems/a402716/README.md) | Candidate proof | Audit the disjoint count on page 3 or independently enumerate the small cases. |
| [Erdős 769 · Dissecting cubes into cubes](problems/erdos-769/README.md) | Partial result | Review the change of scale and the two levels of section averaging. What is the next possible residue class? |
| [Green 24 · Affine copies of {0, 1, 3}](problems/green-24/README.md) | Partial result | Investigate whether savings at other levels compensate for strongly skewed sibling classes. |
| [P versus NP · One fixed program at all depths](problems/p-vs-np/README.md) | Open | Review the record-growth statement in RecordBarrier.lean against the stabilizing four-bit comparison. |
| [Ramsey numbers for pairs of complete bipartite graphs](problems/ramsey-k2/README.md) | Candidate proof | Check the proofs and prior art. Can any coloring survive at order 32 for (5,14) or at order 33 for (5,15)? |
| [Distinct patterns in uniform random permutations](problems/random-patterns/README.md) | Candidate proof | Check the uniform error bound and the lognormal limit. How far can the sparse range extend? |
| [TOPP 44 · Coloring great circles](problems/topp-44/README.md) | Partial result | Find a way to preserve constraints on consecutive original vertices or improve the enlargement bounds. |

## Connections

These are links between ideas or methods. None by itself implies a reduction or a proof.

- [a371823](problems/a371823/README.md) ↔ [erdos-769](problems/erdos-769/README.md) — Both arguments bound counts using entropy. The cube proof conditions on the other coordinates, while the permutation proof encodes subsequence masks with a prefix code.
- [a371823](problems/a371823/README.md) ↔ [random-patterns](problems/random-patterns/README.md) — Both count subsequence patterns through their deletion masks. The same small rectangles control local swaps. The random model gives no deterministic conclusion about the greedy rows.
- [a402716](problems/a402716/README.md) ↔ [p-vs-np](problems/p-vs-np/README.md) — Both study Boolean functions via polynomials. A support count in this graph family gives no general circuit lower bound.
- [a402716](problems/a402716/README.md) ↔ [ramsey-k2](problems/ramsey-k2/README.md) — Both use finite graph enumeration. Here equivalence is up to relabeling. A Ramsey certificate only needs to give one graph achieving a bound.
- [green-24](problems/green-24/README.md) ↔ [p-vs-np](problems/p-vs-np/README.md) — Both projects have explicit examples that block a natural induction. The mechanisms differ, but each example tests which hypothesis the induction is missing.
- [green-24](problems/green-24/README.md) ↔ [ramsey-k2](problems/ramsey-k2/README.md) — Both use congruence classes to organize pair counts. Compare the cyclic sum construction with the residue-class decomposition.
- [ramsey-k2](problems/ramsey-k2/README.md) ↔ [topp-44](problems/topp-44/README.md) — Both use coloring constraints. The Ramsey host has colored edges. Great-circle graphs have colored vertices. A certificate for one cannot be used directly for the other.

## Questions and progress

### [A371823 · Deleting entries from greedy permutations](problems/a371823/README.md)

In each greedy row of length n ≥ 7, do all pairs of deletions give different patterns?

The two largest entries cannot be adjacent eventually, by a candidate proof. Other consecutive-value adjacencies are confined near the two largest labels on almost all rows. The proportion of distinct two-deletion patterns tends to one.

[Source](https://oeis.org/A371823)

### [A402716 · All minimizing graphs](problems/a402716/README.md)

Which connected graphs attain the minimum support of the reduced edge polynomial?

The minimum was known. Our draft classifies equality, including seven extra graph types below order nine.

[Source](https://oeis.org/A402716)

### [Erdős 769 · Dissecting cubes into cubes](problems/erdos-769/README.md)

How fast does the least cutoff c(d) grow if all counts at or above it must tile the d-dimensional unit cube by homothetic cubes?

Candidate first exceptional count 3^d − 2^d + 1 with a unique minimizing dissection up to symmetry. Two proposed progressions through (1 + λ)3^d for fixed 0 < λ < 1/9 in sufficiently large dimensions.

[Source](https://www.erdosproblems.com/769)

### [Green 24 · Affine copies of {0, 1, 3}](problems/green-24/README.md)

How many ordered nonconstant triples satisfying 2x + z = 3y can an n-element set of integers contain?

A parity condition gives a conditional bound. Layered examples obstruct a uniform local estimate.

[Source](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

### [P versus NP · One fixed program at all depths](problems/p-vs-np/README.md)

Can the fixed verifier meet the unrestricted depth condition at every depth?

The Lean project contains equivalences, restricted lower bounds and failed constructions. It does not separate P and NP.

[Source](https://www.claymath.org/millennium/p-vs-np/)

### [Ramsey numbers for pairs of complete bipartite graphs](problems/ramsey-k2/README.md)

Find the ordinary Ramsey numbers for pairs of complete bipartite graphs with two vertices on one side.

Nine candidate exact values with portable graph certificates and alternate checks. The two remaining intervals have tighter degree and symmetry restrictions. Seven earlier entries include prior work.

[Source](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=22)

### [Distinct patterns in uniform random permutations](problems/random-patterns/README.md)

What is the asymptotic expected number of distinct classical patterns in a uniform permutation of size n?

Candidate mean asymptotic e^(−2) 2^n and a nonconstant limiting distribution for the normalized count. The linked preprint on lower bounds was withdrawn.

[Source](https://arxiv.org/abs/2601.13194)

### [TOPP 44 · Coloring great circles](problems/topp-44/README.md)

Is every simple arrangement of great circles vertex 3-colorable?

Every prescribed coloring extends after adding nearby circles. The inserted crossings change adjacency.

[Source](https://topp.openproblem.net/p44)
