# Problem index

[Lab home](README.md) · [Failed approaches](ATTEMPTS.md) · [How to contribute](CONTRIBUTING.md)

Each status describes this repository's progress. A candidate still needs external review. The source link gives the original question or list.

| Problem | Status | Next investigation |
| --- | --- | --- |
| [A402716 · All minimizing graphs](problems/a402716/README.md) | Candidate proof | Audit the disjoint count on page 3 or independently enumerate the small cases. |
| [Green 24 · Affine copies of {0, 1, 3}](problems/green-24/README.md) | Partial result | Investigate whether savings at other levels compensate for strongly skewed sibling classes. |
| [P versus NP · One fixed program at all depths](problems/p-vs-np/README.md) | Open | Review the record-growth statement in RecordBarrier.lean against the stabilizing four-bit comparison. |
| [Ramsey numbers for pairs of complete bipartite graphs](problems/ramsey-k2/README.md) | Candidate proof | Review the order-35 trace contradiction. Seek an order-29 witness or exclusion for (5,12). |
| [TOPP 44 · Coloring great circles](problems/topp-44/README.md) | Partial result | Find a way to preserve constraints on consecutive original vertices or improve the enlargement bounds. |

## Connections

These are links between ideas or methods. None by itself implies a reduction or a proof.

- [a402716](problems/a402716/README.md) ↔ [p-vs-np](problems/p-vs-np/README.md) — Both study Boolean functions via polynomials. A support count in this graph family gives no general circuit lower bound.
- [a402716](problems/a402716/README.md) ↔ [ramsey-k2](problems/ramsey-k2/README.md) — Both use finite graph enumeration. Here equivalence is up to relabeling. A Ramsey certificate only needs to give one graph achieving a bound.
- [green-24](problems/green-24/README.md) ↔ [p-vs-np](problems/p-vs-np/README.md) — Both projects have explicit examples that block a natural induction. The mechanisms differ, but each example tests which hypothesis the induction is missing.
- [green-24](problems/green-24/README.md) ↔ [ramsey-k2](problems/ramsey-k2/README.md) — Both use congruence classes to organize pair counts. Compare the cyclic sum construction with the residue-class decomposition.
- [ramsey-k2](problems/ramsey-k2/README.md) ↔ [topp-44](problems/topp-44/README.md) — Both use coloring constraints. The Ramsey host has colored edges. Great-circle graphs have colored vertices. A certificate for one cannot be used directly for the other.

## Questions and progress

### [A402716 · All minimizing graphs](problems/a402716/README.md)

Which connected graphs attain the minimum support of the reduced edge polynomial?

The minimum was known. Our draft classifies equality, including seven extra graph types below order nine.

[Source](https://oeis.org/A402716)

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

Seven values in rows 10 and 11, including a prior coloring. Five more candidate exact values in rows 13 to 15 and three narrower intervals.

[Source](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=22)

### [TOPP 44 · Coloring great circles](problems/topp-44/README.md)

Is every simple arrangement of great circles vertex 3-colorable?

Every prescribed coloring extends after adding nearby circles. The inserted crossings change adjacency.

[Source](https://topp.openproblem.net/p44)
