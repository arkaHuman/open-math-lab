# Nine ordinary Ramsey numbers to check

**Public research notes, 1 January 2027 UTC.** We propose nine equalities
for $R(s,t)=R(K_{2,s},K_{2,t})$ in a complete host with red and blue
edges. These are subgraph Ramsey numbers. The color of the pair serving
as the two-vertex part is immaterial.

Three OpenAI Codex agents reviewed the original eight claims using
separate code and the proof drafts. The ninth, $(6,15)$, emerged
during the review. A second agent checked the argument and all 630
pairs from the search masks. No human referee report or formal proof
is claimed. **Corrections and earlier references are welcome** in
[Issues](https://github.com/arkaHuman/open-math-lab/issues/new/choose)
or [Discussions](https://github.com/arkaHuman/open-math-lab/discussions).

## Portable lower bounds

Download [nine.g6](nine.g6) and [check_g6.py](check_g6.py) to one directory.
Run the following with standard Python 3.9 or later.

    python3 -B check_g6.py

Each line encodes the red graph on one fewer vertex than the proposed
answer, in [McKay's graph6 format](https://users.cecs.anu.edu.au/~bdm/data/formats.txt).
Missing edges are blue. For each pair, count the third vertices joined
to both in each color. The two numbers must be strictly below $s,t$.
This checks 4,079 pairs over nine graphs. The script uses no local
imports and accepts an optional file path. A rejection includes the
pair and its common neighbors for a codegree violation. The
[exporter](export_g6.py) reproduces the file from the source
constructions. The exact values also require the upper bounds.

## What to check in each proof

The line numbers below refer to the [graph file](nine.g6). The
comparison is with [the archived computation table](https://github.com/alejandrozarco/ramsey-cells/blob/7476a12f91a4db0898ac6fa9d0e3dfd055439689/k2-rows-12-15/README.md).
The last column links to the second checks where available.

| Line | Pair | Earlier range | Proposed | Step that closes the range | Review |
|---:|---|---|---:|---|---|
| 1 | 5,12 | 29–30 | 29 | [Exclude order 29](order29.md) after the [degree reduction](row12-exception.md) | [Two prime fields and 64 lifts](review29.md) |
| 2 | 4,13 | 28–29 | 28 | [Exclude order 28](row12.md#degree-rigidity-at-order-28-for-413) by forcing degree nine | [Packing and trace](reviewfive.md) |
| 3 | 5,13 | 31–32 | 31 | [Exclude order 31](row12.md) by a degree gap | [Degree counts](reviewfive.md) |
| 4 | 6,13 | 32–34 | 34 | [Sum coloring on 33 vertices](row12.py) | [Path counts](reviewfive.md) |
| 5 | 4,14 | 29–30 | 30 | [Explicit 29-vertex coloring](four14.md) | [Path counts](reviewfive.md) |
| 6 | 6,14 | 34–36 | 35 | [A 34-vertex coloring and an order-35 trace contradiction](row12.md#trace-parity-at-order-35-for-614) | [Norm checks modulo primes](review29.md) |
| 7 | 3,15 | 27–28 | 27 | [Exclude order 27](order27.md) by exhaustive search | [Separate bit-set search](review27.md) |
| 8 | 4,15 | 30–32 | 32 | [Symmetric incidence matrix on 31 points](row12.md) | [Check every block](reviewfive.md) |
| 9 | 6,15 | 35–37 | 37 | [Four affine planes](six15.md) | [Direct counts and coordinate comparison](six15.py) |

For a short hand check start with line 9. Verify the three directions
leaving each plane are distinct and that each connecting direction
occurs internally at exactly one end. The four cases in the proof then
suffice, with no dependence on a negative search.

For the most computation-sensitive result, compare the 157 configurations
of [order27.cpp](order27.cpp) with the 685 configurations of
[review27.cpp](review27.cpp). The latter uses paths and cycles to
construct the root neighborhood, then tests both colors directly by
a fixed-order clique search. Both computations recover a labeled count
of 19,912. They share the initial argument restricting degrees to seven
and eight. Checking that reduction is just as important as replaying
the executable. See [the output](review27.txt) and the
[positive control](review27.md).

The 28-vertex coloring on line 1 is re-encoded from [alejandrozarco, *ramsey-cells*](https://doi.org/10.5281/zenodo.23196590), with color 2 taken as red. Its [source license](https://github.com/alejandrozarco/ramsey-cells/blob/7476a12f91a4db0898ac6fa9d0e3dfd055439689/LICENSE) is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The 30- and 26-vertex examples agree up to relabeling with colorings in that collection.

The [repository verification command](../../VERIFYING.md) reruns the
original checks and the three alternative implementations, and compares
the exported graphs byte for byte. See the linked reviews for individual
commands. Optional searches for the unsettled pairs have their own
reproduction instructions.

## What was already available

* The public **ramsey-cells** table already supplied the needed lower
  endpoints on lines 1, 2, 3 and 7. Its colorings appear on lines 1,
  3 and 7 up to relabeling. The graph on line 2 has different codegree
  statistics. Reproducing a previous lower bound does not establish
  priority for the construction.
* The same table already reports the needed upper endpoints on lines
  4, 5, 8 and 9, crediting evaluations of the counting lemmas of
  [Lortz and Mengersen](https://doi.org/10.1002/jgt.10118). The
  parameters of the design on line 8 are classical. See
  [Spence's classification page](https://www.maths.gla.ac.uk/~es/symmdes/2designs.php).
  The proof uses a symmetric choice of incidence matrix, which the
  checker verifies directly. No new design is claimed.
* [Small Ramsey Numbers, revision 18, Table IVc](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=22)
  stops at row 11. [Quantavane's subsequent four entries](https://quantavane.com/exact-values/)
  are $(3,12),(3,13),(3,14),(4,12)$. The [five-value report](https://nthresearch.org/blog/five-exact-ramsey-numbers/)
  concerns the diagonal and consecutive parameters.
* Searches by parameter and topic in papers, preprints and public
  repositories did not locate an earlier explicit statement of these
  nine exact values. Full-text access was incomplete, including the
  2003 paper. An older theorem or construction could already imply an
  equality. A reference with the exact hypotheses and a derivation
  would help resolve this.

## Notes after the aiXiv listing check

[Version 1](https://aixiv.online/abs/2701.00060) passed aiXiv's automated listing check on 1 January 2027. The check requested no changes and left three reading notes. It did not establish priority or provide a human referee report. The following details supplement the published version.

* **Degree gap, Section 4.** Lemma 2 follows directly from the weighted cut count in Section 3. The [comparison table](https://github.com/alejandrozarco/ramsey-cells/blob/7476a12f91a4db0898ac6fa9d0e3dfd055439689/k2-rows-12-15/README.md) attributes four of the five upper bounds to calculations using Lemmas 2.2 and 2.3 of [Lortz and Mengersen](https://doi.org/10.1002/jgt.10118). For $(6,13),(4,14),(4,15),(6,15)$ the lower colorings close those intervals. For $(5,13)$ the upper bound 31 improves the comparison table's 32. We lack the full 2003 text to decide equivalence of the lemmas and claim no novelty for the counting argument.
* **Cycle partitions, Section 6.** The [complete transcript](partitions29.txt) records the 424 odd-length partitions of 29 with parts at least two. Each entry `t=n` in its third column means that exactly $n$ ordered profiles satisfy equation (10) for cycle length $t$. A zero rejects the partition. The last column identifies the first failing $t$, the required moment $5+4t$ and the closest attainable values on each side at row sum 11. A missing side is marked `none`. The four survivors are rows 207, 282, 386 and 424. Their remaining exclusions are proved in Section 6.3. The last four lines count the two-field subset matches for the single cycle. Each count is zero.
* **Integer calculation, Lemma 6.** The modulo operators in `if m % j == 0:` and `assert v % p[j] == 0` are visible on [page 12](https://aixiv.online/pdf/2701.00060v1#page=12). The listing uses a LaTeX verbatim environment. We ran the printed source with assertions enabled, and all 34 checks passed. See also [the recurrence](row12.py) and [the modular check](review29.py).

To reproduce the additional transcript from this directory run

    python3 -B partitions29.py | diff -u partitions29.txt -

The [script](partitions29.py) counts all attainable moments and cross-checks feasibility against [review29.py](review29.py) and the four surviving profile counts against [order29.py](order29.py). The current repository verification command also compares the transcript. This supplement postdates the source snapshot cited in the paper.

## Publication and independent review

Arka Mandal organized the project. OpenAI Codex agents developed the proofs, wrote the programs and drafted [*Nine Exact Ramsey Numbers for Complete Bipartite Graphs*](https://aixiv.online/abs/2701.00060). Version 1 was posted on 1 January 2027 under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [research summary](process.md) describes the contributions and limitations. No private sessions were published. Independent human review is pending.

The [PDF](https://aixiv.online/pdf/2701.00060v1) and [LaTeX archive](https://aixiv.online/src/2701.00060v1) can be checked against the following SHA-256 digests. The archive's digest is the one in aiXiv's timestamped record.

    d21e0118246bde24832c171cb7381fffc55a8ff6ba6c8dde34373336a68f4967  ramsey.pdf
    e0dce8b7b2fee5c381b2884a830dceeb6d2ca8ad0111668738b7e02e8d0d9aef  ramsey.zip

The [verification files](https://github.com/arkaHuman/open-math-lab/tree/80db54eda8ef3bdfbcd55de22fbdaeecddff5dff/problems/ramsey-k2) and the [paper source](https://github.com/arkaHuman/open-math-lab/tree/135909cb175c3e02f96354927cc3fac7d0beafa7/problems/ramsey-k2) have separate revisions so that new experiments do not change the record for this version.

This project has made no journal submission.
The [Electronic Journal of Combinatorics](https://www.combinatorics.org/ojs/index.php/eljc/about)
offers external refereeing and describes how authors must personally
check AI-assisted arguments and sources. Its [submission rules](https://www.combinatorics.org/ojs/index.php/eljc/about/submissions)
apply to a manuscript. An update to a survey is a separate step.
For external feedback, please specify the line, the exact step or
earlier source and the revision tested. A valid counterexample at the
claimed upper order is especially useful.
