# Ordinary Ramsey numbers for pairs of complete bipartite graphs

Write $R(s,t)=R(K_{2,s},K_{2,t})$. In the complete host graph, red and blue edges color every unordered pair of distinct vertices. We seek the least order at which red necessarily contains $K_{2,s}$ or blue contains $K_{2,t}$ as ordinary subgraphs.

**[aiXiv preprint](https://aixiv.online/abs/2701.00060)** · [Paper (PDF)](output/pdf/ramsey.pdf) · [Review the nine claims](REVIEW.md) · [Download the graphs](nine.g6) · [Standalone checker](check_g6.py) · [Report an issue](https://github.com/arkaHuman/open-math-lab/issues/new/choose)

## Paper and verification

[*Nine Exact Ramsey Numbers for Complete Bipartite Graphs*](output/pdf/ramsey.pdf) collects the nine candidate proofs. [aiXiv 2701.00060](https://aixiv.online/abs/2701.00060) was posted on 1 January 2027. [BibTeX](https://aixiv.online/bibtex/2701.00060) and [version 1 sources](https://aixiv.online/src/2701.00060v1) are available. Arka Mandal organized the project. OpenAI Codex agents did the mathematics, coding and writing. The [research summary](process.md) records the approach and its limits. The [verification snapshot](https://github.com/arkaHuman/open-math-lab/tree/80db54eda8ef3bdfbcd55de22fbdaeecddff5dff/problems/ramsey-k2) fixes the data and programs used in the paper.

See the [follow-up to the automated listing check](REVIEW.md#notes-after-the-aixiv-listing-check) and [all 424 cycle partition tests](partitions29.txt).

The [LaTeX source](ramsey.tex) includes [the lower bounds](construct.tex), [the order-29 proof](order29.tex), [the order-27 enumeration](order27.tex) and [the figure](planes.pdf). To rebuild the paper from this directory run the following with Tectonic.

    tectonic --outdir output/pdf ramsey.tex

The figure is included. To regenerate it from the coordinates, run `python3 planes.py` with ReportLab installed. For the lower bounds alone, run `python3 -B check_g6.py`. The [full checks](../../VERIFYING.md) include both exhaustive searches. Corrections and earlier references are welcome.

## Rows 12 to 15

These nine proposed values are compared with the [ramsey-cells table](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2-rows-12-15). We also checked [Quantavane’s later update](https://quantavane.com/exact-values/). Earlier certificates are credited in the notes. A listed interval can lag current work, and independent review is pending.

| Pair | Listed | Candidate | Main step |
|---|---|---|---|
| 5,12 | 29–30 | [29](order29.md) | Four possible partitions after a [degree reduction](row12-exception.md) |
| 4,13 | 28–29 | [28](row12.md) | Degree rigidity |
| 5,13 | 31–32 | [31](row12.md) | Degree gap |
| 6,13 | 32–34 | [34](row12.md) | [33-vertex construction](row12.py) |
| 4,14 | 29–30 | [30](four14.md) | [29-vertex construction](four14.py) |
| 6,14 | 34–36 | [35](row12.md) | Trace parity |
| 3,15 | 27–28 | [27](order27.md) | [157 configurations](order27.cpp) |
| 4,15 | 30–32 | [32](row12.md) | A 31-point design |
| 6,15 | 35–37 | [37](six15.md) | Four affine planes of order three |

## Two remaining intervals

The [unrestricted degree argument](degrees.md) applies even if the graph
has no nontrivial symmetries. The group restrictions below use additional
finite searches. None excludes an asymmetric coloring.

| Pair | Interval | Required graph | Necessary conditions |
|---|---|---|---|
| 5,14 | 32–33 | 32 vertices, red and blue caps 4 and 13 | Degrees 10–12. Its color-preserving group must be a 2-group by the [large-prime](attempts/prime32.md) and [order-three](attempts/triples32.md) exclusions. It [cannot act transitively](attempts/four-eight.md#no-vertex-transitive-avoiding-graph-at-order-32). |
| 5,15 | 33–34 | 33 vertices, red and blue caps 4 and 14 | Degrees 9–12 or 10–13. Group order $2^a$ or $3\cdot2^a$ by [prime-order](attempts/review29-symmetry.md), [order-eleven](attempts/two-orbits.md) and [order-nine](attempts/review29-nine.md) tests. |

[Extending the current graphs](attempts/extend.md) requires at least
nine and ten edits to old edges respectively. The [regular action on
36 vertices](attempts/cayley36.md) failed even though four smaller
orbits worked. A [failed symmetry reduction](attempts/incompatible-minima.md)
also removed a valid coloring at (4,14). These examples explain why
every symmetry assumption needs a separate justification.

## Rows 10 and 11

| $(s,t)$ | [Small Ramsey Numbers, Table IVc, p. 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=22) | Result here |
|---:|---:|---:|
| 6,10 | 27 to 29 | 29 |
| 7,10 | 29 to 31 | [31](#prior-coloring-on-30-vertices) |
| 3,11 | ≥ 22 | 22 |
| 4,11 | ≥ 25 | 26 |
| 5,11 | ≥ 28 | 28 |
| 6,11 | ≥ 29 | [30](order30.md) |
| 7,11 | ≥ 33 | 33 |

The comparison is to revision 18 of the survey. Several entries have earlier public certificates. The 30-vertex construction below comes from [ramsey-cells](https://doi.org/10.5281/zenodo.23196590). No priority claim is intended. In particular, $R(7,11)\le33$ also follows directly from the general upper bound on p. 24, §3.3.2(j), of the [same survey](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=24). See [sources.md](sources.md).

## The cut identity

Put $a=s-1$ and $b=t-1$, allowing general nonnegative integral $a,b$ in the arguments. An avoiding coloring on $N$ vertices has at most $a$ common red neighbors and at most $b$ common blue neighbors for **every** distinct pair. These conditions are also sufficient.

Write $q=N-1$, $d_u$ for red degree and $r_{uv},c_{uv}$ for the red and blue common neighbor counts. For distinct vertices set

$$
w_{uv}=\begin{cases}
 b-c_{uv} & uv\text{ red},\\
 a-r_{uv} & uv\text{ blue}.
\end{cases}
$$

The weights are nonnegative integers. At a vertex of red degree $d$, their sum is

$$
S(d)=bd+a(q-d)-d(q-d).
$$

Indeed each edge between its red and blue neighborhoods is counted once in the subtracted common neighbor counts, at its endpoint in the opposite color class. Inclusion-exclusion gives additional lower bounds

$$
w_{uv}\ge
\begin{cases}
 d_u+d_v-(N+a-b) & uv\text{ red},\\
 N-2+a-b-d_u-d_v & uv\text{ blue}.
\end{cases}
$$

For a red edge, for example, $c_{uv}=N-d_u-d_v+r_{uv}$.

## Six upper bounds by a degree gap

In each row of this table, $S(d)\ge0$ forces $d\le L$ (low) or $d\ge H$ (high).

| $N$ | $a,b$ | $S(d)$ | $L$ | $H$ | Low count at most if a low exists | Low count at least if a high exists |
|---:|---:|---|---:|---:|---:|---:|
| 29 | 5,9 | $(d-10)(d-14)$ | 10 | 14 | 11 | 14 |
| 31 | 6,9 | $(d-12)(d-15)$ | 12 | 15 | 13 | 15 |
| 26 | 3,10 | $(d-9)^2-6$ | 6 | 12 | 7 | 12 |
| 28 | 4,10 | $(d-9)(d-12)$ | 9 | 12 | 10 | 12 |
| 31 | 5,10 | $(d-10)(d-15)$ | 10 | 15 | 11 | 15 |
| 33 | 6,10 | $(d-12)(d-16)$ | 12 | 16 | 13 | 16 |

To see the last two columns, $L+H=N-1+a-b$ and $S(d)<(d-L-1)(d-H+1)$ in all six rows. At low degree $d$, every blue edge to another low vertex costs at least $H-1-d>0$. There are fewer than $L+1-d$ such edges. Including this vertex and its red neighbors gives at most $L+1$ low vertices. At high degree $d$, every red edge to another high costs at least $d-L-1>0$, so fewer than $d-H+1$ red neighbors are high. There are at least $H$ low vertices. Neither a mixture nor a single class is possible.

## A rigidity lemma when the roots are consecutive

Suppose $1\le k<N$, $a(N-1)=k(k-1)$ and $b=N-2k+a$. An avoiding coloring on $N$ vertices exists **if and only if** a symmetric binary matrix $M$ of order $N$ satisfies

$$
M^2=(k-a)I+aJ,
$$

where $J$ is all ones. Its diagonal entries may be either zero or one. Moreover every avoiding coloring is obtained by taking red edges from such a matrix off the diagonal.

**Proof.** Let $A$ be the red adjacency matrix, $L=\operatorname{diag}(d_u)-A$ its Laplacian and $Q$ the Laplacian with edge weights $w_{uv}$. Thus $Q_{uv}=-w_{uv}$ off the diagonal and $Q_{uu}=S(d_u)$. Directly,

$$
L^2-2kL=aJ-aNI+Q.
$$

For $u\ne v$, the left side is $r_{uv}+(2k-d_u-d_v)A_{uv}=a-w_{uv}$. The diagonal follows since both sides have zero row sums. Consequently $Q$ commutes with $L$, since $LJ=JL=0$.

The weight sum is $S(d)=(d-k)(d-k+1)$. Call a vertex ordinary when its degree is $k-1$ or $k$ and exceptional otherwise. An ordinary vertex $z$ has all incident weights zero. Hence $Qe_z=0$ and $QLe_z=0$. Every vector in the kernel of $Q$ has equal coordinates on the ends of any positive-weight edge, by the usual sum of weighted squared differences. In particular the ends of any such edge have **identical red adjacency to all ordinary vertices**.

Split vertices into low ($d\le k-1$) and high ($d\ge k$). At an exceptional high of degree $k+i$, $i\ge1$, each red edge to another high costs at least $i$ and cannot go to an ordinary vertex. It therefore costs at least $i+1$. As $S(k+i)=i(i+1)$, there are at most $i$ such neighbors, so this vertex has at least $k$ red neighbors among the lows. Interchanging colors replaces $k$ by $N-k$ and exchanges high and low. Thus an exceptional low has at least $N-k$ blue neighbors among the highs.

If both exceptions occur there must be exactly $k$ lows and $N-k$ highs. The edge between opposite exceptions would have to be both red and blue. If only exceptional highs occur, take one and an incident edge of positive weight. Both ends are exceptional highs. All lows are ordinary, so both ends have the same at least $k$ red low neighbors. This contradicts $a<k$. The case of exceptional lows only is identical with colors exchanged, since $b<N-k$. This proves $Q=0$.

Now $M=kI-L$ is symmetric and binary, and $M^2=(k^2-aN)I+aJ=(k-a)I+aJ$. Conversely, the matrix identity forces every row to have $k$ ones, with exactly $a$ common ones between distinct rows. Its complement $J-M$ has $b$ common ones between distinct rows. Ignoring both diagonals can only reduce common neighbor counts. This proves the lemma.

The same method always excludes an avoiding coloring at order $N+1$ for these parameters. The new sum is $(d-k)^2-(k-a)$. Take $h=\lceil\sqrt{k-a}\rceil$, $L=k-h$ and $H=k+h$ in the degree-gap argument, using $(h-1)^2<k-a$. Thus the lemma characterizes equality in the upper bound $N+1$.

**Application.** For $N=22$, $k=7$, $a=2$, $b=10$, a matrix as in the lemma would have $(\det M)^2=49\cdot5^{21}$, impossible for an integer determinant. This gives $R(3,11)\le22$. For $N=25$, $k=9$, $a=3$, $b=10$, the required matrix exists and is printed in [verification.txt](verification.txt).

## The upper bound for 6,11

At order 30 the cut weights give a multigraph of degrees one and two after a short counting argument. The [order-30 proof](order30.md) excludes its seven remaining component patterns by exact linear algebra, proving $R(6,11)\le30$.

## Lower certificates

Run `python3 check.py` without optimization. Only the Python standard library is needed. [The checker](check.py) constructs each simple graph, checks symmetry, and counts both colors of common neighbors on every unordered pair. The printed histograms and matrix are in [verification.txt](verification.txt).

### Cyclic sums

For each row below use vertices in the cyclic group of order $N$. Color an edge $ij$ red exactly when $i+j$ belongs to the displayed set $S$, with arithmetic modulo $N$. Allowing diagonal positions for the count, the red rows are translates $S-i$. The number of common ones is $|S\cap(S+j-i)|$, at most $a$ when $i\ne j$. The complementary rows have at most $N-2|S|+a=b$ common ones. Deleting the diagonal preserves both upper bounds.

| $N$ | $a,b$ | $S$ | Intersection size at nonzero shifts |
|---:|---:|---|---|
| 28 | 5,9 | 0,1,2,3,4,6,9,12,13,17,22,24 | 5 except 2 at 14 |
| 29 | 6,9 | 0,1,2,3,4,5,7,9,12,15,19,23,24 | 6 except 5 at $\pm6,\pm9,\pm11$ and 3 at $\pm13$ |
| 29 | 5,10 | 0,1,2,3,4,6,12,16,19,21,24,25 | 5 except 3 at $\pm7$ and 4 at $\pm11,\pm14$ |

These constructions give $R(6,10)\ge29$, $R(7,10)\ge30$ and $R(6,11)\ge30$. To reproduce the search, compile [sums.cpp](sums.cpp) with a C++17 compiler and pass $N$, $|S|$, $a$, e.g. `./sums 29 12 5`. Its output is in [sums.txt](sums.txt).

### Prior coloring on 30 vertices

The [30-vertex witness](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2x10-k2x7-lb31) from alejandrozarco/ramsey-cells closes the gap left by our 29-vertex cyclic sum. We use color 2 of the source as red. In [check.py](check.py), `prior_coloring` encodes just twelve rows of the original matrix. Number the vertices from 0. Rotate each of the first six consecutive groups of four by one step simultaneously, fixing the last six vertices. The first six masks give the red neighbors of 0, 4, 8, 12, 16 and 20. Rotating generates the rest of those groups. The last six masks give the fixed rows in order. Bit zero denotes vertex zero.

The checker verifies symmetry, the empty diagonal and all 435 pairs. Exactly 237 pairs attain the red maximum of 6, and 204 attain the blue maximum of 9. Thus the source gives $R(7,10)\ge31$. The degree gap at 31 gives the reverse inequality. [Source history](sources.md) distinguishes this verification from our own constructions.

### A triplane with polarity

The 25-point example consists of eight triples indexed by $i=0,\ldots,7$ and one fixed point. Read the two arrays $K,P$ in the checker. In block $i,j$, the entry at coordinates $x,y$ modulo three is zero for $K_{ij}=0$, one for $K_{ij}=3$, the indicator of $y-x=P_{ij}$ for $K_{ij}=1$ and its complement for $K_{ij}=2$. The fixed point is incident to the first three triples only. The check verifies $M=M^T$ and $M^2=6I+3J$ and also checks the simple graph independently. [triplane.py](triplane.py) finds these arrays by searching the possible row counts, then shifts.

### Block-circulant certificates

For the other orders (and an auxiliary witness at 28), the masks below describe the red neighbors of the first vertex of each consecutive orbit of size $m$. The least significant bit represents vertex zero. For a vertex at offset $x$ in its orbit, translate the corresponding mask by $x$ positions cyclically within each orbit.

| Order | $m$ | Masks | Max red | Max blue |
|---:|---:|---|---:|---:|
| 21 | 7 | 82328, 53825, 401569 | 2 | 10 |
| 27 | 9 | 11819568, 67737809, 53609681 | 4 | 10 |
| 28 | 14 | 43303904, 24388905 | 5 | 10 |
| 32 | 16 | 213322656, 2954549857 | 6 | 10 |

[blocks.cpp](blocks.cpp) is an optional search utility. Run `clang++ -std=c++17 -O3 blocks.cpp -o blocks`, then e.g. `./blocks 7 3 2 10` for three orbits of size seven. [search.txt](search.txt) contains the search results. [cyclic.py](cyclic.py) records an earlier one-orbit search. The proofs require only the small positive certificates and the mathematical upper bounds. An unsuccessful orbit search cannot rule out unrestricted graphs.
