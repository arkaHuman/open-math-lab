# Extending arbitrary crossing colors by adding nearby great circles

**A partial result related to [Open Problems Project #44](https://topp.openproblem.net/p44).** A simple arrangement has distinct great circles and no triple point. Its graph joins consecutive crossings along each circle. Problem #44 asks whether this graph always has a proper vertex 3-coloring.

## What the construction proves

Let $\mathcal A$ be any simple arrangement of $n\ge2$ great circles. There is a simple arrangement $\mathcal B$ of $5n$ great circles containing $\mathcal A$, obtained by adding four arbitrarily close neighbors per original circle, with both properties below.

* **Universal extension.** Every assignment of three colors to the $n(n-1)$ original crossing points extends to a proper 3-coloring of the graph of $\mathcal B$. The assignment can even be constant. The enlarged arrangement is fixed before the assignment is given.
* **Antipodal extension.** If the assignment agrees at opposite points, the extension can agree at all opposite points.

Thus the enlarged graph has at least $3^{n(n-1)}$ labeled proper 3-colorings and at least $3^{\binom n2}$ antipodal ones. For $n\ge3$, any enlargement with the first property needs **at least $n$ additional circles**. For infinitely many $n$ there are arrangements requiring at least $\lceil4(n-1)/3\rceil$ additions.

The resulting family gives unbounded examples outside the triangle condition of [Chiu et al.](https://arxiv.org/abs/2205.08181). Each grid in the proof has adjacent quadrilateral faces. In a face 2-coloring those faces get different colors, so neither color class consists entirely of triangles.

**Gap to #44.** The inserted crossings subdivide edges of the original graph. Restricting a coloring to the old vertices need not preserve properness. In fact the first property guarantees that every old edge can simultaneously have equally colored endpoints. No claim about solving #44 or about priority is intended.

## Proof of the upper bound

### 1. Geometric construction

Work in real projective coordinates $[X:Y:Z]$, identifying antipodal points of the sphere temporarily. Choose the line at infinity $Z=0$ to avoid all old crossings and choose the axes so that the original lines have affine equations $y=m_i x+b_i$ with all slopes distinct. These choices are possible by avoiding finitely many directions. We will keep every original line exactly.

Use indices $j=0,\dots,4$ and constants

$$
 A=(-14,-4,-1,5,7), \qquad B=(-1,2,-3,7,-9).
$$

Put $\alpha_j=A_j-A_2$ and $\beta_j=B_j-B_2$. For sufficiently small $\varepsilon>0$, replace each line $i$ by the five lines

$$
 L_{ij}:\quad Y=(m_i+\varepsilon^2\beta_j)X+(b_i-\varepsilon\alpha_j)Z .
$$

The central line $L_{i2}$ is the original. Interpreting these equations as planes through the origin gives the promised nearby great circles.

There are two kinds of crossings.

**Between different bundles.** Each old crossing expands into a $5\times5$ grid. Indeed, on $L_{ij}$ the crossing with $L_{hk}$ for $h\ne i$ occurs at

$$
 x=\frac{b_h-b_i-\varepsilon(\alpha_k-\alpha_j)}
          {m_i-m_h+\varepsilon^2(\beta_j-\beta_k)}.
$$

For fixed $i,h,j$, these five values are strictly monotone in $k$ for small positive $\varepsilon$, since consecutive differences have nonzero first-order terms of one sign. They converge to the old crossing coordinate. On any one bundle the grids therefore appear in the old affine order, with no overlaps, and with row and column orders possibly reversed. There are only finitely many inequalities to satisfy.

**Within one bundle.** Its ten crossings concentrate near $[1:m_i:0]$, away from the grids. In local coordinates

$$
 u=Z/(\varepsilon X), \qquad v=(Y-m_i X-b_i Z)/(\varepsilon^2 X)
$$

the five lines are $v=\beta_j-\alpha_j u$. For increasing $u$ their order starts at $0,1,2,3,4$ from low to high. Sort the ten numbers $(B_k-B_j)/(A_k-A_j)$ for $j<k$. They are distinct and nonzero. The resulting pairs of original strand indices are

    34  12  14  24  04  02  01  03  13  23

or, equivalently, the zero-based lower positions in successive adjacent swaps are

    3   1   2   1   0   1   2   3   2   1

and the final order is reversed. This describes the portion of a projective line joining its negative affine end through infinity to its positive affine end. Indeed $x=1/(\varepsilon u)$ there, so all ten crossings leave every bounded affine region as $\varepsilon$ decreases. Distinct bundles approach distinct points at infinity.

These two lists account for every intersection. In particular, no triple point is created. We call the short part of each bundle near infinity its *seam*.

### 2. Coloring outside the seams

Use colors in $\mathbb Z/3$. Sweep the old crossings in increasing affine $x$. Give each crossing a base color $d$ different from the preceding base color on each of its two lines, ignoring missing predecessors. There are at most two forbidden colors. Tied crossings involve disjoint lines and can be processed in either order. At this stage there is no condition joining the first and last crossing of an affine line.

Give the grid at each crossing the checkerboard colors $d$ if $j+k$ is even and $d+1$ otherwise. All four sides read

$$
 R(d)=(d,d+1,d,d+1,d).
$$

Both ends of any connector between consecutive grids in one bundle have strand index $j$ in common and other index either $0$ or $4$. Their colors differ because the corresponding base colors differ. A reversal of side order does not affect $R(d)$.

At this point the same colors are used on both spherical lifts of each grid. Now prescribe any target $t$ at its center $(2,2)$ independently on the two lifts.

* If $t\ne d+1$, simply set the center to $t$.
* If $t=d+1$, change its four grid neighbors to $d+2$, then set the center to $t$. These neighbors are pairwise nonadjacent, and every other neighbor of each has color $d$.

The modifications stay strictly inside the grid. Thus no connector or seam constraint is affected.

### 3. Closing each seam

Let $a$ and $b$ be the base colors of the first and last affine grids on that bundle. The two boundary rows in order of increasing $u$ are $R(a)$ and $R(b)$. Subtract $a$ from every color temporarily. To color a crossing of two strands, give it a color different from the last color seen on either strand, then update both strands to this color. The following table gives the ten crossing colors in the order from step 1.

| $b-a$ modulo 3 | Crossing colors | Final colors in strand index order | Required next row |
|---|---|---|---|
| 0 | 2210212102 | 10222 | 01010 |
| 1 | 2210212010 | 01002 | 12121 |
| 2 | 2210120121 | 12111 | 20202 |

Starting with 01010, each update avoids the two preceding colors and the final vector differs coordinatewise from the next row. This is a ten-step check for each row. Add $a$ back. Use the same table on the antipodal copy of the seam. As every boundary row was preserved on both lifts, even a seam joining opposite hemispheres works.

This completes the proof, including antipodal symmetry whenever the original prescriptions are symmetric.

## Lower bounds from odd faces

Suppose $k$ added circles allow even just the constant prescription. Every old spherical edge must contain at least one new crossing. There are $2n(n-1)$ old edges, and the new circles contribute $2nk$ such crossings in total.

For any old face, the number of new crossings on its boundary is even. Each new circle enters and leaves in pairs, with no tangencies or triple intersections. So every face with an odd number of sides needs at least one crossing beyond the one per edge already counted. If $q$ odd faces have pairwise edge-disjoint boundaries, these extra crossings are distinct. Consequently

$$
 k\ \ge\ n-1+\left\lceil\frac{q}{2n}\right\rceil .
$$

For $n\ge3$ there are no loops or digons. A digon would have antipodal endpoints, and any third circle crosses each of the two bounding semicircles. Euler's formula gives $n(n-1)+2$ faces and average face length strictly below four, so there is a triangle. Taking $q=1$ proves $k\ge n$.

For infinitely many sizes, including $n=2^{t+1}+2$ for integers $t\ge0$, perfect simple arrangements of **straight** projective lines exist. In such an arrangement the triangular faces partition the edges. See [Bartholdi, Blanc and Loisel, introduction and Theorem 1.3](https://algebra.dmi.unibas.ch/blanc/articles/simplearrangements.pdf). Lifting to the sphere doubles each projective triangle. Thus $q=2n(n-1)/3$ is available, giving

$$
 k\ \ge\ \left\lceil\frac{4(n-1)}3\right\rceil .
$$

The exact worst-case number of additions remains undetermined. The constructive upper bound here is $4n$.

## Reproduction

Run `python3 verify.py` with a recent Python 3 interpreter. The standard-library checker sorts rational crossing times, checks all nine ordered seam color pairs and all nine grid prescriptions, then computes actual spherical adjacencies from the enlarged line equations for 24 test arrangements with 10 to 250 circles. The coordinate tests include both symmetric and unrestricted assignments. They are a consistency check on the general argument above.

## Status and sources

* [Open Problems Project, problem 44](https://topp.openproblem.net/p44), revised 11 December 2026, gives the open question and summarizes the verification through eleven circles.
* [Chiu, Felsner, Scheucher, Schröder, Steiner and Vogtenhuber, *Coloring circle arrangements*](https://arxiv.org/abs/2205.08181) gives partial results including the case in which one class of faces consists of triangles.
* [Seamons, counterexample to the antipodal conjecture](https://zenodo.org/records/22969049), also reported by TOPP, shows why the antipodal requirement is genuinely restrictive on the original arrangements.
* [Schubr, *Every simple arrangement of twelve great circles is 3-colourable*](https://research.luminaryoddities.org/LO-2026-0445), revised 25 December 2026, reports a computer-assisted result for twelve. I did not independently verify that computation.

None of these results is needed as a premise of the extension construction. The infinite family for the stronger lower bound uses the cited perfect arrangements.

