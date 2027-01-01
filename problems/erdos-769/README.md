# Erdős 769 · A lower bound for cube dissection counts

**Status, 1 January 2027.** Partial result with a candidate proof. This is an AI-assisted argument for external review. [Source and status check](sources.md) · [Failed approach](attempts/line-sections.md) · [Exact tests](verify.py).

**[Read the 22-page proof draft](output/pdf/counts.pdf)** · [TeX source](counts.tex) · [Weighted argument](weighted.md)

For each fixed $0<\lambda<1/9$ and all sufficiently large $d$, we propose that the attainable counts through $(1+\lambda)3^d$ lie on exactly two progressions. Their first terms are $1$ and $3^d-2^d+1$, both with step $2^d-1$. The proof has no explicit starting dimension. The threshold 3094 applies only to the local estimate in Section 19. This gives the candidate bound

$$
                        \liminf_{d\to\infty} c(d)/3^d\ge 10/9 .
$$

The key step uses both the area and the longer projection of a set of squares. The [failed planar estimate](attempts/nine-dyadic.md) has two exact counterexamples. See [sides outside the dyadic rationals](nine-nondyadic.md) and [the four-dimensional proof](four-sections.md) for the replacement arguments. The [first transfer](constant.md) gives 82/81. The [weighted estimate](weighted.md) retains more of the planar contribution and gives 10/9.

To rebuild the paper, run `python3 paper.py` in this folder with Tectonic, pypdf and ReportLab installed. Compiling `counts.tex` alone gives the proof without the running heads and diagrams. The notes below record how the bound evolved.

## First lower bound

For an integer $d\ge 1$, let $c(d)$ be the least integer such that for every integer $k\ge c(d)$ the unit $d$-cube can be tiled by exactly $k$ axis-parallel cubes of positive real side lengths. Tiles may have different sizes. Use half-open boxes throughout so coverage is exact and disjoint.

[Erdős problem 769](https://www.erdosproblems.com/769) asks for good bounds on this cutoff. The particular proposal $c(d)\gg d^d$ has been refuted. The more general growth problem remains. [Ivaj's December 2026 note](https://github.com/Ivaj1/erdos-769-cube-dissection/blob/30ecd0e056ec1555bc4bd72f2b88ffd31f0f47f9/informe.txt) proposes $c(d)\ge\lceil 3^d/18\rceil$. We use its scaling and projection strategy. The changes are to use line sections at the first range of scales, prove a stronger planar bound at areas seven and eight, and exploit integer area thresholds separately.

[The follow-up](sharpened.md) sharpens the asymptotic coefficient to one and proves a matching asymptotic for the first dissection with an exceptional side. The [error estimate](error-term.md) bounds the shortfall from $3^d$ by $O(2.76^d)$. This first note supplies the explicit estimate and the geometric lemmas that proof uses.

The [exact result for large dimensions](exact.md) then proposes $m_d=3^d-2^d+1$ and characterizes equality. It needs the two-scale argument and only the planar lemma from the error estimate.

The [gap argument](next.md) gives the first three exceptional counts and the resulting candidate bound $c(d)\ge 3^d+2^d-1$ for all sufficiently large $d$.

The [exponential interval theorem](exponential.md) gives the earlier estimate $\liminf (c(d)-3^d)/8^{d/2}\ge1$.

The earlier approach is in [the longer interval theorem](window.md) and its proof dependencies. It gives $\liminf (c(d)-3^d)/(d2^d)\ge\tfrac12$ as $d$ tends to infinity.

## Explicit estimate

For $d\ge32$ set

$$
 p=d-2,\qquad t=1-2(3/4)^p,\qquad
 \gamma=\log_2(4/3),\qquad B_d=\gamma(3t)^d.
$$

**Theorem.** A tiling with even one side length outside $\{2^{-j}:j=0,1,2,\ldots\}$ has at least $B_d$ tiles. Consequently,

$$
 c(d)\ \ge\ \lceil B_d\rceil-1,\qquad
 \liminf_{d\to\infty}\frac{c(d)}{3^d}\ \ge\ \log_2(4/3)>0.415.
$$

In particular $B_d/3^d$ tends to $\gamma$, since $d(3/4)^{d-2}\to0$. For the geometric part of the theorem the constant cannot exceed one. Divide each edge into thirds and merge a corner block of $2^d$ little cubes into one cube of side $2/3$. The resulting count is $3^d-2^d+1$. This example is **not** an upper bound for the cutoff.

### Optional extension to closed cubes with rotations

For a finite tiling of the closed unit cube by closed cubes with disjoint interiors, all tiles are automatically axis-parallel. Here is a short argument contributed during AI review. Choose a linear functional nonzero along all tile edge directions. Suppose some tile is tilted. Among all tilted tiles choose one with least minimum value of the functional, attained at its unique minimizing vertex $v$. Some facet through $v$ has normal not parallel to any coordinate axis. Its inward unit normal $e$ points along an edge leaving $v$, so the functional is positive on $e$.

Choose points of the relative interior of this facet tending to $v$ that avoid the outer boundary and all noncoplanar tile facet hyperplanes. This is possible because only finitely many proper affine subspaces of the facet plane are excluded. Each point belongs to a neighboring tile on the other side, by taking a limit from that side and using finiteness and closedness. It must be on a coplanar facet of that neighbor, since interiors are disjoint. One neighbor occurs along a subsequence, so its closed facet contains $v$. This neighbor is tilted, and from $v$ a short step in its inward normal direction $-e$ stays in that neighbor and decreases the functional. This contradicts minimality.

For the resulting axis-parallel tiles, use lower-closed, upper-open intervals. At any point of the half-open unit cube, moving a sufficiently small distance in the all-positive diagonal direction enters the interior of exactly the tile represented there. This follows by avoiding the finite list of coordinate endpoints strictly above the point. Thus half-open coverage is exact. Conversely taking closures of the half-open tiles gives the closed version.

## 1. Scaling and an averaging rule

Magnify the entire tiling by $2^j$ for $j=0,1,2,\ldots$. Call a tile active when its side is nonintegral in the new units. Let $U$ be the union of the active tiles and write its volume as $R^d$. Each doubling increases $R$ by at most a factor of two because integer sides stay integral.

At some scale $R\ge 3/2$. Indeed a side that never becomes integral grows without bound while active. If an exceptional side eventually becomes integral, it is a reduced fraction with odd numerator at least three and denominator a power of two. Just before it becomes integral it is at least $3/2$ and still active. Start at $R\le1$ and stop at the first scale with $R\ge3t/2$. Since $t>0.99$, we have

$$
 3t/2\le R<3t.
$$

Fix this scale. In any generic coordinate section of dimension $r=1$ or $2$, the active length or area $A$ is integral. The ambient section has integral side and each inactive tile it meets cuts out a cube of integral side. We can ignore sections along tile boundaries, a set of parameters of measure zero.

**Projection fact.** For $q=d-r$, some coordinate projection of $U$ onto $q$ axes has measure at least $R^q$. Here is the finite entropy proof of the needed case of the Bollobás–Thomason inequality. Cut each coordinate axis at all tile endpoints. Let $X_i$ be the index of the interval containing coordinate $i$ of a uniformly random point in $U$, and $w_i$ that interval's length. For a set of axes $S$ let

$$
 H_S=H((X_i)_{i\in S})+\sum_{i\in S}\mathbb E\log w_i ,
$$

with natural-log entropy. This is at most the log of the projected measure. Indeed, for each projected grid cell of probability $a>0$ and volume $v$, its contribution is $a\log(v/a)$, so log concavity gives the bound. For all axes together equality holds, giving $d\log R$. By the chain rule and conditioning reducing entropy, $H_S$ is at least the sum over $i\in S$ of $H(X_i\mid X_1,\ldots,X_{i-1})+\mathbb E\log w_i$. Averaging over $q$-subsets gives at least $q\log R$.

**Averaging rule.** On a section let $F_q=\sum s^{-q}$, summing over the active tiles it meets, with their current sides $s$. If every nonempty active section satisfies

$$
 F_q\ge C(H-A) \qquad (C>0),
$$

then the active tile count $N$ satisfies

$$
 N\ge C(H-R^r)R^q. \tag{1}
$$

Use the projection above as parameter domain. Its measure is at least $R^q$. Each active tile contributes $s^{-q}$ on a set of measure $s^q$, so the integral of $F_q$ is $N$. The integral of $A$ is $R^d$. These facts give (1) for the positive thresholds $H$ used below.

**A sharper line estimate.** Take a uniform point of $U$. For axis $i$ write $L_i$ for the total active length on the line through it parallel to that axis. For fixed grid indices on the other axes, the point's remaining index has probabilities proportional to the available widths on the line. Therefore

$$
 \mathbb E\log L_i
   = H(X_i\mid (X_j)_{j\ne i})+\mathbb E\log w_i .
$$

Summing over $i$ and using the chain rule as above gives at most $d\log R$. Choose an axis with $\mathbb E\log L_i\le\log R$. Positive lengths are integers, so $\Pr(L_i=1)\ge1-\log_2 R$. The parameter set of lines of length one has measure $R^d\Pr(L_i=1)$, since each contributes exactly one unit of volume per unit of parameter measure. On each such line at least two positive nonintegral lengths sum to one. Convexity gives $F_{d-1}\ge2^d$. Integrating gives

$$
 N\ge (2R)^d(1-\log_2 R). \tag{2}
$$

## 2. Small planar sections

Consider a nonempty active plane section. All sides in the following discussion are nonintegral. Only the active squares are counted. Let $A$ be their total area, $m$ their smallest side, and $n$ their number. On any generic horizontal or vertical line let $L$ be the total length inside these squares. It is integral, and any positive $L$ uses at least two squares. Let $P_x,P_y$ be the lengths of the projections of their union onto the two axes. These projections can have gaps.

We prove the following estimates for $p\ge30$.

| Area $A$ | Conclusion |
|---|---|
| $1,2,3$ | $m\le1/2$ |
| $4$ | $F_p\ge5(3/2)^p$ and $m\le2/3$ |
| $5,6$ | $m\le2/3$ |
| $7,8$ | $m\le3/4$ |

If $m>1/2$, every positive $L$ is at least two. Hence $P_x,P_y\le A/2$ by integrating in the perpendicular direction. Each projection has length at least two because it contains the parts of an active line in its own direction. This proves the first row.

We repeatedly use a variance identity. If in one direction almost every active line meets exactly $L$ active squares, integrating the count gives $\sum s=A$. Since $\sum s^2=A$, we obtain

$$
 0<\sum (s-1)^2=n-A. \tag{3}
$$

The strict inequality uses nonintegrality of the sides. In particular $n-A$ is a positive integer.

**Area four.** If $m\le3/5$, one square suffices for the claimed moment bound since $(10/9)^p\ge5$. Otherwise $P_x=P_y=2$ and every active line has length two and contains two or three squares. A line with two has exactly one square of side greater than one. A line with three has none. There is at most one square of side greater than one in the entire section, since two such squares would overlap in both projections.

Write $b$ for that large side, setting $b=0$ if absent. The sum of the sides of the small squares is $6-2b$, by integrating the count of small squares over the horizontal lines. Their squared sides sum to $4-b^2$. If their number is $j$, Cauchy–Schwarz gives

$$
 j\ge\frac{(6-2b)^2}{4-b^2}
    =5+\frac{(3b-4)^2}{4-b^2}.
$$

If $b=0$ then $j\ge9$. If $b>1$ then $j\ge5$, and equality forces $b=4/3$. In all cases $(6-2b)/j\le2/3$, using $j\ge6$ when $b>1$ and $j\ne5$. Thus $m\le2/3$ and convexity gives the moment bound.

**Areas five and six.** Suppose $m>2/3$. In at least one direction all active lines have length two, up to null sets. Otherwise both projections have measure at least three and the presence of length at least three on a positive measure set forces $A>6$. Such a length-two line contains exactly two squares. All sides therefore lie strictly between $2/3$ and $4/3$. By (3), $n-A<n/9$, impossible for $A\le6$ and $n\ge A+1$.

**Areas seven and eight.** Suppose $m>3/4$. If one direction has only active lengths two, the same argument gives $n-A<n/16$, impossible. Thus both directions have a positive measure of lengths at least three. Both projections have measure at least three and strictly below four, since $2P_x<A$ and $2P_y<A$. The only positive lengths are two and three. The set of $x$ with vertical length three has measure $A-2P_x\le2$, and similarly for $y$.

A square of side greater than $5/4$ requires length three on almost every line meeting it in either direction. Each of its projections therefore lies, up to null sets, in the corresponding set of measure at most two. There is at most one such square. Two would have to overlap in both projections in positive length, hence in their interiors.

If every side is below $3/2$, lines of lengths two and three meet exactly two and three squares respectively. Each side differs from one by at most $1/4$ except possibly one, which differs by less than $1/2$. Then (3) gives $n-A<(n-1)/16+1/4$, impossible since $A\le8$ and $n-A\ge1$.

It remains to exclude one square of side $a\ge3/2$. We have $a\le2$ from its projections, hence $a<2$ by nonintegrality. On almost every line meeting it there is exactly one other square, of side $b=3-a$, since two companions would have total length above $3/2$. Uniqueness of the square larger than $5/4$ gives $b\le5/4<a$. To cover its projection of length $a$ requires at least two companions in each direction. The two groups are disjoint because a companion overlapping both projections in positive length would intersect the large square's interior. Therefore

$$
 A\ge a^2+4b^2=8+(b-1)(5b-1)>8
$$

since $b>1$. This contradiction finishes the table.

## 3. Four ranges of the active volume

In dimension two of the section, use the table to get these choices in (1), with $q=p$. Only positive integer areas $A<H$ need to be considered.

| $H$ | $C$ | Reason |
|---|---|---|
| 5 | $5(3/2)^p$ | For $A\le3$, $2^p\ge20(3/2)^p$. Area four uses the moment estimate. |
| 7 | $(3/2)^p/6$ | For $A\le6$, $m\le2/3$ and $7-A\le6$. |
| 9 | $(4/3)^p/8$ | For $A\le8$, $m\le3/4$ and $9-A\le8$. |

Combining (1) and (2) and dividing by $3^{d-1}$ gives the following lower bounds for $N/3^{d-1}$. The constants $54/25$ and $5/2$ just split overlapping ranges.

| Interval for $R$ | Sections and threshold | Lower bound |
|---|---|---|
| $[3t/2,2t]$ | Lines, entropy | $3(1-\log_2 R)(2R/3)^d$ |
| $[2t,54/25]$ | Planes, 5 | $5(5-R^2)(R/2)^p/3$ |
| $[54/25,5/2]$ | Planes, 7 | $(7-R^2)(R/2)^p/18$ |
| $[5/2,3t]$ | Planes, 9 | $(9-R^2)(4R/9)^p/24$ |

Each expression is positive and log-concave as a function of $\log R$ on its interval. Indeed, after setting $u=\log R$ its logarithm is affine plus the log of a positive concave function of $u$. It suffices to check the endpoints against $3\gamma t^d$. We use $\gamma<3/7$, since $(4/3)^7<8$.

* At $3t/2$ the first expression is at least $3\gamma t^d$ since $t<1$. At $2t$ it is at least $(32/3)t^d$, using $-\log_2 t\ge 1-t=2(3/4)^p$.
* At $2t$ the second expression is $5(5-4t^2)t^p/3\ge(5/3)t^p$. At $3t$ the last is $(3/4)(1+t)t^p$. Both exceed $(9/7)t^d$ since $t>0.99$.

At the two fixed breakpoints, each of the four relevant expressions increases with $p$. At $p=30$ they are

$$
 \frac{209}{375}(27/25)^{30},\qquad
 \frac{1459}{11250}(27/25)^{30},\qquad
 \frac1{24}(5/4)^{30},\qquad
 \frac{11}{96}(10/9)^{30},
$$

each greater than $9/7$ by integer multiplication. This proves $N\ge B_d$. In particular the total number of tiles is at least $B_d$.

## 4. From the geometric statement to the cutoff

Every smaller count uses only sides $2^{-j}$. If $J$ is the largest exponent, multiplying the volume equation by $2^{Jd}$ and reducing modulo $2^d-1$ shows that the count must be $1$ modulo $2^d-1$. Of the two consecutive integers $\lceil B_d\rceil-2$ and $\lceil B_d\rceil-1$, at least one is therefore impossible. This proves the cutoff bound.

## Verification and limits

Run `python3 -B problems/erdos-769/verify.py` from the lab root. Python 3.9.6 was used with only the standard library. The [checker](verify.py) uses rational arithmetic to check the endpoint estimates over dimensions 32 through 200. It also enumerates planar grid tilings independently of the small-area proof. On a board of side $n/q$ the corners are multiples of $1/q$. It tests all tilings for $(n,q)=(4,2),(6,2),(6,3)$ and all tilings with sides at least $3/4$ for $n=3q$ and $3\le q\le8$. Choosing the first uncovered cell in bottom-up row order forces the lower left corner of its tile. Trying every size that fits lists every grid tiling once, counting reflections and rotations separately. The script groups by side multiset and checks the table at $p=30$.

Expected totals are 1,352 endpoint checks and 101 side inventories across 21,499 tilings. These finite tests do not certify the general mathematical proof or the entropy argument. The [status note](sources.md) describes the comparison with earlier work. AI tools developed the argument and tests. No human review or priority claim is recorded.

The remaining problem is to close the gap to upper bounds. Even proving that every exceptional tiling needs at least $3^d-2^d+1$ pieces would leave the cutoff's growth on larger scales unresolved. The [two-scale argument](sharpened.md) gives the asymptotic version.
