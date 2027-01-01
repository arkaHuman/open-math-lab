# Beyond Table IVc · Ordinary Ramsey numbers for rows 13 to 15

**Candidate proofs, 2027-01-01.** Write $R(s,t)=R(K_{2,s},K_{2,t})$ for the least $N$ such that every red and blue edge coloring of the complete graph on $N$ vertices contains a red $K_{2,s}$ or a blue $K_{2,t}$ as a subgraph. Both colors must be tested on every unordered pair of distinct vertices. The earlier intervals in this table are those of [ramsey-cells, rows 12 to 15](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md).

| $(s,t)$ | Earlier interval | Candidate result | Upper argument |
|---|---:|---:|---|
| 4,13 | 28–29 | **28** | Degree rigidity |
| 5,13 | 31–32 | **31** | Degree gap |
| 6,13 | 32–34 | **34** | Degree gap |
| 5,14 | 31–33 | 32–33 | Degree gap |
| 6,14 | 34–36 | **35** | Trace parity |
| 4,15 | 30–32 | **32** | Degree gap |
| 5,15 | 33–35 | 33–34 | Determinant |
| 6,15 | 35–37 | [**37**](six15.md) | Degree gap |

The two remaining intervals each require testing just one order to decide between their endpoints. No assertion of publication priority is made.

## Positive certificates

For $(6,15)$ the 35-vertex example below was superseded by [four affine planes on 36 vertices](six15.md). The latter construction closes the interval. The earlier certificate is retained for comparison.

Run `python3 -B row12.py` in this directory, with assertions enabled. The [standalone checker](row12.py) constructs the eight graphs below and the [order-26 lower graph](order27.md), verifies symmetry, drops all loops and recounts common neighbors of both colors on all pairs. The printed lower bound is one more than the order of each graph. After the separate (3,15) check, the expected maxima in table order are $(3,12),(4,12),(5,12),(4,13),(5,13),(3,14),(4,14),(5,14)$.

* The 27-, 30- and 32-vertex examples use masks giving the red neighbors of the first vertex in each orbit. Moving by an offset in an orbit translates the mask by that offset simultaneously within all orbits.
* For $(6,13),(5,14),(6,14),(6,15)$, the red edges are precisely the distinct pairs whose sum modulo the order belongs to the given set. For instance the 33-vertex set is $\{0,1,2,3,4,6,8,13,16,19,23,27,28\}$. A direct count suffices, even when cyclic difference graphs fail.
* For $(4,15)$, the symmetric 31-point binary matrix in `design31` uses ten triples and one fixed point. In each block, the row size is 0, 1, 2 or 3. Size one selects a cyclic shift and size two selects its complement. The fixed point meets itself and the first three triples. Each row has ten ones and two distinct rows meet in exactly three ones. The complements meet in $31-20+3=14$ ones. Deleting the diagonal cannot increase either number. These parameters are classical, see [Spence's design catalogue](https://www.maths.gla.ac.uk/~es/symmdes/2designs.php). The array here was generated locally.

## Counting identities

Suppose an avoiding coloring exists on $N$ vertices. Set $a=s-1,b=t-1$. Write $r_{uv},c_{uv}$ for common red and common blue neighbor counts and $d_u$ for red degree. Thus $r_{uv}\le a,c_{uv}\le b$ for all distinct $u,v$. As in the [cut argument](README.md), give a red edge weight $b-c_{uv}$ and a blue edge weight $a-r_{uv}$. These weights are nonnegative integers. At red degree $d$ their sum is

$$
S(d)=a(N-1-d)+bd-d(N-1-d).
$$

The subtracted common neighbor counts count each edge across the cut between the red and blue neighborhoods exactly once. Inclusion-exclusion gives weight at least $d_u+d_v-(N+a-b)$ on a red edge and at least $N-2+a-b-d_u-d_v$ on a blue edge.

Let $L$ be the red Laplacian, $Q$ the Laplacian of the weighted graph, and $J$ the all-ones matrix. Then

$$
L^2-(N+a-b)L=aJ-aNI+Q. \tag{1}
$$

Off the diagonal both sides equal $a$ minus the edge weight, using $c_{uv}=N-d_u-d_v+r_{uv}$ for a red edge. Both sides have zero row sums. In particular $L$ commutes with $Q$.

**Degree gap.** For each row below, $S(d)<(d-u-1)(d-v+1)$ and $u+v=N-1+a-b$. Thus every degree is low ($d\le u$) or high ($d\ge v$), since the intervening integral degrees make the right side nonpositive.

| Pair | Excluded $N$ | $S(d)$ | $u,v$ |
|---|---:|---|---|
| 5,13 | 31 | $(d-11)^2-1$ | 10,12 |
| 6,13 | 34 | $(d-13)^2-4$ | 11,15 |
| 5,14 | 33 | $d^2-23d+128$ | 9,14 |
| 4,15 | 32 | $(d-10)^2-7$ | 7,13 |
| 6,15 | 37 | $(d-12)(d-15)$ | 12,15 |

At a low vertex every blue edge to another low costs at least $v-1-d$, so there are fewer than $u+1-d$ such edges. Including itself and its red neighbors gives at most $u+1$ lows. At a high vertex every red edge to another high costs at least $d-u-1$, so fewer than $d-v+1$ red neighbors are high. Hence there are at least $v$ lows if there is any high. Since $u+1<v$, a mixture and both single-class cases are impossible.

**Determinant at order 34.** For $(5,15)$ use the [consecutive-roots rigidity lemma](README.md) with $N=34$, $k=12$, $a=4$ and $b=14$. Indeed $4\cdot33=12\cdot11$ and $34-24+4=14$. An avoiding coloring would yield an integer symmetric matrix with square $8I+4J$. Its squared determinant would be $144\cdot8^{33}$, impossible.

**Packing estimate.** For $r>0$ subsets of size $p$ in a universe of size $N-r$, each two meeting in at most $c$ elements, count the number of subsets containing each element. Cauchy–Schwarz applied to those counts and then counting ordered intersections give

$$
rp^2\le(N-r)(p+(r-1)c). \tag{2}
$$

## Degree rigidity at order 28 for (4,13)

Here $a=3,b=12$, $S(d)=(d-9)^2$. Call degrees greater than 9 high, less than 9 low, and 9 ordinary. Every ordinary vertex $z$ is isolated in the positive-weight graph, so $Qe_z=0$ and $QLe_z=0$ by (1). The kernel of $Q$ consists of vectors constant on components, by the expression for its quadratic form as a sum of weighted squares. Hence endpoints of a positive-weight edge have identical adjacency to every ordinary vertex.

At degree $9+i$, $i>0$, each red edge to another high costs at least $i$, so there are at most $i$ such edges. Each high therefore has at least nine red neighbors outside the highs. Interchanging colors, each low has at least eighteen blue neighbors outside the lows. Applying (2) to chosen subsets of these neighbors with $(p,c)=(9,3),(18,12)$ bounds the counts of highs and lows by seven and four respectively.

A positive-weight pair of highs would share at least $9-4=5$ ordinary red neighbors, exceeding three. Thus no two highs are joined by a red edge, since such edges always have positive weight. Use (2) again with $(p,c)=(10,3)$ to obtain at most five highs. A positive-weight pair of lows would now share at least $18-5=13$ ordinary blue neighbors, exceeding twelve. Thus every pair of lows is red.

Any remaining positive-weight edge must join a high to a low. They have identical ordinary neighbors. If there are $l$ lows, the high has at most $l$ exceptional red neighbors and the low has at least $l-1$. Their degrees differ by at most one in the high's favor, a contradiction. All weights therefore vanish and all degrees equal nine.

For the red adjacency matrix $A=9I-L$, equation (1) gives $A^2+A=6I+3J$. Off the all-ones direction its 27 eigenvalues are 2 or $-3$. Trace zero would require $9+2m-3(27-m)=0$, or $5m=72$, impossible.

## Trace parity at order 35 for (6,14)

Here $a=5,b=13$ and $d=13+x$ gives $S(d)=1+x^2$. Call vertices with $x>0$ high and those with $x<0$ low. At a high, each red edge to another high costs at least $x$. There are at most $x+1$ such edges, giving at least twelve red neighbors outside the highs. Interchanging colors uses blue degree $21-x$ and gives at least twenty blue neighbors outside the lows. By (2) with $(p,c)=(12,5),(20,13)$, there are at most nine highs and six lows.

If $x\ge2$, every red edge to a non-low costs at least $x-1$. At least $13+x-\lfloor(1+x^2)/(x-1)\rfloor\ge10$ lows would be required. For $x\le-2$ the color swap requires at least eighteen highs. Hence $x$ is $-1,0$ or 1.

The multigraph with edge multiplicities given by the weights has degrees one or two. Each component is a path on at least two vertices or a cycle, allowing a double edge as a cycle of order two. There are at most fifteen degree-two vertices, so each path has at most seventeen vertices and each cycle at most fifteen.

Set $M=13I-L$. From (1),

$$
M^2+M=7I+5J+Q.
$$

The all-ones vector has $M$-eigenvalue 13. Within its orthogonal complement, each $Q$-eigenspace of eigenvalue $\lambda$ is preserved by $M$. There $M$ satisfies $X^2+X-(7+\lambda)=0$.

**Arithmetic check.** Every $\lambda$ equals $2-\zeta-\zeta^{-1}$ for a root of unity of some order $1\le m\le34$. The path of order $j$ uses eigenvalues $2-2\cos(\pi r/j)$ for $0\le r<j$ by the cosine basis with entries $\cos(\pi r(i+1/2)/j)$ at index $i$. The cycle uses $2\pi$ in place of $\pi$ in the eigenvalues by its Fourier basis.

For every such order, the discriminant $29+4\lambda$ is nonsquare in $\mathbb Q(\lambda)$. Its field norm is the product of $37-4(\zeta+\zeta^{-1})$ over primitive $m$th roots up to inversion, by cyclotomic conjugacy. To check the 34 integers, put $u_0=2,u_1=37,u_j=37u_{j-1}-16u_{j-2}$. The product over **all** $m$th roots is $u_m-2\cdot4^m$, by factoring with the two roots of $X^2-37X+16$ and using $X^m-1$. Divide out the primitive products for all proper divisors. For $m>2$ take the exact square root to fold inverse pairs. The function `check_norms` verifies using integer square roots that the resulting norms are nonsquares, including 29 when $m=1$.

**Trace contradiction.** Each eigenspace in question admits a basis over $\mathbb Q(\lambda)$, since it is defined by linear equations over that field. The quadratic is irreducible there, so its two roots occur with equal multiplicity. Thus the trace contribution is minus half the dimension. This includes the zero eigenspace perpendicular to the all-ones vector. Summing gives $\operatorname{tr} M=13-34/2=-4$. But $\operatorname{tr} M=35\cdot13-\sum d_u$ is odd by the handshaking lemma, a contradiction.

## Sources and review

* Checked 2027-01-01. [Radziszowski, *Small Ramsey Numbers*, revision 18, Table IVc](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=22) ends at 11. Its [§3.3.2(j)](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=24) cites [Lortz and Mengersen (2003)](https://doi.org/10.1002/jgt.10118) for general off-diagonal bounds. The comparison intervals above are from the [ramsey-cells computation record](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md), [archive](https://doi.org/10.5281/zenodo.23196590). That record credits its upper bounds to published counting lemmas. This note makes no priority claim for the counting method.
* [Quantavane's November 2026 update](https://quantavane.com/exact-values/) gives results on $(3,12),(4,12),(3,13),(3,14)$. We excluded those targets and the entries already marked exact in the computation record. A [recent note on five values](https://hexagonmath.org/pdf/2612.04604v1#page=1) concerns diagonal and consecutive parameters. The repository issue searches found no additional solution for the eight pairs above. Searches are not exhaustive.
* OpenAI Codex derived the arguments and generated the certificates locally. Tested with Python 3.9.6. A second calculation checked all graphs by set intersections and all norms via determinants of $37I-4(P+P^{-1})$ for cyclic permutation matrices $P$. Both checks were by the same AI agent. External review is pending. [Search limits and failures](attempts/row12-sums.md).
