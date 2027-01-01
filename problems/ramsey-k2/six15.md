# Four affine planes give a 36-vertex coloring for (6,15)

**Candidate theorem, 1 January 2027 UTC.** The ordinary Ramsey number for the two complete bipartite graphs satisfies

$$
                         R(K_{2,6},K_{2,15})=37 .
$$

The [ramsey-cells table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) reports 35–37. It attributes the upper endpoint to evaluation of the counting lemmas of [Lortz and Mengersen](https://doi.org/10.1002/jgt.10118). The construction below attains that endpoint. Both bounds have short proofs that require no computer search.

An avoiding coloring must give each distinct pair of vertices at most five common red neighbors and at most fourteen common blue neighbors. These conditions are also sufficient. The color of the pair itself is unrestricted because the copies need only be subgraphs.

## Lower bound

Take four copies of the affine plane $F=\mathbb F_3^2$, with vertices $(i,x)$ for $0\le i<4$ and $x\in F$. Denote its four directions, viewed as subspaces, by

$$
 U=\langle(1,0)\rangle,\quad V=\langle(0,1)\rangle,\quad
 D=\langle(1,1)\rangle,\quad E=\langle(1,2)\rangle .
$$

Within copy $i$ join two distinct points by a red edge if their difference lies in one of the two directions in $L_i$, where

$$
       L_0=\{U,V\},\quad L_1=\{V,E\},\quad
       L_2=\{U,D\},\quad L_3=\{D,E\}.
$$

Between copies $i,j$ join two points by a red edge if their difference lies in the direction $H_{ij}$ in this table. A zero difference is allowed between copies.

| Pair of copies | $H_{ij}$ |
|---|---|
| $01,23$ | $U$ |
| $02,13$ | $V$ |
| $03,12$ | $E$ |

Color the remaining edges blue. Two properties of the table are essential. The three directions from any copy to the other three are all different. For any two copies, $H_{ij}$ belongs to exactly one of $L_i,L_j$.

Every vertex has four red neighbors in its own copy and three in each other copy, hence red degree thirteen. Let $r$ be a pair's common red count. If the pair is red its common blue count is $36-26+r=10+r$. If blue the count is $34-26+r=8+r$. Thus it suffices to show $r\le4$ on red pairs and $r\le5$ on blue pairs.

**Within one copy.** Use the two directions in $L_i$ as coordinate axes. Internal red edges join points in the same row or column. A red pair has one internal common red neighbor, the remaining point of its line. A blue pair has two, the other corners of its rectangle. In each other copy the two red neighborhoods are parallel lines of three points. They coincide precisely when the difference between the given points lies in the direction of that copy's connection. Otherwise the lines are disjoint. Since all three directions are different, the external contribution is at most three. This gives both bounds.

**Between two copies.** In each of the two remaining copies, the pair's red neighborhoods are lines in distinct directions. They meet in exactly one point. In the pair's own two copies one must intersect a line parallel to $H_{ij}$ with the two internal lines through the given point, omitting that point.

* For a red pair the parallel line passes through the given point in each copy. In the copy where $H_{ij}$ is internal it contributes two neighbors. In the other copy it contributes zero.
* For a blue pair that parallel line misses the given point in each copy. Where $H_{ij}$ is internal it misses one internal line and meets the other once. In the other copy it meets both internal lines in distinct points.

Consequently $r=4$ on red pairs and $r=5$ on blue pairs between copies. This proves the lower bound.

## Upper bound

For completeness, specialize the [degree-gap argument](row12.md) to 37 vertices. Suppose an avoiding coloring exists. Give a red pair weight fourteen minus its common blue count, and a blue pair weight five minus its common red count. All weights are nonnegative integers.

At a vertex with red degree $d$, the sum of incident weights is

$$
   S(d)=14d+5(36-d)-d(36-d)
       =(d-12)(d-15)<(d-13)(d-14).
$$

Indeed the subtracted common-neighbor counts cover each edge between the two color neighborhoods once. Thus each vertex has low degree at most twelve or high degree at least fifteen. By inclusion-exclusion a red pair of degrees $d,e$ has weight at least $d+e-28$, since its common blue count equals $37-d-e$ plus its common red count. A blue pair has weight at least $26-d-e$ by the analogous formula with $35$ in place of $37$.

At a low vertex each blue edge to another low costs at least $14-d$, giving fewer than $13-d$ such edges. Counting the vertex itself and at most $d$ red neighbors shows there are at most thirteen lows. At a high vertex each red edge to another high costs at least $d-13$, giving fewer than $d-14$ such edges. There must then be at least fifteen red neighbors of low degree. This contradicts the low bound, and the all-low case is impossible too.

## Reproduction and provenance

Run `python3 -B six15.py` in this directory. The [checker](six15.py) constructs the four planes directly, verifies the degree and both common-neighbor limits and compares the graph with the output of the optional search. The [recorded output](six15.txt) counts all 630 pairs.

| Pair color | Common red | Common blue | Number of pairs |
|---|---:|---:|---:|
| Blue | 2 | 10 | 18 |
| Blue | 5 | 13 | 378 |
| Red | 1 | 11 | 18 |
| Red | 4 | 14 | 216 |

The discovery search imposed a group acting regularly on each of four orbits of size nine. The choices were the cyclic group of order nine and the additive group of $F$. For a short filter on the block sizes, let $q_{ij}$ be the number of red neighbors in copy $j$ of a point in copy $i$, and put $d_i=\sum_j q_{ij}$. The matrix is symmetric. Each diagonal size is even since the internal nonzero differences come in opposite pairs. Write

$$
       c(u,e)=\min(5,u-20-2e).
$$

The common red count of distinct vertices of degree sum $u$ is at most $c(u,e)$ when their red adjacency indicator is $e$. This is exactly the pair of required caps at order 36. For a fixed point in copy $i$, summing common red counts over the other eight in that copy yields $\sum_k q_{ik}(q_{ik}-1)$. Across copy $j\ne i$ it yields $\sum_k q_{ik} q_{jk}$. Upper-bound each sum by adding the corresponding $c$ values with $q_{ij}$ red pairs. These tests leave seven matrices up to reordering the four copies. For each matrix enumerate allowable difference sets, using translations to normalize the three blocks of the first row. The search stops at its first solution. The theorem needs only the positive certificate.

To reproduce the [search](six15-search.cpp), with a budget of one process for at most 120 seconds per invocation, run

    work=$(mktemp -d)
    clang++ -O3 -std=c++17 six15-search.cpp -o "$work/orbits"
    "$work/orbits" C3xC3

The final rows of the output are

    FOUND
    78 7 73 84
    7 232 84 73
    73 266 278 7
    266 73 7 432

Bit $x+3y$ represents difference $(x,y)$ modulo three. To identify the geometric construction with the search output, send geometric coordinate $(x,y)$ to search coordinate $(x,y+2)$ in copies 2 and 3, keeping the other coordinates unchanged. The checker compares all entries after this change of origins. Tested with Python 3.9.6 and Apple Clang 21.0.0, without randomness.

The earlier [35-vertex coloring](row12.md) supplied a lower bound of 36. The [survey](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=22) stops Table IVc at 11. [Quantavane's update](https://quantavane.com/exact-values/) covers other parameter pairs. Searches of the public results above and by parameter on 1 January 2027 UTC did not identify an earlier exact value for this pair. This limited check cannot rule out prior constructions or consequences of other results. OpenAI Codex agents developed the construction, proof and checker. Independent review is pending.
