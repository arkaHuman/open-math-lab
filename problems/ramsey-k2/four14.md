# A candidate exact value for the pair (4,14)

**1 January 2027.** We obtain $R(K_{2,4},K_{2,14})=30$ in the ordinary complete host. The [ramsey-cells table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) reports 29–30 and attributes the upper bound to Lortz and Mengersen's counting lemmas. We supply a 29-vertex coloring and include a short proof of the upper bound for completeness.

## Lower bound

Use the 29 integers in [four14.py](four14.py). Number the vertices from 0 to 28. For distinct vertices $i,j$, color the pair red if bit $j$ of integer $i$ is set, numbering from the least significant bit. All other pairs are blue. Run `python3 -B four14.py`. It checks that these rows have zero diagonal and are symmetric. It then counts the common neighbors of each color by testing all other vertices for each of the 406 pairs.

| Common red | Common blue | Pairs |
|---:|---:|---:|
| 1 | 12 | 24 |
| 1 | 13 | 24 |
| 2 | 11 | 12 |
| 2 | 12 | 6 |
| 2 | 13 | 84 |
| 3 | 12 | 208 |
| 3 | 13 | 48 |

A red $K_{2,4}$ would require four common red neighbors of some pair. A blue $K_{2,14}$ would require fourteen common blue neighbors. Neither occurs. This proves the lower bound without relying on the search code.

## Upper bound

Suppose a coloring at order 30 avoids both graphs. Write $d_i$ for red degree, and $r_{ij},b_{ij}$ for the red and blue common neighbor counts. Give each red edge weight $13-b_{ij}$ and each blue edge weight $3-r_{ij}$. They are nonnegative. At degree $d$, the weight sum is

$$
S(d)=13d+3(29-d)-d(29-d)=d^2-19d+87<(d-8)(d-11).
$$

The subtracted common neighbor counts count each edge between the two color neighborhoods once. Since $S(d)\ge0$, every vertex is low ($d\le7$) or high ($d\ge12$).

On a red edge $b_{ij}=30-d_i-d_j+r_{ij}$, so its weight is at least $d_i+d_j-20$. On a blue edge $b_{ij}=28-d_i-d_j+r_{ij}$, so its weight is at least $18-d_i-d_j$.

* At a low vertex of degree $d$, each blue edge to another low costs at least $11-d$. There are fewer than $8-d$ such edges. Counting itself and at most $d$ red neighbors, there are at most eight lows.
* At a high vertex of degree $d$, each red edge to another high costs at least $d-8$. There are fewer than $d-11$ such edges, so at least twelve red neighbors are low.

Thus a high vertex forces low vertices but contradicts their maximum possible count. All vertices being low is also impossible.

## How the coloring was found

The search chose a root of red degree eight and assumed its eight neighbors all have degree nine. This was a construction choice. The winning graph has three vertices of degree eight and twenty-six of degree nine.

Its root is vertex 28. On the neighborhood $S=\{0,\ldots,7\}$ the red edges form the matching $(0,1),(2,3),(4,5),(6,7)$. Each of the twenty exterior vertices gives the set of its red neighbors in $S$, of size at most three. These sets have 56 incidences, since each member of $S$ has seven red neighbors outside $S$ and the root. They use at least $2\cdot56-3\cdot20=52$ pairs counted with multiplicity by $\binom{k}{2}\ge2k-3$.

Every pair in $S$ already shares the root, so occurs in at most two exterior sets. A matched pair shares at most two red neighbors in total by the blue cap and its two degrees of nine. The exterior pair budget is therefore $2\cdot28-4=52$. Equality forces sixteen triples and four pairs. Each member of $S$ belongs to exactly one of those four pairs, since its seven exterior incidences supply exactly $2\cdot7-1=13$ pair occurrences. This yields another perfect matching.

Enumerate the second matching, then decompose the remaining pair multiplicities into triples. For each exterior vertex try lists of exterior neighbors of the desired sizes. Reject rows violating either codegree bound against $S$. Combine rows subject to symmetry and the two codegree bounds between exterior vertices. One successful assignment gives the certificate above. No exhaustive negative search is needed.

## Status

The [survey, revision 18, Table IVc](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=22) ends at row 11. For the later rows see [ramsey-cells](https://doi.org/10.5281/zenodo.23196590) and [Quantavane's November 2026 update](https://quantavane.com/exact-values/), which reports other pairs. Status checked 2027-01-01. OpenAI Codex generated this coloring with a local C++17 search and checked it using Python 3.9.6 by set intersections and separately by the direct loop in the linked checker. External review is pending. No priority claim is made.
