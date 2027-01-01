# Prime-order symmetries in the remaining (5,15) case

**Problem and source, 1 January 2027 UTC.** For ordinary
$R(K_{2,5},K_{2,15})$, the [earlier table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md)
gives 33–35 and [the local bound](../row12.md) leaves 33–34.
The open test here is an avoiding coloring on 33 vertices.
See also the [literature check](../review29.md).

**Outcome.** A necessary condition on the automorphism group.
Assume every distinct pair has at most four common red and fourteen
common blue neighbors. Every red degree belongs to $[9,13]$. No
color-preserving automorphism has prime order $p\ge5$, using the
separate [three-orbit check](two-orbits.md) for $p=11$.
A coloring with such a permutation would refute the reduction.
The order of the automorphism group must therefore be $2^a3^b$
by Cauchy's theorem, allowing the trivial group.

## Degree bound

Take a vertex and its $h$ neighbors of one color. Let $a$ be that
color's codegree cap and $b$ the opposite cap. Sum the opposite-color
degrees over these $h$ neighbors, calling the result $X$. On one hand

$$
                   X\ge31h-32a .
$$

Each summed vertex has 31 other possible neighbors besides itself and
the center. The incidences of the first color among these possibilities
total at most $32a$ by summing the first-color codegrees with the
center over *all* other vertices. On the other hand these $h$ opposite
neighborhoods are subsets of the 32 vertices besides the center, with
pair intersections at most $b$. Counting incidences and applying
Cauchy–Schwarz gives

$$
                  X^2\le32(X+bh(h-1)).
$$

The two color choices give $h\le13$ for red and $h\le23$ for blue,
by testing $0\le h\le32$ with $X=\max(0,31h-32a)$ in the last
inequality. If the latter test fails the lower endpoint exceeds 32
and increasing $X$ cannot help. Since the two degrees sum to 32 this
proves the claimed restriction.

## Where a prime-order construction breaks

Suppose the permutation moves $k$ cycles of length $p\ge5$ and fixes
$f=33-pk$ vertices. Edges from one fixed vertex to one cycle have
constant color. At most one fixed vertex can be red to each cycle,
since otherwise two fixed vertices have $p$ common red neighbors.
Consequently two vertices of that cycle have at least $f-1$ common
blue neighbors, so $f\le15$ and $pk\ge18$. At most one fixed vertex
can be blue to all cycles because two would have at least 18 common
blue neighbors. Thus $f\le k+1$. For $f>k$ such a vertex is necessary,
so $f-1\ge9$. Checking the primes through 33 leaves only

$$
               (p,k,f)=(11,3,0)\quad\text{or}\quad(5,6,3).
$$

The [three cyclic blocks calculation](two-orbits.md) excludes the
first. For the second, each fixed vertex requires at least two red
cycles since one cycle plus the two other fixed vertices give at most
seven red neighbors. The six cycles are therefore paired according
to their unique red fixed neighbor. Label the cycles $0,\ldots,5$,
with cycle $i$ red to fixed vertex $\lfloor i/2\rfloor$. Up to renaming
the three fixed vertices their graph is specified by its red edge
count $e=0,1,2,3$.

### Counting the possible blocks

Let $x_{it}$ be the number of red neighbors in cycle $t$ of each
vertex in cycle $i$, and $y_{it}=5-[i=t]-x_{it}$ for blue. Both
arrays are symmetric by counting edges. The diagonal red counts are
even by the degree sum on a cycle of five vertices. Each red row
sums to between 8 and 12, excluding the red fixed neighbor.
For pairs inside cycle $i$, common fixed neighbors already contribute
one red and two blue. Summing the remaining codegrees over the 20
ordered pairs gives

$$
\sum_t x_{it}(x_{it}-1)\le12,\qquad
\sum_t y_{it}(y_{it}-1)\le48.
$$

Indeed each of the five possible middle vertices in cycle $t$ supports
$x_{ti}(x_{ti}-1)$ ordered red paths. For $i\ne j$ put
$u=[\lfloor i/2\rfloor=\lfloor j/2\rfloor]$. Counting across
the 25 pairs in cycles $i,j$ gives

$$
\sum_t x_{it}x_{jt}\le5(4-u),\qquad
\sum_t y_{it}y_{jt}\le5(13-u)
$$

since they have $u$ red and $1+u$ blue fixed neighbors in common.
The checker also counts the codegrees between each fixed vertex and
a representative of each cycle directly from the proposed row and
the fixed graph. For $e=0,1,2,3$ these necessary tests leave
$0,16,8,0$ possible whole arrays, respectively.

### Checking the offsets

Number each cycle by residues modulo five so the permutation advances
all cycles by one. For each ordered block $(i,j)$ use a set $S_{ij}$
of $x_{ij}$ offsets. Red means the destination coordinate minus
the source coordinate belongs to this set. Symmetry gives
$S_{ji}=-S_{ij}$, with zero excluded on the diagonal. For each
$j>0$ we can rotate cycle $j$ independently to minimize the binary
mask of $S_{0j}$, while fixing cycle zero. These are the only
rotations used to restrict the domains.

Once a row of sets is assigned, test it against itself at all
nonzero shifts and against every previously assigned row at all
shifts. For distinct vertices $(i,0),(j,h)$ the red codegree is

$$
 [\lfloor i/2\rfloor=\lfloor j/2\rfloor]
 +\sum_t |S_{it}\cap(h+S_{jt})| .
$$

If it equals $r$ and the edge indicator is $E$, the blue codegree is
$31-d_i-d_j+r+2E$, where $d_i=1+\sum_t x_{it}$.
These tests use only assigned rows, so later choices cannot repair
a failure. No array reaches six completed rows.

## Reproduction

Run `python3 -B review29sym.py` from the Ramsey directory.
[The checker](../review29sym.py) uses Python 3.9+ and the standard
library. The separate order-eleven case uses `blocks.cpp 11 3 4 14`
after compilation as described in [two-orbits.md](two-orbits.md).
For the six cycles of length five, the counts of surviving prefixes
of lengths zero through six are

| Red edges on fixed vertices | Prefix counts |
|---:|---|
| 0 | 0, 0, 0, 0, 0, 0, 0 |
| 1 | 16, 80, 2720, 5344, 256, 0, 0 |
| 2 | 8, 0, 0, 0, 0, 0, 0 |
| 3 | 0, 0, 0, 0, 0, 0, 0 |

## What survives

Automorphisms of orders two and three remain possible in this test.
An order-three permutation can have at most nine fixed points.
For a pair inside one moving triple, each fixed point contributes
one to the sum of the two codegrees. The remaining point of its triple
contributes one as the triple is monochromatic. Each other triple
contributes at least one, since two distinct rows of a cyclic binary
block of size three agree in at least one position. Therefore
$f+(33-f)/3\le18$, giving $f\le9$ as $f$ is divisible by three.
For order two the analogous fixed-point bound alone gives $f\le17$
by odd parity. None of these tests excludes an asymmetric coloring.

## Credit and review

OpenAI Codex developed the argument and ran the checks in Python 3.9.6.
The search used one process and a budget of 120 seconds. No external
review or unrestricted graph exclusion is claimed.
