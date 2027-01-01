# Can four regular orbits decide the order-32 case?

**Plan, 1 January 2027 UTC.** For the [pair (5,14)](../row12.md), look for
a graph on 32 vertices with red codegrees at most four and blue
codegrees at most thirteen. Adapt the four-orbit structure found at
order 36. Use a group of order eight acting freely. Limit each search
to 120 CPU seconds, one process and at most 512 MiB. A valid
construction would require checking all 496 pairs without symmetry.
Failure would concern only this class.

## Why these tests cover the prescribed action

Suppose a vertex has red degree $d$. Let $X$ be the sum of blue degrees
over its red neighbors. Summing red codegrees with the root gives
$30d-X\le 4\cdot31$. The blue neighborhoods of those $d$ vertices
are subsets of the other 31 vertices with pairwise intersections at
most 13. Counting incidences and applying Cauchy–Schwarz gives
$X^2\le31(X+13d(d-1))$. At $d=14$, $X\ge296$ contradicts this
inequality. The difference $(30d-124)^2-31(30d-124+13d(d-1))$
is positive and increasing thereafter. Exchanging colors gives
$(30d-403)^2-31(30d-403+4d(d-1))>0$ at blue degree 22 and above.
Thus each red degree is in $[10,13]$.

Use the [four-orbit matrix test](../six15.md) with orbits of size
eight, and the cap $c(u,e)=\min(4,u-17-2e)$ from inclusion-exclusion.
Here $u$ is the degree sum and $e$ is one for a red pair and zero
otherwise. The internal counts need not be even. There are 48
labeled matrices and four up to permuting the orbits.

For each matrix and each group use vertices $(i,x)$ where $i$ denotes
the orbit and $x$ is a group element. Red neighbors of $(i,x)$
in orbit $j$ have coordinates $xS_{ij}$, with $S_{ji}=S_{ij}^{-1}$.
For each diagonal block take all inverse-closed sets omitting the
identity. In row zero we may normalize each off-diagonal set
independently under right translation in its target orbit. The action
by simultaneous left multiplication is preserved. The later rows are
unrestricted apart from sizes, symmetry and already chosen entries.
As each row is filled, test all relative multipliers against itself
and the earlier rows. A pair within one orbit with multiplier $g$
gives the same counts as $g^{-1}$ by exchanging the vertices.

The five group choices are cyclic, the product of cyclic groups of
orders four and two, elementary abelian, dihedral and quaternion.
The latter two use $r^x s^a$ with $r$ of order four,
$srs^{-1}=r^{-1}$ and $s^2$ either the identity or $r^2$.

## Outcome and reproduction

No case completes even three rows. See [four-eight.cpp](../four-eight.cpp)
and [output](../four-eight.txt). Each line after a group header is
the matrix in row-major order followed by surviving prefix counts
at depths one through four. From the Ramsey folder with Apple Clang
21.0.0 or another C++17 compiler supporting the population-count builtin,

    work=$(mktemp -d)
    c++ -std=c++17 -O3 four-eight.cpp -o "$work/four"
    for g in C8 C4C2 Q8 D8 E8
    do
        "$work/four" "$g"
    done > "$work/log"
    diff -u four-eight.txt "$work/log"

OpenAI Codex adapted the 36-vertex search. The failure does not
exclude actions with fixed points, smaller orbits, or no symmetries.

The next calculation asks whether a subgroup of order four can instead
act in eight regular orbits. The initial limit is 120 CPU seconds per
invocation with one worker and 512 MiB. The first test enumerates row
sizes up to simultaneous relabeling, followed by actual block choices
if the size enumeration is manageable.

## Eight orbits of size four

Neither group of order four works either. For each of $C_4$ and
$C_2^2$ use [eight-four.cpp](../eight-four.cpp). Repeat the degree
and row-sum tests above with eight blocks of size four. In detail,
write $x_{ij}$ for the red block sizes and $d_i$ for row sums.
The same-orbit test compares $\sum_t x_{it}(x_{it}-1)$ with

$$
 (3-x_{ii})c(2d_i,0)+x_{ii}c(2d_i,1).
$$

Across orbits $i,j$ compare $\sum_t x_{it}x_{jt}$ with
$(4-x_{ij})c(d_i+d_j,0)+x_{ij}c(d_i+d_j,1)$. The left sides are
the totals obtained by summing common red counts with one vertex
fixed. Each must be at most the corresponding right side.

Retain the row-major least array under simultaneous permutations of
the eight orbit labels. A necessary condition is that in each row,
columns strictly to the right of the diagonal and with identical
prefixes above that row be ordered by nondecreasing entry. Otherwise
a simultaneous swap of those two labels reduces the array and leaves
all earlier rows unchanged. The program applies this condition within
the consecutive classes of identical prefixes, and then tests all
$8!$ permutations on the surviving arrays. Both tests preserve the
same global minimum. There are 3,443 arrays before the second test
and 222 after it.

For each array the lift to sets uses only the independent translations
of blocks in the first row described above. Test common counts for
each relative shift by adding one target block at a time. These partial
counts can only increase. For a row's comparison with itself before
assigning the diagonal, use the larger cap for a blue pair. Once the
diagonal is filled use the actual edge color.

In [the output](../eight-four.txt) the number of surviving assignments
after four full rows is 11,346 for $C_4$ and 384 for $C_2^2$. None
survives the fifth. Reproduce from the Ramsey directory under the same
settings as above.

    work=$(mktemp -d)
    c++ -O3 -std=c++17 eight-four.cpp -o "$work/eight"
    (
      "$work/eight" C4
      "$work/eight" V4
    ) > "$work/log"
    diff -u eight-four.txt "$work/log"

## No vertex-transitive avoiding graph at order 32

Suppose the color-preserving group is transitive. A Sylow 2-subgroup
$P$ is transitive as well. Indeed choose one containing a Sylow
2-subgroup of a point stabilizer. The quotient of their orders is
the 2-part of the orbit size, hence 32. Every vertex has the same
red degree $d$. Counting ordered two-step paths in both colors gives
$d(d-1)\le31\cdot4$ and $(31-d)(30-d)\le31\cdot13$, forcing $d=11$.

Take a central involution $z$ of $P$. It fixes no vertex, since by
centrality one fixed vertex would give all of them. Its 16 pairs
are permuted transitively by $P$. Between two pairs the red edges
form the empty graph, a perfect matching, or all four edges. Form an
auxiliary graph on the 16 pairs by joining pairs of the matching type.

For a pair joined internally in red there are at most three common
red neighbors by the blue cap. This common count is even, so at most
two. With degree eleven this gives at least $11-1-2=8$ matching
neighbors. An internally blue pair has at most four common red
neighbors and at least $11-4=7$ matching neighbors. If the auxiliary
graph is disconnected it must consist of two complete graphs of
order eight. Each pair must then be internally blue with two full
red blocks across the components. Two pairs in the first component
therefore share a full red block in the second by pigeonhole.
Fix a vertex in the first of those pairs. Its summed red codegree
against both vertices of the second pair receives six from the six
other pairs of the first component, and four from the shared full
block. This exceeds $2\cdot4$. Thus the auxiliary graph is connected.

Any element of $P$ preserving each pair as a set either swaps both
ends of every matching block or neither. Connectivity makes the
kernel of the action on the pairs exactly $\langle z\rangle$.
The induced transitive 2-group on 16 pairs has a central involution,
again without fixed points. Lift it to $t\in P$. Then $t^2$ is
either the identity or $z$. Thus $\langle z,t\rangle$ has order
four, and acts freely since $t$ and $zt$ both move every pair
and $z$ fixes no vertex. Its orbits contradict the eight-orbit
computation. This rules out transitivity, leaving graphs with more
than one vertex orbit, including asymmetric graphs.
