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
