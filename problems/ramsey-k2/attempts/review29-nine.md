# Excluding symmetry groups of order nine at 33 vertices

**Problem and source, 1 January 2027 UTC.** The [earlier table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md)
and [counting bounds](../row12.md) leave $R(K_{2,5},K_{2,15})$ at
33 or 34. Can a coloring on 33 vertices avoiding both targets admit
a color-preserving group of order nine?

**Outcome.** The proposed construction fails for both groups of order
nine, including actions with unequal orbit sizes. In conjunction with
[the prime-order tests](review29-symmetry.md), this would force the
order of the full automorphism group to have the form $2^a$ or
$3\cdot 2^a$. Indeed a finite group whose order is divisible by nine
has a subgroup of order nine by the Sylow theorems and the subgroup
orders of finite prime-power groups.

## Reducing the orbit sizes

Write $k,l,f$ for the numbers of orbits of sizes nine, three and one.
The group is cyclic or $C_3\times C_3$, hence abelian. Each large orbit
is regular. Each triple is acted on by a quotient of order three.
Group the triples by their kernels and let $l_i$ be the number with
kernel $i$. There are four possible kernels for $C_3\times C_3$ and
one for the cyclic group.

By the [fixed-point bound](review29-symmetry.md#what-survives),
every element of order three fixes at most nine points. Thus $f\le9$
and $f+3l_i\le9$ by taking a generator of kernel $i$.
If $l_i>0$, take two points of one triple with this kernel. Their
common red and blue counts sum to at most 18. They get one common
neighbor per fixed point, one inside their own monochromatic triple,
and at least one from each other triple with the same kernel, as two
translates of a coloring of three points agree somewhere. A triple
with different kernel gives all three points, since the action on
the product of the two triples is transitive. Each large orbit gives
at least three points. On it, each row from the chosen triple is
constant on the three cosets of its kernel, and the two rows are
translates. Hence

$$
   18\ge f+l_i+3(l-l_i)+3k=33-6k-2l_i.
$$

In particular $k\ge2$, since $l_i\le3$ and $l=0$ already forces
$k=3$. With $k=2$, each positive $l_i$ is at least two. The only
possibilities are $f=0$ with classes of sizes two and three, or
$f=3$ with two classes of size two. Both require $C_3\times C_3$.
With $k=3$ there are six vertices outside the regular orbits. They
cannot all be fixed, since each would need a red regular orbit by
the [degree lower bound of nine](review29-symmetry.md#degree-bound),
and no two could share one. This leaves a triple plus three fixed
vertices, or two triples.

## Testing row counts

Let orbit $i$ have size $q_i$ and put $x_{ij}$ equal to the number
of red neighbors each of its vertices has in orbit $j$. This is
constant by transitivity. Then $q_i x_{ij}=q_j x_{ji}$ and the
diagonal entries are even by the degree sum within an odd orbit.
Red row sums are between nine and thirteen. For distinct triple
kernels the corresponding block is constant. For each red row and
each pair of distinct rows we require

$$
   \sum_t x_{it}(x_{ti}-1)\le4(q_i-1),\qquad
   \sum_t x_{it}x_{tj}\le4q_j\quad (i\ne j).
$$

These count two-step red walks from one vertex to its own orbit
except itself, or to another orbit, respectively. The same tests
apply to $y_{ij}=q_j-[i=j]-x_{ij}$ with cap 14. The [Python
enumeration](../review29nine.py) builds one row at a time and uses
the transpose relation to evaluate these conditions. Its second test
is written with $i,j$ interchanged. For two triples and three large
orbits it omits the constant-block condition at this stage, retaining
a superset for the different-kernel case.

| Orbit sizes | Count arrays | Representatives |
|---|---:|---:|
| $1^3,3,9^3$ | 0 | 0 |
| $3^2,9^3$ | 336 | 47 |
| $1^3,3^4,9^2$ | 0 | 0 |
| $3^5,9^2$ | 540 | 55 |

Here exponents count orbits. We permit permutations of the regular
orbits, permutations of triples sharing a kernel and, for two triples,
their interchange. In the distinct-kernel case this last interchange
is realized by also exchanging the coordinate directions of the group.

## Testing each remaining action

[The C++17 search](../review29nine.cpp) puts regular orbits first.
Label their points by group elements, identifying $x\in\{0,\ldots,8\}$
with either the residue $x$ modulo nine or the vector
$(x\bmod 3,\lfloor x/3\rfloor)$. Label triples by residues modulo
three. In the cyclic case the quotient is reduction modulo three.
In the vector case choose coordinates so the one or two quotient
maps are the first and, if needed, second coordinate projections.
Distinct kernels give independent linear forms and the labeling of
each triple can absorb a sign.

For each block on or above the diagonal select the red neighbor set
of the source point zero, with size fixed by its array entry. A
regular source row at $x$ is the translate by $x$ on regular targets
and by its image on triples. Between triples with the same kernel
translate by the source coordinate. For distinct kernels allow only
empty or full sets. Diagonal sets omit zero and are inverse closed.
Below the diagonal fill by transposition. In the first block row only,
independent translations of the target orbits normalize each
off-diagonal set to its least binary mask. These translations commute
with the group action, so they are simultaneous legal relabelings.

After assigning a block row, count common neighbors of its first
vertex with all distinct vertices of the completed orbits, in both
colors. The total adjacency rows of all these vertices are already
fixed. Every pair with one endpoint in the new orbit and the other
in a completed orbit can be moved to a tested pair by the group.
A count above either cap therefore rejects that branch permanently.

## Reproduction

From the Ramsey directory, with Python 3.9+ and a C++17 compiler
supporting `__builtin_popcount` and `__builtin_popcountll`, run

    work=$(mktemp -d)
    clang++ -std=c++17 -O3 review29nine.cpp -o "$work/lift"
    python3 -B review29nine.py > "$work/counts"
    "$work/lift" < "$work/counts"

The first column is the action, then the number of arrays tested
and counts of surviving prefixes after each block row.

    0 47 2448 654 0 0 0
    1 47 2424 600 0 0 0
    2 47 2798 13250 0 0 0
    3 55 252 0 0 0 0 0 0

Action 0 is cyclic. Actions 1 and 2 use three regular vector orbits
and two triples, with equal and distinct kernels respectively. Action
3 has two regular vector orbits, two triples for the first coordinate
and three for the second. None gives a full coloring.

## What survives

This leaves possible colorings with trivial automorphism group and
with smaller symmetry groups, including a single order-three action.
The interval 33–34 does not change.

## Credit and review

OpenAI Codex developed the argument and ran the finite checks with
Python 3.9.6 and Apple Clang 21.0.0. Each search used a single process
with a 120-second budget. Independent review is pending.
