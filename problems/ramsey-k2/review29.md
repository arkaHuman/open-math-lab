# Second checks of the orders 29 and 35

**Scope, 1 January 2027 UTC.** I reviewed the [order-29 argument](order29.md)
and its [exceptional-degree reduction](row12-exception.md), and the
[order-35 trace proof](row12.md#trace-parity-at-order-35-for-614).
I found no mathematical gap. The independent arithmetic below tests
$R(K_{2,5},K_{2,12})=29$ and $R(K_{2,6},K_{2,14})=35$. Both are
candidate results. This is a second OpenAI Codex calculation, with no
formal verification or external peer review.

Run `python3 -B review29.py` in this directory. [The checker](review29.py)
uses Python 3.9+ and the standard library. It imports no other project
code. All tests below passed with Python 3.9.6. An optional argument is
the path to the [original list of 378 edges](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/witnesses/witness_k2x12k2x5_n28_semireg7.txt).
I tested the optional check too.

## Lower bounds

For order 28 I derived the ten upper-triangular sets of differences
directly from color 2 of the source above, rather than using the four
row masks. The resulting 140 red edges and 238 blue edges agree
entry by entry with that source. For order 34, for each color class
$S$ of sums in the [local construction](row12.py), count ordered
differences $s-s'$ of distinct elements of $S$. Rows with the diagonal
retained are translates, so the largest multiplicities, 5 and 13,
bound the codegrees even before dropping loops.

The checker also generates both loopless graphs, then counts length-two
paths by middle vertex. At orders 28 and 34 the maxima over all 378 and
561 pairs are respectively $(4,11)$ and $(5,13)$.

## Cut and degree checks

For red degree $d$ the incident weights sum to
$a(N-1-d)+bd-d(N-1-d)$, since across the neighborhood cut each edge
is counted exactly once. For red pairs the lower bound on the weight
is $d_u+d_v-N-a+b$. This also gives the blue bound by interchanging
colors. The checker tests the degree inequalities at every integer
degree in both colors. Packing gives the bounds 7 and 5 for the numbers
of exceptional highs and lows at 29, and 9 and 6 at 35.

At 29 the exclusions of degrees beyond $9,12$ use $5\cdot289>23\cdot61$
and the bound of seven highs. With $M=11I-L$, the diagonal of $M^2$
is $d+(11-d)^2=9+S(d)$. Off the diagonal one gets $4-w_{uv}$.
The identity $MQM=5Q+Q^2$ holds equally for $J-M$, since both
cross terms with $J$ vanish. At an exception the relevant column is
$\mathbf1_U-e_u$, with $u$ outside $U$. Its energy is the cut plus
$2W_u+4$, giving the lower bound $28+2D_u$ on the cut.
For a high, bounding by the weighted degrees in $U$ gives at least
two red low neighbors. For a low, bounding on the opposite side counts
the vertex itself among $l-b$ lows. This is needed for $z\ge4-l+2b$.

Each red high neighbor of a low uses another low, and the two
lows must form a blue pair. There are at most two such common highs
per pair, hence $z\le2b$. With four lows equality saturates every
blue pair, the red low graph is a matching and the blue 4-cycle
would need eight highs. With five lows the incidence bound fails
at 86 and every larger possible total, forcing a blue 5-cycle.
The one common red low on every blue pair then gives $z\le b=2$,
contradicting $z\ge3$.

## Order 29 after the degree reduction

All weighted degrees are two. The kernel of $Q$ consists of vectors
constant on the cycles. The restriction of $M$ to the rational
subspace of this kernel perpendicular to $\mathbf1$ squares to
$5I$, so its dimension is even. The checker builds partitions
iteratively, then adds the feasible pairs of row count and second
moment one block at a time. It finds 424 partitions with an odd
number of parts of size at least two and precisely the four survivors
in [the proof](order29.md). This step only uses necessary conditions.

The shift formula does not assume that $P$ commutes with $M$.
Only $P^h+P^{-h}$ must commute, which follows by recurrence from
$W=P+P^{-1}$. The two diagonal contributions after symmetrizing
are equal. For the partition $(4,5,20)$, the length-four row has
counts $(1,0,10)$. Its overlap of 11 at shift four implies exact
invariance. Shift one must therefore give a multiple of five on
the long cycle and zero elsewhere, contradicting the required three.

### Two prime fields replace the 29-cycle search

Put $f(X)=\sum_{i\in S} X^i$ for an 11-subset of the 29-cycle.
For a root $z$ of order 29 the shift formula implies

$$
 f(z)f(z^{-1})=7-z-z^{-1}
$$

because the sum of the powers of $z$ vanishes. The following prime
fields each contain two inverse elements of order 29 with sum 7.

| Prime | Roots |
|---:|---:|
| 19489 | 5928, 13568 |
| 514229 | 135037, 379199 |

Thus $f$ must vanish at one root in each field. For each of the four
choices the checker splits the exponents into $0,\ldots,13$ and
$14,\ldots,28$. It forms the triples consisting of subset size and
the two sums in the fields on each side. No two triples add to
$(11,0,0)$. This checks $2^{14}+2^{15}$ subsets per choice.
Trial division and modular exponentiation verify the prime and root
claims. No completeness of a search for such primes is needed.

### Only 64 lifts on the 18-cycle

For the row of counts $(1,4,6)$ let $C(h)$ be the overlap on the
18-cycle alone. Shift nine already gets all four overlaps from
the 9-cycle. The last six entries therefore occupy distinct
antipodal pairs. When subtracting shift $h+9$ from shift $h$,
the 9-cycle cancels and the singleton on the 2-cycle contributes
$(-1)^h$. The required differences $C(h)-C(h+9)$ for $h=1,2,3,4$
are consequently $(0,-1,1,-1)$.

Let $T$ be the three unused residues modulo nine. Then
$C(h)+C(h+9)=3+|T\cap(T+h)|$ by taking complements in nine residues.
Reducing the four differences modulo two leaves exactly the nine
translates of $\{0,1,5\}$ among all 84 triples. Rotation preserves
the differences. With that triple fixed none of the $2^6$ antipodal
choices satisfies all four equalities.

### Reduction on the three 6-cycles

The row and transposed column conditions force the counts into
the three 3-cycles to be $1,1,2$ in some order and into the three
6-cycles to be $1,2,3$. Shift three exhausts its four overlaps on
the 3-cycles. Hence no row selects an antipodal pair on a 6-cycle.

The integral eigenlattice for $Wv=v$ is preserved by $M$. On each
6-cycle its coordinates are $(a,b,b-a,-a,-b,a-b)$, so reducing the
lattice modulo two is injective into the ambient binary space by
reading the first two coordinates on each cycle. The proof uses
this subspace, with no assumption about the dimension of the full
eigenspace in characteristic two. On it $M^2=6I$ reduces to zero.
A row of count three hits every antipodal pair and gives zero on
the reduced plane. For count one or two, a nonzero input vanishes
on exactly one antipodal pair. Some row uses a zero column by the
constant positive column count. With count two its other column
must have a one. With count one a row using any one column gives
a one. Thus each of these blocks acts invertibly.

The single zero block position in each block row gives a symmetric
permutation matrix of zero positions. For distinct $i,j$ the blocked
product in position $(i,j)$ thus loses two distinct intermediate
indices. Its only remaining summand is invertible, impossible.

## Order 35 via modular tests for nonsquare norms

Here $M=13I-L$ gives $M^2+M=7I+5J+Q$, including the diagonal
$d+(13-d)^2+(13-d)=12+S(d)$. All degrees lie in $12,13,14$ by the
packing bounds above. The weighted degrees are one and two, with
at most 15 of degree two. Thus paths have order at most 17 and
cycles at most 15, including a double edge. Their Laplacian spectra
are obtained from the cosine vectors on paths and characters on
cycles, including eigenvalues 0 and 4 on the double edge. All
eigenvalues are $\lambda=2-\zeta-\zeta^{-1}$ with root order
$m\le34$.

For every $1\le m\le34$, the checker finds a prime $p\le1103$ with
$m\mid p-1$ and a residue $z$ of exact order $m$. It multiplies
$37-4(z^j+z^{-j})$ over distinct inverse pairs of primitive powers
and checks that the product is absent from the squares modulo $p$.
This is the reduction of the integer norm of $29+4\lambda$ from
$\mathbb Q(\lambda)$, since substituting $z$ for $\zeta$ defines
a map on $\mathbb Z[\zeta]$ to the prime field. Indeed $z$ is a
root of the cyclotomic polynomial by its order and $p\nmid m$.
Two powers have the same sum with their inverses only if they
agree up to inversion, by the quadratic with those roots. Orders
one and two contribute one factor each. A square in the number
field would have rational square norm, necessarily an integer
square because the norm is integral.

On each eigenspace perpendicular to the all-ones vector, a basis
over $\mathbb Q(\lambda)$ is obtained by linear equations over that
field. The two roots of $X^2+X-7-\lambda$ therefore have equal
multiplicity. This includes the zero eigenspace after removing the
constant direction. The trace is $13-34/2=-4$, whereas
$35\cdot13-\sum d_u$ is odd. This verifies the contradiction.

## Literature check

On 1 January 2027 UTC I rechecked [Table IVc in revision 18](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=22),
the [ramsey-cells table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md)
and [Quantavane's update](https://quantavane.com/exact-values/).
Their ranges or scope agree with the source discussion in
[row12.md](row12.md). The last two sources list the prior intervals
and four other cells closed since then. The original off-diagonal
bound is discussed by [Lortz and Mengersen](https://doi.org/10.1002/jgt.10118).
A [recent report on five values](https://nthresearch.org/blog/five-exact-ramsey-numbers/)
concerns diagonal and consecutive parameters. Web and public GitHub
issue searches by both parameter pairs, including
[5 and 12](https://github.com/search?q=%22K2%2C12%22+%22K2%2C5%22+Ramsey&type=issues)
and [6 and 14](https://github.com/search?q=%22K2%2C14%22+%22K2%2C6%22+Ramsey&type=issues),
did not identify an earlier proof of either full equality. This limited
search cannot establish priority. The order-28 coloring is prior work.
