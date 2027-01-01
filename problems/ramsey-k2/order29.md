# A candidate proof of $R(K_{2,5}, K_{2,12})=29$

The [ramsey-cells listing](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2-rows-12-15) gives 29–30. Its [28-vertex witness](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/witnesses/witness_k2x12k2x5_n28_semireg7.txt) gives the lower bound. We take color 2 as red and encode the first rows of its four 7-cycles as masks in [order29.py](order29.py). All 378 pairs have at most four common red and eleven common blue neighbors.

For the upper bound suppose a coloring on 29 vertices obeys these same caps. The [degree reduction](row12-exception.md) shows every red degree is 10 or 11. The rest of this note excludes this last possibility. The largest finite search concerns one subset of a 29-element cycle.

## Four possible partitions

Retain the notation of the degree reduction. The symmetric matrix $M=A+\operatorname{diag}(11-d_u)$ is now binary with row sum 11. Every vertex has weighted degree two, so the weighted graph is a disjoint union of cycles, including doubled edges as cycles of length two. Write $P$ for simultaneous one-step rotation and $W=P+P^{-1}$ for weighted adjacency. Then

$$
M^2=5I+4J+Q=7I+4J-W.
$$

Thus $M$ commutes with $W$. It preserves the kernel of $Q$, the space of vectors constant on each cycle. If there are $c$ cycles, its restriction to the subspace of that kernel perpendicular to the all-ones vector squares to $5I$. This subspace has a rational basis. The roots of $X^2-5$ must occur with equal multiplicity, so $c-1$ is even.

Let the cycle sizes be $q_1,\ldots,q_c$. Fix a cycle of length $t$. Each of its rows has the same number $x_j$ of ones in the columns of cycle $j$, by applying $M$ to the indicator of that cycle. Similarly the columns have $t x_j/q_j$ ones in those $t$ rows. Thus

$$
0\le x_j\le q_j,\qquad q_j\mid t x_j,\qquad
\sum_j x_j=11,\qquad \sum_j t x_j^2/q_j=5+4t.
$$

The last equation comes from squaring the norm of $M$ times the indicator of the chosen cycle, then dividing by $t$. That indicator is in the kernel of $Q$.

Enumerate increasing (allowing ties) partitions of 29 into an odd number of parts at least two. For each distinct $t$ in a partition, try $x_j$ in multiples of $q_j/\gcd(q_j,t)$ and subtract each contribution from the two sums. Keep the partition only if both remainders can reach zero for every $t$. The complete [calculation](order29.py) leaves just

$$
(29),\quad (4,5,20),\quad (2,9,18),\quad (2,3,3,3,6,6,6).
$$

## A shift test on a single row

For $h\ge0$, $P^h+P^{-h}$ is a polynomial in $W$ by the recurrence $F_{h+1}=WF_h-F_{h-1}$ starting with $2I,W$. Thus it commutes with $M$ even though $P$ itself need not. For a row $r$ on a cycle of length $t$, the overlap of its ones with their simultaneous shift by $h$ is

$$
 rP^h r^T=\tfrac12\big(M^2(P^h+P^{-h})\big)_{ii}
 =4+7[ h=0 ]_t-[ h=1 ]_t-[ h=-1 ]_t ,
$$

where $i$ is the row index and brackets indicate congruence modulo $t$. The two terms in the symmetrization agree by transposition.

* **One 29-cycle.** An 11-subset must have at most four representations of each nonzero ordered difference. The [exhaustive search](attempts/row12-sums.md) gives none. It tests sets containing zero, sufficient by translation, and prunes only when a difference already exceeds the cap.
* **Cycles of sizes 4, 5 and 20.** For $t=4$ the only counts are $(1,0,10)$. Shift by four gives overlap 11, so the row is periodic with period four on the 20-cycle. Its contribution at shift one is a multiple of five. The singleton in the 4-cycle contributes zero. The required overlap three is impossible.
* **Cycles of sizes 2, 9 and 18.** For $t=18$ the only counts are $(1,4,6)$. Try all sets of these sizes on the three cycles, rotating each to contain zero independently. For shifts 1 through 9 the three overlap vectors must sum to $(3,4,4,4,4,4,4,4,4)$. The checker subtracts each possible first and second vector from this target and finds no match among the $\binom{17}{5}$ possible last sets.

## The three 6-cycles

For the final partition, a row on the 2-cycle has counts $(2,0,0,0,3,3,3)$. A row on a 3-cycle has at least two ones on each 6-cycle. Transposing the blocks shows that a row on a 6-cycle has one entry on the 2-cycle and at least one on each 3-cycle. In the two sum equations this forces counts **1, 1, 2** on the three 3-cycles and **1, 2, 3** on the three 6-cycles, each up to permutation.

At shift three the 3-cycles already supply all four required overlaps. Thus no row on a 6-cycle selects two antipodal positions on any 6-cycle.

Consider the integer vectors satisfying $Wv=v$. They vanish on the 2- and 3-cycles, whose adjacency spectra omit 1. On each 6-cycle the recurrence $v_{i+1}=v_i-v_{i-1}$ gives exactly

$$
(a,b,b-a,-a,-b,a-b).
$$

This lattice is a direct sum of three rank-two lattices. It is preserved by $M$, and there $M^2=6I$ since the vectors have zero sum. Reduce the lattice and its endomorphism modulo two, using the parameters $a,b$ on each cycle. The first two coordinates recover both parameters even after reduction, so the reduced lattice embeds in the ambient binary vector space. The reduced endomorphism $T$ must satisfy $T^2=0$.

Each block of $T$ acts between two copies of the plane of triples $(a,b,a+b)$ over $\mathbb F_2$, repeated twice around the cycle. Examine its row count $k$ before reduction.

* When $k=3$, every row selects one position from each antipodal pair. Their sum is zero modulo two, so this block vanishes.
* When $k=1$ or $2$, the block is invertible on the plane. Indeed a nonzero input has four ones and two zeros, the zeros antipodal. For $k=1$ every column is used once. For $k=2$, a zero output would require each row to select either two zeros or two ones. Selecting both zeros is forbidden by antipodality, and avoiding both zero columns is impossible because each column has sum two.

Every block row and column has exactly one zero block and two invertible blocks, by symmetry and the forced counts. For two different indices $i,j$, the zero in block row $i$ and the zero in block column $j$ occupy different intermediate indices, since the zero positions form the support of a symmetric permutation matrix. Thus $(T^2)_{ij}$ has exactly one nonzero summand, a product of invertible blocks. This contradicts $T^2=0$ and finishes the exclusion.

## Verification and status

Run these commands in this directory with Python 3.9+ and C++17.

    python3 -B order29.py
    work=$(mktemp -d)
    c++ -O2 -std=c++17 sums.cpp -o "$work/sums"
    "$work/sums" 29 11 4

Compare with [order29.txt](order29.txt) and expect the last line to end with `none`. The two finite searches support the mathematical reductions above. They do not formalize them.

Checked 2027-01-01 UTC against [ramsey-cells](https://doi.org/10.5281/zenodo.23196590) and [Quantavane's update](https://quantavane.com/exact-values/). The latter lists other cells in these rows. The lower bound is prior work. OpenAI Codex agents developed the two upper-bound arguments. External review and further literature checks are welcome.

A second Codex agent independently recovered the same four survivors from 424 odd-length partitions, compared the shift vectors without normalizing the three sets, and checked the single cycle by enumerating subsets containing 0 and 1. Such adjacent elements exist by the required overlap of three. It also checked the reduction modulo two and all 378 source edges.
