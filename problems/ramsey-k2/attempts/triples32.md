# Order-three symmetry on 32 vertices

**Plan, 2027-01-01 UTC.** For the unresolved order 32 of
[$R(K_{2,5},K_{2,14})$](../row12.md), test all nonidentity
order-three automorphisms, including fixed points. The target is
a simple graph with red codegrees at most four and blue codegrees
at most thirteen on all pairs. A valid coloring would yield the
larger endpoint. Failure rules out only this symmetry. Use one
worker, 120 CPU seconds per invocation and 512 MiB or less.

**Outcome.** Candidate computational exclusion of all order-three
automorphisms. Together with the [larger prime search](../prime32.py)
this would leave only automorphism groups of order a power of two,
including the trivial group, by Cauchy's theorem. The unrestricted
coloring question remains open in this work.

## Quotient constraints

Use the [degree bounds](four-eight.md) $10\le d\le13$.
For degree sum $s$ and red adjacency $e\in\{0,1\}$, the red
codegree $r$ must satisfy

$$
r\le C(s,e)=\min(4,s-17-2e).
$$

Indeed the blue codegree is $30-s+2e+r$. The
[cut identity](../row12.md) assigns weight $4-r$ on a blue pair
and $s-19-r$ on a red pair. The total at a vertex of degree $d$
is $(d-11)^2+3$. This gives a budget for partial assignments since
all weights are nonnegative.

Let the automorphism have $t\ge1$ triples and $f=32-3t$ fixed points.
Write $F$ for the fixed adjacency matrix, $P_{iu}$ for adjacency of
triple $i$ to fixed point $u$, and $M_{ij}$ for the number of red
neighbors in triple $j$ of one vertex of triple $i$. Then $M$ is
symmetric by double counting. Each $M_{ii}$ is zero or two.
Rows of $P$ and $F$ are also used as sets. A triple has degree
$d_i=|P_i|+\sum_j M_{ij}$, and a pair within it has red codegree

$$
r_i=|P_i|+\sum_j\binom{M_{ij}}2 .
$$

This follows because the three pairs are equivalent and each vertex
in triple $j$ contributes to $\binom{M_{ij}}2$ pairs. Thus
$r_i\le C(2d_i,M_{ii}/2)$. Since $m\le 1+\binom m2$,
$d_i\le t+r_i-\mathbf1_{M_{ii}=0}$.
For $d_i=10,11$ the two diagonal choices both require $t\ge8$,
as does $d_i\ge12$ since $r_i\le4$. This leaves
$(t,f)=(8,8),(9,5),(10,2)$.

The fixed degree at $u$ is $D_u=|F_u|+3\sum_i P_{iu}$. Fixed pairs
and mixed pairs have exact red codegrees

$$
r_{uv}=|F_u\cap F_v|+3\sum_i P_{iu}P_{iv},\qquad
r_{iu}=|P_i\cap F_u|+\sum_j M_{ij}P_{ju}.
$$

For distinct triples $i,j$, sum over pairs from a fixed member of
$i$ to the three members of $j$. With $x=M_{ij}$ and $s=d_i+d_j$,

$$
R_{ij}=3|P_i\cap P_j|+\sum_k M_{ik}M_{jk}
\le x C(s,1)+(3-x)C(s,0).
$$

The corresponding sum of weights is $x(s-19)+(3-x)4-R_{ij}$.
It is the same at either end. Charge a mixed pair three times at
its fixed endpoint and once at a triple vertex. Charge the internal
pair weight twice at each triple vertex.

## Coverage of the enumeration

[triples32.cpp](../triples32.cpp) fills $F$, the column sizes of
$P$, its entries, then $M$, testing each displayed bound once all
its inputs are known. Column sizes are at most four by $D_u\le13$.
When a partial row of $M$ has current degree $a$, codegree $b$
and $q$ missing entries, the final degree is at most $a+q+4-b$
by the same binomial inequality.

* In building $F$, permute future fixed points with identical columns
  on already completed rows to put current neighbors first. When
  selecting the next vertex from the first tied group, choose one with
  maximum degree **in $F$** within the group. The code compares its
  degree with each earlier vertex that had the same prefix when that
  earlier vertex was chosen. These choices are possible for every $F$.
* Each new column of $P$ places ones before zeros among triples whose
  rows of $P$ agree so far. This only permutes triples.
* While choosing row $i$ of $M$, put future entries in increasing
  order within each group having equal rows of $P$ and equal previous
  $M$-columns on rows before $i$. Permute the corresponding future rows
  simultaneously. This preserves all previous choices, including the
  current diagonal.

As a check, `--loose` omits the maximum-degree choice and the ordering
of the future entries of $M$.

## Lifting by first moments

[triples32.py](../triples32.py) labels each triple by $\mathbb F_3$
so that the automorphism adds one. Let $S_{ij}$ be the neighbors in
$j$ of vertex zero of $i$, and $T_{ij}=\sum_{h\in S_{ij}} h$ in
$\mathbb F_3$. Then $T_{ji}=-T_{ij}$. For sizes zero or three the
set is forced and the moment zero. At size one the set is
$\{T_{ij}\}$, at size two it omits exactly $-T_{ij}$. This includes
the diagonal where $T_{ii}=0$. Changing origins by $a_i$ in the
triples translates $S_{ij}$ by $a_i-a_j$. Since sizes one and two
are invertible modulo three, choose origins successively to set $T$
to zero on a spanning forest of blocks of these sizes.

If the bound on $R_{ij}$ is tight, each of its three inequalities
is tight. Multiply each by the corresponding displacement $h$ in
$j$ and sum in $\mathbb F_3$. A common neighbor in triple $k$
comes from $p\in S_{ik},q\in S_{jk}$ with $p-q=h$, while constant
terms vanish because $0+1+2=0$ in the field. This gives the linear
equation

$$
\sum_k (M_{jk}T_{ik}-M_{ik}T_{jk})
= (C(s,1)-C(s,0))T_{ij}.
$$

Every surviving matrix gives 32 tight pairs and rank 22 on 27 remaining
variables. Gaussian elimination and back substitution enumerate all
$3^5=243$ assignments per matrix. Construct all 32 neighborhoods for
each assignment and test actual codegrees in both colors, stopping
at the first violating pair. The second run reverses the edge order
used to select the spanning forest and columns for elimination.

## Reproduction and scope

From the Ramsey directory, tested with Apple Clang 21.0.0 and
Python 3.9.6, with assertions enabled,

    work=$(mktemp -d)
    c++ -std=c++17 -O3 triples32.cpp -o "$work/t"
    for t in 8 9 10
    do
        "$work/t" "$t" > "$work/$t" || exit 1
        tail -3 "$work/$t"
    done
    python3 -B triples32.py < "$work/10"
    for t in 8 9 10
    do
        "$work/t" "$t" --loose > "$work/$t.alt" || exit 1
        tail -3 "$work/$t.alt"
    done
    python3 -B triples32.py --loose < "$work/10.alt"

The C++ summaries give prefix counts starting at depth zero for
columns of $P$ and rows of $M$. Counts include isomorphic repeats.

| Run | $t$ | Fixed graphs | Completed $P$ | Completed $M$ |
|---|---:|---:|---:|---:|
| Normal | 8 | 41262 | 36 | 0 |
| Normal | 9 | 40 | 1003 | 0 |
| Normal | 10 | 2 | 9 | 10 |
| Loose | 8 | 664666 | 1140 | 0 |
| Loose | 9 | 166 | 4896 | 0 |
| Loose | 10 | 2 | 9 | 1080 |

Expected Python output in order,

    matrices 10 tried 2430 valid 0
    matrices 1080 tried 262440 valid 0

## Direct check without first moments

A [second lift](../triples32.direct.cpp) consumes the same ten-triple
quotients and exhausts the subsets directly. It fills the upper triangle
of the block array $S$ row by row, using $S_{ji}=-S_{ij}$. When
the earlier rows contain only empty or full sets in column $j$, the
origin in triple $j$ remains free. In that case choose the first subset
of the required size for $S_{ij}$, since translation is transitive
on subsets of a given size in a three-element cyclic group. Otherwise
enumerate every subset of that size.

For each completed row $i$, each previous row $j$ and each $h$,
count the red codegree directly as
$|P_i\cap P_j|+\sum_k |S_{ik}\cap(h+S_{jk})|$. Test it against the
red and blue bounds with adjacency $\mathbf 1_{h\in S_{ij}}$.
This already fails by the seventh row in both runs, without needing
to recheck mixed or internal pairs. Using the files generated above,

    c++ -std=c++17 -O3 triples32.direct.cpp -o "$work/direct"
    "$work/direct" < "$work/10"
    "$work/direct" --loose < "$work/10.alt"

The numbers of surviving prefixes at depths zero through ten are

    10 10 1145 9584 5340 1232 78 0 0 0 0
    1080 1080 58680 588024 375696 83040 4224 0 0 0 0

OpenAI Codex adapted this calculation from the linked orbit and cut
arguments. The two lift implementations share the quotient generator.
A separate verification of that generator would strengthen the check.
