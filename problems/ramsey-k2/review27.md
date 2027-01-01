# A second computation at order 27

**Candidate result, checked 1 January 2027 UTC.** A second implementation
supports [the value $R(K_{2,3},K_{2,15})=27$](order27.md). It found no
avoiding coloring in 685 configurations of the eight fixed rows. It
also found a completion from eight rows of a known coloring at order 26.

This is the ordinary Ramsey problem in a complete host graph. A color
contains $K_{2,k}$ precisely when some pair of vertices has at least
$k$ common neighbors of that color. The edge between the pair may be
either color. We call a coloring avoiding if all pairs have at most two
common red neighbors and at most fourteen common blue neighbors.

## Published bounds and public computations

* [Radziszowski, *Small Ramsey Numbers*, revision 18, Table IVc](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=22)
  stops at 11 in this family. The
  [ramsey-cells table at the revision checked](https://github.com/alejandrozarco/ramsey-cells/blob/7476a12f91a4db0898ac6fa9d0e3dfd055439689/k2-rows-12-15/README.md)
  gives 27–28 for the present cell. It credits the upper bound to a
  numerical evaluation of Lemmas 2.2 and 2.3 of
  [Lortz and Mengersen](https://doi.org/10.1002/jgt.10118).
* [Quantavane's exact values](https://quantavane.com/exact-values/) and
  [its accompanying computation](https://github.com/arhancanli/quantavane-zarankiewicz-ramsey-cells)
  include the pairs $(3,12),(3,13),(3,14)$ and $(4,12)$.
  The recent [five-value paper](https://hexagonmath.org/pdf/2612.04604v1#page=1)
  covers a diagonal and four consecutive-parameter pairs.
* Searches by the parameters and by topic, including the public issues
  and pull requests of [ramsey-cells](https://github.com/alejandrozarco/ramsey-cells/issues?q=is%3Aissue)
  and [Quantavane's repository](https://github.com/arhancanli/quantavane-zarankiewicz-ramsey-cells/issues?q=is%3Aissue),
  located no prior upper bound of 27 for this pair. This limited
  check does not establish priority.

## The positive certificate at 26

The lower bound is due to **alejandrozarco/ramsey-cells**. I compared
all 325 entries of its [edge list dated 10 September 2026](https://github.com/alejandrozarco/ramsey-cells/blob/7476a12f91a4db0898ac6fa9d0e3dfd055439689/k2-rows-12-15/witnesses/witness_k2x15k2x3_n26_semireg13.txt)
with the following description. Use vertices $A_i,B_i$ for
$i\in\mathbb Z/13$, numbered $1+i,14+i$ in that file. Take its color 2
as red. The red edges within $A$ have differences $\pm2$ and those
within $B$ have differences $\pm6$. For cross edges,

$$
       A_i B_j\text{ is red}\quad\Longleftrightarrow\quad
       j-i\in\{0,5,7,10,11\}\pmod {13}.
$$

Swapping the two groups gives exactly the two base masks in
[order27.md](order27.md). The function `lower` in
[review27.cpp](review27.cpp) reconstructs the differences and checks
this correspondence entry by entry. The function `verify` checks
symmetry and the diagonal, then loops over every third vertex for each
pair, counting the two colors separately.

| Common neighbors | Red pairs | Blue pairs |
|---:|---:|---:|
| 0 | 13 | 0 |
| 1 | 78 | 0 |
| 2 | 234 | 0 |
| 11 | 0 | 78 |
| 12 | 0 | 169 |
| 14 | 0 | 78 |

## The degree reduction at 27

Here is a check of the shared reduction. If $d_u$ is the red degree
and $r_{uv}$ the red common count, the blue common count for $u\ne v$
is $25-d_u-d_v+2[uv\text{ red}]+r_{uv}$. Thus $d_u+d_v\ge11$.
Counting ordered pairs of red neighbors at each center gives

$$
                 \sum_u d_u(d_u-1)\le 2\cdot27\cdot26=1404 .
$$

A degree of at most three forces all 26 other degrees to be at least
eight, already contributing at least 1456. At a vertex of degree $d$,
let $S$ be its red neighbors and $T$ its blue neighbors. Each member
of $S$ has at most 14 blue neighbors in $T$. Each member of $T$ has
at most two red neighbors in $S$, and a pair in $S$ can be used at most
once since it already shares the root. The red cut size is therefore
between $d(12-d)$ and $26-d+\binom d2$. For $d=4,5,6$ the lower
values are $32,35,36$ and the upper values are $28,31,35$ respectively.
Hence all degrees are at least seven. Now

$$
        6d_u\le\sum_{w\in N_R(u)}(d_w-1)
             =\sum_{v\ne u}r_{uv}\le52 ,
$$

so all degrees are seven or eight. All eight would violate the
1404 bound. We can choose a root of degree seven.

## Generating the eight fixed rows

The first program chooses a set of high neighbors and then the
internal and missing-pair graphs. This version leaves the high labels
undetermined until the eight rows are complete.

1. Number the root 7 and its red neighbors $S=\{0,\ldots,6\}$. The
   internal graph on $S$ has maximum degree at most two by the red
   cap on each root-neighbor pair. Its components are paths, including
   isolated vertices, and cycles of length at least three.
   `components` enumerates nondecreasing multisets of these component
   types with seven vertices in total. Consecutively labeling the
   vertices around each component only chooses names for the seven
   vertices. All attachments to those names are still examined.
2. Each vertex in $T=\{8,\ldots,26\}$ has an empty, singleton or
   two-element set of red neighbors in $S$. There are at least 35 red
   cut edges, so at least $35-19=16$ of the 19 sets are pairs.
   The pairs are distinct. `shape` scans all $2^{21}$ masks of
   pairs and uses those with 16 to 19 bits. It places the pairs first.
   `singles` then tries every nondecreasing list of singleton labels
   fitting the space left, including the empty list. Remaining sets
   are empty. Reordering $T$ this way loses no graph because nothing
   has yet prescribed its internal edges or degrees.
3. `visit` tests the seven degrees and compares each pair of fixed
   rows against both color caps. It passes **every** survivor to the
   completion search, including isomorphic copies.

This gives 29 component multisets and 685 surviving configurations.
The column called `fixed-label` is a separate check on their coverage.
For an internal graph with automorphism group size $a$, its number of
labeled copies is $7!/a$. Each path of order at least two contributes
two automorphisms, an isolated vertex contributes one, and a cycle of
length $k$ contributes $2k$. For each component type occurring $r$
times, multiply also by $r!$. Every labeled copy has the same number
of valid attachments at each high count $g$. Thus weight each survivor
by $7!/a$, sum by $g$, then divide by $\binom7g$ to fix which $g$
vertices are high. This last division uses the bijection on fully
labeled graphs given by relabeling $S$. It gives 19,912 in total and
matches [the separate inclusion-exclusion count](audit27.txt) for
each $g$. These weights never prune branches.

## Completing the remaining 19 rows

For each remaining vertex $u$, a part of an auxiliary graph contains
all possible complete red and blue rows at $u$. `solve` takes its
prescribed red neighbors from the eight fixed rows. It scans subsets
of the exterior with the required size to reach degree seven or eight,
rejects loops, constructs the blue row by complementation off the
diagonal and checks compatibility with all eight fixed rows.

Rows at different vertices are compatible when they agree on their
mutual edge and the two red rows intersect in at most two places and
the two blue rows in at most fourteen. This definition tests the
original subgraph constraints directly. There are no edges within a
part. A completion is precisely a clique choosing one row per part.

Sort the parts once by initial size. At depth $j$, `extend` tries
each surviving row in part $j$. For each later part, it intersects the
current bit set with the bit set of neighbors of that row. The latter
is computed against the **entire** later part on first use and cached.
The current sets therefore contain exactly the rows compatible with
all earlier choices, by induction from the initial full sets. An
empty set rules out that branch. If a full clique exists, its rows
survive successively along the branch choosing them. A full clique
triggers direct verification and a nonzero exit in the order-27 run.

The search examined 6,323,684 candidate rows across the 685
configurations. It made 27,973,242 recursive calls without reaching
a complete clique. For a positive control, `control` gives the same
completion routine just eight rows of the 26-vertex example, keeping
the degree choices seven and eight since that witness is 7-regular.
The routine finds a completion and the direct checker accepts it.
That control tests the completion code only.

## Reproduction and scope

Run from this directory with a C++17 compiler supporting GCC/Clang
bit-count and trailing-zero builtins.

    set -e
    work=$(mktemp -d)
    ulimit -t 120
    c++ -std=c++17 -O3 -Wall -Wextra -pedantic review27.cpp -o "$work/review27"
    "$work/review27" > "$work/run"
    diff -u review27.txt "$work/run"

An optional second build checks for undefined behavior.

    c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined review27.cpp -o "$work/checked"
    "$work/checked" > "$work/checked-run"
    diff -u review27.txt "$work/checked-run"

On Apple Clang 21.0.0, arm64, the two builds returned zero and matched
[review27.txt](review27.txt). The searches took approximately 18 and 33
seconds respectively. The limit was one process and 120 CPU seconds
per invocation. No random seed or external solver was used. A timeout
would leave the exclusion unproved.

I also reran [the original search and orbit audit](order27.md#verification)
with the same compiler and Python 3.9.6. Both matched the recorded
counts. The original search uses the equivalent common-neighbor cap
of one on a red edge between two degree-seven vertices. The blue cap
imposes exactly that extra restriction once all degrees are seven
or eight. I found no issue with its successive symmetry reductions or
its filtering of partial rows.

OpenAI Codex wrote this second implementation after reading the first.
It shares the degree reduction and the strategy of reconstructing
around one vertex. The configuration generation, both-color tests and
fixed-order bit-set recursion were implemented separately. Verification
still depends on auditing executable code. The transcripts are counts,
and external human review and formal certification remain open.
