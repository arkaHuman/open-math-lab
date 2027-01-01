# Independent agent review of five ordinary Ramsey pairs

**1 January 2027 UTC.** I reviewed the proofs in [row12.md](row12.md) and [four14.md](four14.md) for the five rows below. I found no contradiction in their upper bounds and reproduced all 2,185 unordered-pair checks in the five lower certificates. These are candidate exact values pending external review. This report concerns ordinary two-color edge Ramsey numbers $R(s,t)=R(K_{2,s},K_{2,t})$ on a complete host. The copies are subgraphs and need not be induced.

| $(s,t)$ | [Earlier interval](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) | Candidate value | Pairs in lower graph | Maximum common counts, red and blue |
|---|---:|---:|---:|---:|
| 4,13 | 28–29 | 28 | 351 | 3,12 |
| 5,13 | 31–32 | 31 | 435 | 4,12 |
| 6,13 | 32–34 | 34 | 528 | 5,12 |
| 4,14 | 29–30 | 30 | 406 | 3,13 |
| 4,15 | 30–32 | 32 | 465 | 3,14 |

## Lower certificates and earlier witnesses

Run `python3 -B reviewfive.py` from this directory with a standard Python 3 installation. I tested with Python 3.9.6. The [checker](reviewfive.py) has no local imports and uses no randomness. Its [recorded output](reviewfive.txt) gives full joint histograms. The checker recreates the two three-orbit graphs by translating edge representatives, the 33-point graph by adding matchings of fixed sum, the 29-point graph from binary rows and the 31-point graph by assembling blocks of cyclic matchings or their complements. It checks the symmetric design equations for the latter before deleting loops.

Instead of intersecting neighbor sets to verify the Ramsey caps, the checker goes through each center and increments a counter for each pair of neighbors of one color. A pair's count is precisely its number of common neighbors of that color. The checker verifies both caps on all distinct pairs, including pairs with no two-edge path of one color. The inputs are transcribed from [row12.py](row12.py) and [four14.py](four14.py). This is an independent implementation of the checks, using the same certificate data.

For the first two rows, the public **ramsey-cells** lower bounds already suffice. I checked [the 27-point listing](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/witnesses/witness_k2x13k2x4_n27_semireg9.txt) and [the 30-point listing](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/witnesses/witness_k2x13k2x5_n30_semireg10.txt), taking color 2 as red and subtracting one from each vertex number. For orbit size $m=9,10$, encode the red neighbors of each of $0,m,2m$ as a bit mask. Translating those masks reproduces all 351 and 435 pair colors respectively. To check the earlier edge listings against the compact masks, run `python3 -B reviewfive.py --prior DIR` where DIR holds both linked text files under their original names.

* At order 27 the local and earlier graphs have different common-neighbor histograms. For example the local graph has 18 pairs with counts $(0,8)$ and the earlier one has none.
* At order 30 the local and earlier graphs **are isomorphic**. In zero-based notation map local vertex $10i+x$ to the earlier vertex $10p_i+((3x+c_i)\bmod 10)$, with $p=(2,0,1)$ and $c=(0,1,8)$. The checker verifies the bijection and every neighborhood.

## Upper bounds by degree separation

Take $N$ equal to the claimed value. Put $a=s-1,b=t-1$. In an avoiding coloring write $r,c$ for common red and blue counts and $d,e$ for red degrees at a pair. Give it weight $b-c$ if red and $a-r$ if blue. Each weight is a nonnegative integer. The incident weight sum at degree $d$ is

$$
 S(d)=a(N-1-d)+bd-d(N-1-d).
$$

Indeed, each edge between the two neighborhoods contributes to the subtracted sum at its red-neighborhood endpoint if blue and at its blue-neighborhood endpoint if red. Inclusion-exclusion gives $c=N-d-e+r$ on red and $c=N-2-d-e+r$ on blue. Thus the weights are at least $d+e-N-a+b$ and $N-2+a-b-d-e$, respectively.

For four of the five cases, discard the degrees where $S(d)<0$. The rest split into lows $d\le u$ and highs $d\ge v$. At any low vertex a blue edge to another low costs at least $B(d)=N-2+a-b-d-u$. At any high vertex a red edge to another high costs at least $T(d)=d+v-N-a+b$. Both expressions are positive in their specified ranges. The number of low vertices is at most $1+d+\lfloor S(d)/B(d)\rfloor$ given a low of degree $d$, and at least $d-\lfloor S(d)/T(d)\rfloor$ given a high of degree $d$. Direct integer evaluation gives

| $(s,t)$ | $N$ | $u,v$ | Maximum low count given any low | Minimum low count given any high |
|---|---:|---:|---:|---:|
| 5,13 | 31 | 10,12 | 11 | 12 |
| 6,13 | 34 | 11,15 | 12 | 15 |
| 4,14 | 30 | 7,12 | 8 | 12 |
| 4,15 | 32 | 7,13 | 8 | 13 |

These bounds contradict a mixture. They also rule out either class alone. The checker computes the splits and extrema from the input parameters.

## Upper bound at order 28

Here $a=3,b=12$ and $S(d)=(d-9)^2$. Write $L$ for the red Laplacian and $Q$ for the weight Laplacian. Off the diagonal $L^2-19L$ has entry $r$ for a blue pair and $r+19-d-e$ for a red pair. These equal three minus the weight, so the zero row sums give
$$
 Q=L^2-19L-3J+84I
$$
with $J$ all ones. In particular $Q$ commutes with $L$. For an ordinary vertex $z$ of degree nine the weight sum is zero, giving $QLe_z=LQe_z=0$. The quadratic form of $Q$ is the sum of weighted squared differences, so $Le_z$ is constant across every positive-weight edge. Its endpoints have identical ordinary neighborhoods.

At a high vertex of degree $9+i$ with $i>0$, every red edge to another high costs at least $i$ and at most $i$ such edges are affordable. Thus there are at least nine exterior red neighbors. Similarly at degree $9-i$ each blue edge to another low costs at least $i$, so there are at least eighteen exterior blue neighbors.

For a sharpened integer check, let $h$ sets of size $p$ be chosen from $28-h$ points with pairwise intersections at most $c_0$. Write $hp=q(28-h)+z$ with $0\le z<28-h$. Summing the pairwise intersections point by point gives
$$
 (28-h-z)\binom q2+z\binom{q+1}2\le c_0\binom h2.
$$
The minimum on the left comes from balancing the incidence counts, since transferring one incidence from a larger count to a smaller one reduces the sum whenever they differ by at least two. Testing $1\le h\le28-p$ for $(p,c_0)=(9,3),(18,12),(10,3)$ gives upper limits $7,4,4$. The first two apply to highs and lows using their exterior neighbors.

Positive-weight endpoints that are both high would have at least $9-4=5$ common ordinary red neighbors, impossible. Thus every high pair is blue because a red one would have positive weight. Now each high has at least ten exterior red neighbors. The third packing limit applies, improving the number of highs to at most four. Positive-weight endpoints that are both low would share at least $18-4=14$ ordinary blue neighbors, impossible. Thus every low pair is red. Across a positive-weight high–low edge, if there are $\ell$ lows, the high has at most $\ell$ exceptional red neighbors and the low at least $\ell-1$. Their ordinary neighborhoods agree, contradicting the degree gap of at least two.

All weights therefore vanish and every vertex has degree nine. The adjacency matrix $A=9I-L$ satisfies $A^2+A=6I+3J$. On the 27-dimensional complement of the all-ones vector the eigenvalues must be $2,-3$. Trace zero requires $9+2m-3(27-m)=0$ or $5m=72$ for the multiplicity of $2$. This is impossible.

## Scope of the source check

Checked 1 January 2027 UTC. [Radziszowski's survey, revision 18, Table IVc](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=22) ends at row 11. The later [ramsey-cells computation record](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) credits its upper bounds to evaluations of the counting lemmas of [Lortz and Mengersen](https://doi.org/10.1002/jgt.10118). In particular, the upper endpoints 34, 30 and 32 for the last three rows above were already reported. The degree arguments here verify the needed arithmetic directly. [Spence's catalogue](https://www.maths.gla.ac.uk/~es/symmdes/2designs.php) contains the classical design parameters $(31,10,3)$. The checker verifies the additional symmetry of this particular matrix.

Searches by parameter, [Quantavane's exact-values page](https://quantavane.com/exact-values/), and the computation repository's [issues](https://github.com/alejandrozarco/ramsey-cells/issues?q=is%3Aissue) and [pull requests](https://github.com/alejandrozarco/ramsey-cells/pulls?q=is%3Apr) did not reveal an earlier exact value for these five rows. This is a limited search. A general theorem or earlier construction might still imply one of them. This work does not establish priority. The proof review and alternative code were produced by a separate OpenAI Codex agent. No external human review is claimed.
