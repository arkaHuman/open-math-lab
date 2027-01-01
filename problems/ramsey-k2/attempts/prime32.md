# Prime symmetries at order 32 for (5,14)

**Outcome, 1 January 2027 UTC.** In the remaining [32–33 interval](../row12.md)
a coloring at order 32 can have no color-preserving automorphism of
prime order at least five. As in [the order-33 case](review29-symmetry.md),
the order of the automorphism group must be of the form $2^a3^b$.
This does not settle the Ramsey value. A valid coloring with one of
the tested symmetries would disprove this bound.

## Restricting the prime

Let the automorphism have order $p\ge5$, with $m$ cycles of size $p$
and $f=32-mp$ fixed points. Each cycle has at most one fixed red
neighbor, since two would share $p>4$ common red neighbors.
Consequently any two vertices on the cycle have at least $f-1$
common blue neighbors and $f\le14$. As $mp\ge18>13$, at most
one fixed vertex can be blue to all moving points. Thus $f\le m+1$.

By the [neighborhood packing bound](four-eight.md), red degrees are in
$[10,13]$. Each fixed vertex meets at least
$L=\max(0,\lceil(11-f)/p\rceil)$ and at most
$U=\min(m,\lfloor13/p\rfloor)$ cycles in red. Here $f>0$ for all
primes under consideration. We need $L\le U$, $fL\le m$, and
$p(m-2U)\le13$ if $f\ge2$, by the common blue count on any two
fixed vertices. Trying all primes up to 32 leaves only $p=5,m=6,f=2$.

## Six cycles of length five

Each fixed point has exactly two red cycles, so number the cycles
$0,\ldots,5$ with the first two red to the first fixed point,
the next two to the second, and the last two to neither. Try both
colors for the pair of fixed points.

Let $x_{ij}$ count red neighbors in cycle $j$ from any vertex of
cycle $i$. These counts are symmetric and $x_{ii}$ is even. The red
degree is $d_i=[i<4]+\sum_j x_{ij}$. Given degree sum $u$ and red
adjacency indicator $e$, the common red count must be at most
$c(u,e)=\min(4,u-17-2e)$. This is equivalent to both color caps.
Use this first to test each moving vertex against each fixed point.
For pairs within cycle $i$, the total common red count for one
vertex against the other four is

$$
          4[i<4]+\sum_j x_{ij}(x_{ij}-1).
$$

It cannot exceed $(4-x_{ii})c(2d_i,0)+x_{ii}c(2d_i,1)$.
Across two cycles $i,j$ the corresponding sum against five vertices is
$5h+\sum_t x_{it}x_{jt}$, where $h$ indicates a shared fixed red
neighbor. Its upper bound is $(5-x_{ij})c(d_i+d_j,0)+x_{ij}c(d_i+d_j,1)$.
These counts follow by summing length-two paths by middle vertex.

With the fixed points blue to each other there are no complete arrays.
With them red there are four. For each array assign sets of offsets
modulo five by exactly the [rotation rule used at 33](review29-symmetry.md).
The only normalizations are rotations of cycles 1 through 5 for
their connections to cycle zero. Test each filled row against itself
at all nonzero shifts and against all previous rows at all shifts.
The numbers of surviving prefixes, starting with the four empty ones,
are $4,16,848,1984,64,0,0$. No coloring remains.

## Reproduction

Run `python3 -B prime32.py` in the Ramsey folder with Python 3.9+
and assertions enabled. [The program](../prime32.py) uses the
offset utilities of [review29sym.py](../review29sym.py).
The [output](../prime32.txt) gives the fixed edge indicator, the
six initial domain sizes, and prefix counts for the integer arrays
and the offset assignments. No random choices were used. OpenAI
Codex ran it with Python 3.9.6 in a single process within 120 CPU
seconds. External review is pending.
