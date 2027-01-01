# Testing cyclic sums beyond the Ramsey table

**Problem and source** — Ordinary $R(s,t)=R(K_{2,s},K_{2,t})$, using the [ramsey-cells list for 12 to 15](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2-rows-12-15) checked on 2027-01-01. The [survey](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/#page=22) stops its Table IVc at 11.

**Outcome** — No cyclic set passed the difference test at orders 29 and 31 for two pairs still listed as intervals after [Quantavane’s update](https://quantavane.com/exact-values/). A design works for the second pair.

## Approach

For each pair and proposed order $N$, look for a set $S$ in the integers modulo $N$. Color distinct $i,j$ red if their sum lies in $S$ and blue otherwise. Every unordered pair must have at most $s-1$ common red neighbors and at most $t-1$ common blue neighbors. A single pair exceeding either cap refutes a certificate. A missing construction in this model does not rule out a coloring of the full complete graph.

## Reproduction

Budget set before search on 2027-01-01. Use deterministic integer calculations with one process, at most 60 CPU seconds per individual search and 256 MiB for its data. Focus on the still-open intervals from the list, with orders below 40 for the initial tests.

## Where it breaks

At order 29 for $(5,12)$ the desired size is 11. The sum construction asks for at most four representations of each nonzero ordered difference in $S$. The $11\cdot10=110$ representations have only $4\cdot28=112$ available slots. The search rules out this sufficient condition for every such cyclic subset. It does not exclude differently structured colorings.

Likewise at order 31 for $(4,15)$ a set of size 10 would have to cover every nonzero difference exactly three times. The cyclic search fails there too. The [31-point construction](../row12.md) replaces the single cyclic orbit by ten triples and one fixed point.

## Reproduction details

From the problem directory, use a temporary executable for the existing search. Tested with Apple Clang 21.0.0.

    work=$(mktemp -d)
    clang++ -O3 -std=c++17 sums.cpp -o "$work/sums"
    "$work/sums" 29 11 4
    "$work/sums" 31 10 3

Both return `none`. The depth-first search fixes the first member at zero by translation. It visits increasing subsets and prunes whenever one nonzero difference has too many representations, which cannot decrease on extension. No randomness is used.

## What survives

The same search succeeds with parameter triples $(N,|S|,a)$ equal to $(33,13,5),(31,11,4),(34,13,5),(35,13,5)$. The existing `blocks.cpp` gives the other masks for $(m,q,a,b)=(9,3,3,12),(10,3,4,12),(16,2,4,14)$, with $q$ orbits of size $m$. The [checker](../row12.py) verifies the resulting graphs without relying on the search. Next, try to obstruct the order-29 coloring directly via the weighted graph of the [proof note](../row12.md).

## Credit and review

OpenAI Codex performed the local searches and wrote the argument, following the existing cyclic and block search programs. No external review is claimed.
