# Fixed points and equal cycles in four remaining Ramsey intervals

**Outcome, 2027-01-01 UTC.** Negative heuristic search. No zero-penalty coloring was found. The four target orders remain undecided here. The [original intervals](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2-rows-12-15) and the [updated bounds](../row12.md) explain the choices. The earlier [order-30 coloring for a different pair](../README.md#prior-coloring-on-30-vertices) motivated the use of several fixed points.

## Method

Prescribe a permutation of the vertices with $f$ fixed points and all other cycles of size $m$. Force the color to be constant within the orbit of an edge. For each pair orbit take one representative and compute both common-neighbor counts. Sum the squares of all positive excesses over the two caps, counting each orbit only once. Zero would imply an avoiding coloring.

The [C++17 search](../fixed.cpp) flips one edge orbit at a time. Three quarters of proposals target an offending common neighbor and the rest are uniform. The acceptance rule always takes a non-increasing move, otherwise it accepts with probability approximately $\exp(-\Delta/T)$ using a decreasing temperature. It recomputes penalties for every affected pair representative. A positive score is evidence only about this run.

## Budget and reproduction

There were 57 choices of parameters, 12 starts per choice and 40,000 proposals per start. Each call used a single process with a nine-second timeout. From the Ramsey directory, compile with Apple Clang 21.0.0 or another C++17 compiler with the usual bit-count builtins.

    work=$(mktemp -d)
    c++ -O3 -std=c++17 fixed.cpp -o "$work/fixed"
    python3 - "$work/fixed" <<'PY'
    import subprocess, sys
    for n,a,b in [(31,5,11),(36,5,14),(32,4,13),(33,4,14)]:
        for m in [4,5,3,6,7,8,2]:
            for f in range(n%m or m,9,m):
                args = n,a,b,m,f,40000,12,20270101
                subprocess.run([sys.argv[1],*map(str,args)],check=True,timeout=9)
    PY

The arguments are order, red cap, blue cap, cycle length, fixed count, proposals per start, starts and seed. Floating-point comparisons and runtime may vary across machines.

| Pair | Order | Smallest score seen | $(m,f)$ giving that score |
|---|---:|---:|---|
| 6,12 | 31 | 7 | 6,1 |
| 6,15 | 36 | 11 | 7,1 |
| 5,14 | 32 | 14 | 5,2 and 6,2 and 7,4 |
| 5,15 | 33 | 8 | 8,1 |

## What survives

No lower or upper bound changes. These searches do not exhaust even the individual symmetry classes. An exact argument would have to construct and verify a zero-score graph or exclude graphs outside the imposed symmetry as well. OpenAI Codex wrote and ran this exploratory search. No independent review is claimed.
