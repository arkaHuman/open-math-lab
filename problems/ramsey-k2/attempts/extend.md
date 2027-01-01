# How many edges must change to add one more vertex?

**Plan, 1 January 2027 UTC.** Test the three original [lower
certificates](../row12.md) for $(5,14),(5,15),(6,15)$, of orders
31, 32 and 35. Can any witness be extended by a single vertex
with a small number of edits to old edges? Enumerate maximal sets
of old vertices that could remain unchanged on each color side.
Use exact arithmetic with one process, 60 CPU seconds, at most
256 MiB of working data. A new simultaneous extension with fewer
edits than the bound would refute the argument.

## Obstruction

Call an old vertex untouched if no edge between it and another old
vertex changed color. For each color make a compatibility graph on
the old points. A pair is compatible when its old common-neighbor
count of that color is strictly below the cap.

All untouched vertices adjacent to the new one in red form a clique
of red-compatible pairs. Indeed, each such pair keeps all its old
common red neighbors and obtains another. Likewise the untouched
vertices adjacent in blue form a blue-compatible clique. Let $M$
be the largest union size of one maximal clique of each compatibility
graph. The two maximal cliques may overlap, since extending a clique
need not keep it disjoint from the other one. At least $n-M$ old
vertices have therefore been touched, and at least
$\lceil(n-M)/2\rceil$ old edges have changed color.

| Pair | Old order | Maximal red sets | Maximal blue sets | $M$ | Old edges changed, at least |
|---|---:|---:|---:|---:|---:|
| 5,14 | 31 | 132 | 681 | 13 | 9 |
| 5,15 | 32 | 492 | 192 | 12 | 10 |
| 6,15 | 35 | 315 | 1090 | 15 | 10 |

The last case is a useful control. A [36-vertex graph](../six15.md)
exists, yet it cannot be obtained cheaply from the old cyclic graph.
The bounds concern the three specified witnesses, with arbitrary
relabeling. They supply no upper bounds on the Ramsey numbers.

## Reproduction

Run `python3 -B extend.py` with assertions enabled in the Ramsey
folder. [The program](../extend.py) uses Python 3.9.6, the standard
library and the two graph constructors from [row12.py](../row12.py).
The [record](../extend.txt) includes maximizing masks, least significant
bit first. The maximal-clique recursion keeps a set of unused candidates
and a set of excluded vertices that could still extend the current
clique. For a pivot from their union any new maximal clique must
contain a candidate outside its open neighborhood, since otherwise
the pivot could be added. After each branch its vertex is excluded
from later branches. Both sets must be empty to output a clique.

OpenAI Codex developed this calculation for external review.
