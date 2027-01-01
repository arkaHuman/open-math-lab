# A pair at distance three can expose very few extra ranks

**Problem and source.** [A371823](https://oeis.org/A371823), 1 January 2027.
See the [status check and greedy row rule](../README.md).

**Outcome.** Counterexample to extending the universal factor in the
[adjacency estimate](../adjacencies.md) to Manhattan distance three.
The greedy conjecture remains open.

## Approach

For a permutation $p$, let $D(p)$ count all distinct subsequence patterns,
including the empty one. For a pattern $P$, write $R_g(P)$ for the possible
numbers of selected positions among the first $g$ over all its occurrences.
Put $L_g=\sum_P(|R_g(P)|-1)$. A pair at distance two gives $D(p)\le3L_g$
at the gap between the entries. At distance three, could some intervening
gap always give $D(p)\le C L_g$ with an absolute constant $C$? This would
let us reuse the argument locating close pairs near large labels.

## Where it breaks

Let $m\ge1$, $n=2m+3$, $x=2m+2$, $A=(1,\ldots,m)$ and
$B=(m+1,\ldots,2m)$. Use either of the words

$$
p=(A,x,B,x-1,x+1),\qquad
p^{-1}=(1,\ldots,m,m+2,\ldots,2m+2,m+1,2m+3).
$$

In $p$ take the last two positions. In $p^{-1}$ take positions $n-2,n$.
Both pairs have Manhattan distance three. Selecting $i$ entries of $A$,
then $x$, then $j$ entries of $B$ with $0\le i\le m$ and $1\le j\le m$
gives $m(m+1)$ distinct patterns. Their length and the position of their
maximum recover $i,j$. Inversion exchanges the two coordinates of each
selected point, so the inverse word has just as many distinct patterns.

* In $p$, a pattern with a descent must use $x$ followed by a smaller
  entry. Its last entry is the maximum exactly when it uses $x+1$.
  This determines the number selected after gap $n-1$.
* In $p^{-1}$, a pattern with a descent must use the penultimate entry
  $m+1$. Its last entry is the maximum exactly when the final entry is
  selected. This determines the numbers selected after both gaps
  $n-2$ and $n-1$.

Thus only increasing patterns contribute extra ranks. The empty pattern
contributes none. There are at most $n$ positive lengths and a gap under
consideration has at most two positions after it. Consequently

$$
                 D\ge m(m+1),\qquad L_g\le2n
$$

at **every** intervening gap. This rules out any absolute $C$.

## Adding an arbitrary prefix

The obstruction also survives prepending any permutation $u$ with its
values shifted above those of the displayed word. If an occurrence has
a descent in its final word, the last descent of the whole pattern is
inside that word. In either orientation the final host entry was selected
exactly when the last pattern entry exceeds the upper entry of the last
descent. Thus two such occurrences of the same pattern give the same gap
rank. A pattern with extra ranks must have some occurrence whose final
word part is increasing or empty. There are at most $(n+1)D(u)$ such
patterns, so $L_g\le2(n+1)D(u)$ at each shifted gap.

In the lower bound restrict to $i,j\ge1$. The resulting $m^2$ patterns
begin with their minimum. Their inverses do too. None can split into two
nonempty parts with every entry in the first above every entry in the
second. Append any of them to any prefix pattern. The split is recoverable
as the rightmost cut before a nonempty suffix with all earlier entries
above all later entries, allowing the initial cut. This gives at least
$m^2 D(u)$ patterns.

## What survives along a sequence

Even convergence to a positive normalized score permits examples with
arbitrarily large ratios. Fix $m$ and the orientation. For each total
length $N>n$ maximize the score over the prefixes above and call this
maximum $E_N$. Taking the greedy row of length $N-n$ as a prefix shows
$\liminf E_N/2^N>0$ by the [density result](../README.md).

To see convergence, apply the [prefix estimate in Step 3](../README.md)
to a maximizing word of length $N$. Put $t=\lceil 3\log_2 N\rceil$.
For large $N$ there is a gap in the prefix at distance at least $N/(4t)$
from each gap immediately before a top-$t$ label. The forbidden regions
cover at most $N/2+t$ gaps and the suffix has fixed length $n$. Inserting
the new maximum there preserves the required form. Choose one occurrence
per pattern and extend it using the inserted maximum. The extensions are
distinct by deleting their maximum. If an extension occurs in the old
word with maximum among the top $t$, one of the two masks must fail the
prefix deviation test with threshold $N/(32t)$, by equality of the
insertion ranks. The number of such extensions is at most twice the
number of failing masks, hence at most
$4(N+1)2^N\exp(-N/(512t^2))$. The other old extensions avoid the top
$t$ labels and number at most $2^{N-t}$. Therefore

$$
            E_{N+1}/2^{N+1}\ge E_N/2^N-O(N^{-3}).
$$

The decreases are summable and the scores are bounded after normalization,
so the normalized scores converge to a positive limit. In particular
$E_{N+1}/E_N\to2$. At every tested gap we still have
$E_N/L_g\ge m^2/(2(n+1))$. The limit may depend on $m$. This leaves open
a bound depending on the density floor and any stronger result for
actual greedy rows. The maximization here fixes a suffix and does not
implement the greedy row rule.

## Reproduction

Run the following from the lab root with Python 3.9 or later, standard
library only. It exhausts all masks of the two words for $1\le m\le6$
and also checks each with every prefix of length three for $1\le m\le3$.

```python
from itertools import permutations
from collections import defaultdict

def ranks(word, g):
    result = defaultdict(set)
    for bits in range(1 << len(word)):
        sub = [v for k, v in enumerate(word) if bits >> k & 1]
        order = {v: i for i, v in enumerate(sorted(sub))}
        result[tuple(order[v] for v in sub)].add(bin(bits % (1 << g)).count("1"))
    return result

checks = 0
for m in range(1, 7):
    n = 2*m + 3
    p = list(range(1, m+1)) + [n-1] + list(range(m+1, 2*m+1)) + [n-2, n]
    inv = [p.index(i) + 1 for i in range(1, n+1)]
    for word, start in [(p, n-1), (inv, n-2)]:
        assert n-start + abs(word[start-1]-word[-1]) == 3
        prefixes = [()] + (list(permutations(range(3))) if m <= 3 else [])
        for u in prefixes:
            host = [n+1+i for i in u] + word
            d = len(ranks(u, 0))
            for g in range(start, n):
                r = ranks(host, g + len(u))
                extra = sum(len(s)-1 for s in r.values())
                assert len(r) >= m*m*d and extra <= 2*(n+1)*d
                if not u:
                    assert len(r) >= m*(m+1) and extra <= 2*n
                    assert all(len(s) == 1 or list(t) == sorted(t)
                               for t, s in r.items())
                checks += 1
print(checks, "gap checks")
```

Expected output is `72 gap checks`.

## Credit and review

OpenAI Codex developed the counterexamples and ran the finite check
with Python 3.9.6. The bounds for arbitrary lengths use the argument above.
