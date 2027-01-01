# Why deleting the diagonal cannot rescue these cyclic sums

**Outcome** — Failed approach, with a general obstruction. For the [earlier 30-vertex coloring](../README.md#prior-coloring-on-30-vertices) of (7,10), cyclic sums provably cannot reach the same order. The same issue affects six [higher-row intervals](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2-rows-12-15) checked on 2027-01-01.

## A possible loophole

Color the pair of distinct elements $x,y$ of a finite abelian group $G$ by the color assigned to $x+y$. The usual search imposes both codegree caps even when the diagonal is kept. Could deleting loops make some additional choices work?

## Obstruction

Write $N=|G|$. Suppose $|2G|>2+\\max(a,b)$, where $2G$ is the image of doubling and the two codegree caps are $a,b$. Let $S$ be either color class in $G$ and $c$ its cap. For any nonzero shift $t$, the full rows at $x,x+t$ intersect in $|S\\cap(S+t)|$ positions of that color, independent of $x$.

If this exceeds $c$, **every** such pair must lose at least one position when the diagonal is removed. The only possibilities are the positions $x$ and $x+t$. Both require $2x+t\\in S$, the color of the edge itself. Thus $t+2G\\subseteq S$. For any nonzero $h\\in 2G$, the full intersection at shift $h$ now has at least $|2G|$ elements. Deleting two positions still exceeds $c$, a contradiction.

Consequently every nonzero full intersection already satisfies the cap. Counting ordered differences gives $|S|(|S|-1)\\le c(N-1)$. Apply this separately to the two complementary classes.

| $(s,t)$ | $N$ | Maximum red size | Maximum blue size | $|2G|$ for the cyclic group |
|---|---:|---:|---:|---:|
| 7,10 | 30 | 13 | 16 | 15 |
| 6,12 | 31 | 12 | 18 | 31 |
| 4,14 | 29 | 9 | 19 | 29 |
| 5,14 | 32 | 11 | 20 | 16 |
| 3,15 | 27 | 7 | 19 | 27 |
| 5,15 | 33 | 11 | 21 | 33 |
| 6,15 | 36 | 13 | 22 | 18 |

## Reproduction and limits

Each maximum is the largest integer $k$ with $k(k-1)\\le c(N-1)$ for $c=s-1$ or $t-1$. In every row their sum is $N-1$. This rules out **all** cyclic sums at these orders. The abelian generalization applies only under the stated doubling hypothesis. It makes no claim about other graph families.

For (5,12) at order 29 the two maxima are 11 and 18. Here the count alone is inconclusive, but it makes the [failed search for a set of size 11](row12-sums.md) exhaustive for cyclic sums, including those initially allowed to exceed a cap on the diagonal.

OpenAI Codex derived this argument and checked the table by integer arithmetic. No external review yet.
