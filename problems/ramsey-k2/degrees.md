# Degree restrictions without assuming any symmetry

**Candidate partial result, 1 January 2027 UTC.** For the two
[unresolved orders](row12.md) write $G$ for an avoiding red graph.
These assertions concern arbitrary graphs, including those with trivial
automorphism group.

* At order 32 for $(5,14)$, every red degree is **10, 11 or 12**.
* At order 33 for $(5,15)$, every red degree lies in **9 through 12**
  or every red degree lies in **10 through 13**. In particular, the
  two extreme degrees 9 and 13 cannot occur in the same graph.

## A bound for a specified neighbor

Use $N$ for the order and $q=N-1$. Fix a first color with codegree
cap $a$ and let the other color have cap $b$. Take a vertex $u$ and
its set $S$ of first-color neighbors of size $d$. For another vertex
$z$ write $r_z$ for its first-color codegree with $u$, so
$e_z=a-r_z\ge0$. Then $z$ has exactly
$d-[z\in S]-a+e_z$ neighbors of the other color in $S$.

Fix $v\in S$, let $B(v)$ denote its other-color neighbors, and put
$h=|B(v)|$. None of them is $u$. Count the common other-color
neighbors of $v$ with the other $d-1$ members of $S$, by middle vertex.
Each $z\in B(v)$ has to omit $v$ itself, giving

$$
\begin{aligned}
 b(d-1)
 &\ge \sum_{z\in B(v)}(d-a-1-[z\in S]+e_z)\\
 &= (d-a-1)h-(d-1-r_v)+\sum_{z\in B(v)}e_z. \tag{1}
\end{aligned}
$$

Here $|B(v)\cap S|=d-1-r_v$. In particular we can drop the nonnegative
sum in (1). This keeps information about one neighbor that can be lost
in an average over $S$.

## Starting intervals

Let $X$ be the sum of the other-color degrees of all vertices in $S$.
Summing first-color codegrees with $u$ shows
$X=(q-1)d-\sum_{z\ne u}r_z\ge(q-1)d-qa$. The $d$ other-color
neighborhoods are subsets of the $q$ vertices excluding $u$. If
$X=kq+l$, $0\le l<q$, the sum over all points of their ordered pair
counts is minimized by $q-l$ incidence counts $k$ and $l$ counts
$k+1$. Moving one incidence from a count to a count at least two
smaller strictly decreases the sum. Thus

$$
                     qk(k-1)+2kl\le b\,d(d-1).                 \tag{2}
$$

Even the weaker Cauchy bound $X^2\le q(X+b\,d(d-1))$ gives the
starting intervals. The [order-32 calculation](attempts/four-eight.md)
gives red degrees 10 through 13. The
[order-33 calculation](attempts/review29-symmetry.md) gives 9 through 13.

## Order 32

If $u$ has red degree 13, take red first. Then $X\ge30\cdot13-31\cdot4=266$.
Already $X=267$ gives $k=8,l=19$ and the left side of (2) is
$2040>13\cdot13\cdot12=2028$. This left side is nondecreasing in $X$.
Hence $X=266$ and all 31 red codegrees with $u$ equal four.
The 13 neighbors have total red degree $13\cdot31-266=137$, so
at least one has red degree ten, with $h=21$. For this neighbor
(1) requires $156\ge8\cdot21-(12-4)=160$, impossible.

## Order 33

Suppose there are vertices of red degrees 13 and 9.

* If they are red-adjacent take red first and $d=13$. Then $h=23$
  and (1) requires $168\ge8\cdot23-12+r_v\ge172$.
* If blue-adjacent take blue first and put the red-degree-nine
  vertex at $u$. Then $d=23$ and $h=13$. Their common blue count
  is at least $31-9-13=9$ by inclusion-exclusion in red.
  Hence (1) requires $88\ge8\cdot13-22+9=91$.

Both colors are impossible. This proves the two restrictions without
any assumption about repeated neighborhoods or group actions.

OpenAI Codex developed the argument for review. It does not exclude
all the remaining degree sequences.

## An extra restriction at order 33

If $u$ has extreme red degree 13 or 9, take the first color as in the
corresponding bullet above, so $d=13$ or 23 and $d-a-1=8$.
Each neighbor in $S$ has other-color degree at most
$H=22$ or 12 respectively, by the incompatibility just proved.
Let $m=Hd-X$ and $E=\sum_{z\ne u}e_z$. In both cases
$E=X-(q-1)d+qa=11-m$.

In (1) use $d-1-r_v=8+e_v$ and $b(d-1)=8H-8$. Rearranging gives

$$
             \sum_{z\in B(v)}e_z\le 8(H-|B(v)|)+e_v .
$$

Sum over $v\in S$. Every $z\ne u$ has at least eight other-color
neighbors in $S$, so $8E\le 8m+E$. Since $E=11-m$, this gives
$6\le m\le11$. In particular **at most five units of first-color
codegree deficit** are possible at an extreme vertex.

## Checks

Run `python3 -B degrees.py` beside this note. [The checker](degrees.py)
tests the two counts on every labeled graph of orders two through six
with a specified root, computes the starting intervals, checks the unique
feasible $X$ at order 32 and evaluates the three contradictions. See
[the log](degrees.txt). It uses Python 3.9.6 with assertions enabled
and no external dependencies. The final summed estimate is algebraic.
