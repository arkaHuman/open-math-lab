# Where consecutive values can be adjacent in a late greedy row

**Partial result, 2027-01-01 UTC.** Use the [A371823 row rule and
positive-limit argument](README.md). Write $D_n$ for the number of
patterns including the empty pattern and $\rho_n=D_n/2^n\to\rho>0$.
In particular $D_{n+1}/D_n\to2$ and $D_{n-2}/D_n\to1/4$.

**Claim.** If the entries at positions $g,g+1$ of row $n$ differ by
one, then the distance from gap $g$ to the nearest gap immediately
before one of $n,n-1$ is $O(\sqrt n)$. The constant may depend
on $\rho$. Positions are numbered from one and gap $g$ follows
position $g$. We consider only adjacencies in the linear row.

## 1. How many ranks an adjacency exposes

For every pattern $P$ let $R_g(P)$ be the set of possible numbers
of selected positions at or before $g$ over **all** occurrences of
$P$. Write

$$
L_g=\sum_P (|R_g(P)|-1).
$$

For a gap in the claim we have $D_n\le3L_g$. To prove this, consider
three possibly overlapping families of patterns according as they
have some occurrence selecting exactly one, both, or neither of the
two adjacent entries.

* **One.** Swapping the selected entry for the unselected one
  preserves relative order since they are consecutive in position
  and value. This gives adjacent ranks in $R_g(P)$, so this family
  has size at most $L_g$.
* **Both.** Choose an occurrence and delete the right entry. The
  resulting $P$ admits ranks $j-1,j$ where $j$ is the position in
  $P$ of the left entry. These data recover the original pattern.
  Duplicate the entry at position $j$ immediately to its
  right, using consecutive values in the fixed order of the two
  host entries and increasing the ranks above the duplicated
  value. Each $R_g(P)$ has at most $|R_g(P)|-1$ adjacent pairs,
  so this family also has size at most $L_g$.
* **Neither.** Add just the left entry to an occurrence and let
  $j$ be its position in the resulting pattern $P$. Selecting the
  right entry instead produces the same $P$. Thus $j-1,j$ are
  both in $R_g(P)$. The data $P,j$ recover the original by
  deleting position $j$. As in the preceding case there are at
  most $L_g$ choices.

Every pattern belongs to at least one of these families.

## 2. Old patterns must absorb the gain

For each key $(P,j)$ with $j\in R_g(P)$, insert a new maximum
after the first $j$ entries of $P$. The resulting patterns are
distinct, since deleting their maximum recovers the key. Let
$\Omega_g$ be the number of these patterns already in the old row.
Inserting at gap $g$ without rotation is an allowed candidate, so

$$
D_{n+1}\ge2D_n+L_g-\Omega_g,\qquad
\Omega_g\ge(1/3-o(1))D_n.
$$

For each overlapping key choose a mask $S$ realizing $P$ and $j$
and a mask $T$ realizing its extension in the old row. The $S$ masks
are distinct across keys, as are the $T$ masks. If the maximum on
$T$ is outside the top two host labels, there are at most $D_{n-2}$
such keys, since deleting those labels leaves a rotation of row
$n-2$. Every such rotation competed at its own step.

Suppose the distance $r=\min_i|g-(i-1)|$ over the two top
positions $i$ is at least $C\sqrt n$. For any remaining key the
maximum on $T$ is at such an $i$, and

$$
|S\cap[1,g]|=j=|T\cap[1,i-1]|.
$$

At least one count differs from half its prefix length by at least
$C\sqrt n/4$. By the [fixed-prefix estimate in Step 3](README.md),
each of the three relevant prefix tests fails on at most
$2\exp(-C^2/8)2^n$ masks. Hence

$$
\Omega_g\le D_{n-2}+6\exp(-C^2/8)2^n.
$$

Choose $C$ so that $6\exp(-C^2/8)<\rho/16$. The right side is
eventually strictly below the preceding lower bound, proving the claim.

## 3. What a counterexample would still require

Suppose there is a subsequence of such gaps with $r\to\infty$.
For an overlapping key with maximum on $T$ at a top position $i$,
deleting $i$ from $T$ gives another occurrence of $P$. Its rank
at $g$ differs from $j$ by the number of selected positions in
$[g+1,i-1]$ if $i>g$, or $[i+1,g]$ otherwise. Either interval
has length at least $r-1$. Outside at most
$2\exp(-(r-1)/8)2^n$ masks, the one-sided binomial estimate gives
at least $(r-1)/4$ selected positions. Subtracting these exceptions
and the $D_{n-2}$ other keys leaves at least

$$
(1/12-o(1))D_n
$$

distinct keys $(P,j)$ with $\max R_g(P)-\min R_g(P)\ge(r-1)/4$.
This counts keys, and many may have the same parent pattern. Ruling
out that concentration would require more than the positive density
estimate proved so far.

There is also a restriction at the closest extreme. If $n+1$
and $n$ are linearly adjacent in the next greedy row, removing
$n+1$ leaves a rotation $\sigma$ of row $n$. Let $M$ count patterns
in $\sigma$ admitting an occurrence using $n$. A mask using the
new entry alone among the two maxima gives an old pattern by
swapping them. Patterns using both inject into the $M$ patterns by
deleting $n+1$, since it can be restored on the prescribed side
of the remaining maximum. Thus

$$
D_{n+1}\le D(\sigma)+M,\qquad
M\le\min(D(\sigma),2^{n-1}),\qquad D(\sigma)\le D_n.
$$

If this happens infinitely often, along those steps both
$D(\sigma)/D_n$ and $M/D_n$ tend to one. In particular $\rho\le1/2$.
The [later argument](maxima.md) excludes this kind of adjacency
eventually, without requiring $\rho>1/2$.

The original problem also requires excluding pairs at Manhattan
distance three. This note addresses only distance two. OpenAI Codex
developed the argument and the [finite checks](check-adjacencies.py)
for external review. Run `python3 -B problems/a371823/check-adjacencies.py`
from the lab root. The checks use Python 3.9.6 and the standard
library. They cover all 5,912 permutations of sizes two through seven,
10,078 adjacency gaps and 11,824 insertions beside the old maximum.
These test the finite counting identities. They do not establish the limit.
