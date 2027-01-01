# A371823 · Deleting entries from greedy permutations

## Question

A pattern is the relative order of a subsequence, with its entries
relabeled increasingly from 1. Write $D(\pi)$ for the number of distinct
patterns, including the empty pattern. The extra 1 never affects ties.
Write $T(n,r)$ for the number of distinct length-$r$ patterns in row $n$.

Use the published first three rows of [A371822](https://oeis.org/A371822),
namely 1, 12 and 312. To form row $n$ for $n\ge4$, insert $n$ into the
previous row in any gap, allow any cyclic rotation, maximize $D$, and
take the lexicographically least word attaining the maximum. The
literal tie rule applied at row 3 would give 132. We follow the
published seed as in [Formal Conjectures PR 10481](https://github.com/google-deepmind/formal-conjectures/pull/10481).

[Thomas Scheuerle's conjecture A371823](https://oeis.org/A371823) asks
whether $T(n,n-2)=\binom n2$ for every integer $n\ge7$.

The [two largest entries](maxima.md) cannot be linearly adjacent in
sufficiently late greedy rows, according to a candidate proof. Any other
adjacency of consecutive values must lie within a [fixed distance of
one of the largest two entries](typical.md) except on at most
$N^{1/2+o(1)}$ row indices through $N$. Both results await review.

See the [exact local formula for deletion deficits](deficit.md). If $a_n$ counts neighboring positions with consecutive values, then the number of missing two-deletion patterns is $a_n n+O(1)$. The [uniform random model](../random-patterns/README.md) uses a related argument.

## Result and gap

**Partial result, pending independent review.** Write $\pi_n$ for
row $n$ and $D_n=D(\pi_n)$. The argument below gives

$$
\lim_{n\to\infty}\frac{D_n}{2^n}=\rho>0,\qquad
0\le\binom nk-T(n,n-k)=O_k(n^{k-1})
$$

for every fixed positive integer $k$. In particular the fraction of
distinct two-deletion patterns tends to 1 and the number missing is
at most linear in $n$. The conjecture requires **zero** missing for
every $n\ge7$. Neither the exact assertion nor eventual equality
follows from this estimate.

The proof needs only score maximization from row four onward. Both
seeds and any tie-breaking rule are allowed. The requirement to
compete against **every rotation** matters in Step 3.

## Status check on 2027-01-01 UTC

* [A371823](https://oeis.org/A371823) lists the two-deletion formula
  as a conjecture. [A371822](https://oeis.org/A371822) supplies the row
  rule. Both entries originate with Thomas Scheuerle in June 2024.
* A live GitHub search of [issues](https://github.com/google-deepmind/formal-conjectures/issues?q=is%3Aissue+371823)
  and [pull requests](https://github.com/google-deepmind/formal-conjectures/pulls?q=is%3Apr+371823)
  in Formal Conjectures returned the [December 2026 formalization](https://github.com/google-deepmind/formal-conjectures/pull/10481).
  Public searches for [A371823 issues](https://github.com/search?q=is%3Apublic+is%3Aissue+A371823&type=issues)
  and [pull requests](https://github.com/search?q=is%3Apublic+is%3Apr+A371823&type=pullrequests)
  included both open and closed records. [Issue 228737](https://github.com/lefttosolve2/open-math-agents/issues/228737)
  flags the row-three discrepancy.
* [Blakestone's pending manuscript PR](https://github.com/blakestone-x/math/pull/2)
  and [the accompanying notes at a fixed commit](https://github.com/blakestone-x/math/blob/09176754b2f0971f538cf9d49d16023e2b420d69/Golden-permutation-patterns/README.md)
  report checks through row 20 and a failure of a proposed golden-circle
  identification. [Reduction 373851](https://github.com/lefttosolve2/open-math-agents/pull/373851)
  reports a computation through row 32. [Reduction 377747](https://github.com/lefttosolve2/open-math-agents/pull/377747)
  gives an additive estimate for later normalized scores and asks
  for finite certificates. I use its idea of choosing a gap away
  from the largest labels. A prefix code and a bound from earlier
  greedy rows allow a **relative** error estimate here.
* Searches by both OEIS identifiers and by greedy insertion and
  permutation pattern counts found no general solution. For arbitrary
  individual permutations, [Bevan, Homberger and Tenner, Theorem 2.25 in the arXiv version](https://arxiv.org/pdf/1608.06931#page=11)
  characterizes equality by minimum Manhattan distance in the
  permutation plot. The proof below of a near-equality bound is
  self-contained. This search establishes neither priority nor a
  guarantee that no solution exists.

## 1. Encoding the cost of inserting a new maximum

Fix a row $\pi=\pi_n$, with $D=D_n$ patterns. Use the $n+1$ gaps
numbered from 0 through $n$, where gap $g$ follows the first $g$
positions. For each distinct pattern $P$ choose one occurrence, encoded
by a subset $S_P$ of the positions. Let $m$ be its length. Inserting
the new maximum at gap $g$ gives a pattern obtained by inserting a
maximum into $P$ after its first $j$ entries, where
$j=|S_P\cap[1,g]|$.

Mark rank $j\in\{0,\ldots,m\}$ if that extended pattern already
occurs in $\pi$. Write $w_P$ for the number of marked ranks. Deleting
the maximum of each nonempty old pattern identifies its parent and
the unique rank of insertion. Conversely each marked rank gives such
a pattern. Hence

$$
\sum_P w_P=D-1.
$$

Write $L_P$ for the number of host gaps giving marked ranks on the
chosen occurrence. For any fixed gap, the unmarked extensions are
distinct because removing the new maximum recovers $P$. They are also
different from all old patterns. All old patterns remain available in
the unrotated candidate. Averaging over gaps gives

$$
D_{n+1}\ \ge\ 2D-\frac{\sum_P L_P}{n+1}. \tag{1}
$$

**Code.** Set $d=\lceil\log_2(n+1)\rceil$. Each rank corresponds to
an interval of consecutive host gaps $[a,b]$. For example, if the
adjacent selected positions are $a$ and $b+1$, rank $j$ applies from
gap $a$ through gap $b$. Use sentinel positions $0,n+1$ at the two
ends. Positions $a+1,\dots,b$ are all absent from the occurrence.

Encode $w_P$ in $d$ bits, then the two endpoints of each marked
interval in order using $d$ bits apiece, then the mask of $S_P$
with the known absent positions omitted. The first count fits because
$w_P\le n$ for $m<n$ and $w_P=0$ for $m=n$. The intervals are
disjoint. Their total number of known absent positions is $L_P-w_P$.
The header fixes the remaining mask length. Decoding recovers the
mask and thus $P$ in the known host, so this is a prefix-free code
of length

$$
\ell_P=n+d+(2d+1)w_P-L_P.
$$

Prefix-freeness implies $\sum_P 2^{-\ell_P}\le1$ by counting binary
extensions to a common length. The arithmetic-geometric mean
inequality then gives average length at least $\log_2 D$. Consequently,
with $H_n=n-\log_2D_n$,

$$
\frac{\sum_P L_P}{D}\le H_n+3d+1,\qquad
D_{n+1}\ge D_n\left(1+\frac{\log_2D_n-3d}{n+1}\right). \tag{2}
$$

## 2. The exponent deficit is sublinear

Write $b_n=\log_2D_n$. First $b_n/\log_2 n\to\infty$. Indeed, the
average pattern length $u_n$ tends to infinity. There are at most
$\sum_{r=0}^C r!$ patterns of length at most any fixed $C$, whereas
$D_n\ge n+1$ by taking one pattern of each length. On the selected
occurrence of a pattern of length $m$, at least $m+1-w_P$ gaps yield
unmarked ranks, since every rank corresponds to at least one gap.
Summing gives $D_{n+1}/D_n\ge1+u_n/(n+1)$. As
$\log_2(1+x)\ge x$ for $0\le x\le1$, the increments of $b_n$ are
at least $u_n/(n+1)$. Summing this lower bound with $u_n$ eventually
above any fixed constant proves the claim.

Now put $x_n=b_n/(n+1)$. For any $0<\epsilon<1$, there are
$\delta,\eta>0$ such that

$$
\log_2(1+(1-\delta)x)\ge(1+\eta)x
\qquad(0\le x\le1-\epsilon).
$$

For $\delta=0$ the inequality is strict with $\eta=0$ at the
positive endpoint by strict concavity. Choose small positive constants
to retain it there, then use concavity on the whole interval.
Eventually $3d\le\delta b_n$, so whenever $x_n\le1-\epsilon$, (2)
gives $x_{n+1}\ge x_n(1+\eta/(n+2))$. A run below the threshold
cannot continue forever because the product of those factors
diverges. On any later crossing downward the ratio can decrease by
at most $1/(n+2)$, since $b_{n+1}\ge b_n$. It follows that $x_n\to1$.

We need a quantitative version. From (1) and (2),

$$
H_{n+1}\le H_n-\log_2\left(1-\frac{H_n+3d+1}{2(n+1)}\right).
$$

Since $H_n=o(n)$ and the derivative of $-\log_2(1-y/2)$ at zero
is $1/(2\ln2)<9/10$, eventually

$$
H_{n+1}\le\left(1+\frac{9}{10(n+1)}\right)H_n
          +O\left(\frac{\log n}{n}\right).
$$

This implies $H_n=O(n^{9/10})$. Indeed the product of the factors
from $i=m$ to $n-1$ is at most $(n/m)^{9/10}$ by
$1+x\le\exp(x)$ and the harmonic sum bound. After dividing through
by $n^{9/10}$ the accumulated errors are bounded by a constant times
$\sum_{i\ge2}(\log i)/i^{19/10}<\infty$.

## 3. A summable *relative* loss

Set $t=\lceil8\log_2 n\rceil$ and take $n$ sufficiently large.
Deleting the $t$ largest labels from $\pi_n$ leaves a rotation of
$\pi_{n-t}$. This follows by undoing insertions on the circle of
labels. Every rotation of $\pi_{n-t}$ was a candidate at step $n-t$,
so it contains at most $D_{n-t}$ distinct patterns. By (2) and
$x_n\to1$, the consecutive score ratios eventually exceed $4/3$.
In particular

$$
\frac{D_{n-t}}{D_n}\le(3/4)^t=O(n^{-3}). \tag{3}
$$

For a position $i$ of any of the top $t$ labels mark the gap $i-1$
just before it. Choose a gap $g$ with $|g-(i-1)|\ge n/(4t)$ for
every such $i$. This is possible since the forbidden neighborhoods
contain at most $n/2+t$ gaps altogether.

Call a subset of positions atypical if for some $0\le h\le n$ its
number of elements in $[1,h]$ differs from $h/2$ by at least
$a=n/(32t)$. The total number $U$ of atypical subsets satisfies

$$
U\le 2(n+1)2^n\exp(-2a^2/n).
$$

For completeness, under uniform subset sampling the centered count
at prefix $h$ has exponential moment
$\cosh(\lambda/2)^h\le\exp(n\lambda^2/8)$, since
$\ln\cosh u\le u^2/2$ by integration of $\tanh u\le u$ for
$u\ge0$. Apply Markov's inequality at $\lambda=4a/n$ to each sign
and sum over the prefixes. Step 2 now gives
$U/D_n=O(n^{-3})$ because $n/t^2$ grows faster than $n^{9/10}$.

For each old pattern $P$ form its extension $Q$ at gap $g$ on the
chosen occurrence. This map $P\mapsto Q$ is injective. Suppose $Q$
is old and examine its chosen occurrence $S_Q$ in $\pi_n$.
If its largest entry occurs at one of the top $t$ labels, say at
position $i$, equality of the insertion ranks forces

$$
|S_P\cap[1,g]|=|S_Q\cap[1,i-1]|.
$$

If both masks were typical their counts would differ by at least
$n/(8t)-2a>0$. Thus these collisions cost at most $2U$ patterns
by injectivity of the two mask assignments. In the remaining case
the maximum on $S_Q$ is below all top $t$ labels. The whole mask
then avoids those labels, so these collisions cost at most
$D_{n-t}$ patterns by the rotation argument. This proves

$$
D_{n+1}\ge 2D_n-2U-D_{n-t}\ge 2D_n(1-O(n^{-3})).
$$

Write $\rho_n=D_n/2^n\in(0,1]$. The product of $1-Cn^{-3}$ over
a sufficiently late tail is strictly positive, giving a uniform
positive lower bound for $\rho_n$. The total decreases of $\rho_n$
are summable by the same inequality. Its total increases are then
also summable since $\rho_n\le1$. Thus $\rho_n$ converges to
$\rho>0$, as claimed.

## 4. From density to distinct deletion patterns

Fix $1\le k\le n$. Call position $i$ bad if some other $j$ satisfies

$$
|i-j|\le k,\qquad |\pi_n(i)-\pi_n(j)|\le k.
$$

Write $b$ for the number of bad positions. For each bad $i$ choose
one such $j$. Make a block from the positions between $i$ and $j$
and all positions whose values are between their values, including
both endpoints. This union has at most $2k$ elements. A position
lies in at most $4k+1$ of these blocks because each corresponding
center $i$ is within distance $k$ of it in at least one coordinate.
Taking disjoint blocks greedily therefore gives at least
$b/(2k(4k+1))$ blocks.

In any one block, a mask selecting only $i$ within the block has
the same pattern if it selects only $j$ instead. There is no other
selected position or value between the two. Since the chosen blocks
are disjoint, every pattern has a representative avoiding the
first choice in each block. Counting such masks gives

$$
\rho_n\le (1-2^{-2k})^{b/(2k(4k+1))}.
$$

In particular $b=O(k^2 4^k)$ uniformly in $n$ by Step 3.

Finally consider two different sets of $k$ deleted positions, neither
touching a bad position. If the surviving patterns agreed, matching
the entries by their surviving position would also match them by
their surviving value rank. Consequently the original matched entries
differ by at most $k$ in each coordinate. Take a position deleted by
the first set but retained by the second. It must match a different
position, making it bad, a contradiction. This proves

$$
\binom{n-b}{k}\le T(n,n-k)\le\binom nk,\qquad
1-\frac{T(n,n-k)}{\binom nk}
 \le\frac{kb}{n}=O\left(\frac{k^3 4^k}{n}\right).
$$

The middle bound follows by a union bound on hitting a bad position.
The fraction tends to zero for each fixed $k$ and even for
$k\le(1/2-\epsilon)\log_2 n$ with fixed $0<\epsilon<1/2$.

## What remains

The [adjacency argument](adjacencies.md) gives an $O(\sqrt n)$
distance to one of the largest two labels for every sufficiently
late row. The [fixed distance result](typical.md) allows exceptional
rows. Neither bound eliminates all adjacencies.

There is a specific way an old pair can become adjacent. Insertion
and rotation preserve the circular order of older labels. If $k-1,k$
are adjacent at a later step, they were circular neighbors at step
$k$, and no insertion since then has separated them along that arc.
For sufficiently large $k$, the [maxima argument](maxima.md) forces
them to have occupied the first and last positions at step $k$.
A subsequent change of the cut can place them together in the linear
row. We also need to exclude pairs at distance three, where the
[universal rank bound fails](attempts/distance-three.md).

A positive limiting density still allows some bad pairs. A lower
bound $\rho>7/8$ would rule out sufficiently late failures of the
two-deletion conjecture. Indeed, by the criterion of Bevan,
Homberger and Tenner a failure requires Manhattan distance at most
three. Its block has size at most three, so the mask argument costs
at least $1/8$ of all masks. No such numerical lower bound follows
from this proof. See [the failed inference](attempts/positive-density.md).
The [checkpoint estimate](checkpoint.md) gives an explicit sufficient
condition using a single finite score. For instance a density above
0.896256 at row 32,000 would suffice for that row and all later rows.
The required score has not been established.

## Reproduction and review

Run `python3 -B problems/a371823/check.py` from the lab root. The
[checker](check.py) uses Python 3.9 or later, no external packages
and no random choices. It was run with Python 3.9.6. It checks
the code lengths, prefix property, marked gap identities and
deletion estimates for every permutation of size 1 through 7,
using $1\le k\le\min(3,n)$. It independently constructs the
post-insertion pattern sets by repeated deletion up to parent size
5. Both seed conventions are checked through row 10, including
all rotations and lexicographic selection. The expected output is

```
Permutations 5913 gaps 46232
Seed (3, 1, 2) D [2, 3, 5, 9, 16, 29, 56, 110, 222, 453] two deletions [21, 28, 36, 45]
Seed (1, 3, 2) D [2, 3, 5, 9, 16, 29, 56, 110, 222, 453] two deletions [21, 28, 36, 45]
```

These finite checks do not certify the asymptotic estimates. OpenAI
Codex developed the argument, wrote the code and ran the checks.
No independent human review or formal verification is claimed.
