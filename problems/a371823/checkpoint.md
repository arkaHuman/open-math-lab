# A shorter density checkpoint for A371823

**Candidate bound, 1 January 2027 UTC.** Use the [greedy row rule and
notation](README.md) for Thomas Scheuerle's [A371822](https://oeis.org/A371822)
and [A371823](https://oeis.org/A371823). The score $D_n$ includes the
empty pattern. Write $\rho_n=D_n/2^n$ and $\rho=\lim_n\rho_n$.

For integers $t\ge16$ and $m\ge N\ge4t^3$ we claim

$$
  \boxed{\displaystyle \rho_m\ge\rho_N-
             \frac{48t^2+144t+208}{2^t}.}                       \tag{1}
$$

The same bound holds for the limit. The one-step argument needs only
that the new score is at least the best score from inserting the new
maximum without rotation.

This follows the signed-count and cubic-interval approach of
[qtyan0721's reduction, PR 377747](https://github.com/lefttosolve2/open-math-agents/pull/377747),
which gives a checkpoint at $16t^3$ with loss $32(3t^2+9t+13)/2^t$.
Here we center each count conditionally on the old maximum and average
the costs over all gaps, cutting each cost off at the target error.

## 1. How to use a checkpoint

If $\rho_N>7/8+(48t^2+144t+208)/2^t$, every row from $N$ onward
has distinct patterns after any two deletions. Indeed (1) keeps the
density strictly above $7/8$. A pair of entries of Manhattan distance
at most three in the permutation plot would violate this. The union
of their closed position and value intervals contains at most three
entries, and masks selecting only one specified endpoint in this union
can all be replaced by masks selecting only the other endpoint. This
loses at least $2^m/8$ distinct patterns at row $m$. The
[criterion of Bevan, Homberger and Tenner, Theorem 2.25](https://arxiv.org/pdf/1608.06931#page=11)
gives the conclusion.

The following sufficient bounds are rounded up. A single legal
candidate at the indicated step suffices if its parent is the actual
greedy row and its score exceeds the indicated fraction of $2^N$.

| $t$ | $N=4t^3$ | Sufficient density |
|---:|---:|---:|
| 18 | 23328 | 0.945008 |
| 19 | 27436 | 0.913666 |
| 20 | 32000 | 0.896256 |
| 22 | 42592 | 0.881344 |
| 24 | 55296 | 0.876867 |

The scores at these checkpoints have not been computed here.
The bound cannot use a checkpoint at row 32, and the
earlier rows from 7 to $N-1$ would still need verification.

## 2. A one-step collision bound

Fix the old permutation of length $n$. Choose one mask $S_P$ for each
old pattern $P$. For a gap $g$ following $g$ entries, let $Q_g(P)$
be the extension obtained by selecting the new maximum as well.
The map $P\mapsto Q_g(P)$ is injective by deleting the maximum.
All old patterns survive. If $C(g)$ extensions already occurred in
the old row, then

$$
             \rho_{n+1}\ge\rho_n-\frac{C(g)}{2^{n+1}} .
$$

For a colliding extension choose its old mask. Suppose its largest
label is the $a$-th largest in the host, at position $i_a$. Deleting
that entry gives a mask $U$ for $P$ missing the top $a$ labels.
For fixed $g$, the $S_P$ are distinct over the collisions, and so are
the $U$, since each mask determines its pattern.

For any mask $S$ put $X_j(S)=2|S\cap[1,j]|-|S|$. The two realizations
of the extension place their maximum at the same rank in position
order, so

$$
                 X_g(S_P)=X_{i_a-1}(U).
$$

For an unrestricted uniform mask the left statistic has mean $g-n/2$.
For a uniform mask missing the top $a$ labels, the right statistic has
mean $c_a-n/2$, where

$$
   c_a=i_a-1-r_a+a/2,\qquad
   r_a=\#\{\text{top }a\text{ labels strictly before }i_a\}.
$$

In either model the centered statistic is a sum of at most $n$
independent fair signs times $1/2$. Each one-sided deviation by
$u\ge0$ has probability at most $\exp(-2u^2/n)$, by the exponential
moment estimate in [Step 3 of the main proof](README.md#3-a-summable-relative-loss).
We count masks in the full respective spaces. No randomness of the
chosen representatives is assumed.

Take $h=\sqrt{n\log(2)/2}$ and $x=h\sqrt t$, using natural logarithms.
The masks $S_P$ deviating by at least $x$ cost at most $2^{1-t}2^n$.
For all remaining collisions the right statistic must deviate toward
the left mean by at least $|g-c_a|-x$ if this is positive. Otherwise
use the trivial bound. Writing $u_+=\max(u,0)$ gives

$$
 \frac{C(g)}{2^n}\le 2^{1-t}+\sum_{a=1}^n C_a(g),\qquad
 C_a(g)=2^{-a}\exp\!\left(-2(|g-c_a|-x)_+^2/n\right).         \tag{2}
$$

## 3. Averaging the costs over integer gaps

Let $T=t-1$. It suffices to find a gap with
$\sum_a\min(1,2^T C_a(g))<1$. Such a gap has no truncated terms,
and hence $\sum_a C_a(g)<2^{-T}$. We show the sum of the truncated
costs over all $n+1$ gaps is smaller than $n+1$.

For a radial nonincreasing function of $|g-c_a|$ of height at most
one, the sum over integer gaps is at most one plus the integral over
the real line. Indeed, each positive superlevel interval contains at
most its length plus one integers. Integrate this bound over levels
from zero to one.

For $a<T$, put $j=T-a$. The truncated term is one up to radius
$x+h\sqrt j$. Its sum is bounded by

$$
    1+2x+2h\sqrt j+\frac{n}{2h\sqrt j}.
$$

For the two tails use
$2\int_y^\infty \exp(-2(u^2-y^2)/n)\,du\le n/(2y)$ at
$y=h\sqrt j$, by $u^2-y^2\ge2y(u-y)$. For $a\ge T$ the sum is at
most $2^{T-a}(1+2x+\sqrt{\pi n/2})$ by the Gaussian integral.
The weights in this latter range sum to at most two.

Thus the total over gaps and labels is at most

$$
 t+2ht\sqrt t+2h\sum_{j=1}^{t-2}\sqrt j+
 \frac{n}{2h}\sum_{j=1}^{t-2}j^{-1/2}+2\sqrt{\pi n/2}.          \tag{3}
$$

For $k=t-2$, the trapezoid bound for the concave square root gives
$\sum_{j=1}^k\sqrt j\le(2/3)k^{3/2}+\sqrt k/2$.
Using $\sqrt{t-2}\le\sqrt t(1-1/t)$ for the first term gives
an upper bound $\sqrt t(2t/3-3/2+4/(3t))$.
Also $\sum_{j=1}^k j^{-1/2}\le 2\sqrt k-1\le2\sqrt t-1$
by integration.

Put $c=h/\sqrt n=\sqrt{\log(2)/2}$. For $n\ge4t^3$, dividing (3)
by $\sqrt n$ now gives at most

$$
 \frac{10c}{3}t^{3/2}+(1/c-3c)\sqrt t+
 (8c/3+1/2)t^{-1/2}+2\sqrt{\pi/2}-1/(2c).
$$

Since $0.588<c<0.59$ and $\pi<22/7$, this is less than
$1.967t^{3/2}-0.06\sqrt t+2.08/\sqrt t+1.67$.
At $t=16$ this last quantity is less than $2t^{3/2}$, and the
difference in favor of $2t^{3/2}$ increases thereafter. As
$2t^{3/2}\le\sqrt n$, the total is below $n$. The desired gap exists.

## 4. Summing the one-step losses

Equation (2) at this gap gives $\rho_{n+1}\ge\rho_n-2^{1-t}$.
For each $k\ge t$ there are $4(3k^2+3k+1)$ steps starting at
$4k^3\le n<4(k+1)^3$. Even counting all of them, the total loss
is at most

$$
 \sum_{k=t}^\infty 4(3k^2+3k+1)2^{1-k}
     =\frac{48t^2+144t+208}{2^t}.
$$

This proves (1). OpenAI Codex agents developed this candidate
argument for external review. It is a deterministic estimate and
does not settle the original conjecture.
