# A fixed neighborhood for adjacencies on almost all rows

**Candidate partial result, 1 January 2027 UTC.** In the [greedy rows](README.md)
for [A371823](https://oeis.org/A371823), call a gap $g$ a bond if the
entries in positions $g,g+1$ differ by one. There is an absolute
constant $K$ for this sequence such that, outside a set of at most

$$
                    \sqrt N\exp\!\big(O((\log\log N)^2)\big)
                        =N^{1/2+o(1)}
$$

row indices up to $N$, **every bond is within $K$ gaps of the gap
immediately before one of the two largest labels**.

The [previous estimate](adjacencies.md) gives a distance of order
$\sqrt n$ with no exceptional rows. The [adjacent maxima result](maxima.md)
rules out a particular bond at every sufficiently late step. Here
the bond may involve two old entries. The conclusion permits bonds
inside the fixed neighborhoods, and does not settle the conjecture.

## 1. From growth of the score to ambiguity at a gap

Write $D_n$ for the score including the empty pattern and
$\rho_n=D_n/2^n$. From [Steps 2 and 3](README.md) we have
$\rho_n\to\rho>0$ and $\sum_n|\rho_{n+1}-\rho_n|<\infty$. In particular

$$
 b_n=\max(0,D_{n+1}/D_n-2)
       =2(\rho_{n+1}-\rho_n)_+/\rho_n,\qquad \sum_n b_n<\infty.
$$

Fix the actual row of length $n$. For a pattern $P$ let $R_g(P)$
contain the numbers of selected positions among the first $g$ over
all masks realizing $P$. Set

$$
                A_g=D_n^{-1}\sum_P(|R_g(P)|-1).
$$

Each key $(P,j)$ with $j\in R_g(P)$ produces a distinct extension by
inserting a maximum after $j$ entries. Let $\Omega_g$ count these
extensions already present in the row. By the [insertion and bond
inequalities](adjacencies.md),

$$
                 A_g\le b_n+\Omega_g/D_n,\qquad
                 A_g\ge1/3\ \text{at a bond}.                  \tag{1}
$$

The lower bound uses only that consecutive positions carry consecutive
values. The upper bound uses competition with the unrotated insertion.

## 2. Comparing two cuts

Use natural logarithms except in $\log_2$. Let $r$ be a sufficiently
large real number, put $f(r)=r^2/(\log r)^6$, and suppose the gap $g$
has distance at least $r$ from the gaps immediately before the top $t$
labels, where $1\le t\le\lceil20\log_2 r\rceil$. For any gap $h$ with

$$
               u=|h-g|\le 300 r^2/(\log r)^5
$$

we claim, for $n-t\ge4$,

$$
       A_g\le b_n+\frac{D_{n-t}}{D_n}+O(r^{-20})+6r A_h .       \tag{2}
$$

All constants are independent of $n,r,g,h,t$. In particular the
direction of motion need not be chosen separately for different
large labels.

For each overlap choose a mask $S$ realizing its key $P,j$ at $g$
and a mask $T$ realizing the old extension. Each of the two assignments
is injective. If the largest selected label on $T$ is outside the top
$t$, there are at most $D_{n-t}$ such extensions. Removing the largest
$t$ labels leaves a rotation of the earlier greedy row, and each such
rotation competed when that row was chosen.

For all other keys let $i$ be the position of the maximum on $T$,
$e=i-1$ and $x=|e-g|\ge r$. Then $T'=T\setminus\{i\}$ represents $P$.
Write $F_z(S)$ for the number selected in the first $z$ places. Thus

$$
                     F_g(S)=F_e(T')=j.
$$

If $|R_h(P)|=1$, we also have $F_h(S)=F_h(T')$. Therefore
$F_g(S)-F_h(S)=F_e(T')-F_h(T')$. Replacing $T'$ by $T$ changes the
right side by at most one. In uniform unrestricted masks the two signed
interval counts have means $(g-h)/2$ and $(e-h)/2$, differing by
$x/2$ in absolute value. At least one deviates by at least $x/8$
for $x\ge4$. Both intervals have length at most $u+x$. For a fixed
choice of $i$ the [binomial tail estimate](maxima.md) and injectivity
bound the number of such keys by

$$
                        4\cdot2^n\exp\left(-\frac{x^2}{32(u+x)}\right).
$$

The exponent in magnitude is at least $r^2/[32(u+r)]$, which grows
at least as a constant times $(\log r)^5$. Even after summing over
$t$ choices and dividing by $D_n$, the bound is $O(r^{-20})$.

For the remaining keys $|R_h(P)|\ge2$. Discard the masks $S$ for
which $F_g(S)-F_h(S)$ differs from $(g-h)/2$ by more than $r$.
For $u>0$ there are at most $2^{n+1}e^{-2r^2/u}$ such masks, again
$O(r^{-20}D_n)$. For $u=0$ none need to be discarded. Now every
rank at $h$ allows at most $2r+1$ possible integer ranks at $g$,
since the signed difference lies in an interval of length $2r$.
Summing $|R_h(P)|\le2(|R_h(P)|-1)$ over these parents gives at
most $6r A_h D_n$ remaining keys. This proves (2).

## 3. Moving to successively larger distances

Put $T=\sqrt n\log n$. For large $n$, at any gap at distance at least
$T$ from the gaps before the largest $\lceil20\log_2 T\rceil$ labels,

$$
                           A_g\le b_n+O(T^{-20}).               \tag{3}
$$

Indeed the small-maximum tail just used is $O(2^{-\lceil20\log_2 T\rceil})$
after normalization. At any remaining overlap $F_g(S)=F_e(T)$.
The prefix lengths differ by at least $T$, so one count deviates
by at least $T/4$. The bound after summing over the large labels
is $O((\log T)e^{-T^2/(8n)})=O(T^{-20})$.

Fix a large constant $R$. On $[R,\infty)$ the function $f$ is
increasing and $f(r)\ge r^{3/2}$. Starting at $T$, take inverse
steps until the next inverse would be below $R$. This gives

$$
 R\le r_0<f(R),\qquad r_{j+1}=f(r_j),\qquad r_m=T .
$$

For large $n$ there is at least one step. Starting with any gap $g_0$
at distance at least $K=\lceil f(R)\rceil$ from the two top gaps,
use $t_0=2$ and $t_j=\lceil20\log_2 r_j\rceil$ for $j\ge1$.
Choose $g_{j+1}$ at distance at least $r_{j+1}$ from all $t_{j+1}$
specified gaps. The forbidden set contains at most
$(2r_{j+1}+1)t_{j+1}$ integer gaps, which is $o(n)$ uniformly.
Some allowed gap is within that many steps of $g_j$, also if $g_j$
is at an endpoint. This distance is at most
$300r_j^2/(\log r_j)^5$ by $r_{j+1}=f(r_j)$ and the definition of
$t_{j+1}$. Hence (2) applies at each step. For $j\ge1$ we have
$D_{n-t_j}/D_n=O(r_j^{-20})$. At the first step the bound is
$D_{n-2}/D_n=1/4+o(1)$.

Put $P_0=1$ and $P_j=\prod_{\ell<j}6r_\ell$. Iterating (2) and using
(3) at the final gap gives

$$
 A_{g_0}\le 1/4+o(1)+b_n\sum_{j=0}^m P_j+
                            O\left(\sum_{j=0}^m P_jr_j^{-20}\right).    \tag{4}
$$

For the final error $P_j\le r_j^3$ follows by induction using
$6r_j^4\le r_{j+1}^3$ for large $R$. The error is uniformly as
small as desired by increasing $R$, since $r_{j+1}\ge2r_j$.
Take $R$ large enough to make it below $1/64$.

For the growth term we need a sharper estimate. The identity
$r_j=(r_{j+1}/r_j)(\log r_j)^6$ telescopes to

$$
  \sum_{j=0}^m P_j\le2P_m
   =2\frac{T}{r_0}\prod_{j<m} 6(\log r_j)^6
   \le\sqrt n\exp\!\big(O((\log\log n)^2)\big).
$$

Here $m=O(\log\log n)$ since $\log r_j$ grows by a factor of
at least $3/2$ at each step. If $g_0$ is a bond, (1) and (4) now
force $b_n\sum P_j\ge1/16$ for large $n$. Summing over the row
indices supporting even one such bond and using $\sum_n b_n<\infty$
proves the claimed bound. Initial rows can be absorbed in its constant.

## Scope and review

This argument extends the comparison of two cuts in [the proof for
adjacent maxima](maxima.md). The shorter signed interval comparison
in (2) and the telescoping estimate in (4) are the main steps to
check. No effective value of $K$ or classification inside the
neighborhoods is claimed. OpenAI Codex developed the argument for
independent review.
