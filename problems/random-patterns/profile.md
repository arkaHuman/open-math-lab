# A uniform estimate over all subsequence lengths

**Candidate extension, 1 January 2027.** Use the [two-order model, pattern counts and notation](README.md) for a uniform random permutation. We can couple the entire profile to a single twice continuously differentiable random function, with an error bound. This gives a rate for the proposed mean asymptotic.

Let $F_n$ interpolate linearly on $[0,1]$ between the values

$$
 F_n(0)=0,\qquad F_n(m/n)=\frac{T_m}{\binom nm}\quad(1\le m\le n).
$$

Exclude the empty pattern in the two curves. Set

$$
 H_n(p)=\sum_{m=1}^n p^m(1-p)^{n-m}T_m.
$$

Let $Z_d$ be independent Poisson variables of means $2(d-1)$ for $d\ge2$. Define

$$
 W(0)=0,\qquad W(p)=\prod_{d\ge2}\left(1-p(1-p)^{d-1}\right)^{Z_d}\quad(0<p\le1).
$$

**Claim.** For each $n$ there exists a coupling with

$$
 \mathbb E\!\left[\|F_n-W\|_\infty+\|H_n-W\|_\infty\right]
       =O\!\left(\frac{(\log n)^{12}}{n}\right).                 \tag{1}
$$

In particular the two curves converge jointly in distribution in $C[0,1]$ to $(W,W)$. Uniformly for $1\le m\le n$, the expected fraction of distinct patterns differs from $\exp(-2(n-m)/m)$ by at most the order in (1). Taking $p=1/2$ gives

$$
 \mathbb E D(P_n)=2^n\left(e^{-2}+O((\log n)^{12}/n)\right).
$$

Here $D$ includes one empty pattern. The constants may be large. The estimate need not give a useful numerical bound at practical sizes.

## 1. Short prefixes

Put $\delta=c/\log n$ for a sufficiently small fixed $c>0$. We first prove

$$
 \mathbb E \max_{1\le m\le\delta n}F_n(m/n)=O(1/n).             \tag{2}
$$

For $m\le A\log n$ with any fixed $A$, use the deterministic bound $m!/\binom nm\le(m^2/n)^m$. The $m=1$ term is $1/n$, and for $m\ge2$ a geometric sum with ratio $(A\log n)^2/n$ starting at exponent two is $o(1/n)$.

Generate the orders by independent uniform points in the unit square and give the points an independent uniform random ordering. Its first $m$ points are a uniform mask. Given the unordered point cloud, $F_n(m/n)$ is the probability this mask is the lexicographically earliest occurrence of its pattern. The expected maximum over $m$ in a range is therefore at most the probability some prefix in that range is earliest.

Take $a\le m\le2a$ with $a\le\delta n$. Around each of the first $a$ points draw a rectangle immediately to its lower left. Its width is the horizontal spacing from the preceding point in horizontal order among the first $2a$ points, or from zero if first. Its height uses the preceding vertical spacing in the same way. The rectangles have disjoint interiors. If any point after the first $2a$ lands in a rectangle, it replaces the associated point in every one of these prefixes, preserving both orders and giving an earlier occurrence.

The two vectors of spacings, including the final spacings to one, are independent. Conditional on the rank labels in each order, each vector is distributed as $2a+1$ independent mean-one exponentials divided by their sum. Indeed the spacings of uniform order statistics have constant density on the simplex, as do normalized exponentials by changing variables to total and proportions. Each of the $a$ rectangles uses two distinct exponential variables, one per axis, with all $2a$ selected variables independent before normalization.

Except with probability $O(e^{-\gamma a})$ for an absolute $\gamma>0$, both normalizers are at most $6a$ and at least $a/10$ of the pairs of numerators are both at least one. For the sums use exponential Markov at parameter $1/2$, giving $2^{2a+1}e^{-3a}$ per axis. The number of successful pairs is binomial with probability $e^{-2}>1/10$, so the lower tail is exponential by the same inequality applied with a small negative parameter. On this event the total area is at least $1/(360a)$. With $n-2a\ge n/2$ fresh points the probability of no hit is therefore at most

$$
                    O(e^{-\gamma a})+e^{-n/(720a)}.
$$

Use powers of two $a$ from $A\log n/2$ to $\delta n$, taking $A$ sufficiently large and $c$ sufficiently small. Each bound is $O(n^{-3})$ and these intervals cover the remaining lengths. This proves (2).


## 2. Localization with a moving cutoff

Fix a uniform mask of size $m$, put $p=m/n$, and take $0<b\le p$. Let $Q\ge 1/b+\log n$. With sufficiently large absolute constants $A_0,B_0$, let

$$
            R=\lceil A_0Q\rceil,\qquad L=\lceil B_0 Q/b\rceil.
$$

Assume $L\le n$. Except with probability $O(e^{-10Q})$ over the orders and mask, every alternative occurrence matches all points within distance $L$ in each coordinate.

Indeed, in the path count and order bound of [Section 2](README.md#2-counting-alternative-occurrences), retain the bound $(m)_r\le m^r$. Using $\binom{r-1}{t-1}\le2^r$ and setting $C=2(18e)^2/b$, the expected number of maps moving more than $R$ points is bounded by

$$
             \sum_{t+u>R,\ t\ge1,\ u\ge0}
                      \frac{C^t}{t!}(C/n)^u
             \ \le\ \frac{2^{-R}e^{2C}}{1-2C/n}.
$$

For our choices $C=O(Q)$, and $2C/n\le1/2$ by taking $B_0$ large. Choose $A_0$ so this bound is at most $e^{-12Q}$.

On any interval of $L$ ranks, let $X$ count the selected points. We have

$$
                \mathbb E e^{-X}\le(1-p+pe^{-1})^L .
$$

To see this, write $e^{-X}=e^{-L}\prod_i(1+(e-1)U_i)$ where $U_i$ indicates an unselected rank. For any $k$ distinct ranks the probability all are unselected is $(n-m)_k/(n)_k\le(1-p)^k$. Expand the product. Thus $\Pr(X\le R)\le \exp(R-(1-e^{-1})bL)$. Taking $B_0$ large enough, even a union bound over both orders and all interval starts costs $O(e^{-10Q})$. A moved arrow cannot cross a fixed point. Hence its interval contains at most $R$ selected points and cannot have length $L$ or more.

## 3. Uniformity over the longer masks

Use $b=\delta$, $Q=1/\delta+\log n$, so $L=O((\log n)^2)$. A close pair has coordinate distances at most $L$, and its block consists of everything between the endpoints in either order, including the endpoints. The probability two such blocks intersect is $O(L^6/n)$ by [the three overlap estimates](README.md#3-localizing-the-moves). This is a single event for the permutation.

Let $J$ count close pairs, and $h$ be the size of the union of the blocks. We have $\mathbb E J=O(L^2)$ and $\mathbb E J^2=O(L^4)$. Indeed pairs of edges sharing an endpoint contribute $O(L^4/n)$ as in the same estimates. On four distinct vertices there are $O(n^2L^2)$ horizontal choices, with probability $O(L^2/n^2)$ of both vertical tests. Thus $h\le 2LJ$ gives $\mathbb E h^2=O(L^6)$.

On the disjoint-block event the conditional probability of avoiding the forbidden pairs for a uniform size-$m$ mask differs from

$$
             G_n(p)=\prod_{e\ {\rm close}}\left(1-p(1-p)^{d(e)-1}\right)
$$

by at most $\binom h2/n$, uniformly in $m$. This uses the [sampling coupling](README.md#4-counting-designated-masks), with $d(e)$ the Manhattan distance. By the same section the error in replacing designation by avoidance is bounded by the conditional localization failure probability on this event. The expected maximum of these conditional failure probabilities over $m\ge\delta n$ is at most their sum in expectation, $O(n e^{-10Q})$. In particular

$$
        \mathbb E\max_{\delta n\le m\le n}|F_n(m/n)-G_n(m/n)|
                 =O(L^6/n).                                      \tag{3}
$$


## 4. Coupling the close pairs

We give details to control the number of distances growing with $n$. For $1\le i<j\le n$ and distinct $u,v\in[n]$ with $j-i,|u-v|\le L$, index the event $\pi(i)=u,\pi(j)=v$ by $\alpha=(i,j,u,v)$. Write $I$ for the vector of these indicators and $\lambda_\alpha=1/(n)_2$ for their probabilities. Their sum of means is $O(L^2)$.

For each $\alpha$ form a conditional permutation by swapping value $u$ into row $i$, then $v$ into row $j$, allowing identity swaps. Write $I^\alpha$ for the resulting indicators. The two swap partners and the final permutation are jointly uniform on the Cartesian product of all rows, all rows except $i$, and permutations satisfying the event. Indeed the two recorded partners let us undo both swaps bijectively. Thus $I^\alpha$ has the law of $I$ given $I_\alpha=1$.

With $e_\alpha$ the unit vector, uniformly in $\alpha$,

$$
        \mathbb E\left\|I-(I^\alpha-e_\alpha)\right\|_1=O(L^2/n).
$$

Every lost event in the old permutation touches row $i,j$ or value $u,v$. Each fixed row has $O(L)$ possible neighboring rows and probability $O(L/n)$ per neighbor of a close vertical difference, and the same holds for fixed values. In the new permutation, aside from the forced pair, rows $i,j$ still have expected incidence $O(L^2/n)$ by conditioning. For each independent random partner the same bound follows by averaging, since the conditional expected total number of close pairs is $O(L^2)$, counting the forced pair and using uniformity on the remaining rows. These rows cover every change. If $\alpha$ already occurred it is included in the old incidence bound.

Here is the probability comparison used with this coupling. Take independent Poisson counts of means $(1-s)\lambda_\alpha$ and add the independent $s$-thinning of the vector $I$, for $0\le s\le1$. Write $K_s(x)$ for the resulting random vector with $I$ replaced by $x$. For any indicator function $f$ let $\Delta_\alpha f(x)=f(x+e_\alpha)-f(x)$. Differentiating gives

$$
 \frac{d}{ds}\mathbb E f(K_s(I))
 =\sum_\alpha \lambda_\alpha\left(
  \mathbb E\Delta_\alpha f(K_s(I^\alpha-e_\alpha))-
  \mathbb E\Delta_\alpha f(K_s(I))\right).
$$

For the thinning term, differentiate the inclusion probability of one occupied coordinate and condition on that coordinate being occupied before thinning. For the Poisson term, differentiating its series with respect to the mean gives the expectation of the forward difference. The index set is finite and the Poisson series and its derivative converge uniformly on bounded mean intervals. Use the same auxiliary randomness for both terms at each index. They agree whenever $I=I^\alpha-e_\alpha$. Integrating the absolute bound gives total variation distance from the independent Poisson vector at most

$$
       2\sum_\alpha \lambda_\alpha
                 \mathbb E\|I-(I^\alpha-e_\alpha)\|_1=O(L^4/n).
$$

Group by Manhattan distance $d\le L$, where all eligible edges are included. The corresponding independent Poisson means are

$$
        \sum_{a=1}^{d-1}\frac{2(n-a)(n-d+a)}{n(n-1)}
            =2(d-1)+O(d^2/n).
$$

Adding independent Poisson differences to the smaller means costs $O(L^3/n)$ in total variation. Matching common probability masses therefore couples the distance counts through $L$ to the $Z_d$ with failure probability $O(L^4/n)$. Extend to a permutation by its conditional law given these counts and take the other $Z_d$ independently.

For $p\ge\delta$, the omitted factors of either product change its value in expected supremum by at most

$$
             \sum_{d>L}2(d-1)e^{-\delta(d-1)}=O(n^{-3}),
$$

using the first-moment bound in [Section 6](README.md#6-removing-the-distance-cutoff), and increasing $B_0$ if needed. This proves the replacement of $G_n$ by $W$ in (3).


## 5. From the grid to the full curves

We verify that $W$ extends to a twice continuously differentiable function with $\mathbb E\|W''\|_\infty<\infty$ and $\mathbb E\sup_{p\le\delta}W(p)=O(1/n)$ for $c$ small enough.

For each $q=2^{-k}$ with $k=1,2,\ldots$, consider $q/2\le p\le q$. On $1/q\le d<2/q$ we have $p(1-p)^{d-1}\ge q/32$, since $(1-q)^{2/q}\ge 1/16$. The sum of the $Z_d$ on this band of distances is Poisson with mean at least a constant times $q^{-2}$. Bounding all other factors by one and using the Poisson generating function gives

$$
         \mathbb E \sup_{q/2\le p\le q} W(p)^2\le e^{-\kappa/q}
$$

for some absolute $\kappa>0$. In particular the required short-range bound follows by summing square roots of these bounds over $q\le2\delta$.

For $p>0$ the product is positive almost surely. On each such band the absolute values of the first two derivatives of its logarithm are bounded by

$$
                   C\sum_{d\ge2} Z_d d^2 e^{-qd/2}.
$$

Indeed differentiate the logarithms of the factors, whose bases are at least $3/4$. Each derivative loses at most two powers of $1-p$, giving the displayed bound after adjusting a constant for small $d$. The sum has fourth norm bounded by a polynomial in $1/q$ since $\|Z_d\|_4=O(d)$. This justifies termwise differentiation on each band by uniform convergence, with the same estimates on $[1/2,1]$ using $q=1/2$ and the bound $(1-p)^{\max(d-3,0)}$.

By $W'=W(\log W)'$ and $W''=W((\log W)''+((\log W)')^2)$, Cauchy–Schwarz bounds the expected suprema of these derivatives on the band by a polynomial in $1/q$ times $e^{-\kappa/(2q)}$. The sum over bands is finite. Almost surely the band suprema of $W,W',W''$ tend to zero, which gives the claimed extension by the mean value theorem.

Combine (2) and (3) with Section 4 and the short-range bound to control the expected maximum error at the grid points. Linear interpolation of $W$ on that grid adds at most $\|W''\|_\infty/(8n^2)$. For $H_n$, observe that $H_n(p)$ is the average of $F_n(X/n)$ for $X$ binomial with parameters $n,p$, holding the permutation fixed. This averaging cannot increase the maximum grid error. By Taylor's theorem, averaging $W(X/n)$ in place of $W(p)$ costs at most $\|W''\|_\infty p(1-p)/(2n)$, uniformly bounded by $\|W''\|_\infty/(8n)$. Taking expectations proves (1).

## Review

This argument was developed by OpenAI Codex agents. The [main note](README.md) gives the question, prior-work search, small finite tests and the separate proof for fixed $p$. Those tests do not verify this quantitative result. Particular points for independent review are the conditional swap estimate, the localization bound uniform in mask size and the use of the same underlying point cloud in (2).
