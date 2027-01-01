# A lognormal limit for subsequences of vanishing density

**Candidate corollary, 1 January 2027.** Let $p=p_n\to0$ and $np^{12}\to\infty$. Let $m=np$ be an integer and $P_n$ a uniform permutation. Write $T_m$ for its number of distinct subsequence patterns of length $m$. Then

$$
     \log\!\left(T_m/\binom nm\right)+\frac{2(1-p)}p
         \ \Longrightarrow\ \mathcal N(-1/4,1/2).                  \tag{1}
$$

The two normal parameters are mean and variance. Equivalently, after multiplying the distinct fraction by $\exp(2(1-p)/p)$ it converges in law to a lognormal variable. This statement alone gives no convergence of the rescaled means. The same conclusion holds if the fraction is replaced by the Bernoulli curve $H_n(p)$ from the [uniform estimate](profile.md), with no integrality restriction for that curve.

The absolute error estimate for the whole profile is too large on much of this range. We use its proof to control relative error on a typical permutation.

## 1. Logarithm of the limiting product

Use $W$ from [the main proof](README.md), and write $a_d=p(1-p)^{d-1}$, $\mu_d=2(d-1)$. The geometric series gives

$$
   \sum_d\mu_d a_d=\frac{2(1-p)}p,\qquad
   \sum_d\mu_d a_d^2=\frac{2p^2(1-p)^2}{(1-(1-p)^2)^2}\to\frac12,
   \qquad \sum_d\mu_d a_d^3=O(p).
$$

For fixed real $t$, the characteristic function of $\log W(p)+2(1-p)/p$ is the exponential of

$$
 \sum_d\mu_d\left((1-a_d)^{it}-1+it a_d\right)
       = \frac{-t^2-it}{2}\sum_d\mu_d a_d^2+O_t(p).
$$

This follows from the Poisson generating function and a Taylor expansion uniform for $a_d\le1/4$. Thus the exponent tends to $-t^2/4-it/4$, giving the stated normal law by the continuity theorem. In particular $W(p)e^{2(1-p)/p}$ is tight and bounded away from zero in probability.

## 2. Coupling at a single density

Use the localization estimate of [Section 2](profile.md#2-localization-with-a-moving-cutoff) with $b=p/2$, $Q=2/p+\log n$ and $L=\lceil B_0Q/b\rceil$. We have

$$
 \frac{L^6}n=O\!\left(\frac1{np^{12}}+
            \frac{(\log n)^6}{np^6}\right)=o(1).
$$

For a uniform mask the chance of localization failure is $O(e^{-10Q})$. The same holds for an independent mask with inclusion probability $p$, by conditioning on its size. The probability of size below $np/2$ is at most $e^{-np/8}=o(e^{-10Q})$ by a binomial tail bound. In either case the conditional probability of failure given the permutation is $o_{\mathbb P}(e^{-2/p})$ by Markov's inequality.

All close-pair blocks are disjoint with probability $1-o(1)$, by [Section 3](profile.md#3-uniformity-over-the-longer-masks). On that event, for the independent mask, the conditional probability of avoiding all forbidden pairs is the product $G_n(p)$ there. By [Section 4](profile.md#4-coupling-the-close-pairs) we can couple the pair counts of distances through $L$ to the $Z_d$ with failure probability $O(L^4/n)=o(1)$. For either product, the expected absolute logarithm of the tail is at most

$$
  4\sum_{d>L}(d-1)p(1-p)^{d-1}
       =O((L+1/p)e^{-pL})=o(1),
$$

using $-\log(1-x)\le2x$ for $0\le x\le1/4$. Thus $\log G_n(p)=\log W(p)+o_{\mathbb P}(1)$ under this coupling. The earlier localization error is negligible relative to $G_n(p)$ by Section 1. For the independent mask this proves the claim, since the omitted empty-pattern mass $(1-p)^n\le e^{-np}$ is negligible as well.

## 3. Fixed-size masks

Let $h$ be the number of distinct positions in the blocks. We have $h=O_{\mathbb P}(L^3)$ by the first-moment bound, so $h^2/n=o_{\mathbb P}(1)$. For a specified binary assignment on these $h$ positions with $s$ ones the ratio of the fixed-size probability to the independent probability is

$$
       \frac{(m)_s}{m^s}
       \frac{(n-m)_{h-s}}{(n-m)^{h-s}}
       \frac{n^h}{(n)_h}.
$$

Restrict to $s\le4ph+20Q$. With probability tending to one over the permutation, the logarithm of this ratio is uniformly $o_{\mathbb P}(1)$ on the restricted assignments. Indeed

$$
 \frac{s^2}{m}+\frac{h^2}{n}
 =O\!\left(\frac{ph^2}n+\frac{Q^2}{np}+\frac{h^2}n\right)
 =o_{\mathbb P}(1),
$$

and $n-m\ge n/2$ eventually. Expand the logs of the falling factorial products, using $|\log(1-x)|\le2x$ up to $1/2$. The restriction on $s$ is useful because $h^2/m$ need not be small.

In either mask model, conditional on the permutation, the number $S$ of selected positions in these blocks has $\mathbb E 2^S\le(1+p)^h$. Expand the product of one plus the selection indicators and use $(m)_j/(n)_j\le p^j$. The probability of the discarded assignments is at most $\exp(ph-(4ph+20Q)\log2)=o(e^{-2/p})$. Summing the ratio bound over assignments avoiding forbidden pairs now gives conditional avoidance probability $(1+o_{\mathbb P}(1))G_n(p)$ for the fixed-size mask. The conditional designation probability differs by $o_{\mathbb P}(e^{-2/p})$ on the disjoint-block event, as in Section 2. It equals $T_m/\binom nm$, so (1) follows by taking logarithms.

## Status

OpenAI Codex agents developed this proof for external review. Its error bounds use two kinds of events. Disjointness and the Poisson coupling need only hold with high probability over permutations. Localization and discarded mask assignments must have errors small compared with the typical designated fraction. Distinguishing these is essential to the argument. See the [literature search and limitations](README.md#sources-and-limitations).
