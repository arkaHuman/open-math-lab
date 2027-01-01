# The first exceptional cube dissection in sufficiently large dimension

**Candidate theorem, 1 January 2027.** For all sufficiently large integers $d$, the least number $m_d$ of cubes in a dissection of the unit $d$-cube having some side outside $\{2^{-j}:j\ge0\}$ is

$$
                 m_d=3^d-2^d+1 .
$$

Up to symmetries, the only minimizing dissection subdivides every coordinate into thirds and merges a corner block of $2^d$ little cubes into a single cube of side $2/3$. Consequently the cutoff of [Erdős 769](https://www.erdosproblems.com/769) satisfies $c(d)\ge3^d-2^d$ for all sufficiently large $d$. The problem of determining the cutoff's growth remains open.

The proof uses the [two-scale argument](sharpened.md) and the [rigidity of area-four sections](error-term.md#2-a-rigid-planar-section). It needs no quantitative error rate from the latter note. The key extra step is to pair large tiles and use a weighted average of the coordinate slices separating their projections.

## 1. Setup and the volume estimate

Take a minimizing dissection. The construction in the statement uses exactly $3^d-2^d+1$ tiles, so its count bounds our $N=m_d$ from above. Magnify the dissection by a power of two and take the scale selected in [Section 1 of the two-scale proof](sharpened.md#1-a-stopping-rule-with-information-at-the-next-scale). Let $U$ be the union of the active tiles, those whose sides are nonintegral at that scale. Put $V=|U|=R^d$.

We need $V/2^d\to1$. For clarity, all exclusions of subsequential limits except $R\to2$ in the two-scale proof hold under $N\le3^d$ alone. The limit $3/2$ gives a strict contradiction already with this weak upper bound. At the remaining limit, the first paragraph of Section 4 gives $V\ge(1-o(1))2^d$, and the fixed-dimensional section argument there gives $N\ge(1-o(1))V(3/2)^d$. Thus $V=(1+o(1))2^d$ as needed.

Let $T$ count the active tiles of side at most $1/2$, and write

$$
 p=\frac{T}{2^d V},\qquad \delta=\max(0,\log(R/2)).
$$

Logarithms are natural. For any one axis the volume of points of $U$ on lines of total active length one is at most $2pV$. Each such line meets a tile of side at most $1/2$, because a single active interval cannot have integral length. The line-parameter measure is therefore at most $T(1/2)^{d-1}$, and these lines contribute exactly their parameter measure in volume. Applying the section entropy inequality to lines gives

$$
                \log R\ge(1-2p)\log2. \tag{1}
$$

## 2. All but a controlled volume has one of two sizes

Sample an active point by volume and an unordered coordinate pair uniformly. Write $A$ for the active area of the corresponding plane section. By [the section-measure estimate](sharpened.md#2-section-estimates), the probability that $A\le4$ and the section meets a tile counted by $T$ is at most

$$
 \frac{4}{V}T(1/2)^{d-2}=16p.
$$

When all active sides exceed $1/2$, every positive active line length is at least two, and hence $A\ge4$. Thus $\Pr(A<4)\le16p$. Since $A$ is a positive integer, $\log(A/4)$ is bounded below by $-\log4$, and for $A>4$ it is at least $\log(5/4)$. The entropy inequality gives $\mathbb E\log(A/4)\le2\delta$. In particular

$$
 \Pr(A>4)\le\frac{2\delta+16p\log4}{\log(5/4)} .
$$

Outside these two exceptional events the section has area four and minimum side greater than $1/2$. Rigidity then gives only sides $2/3$ and $4/3$. The section contains the tile of the sampled point with its full side in both directions. Hence the active volume $E$ in all other sizes satisfies, for a fixed absolute $K$,

$$
                         E\le KV(\delta+p). \tag{2}
$$

## 3. Multiple large tiles force many small ones

Write $a=4/3$ and let $m$ count active tiles of side $a$. We claim that, **if $m\ge2$**, then

$$
                    ma^d=O(d^2 T/2^d). \tag{3}
$$

Pair off the tiles arbitrarily, ignoring one if necessary. Each pair has disjoint interval interiors on at least one axis. Assign the pair to one such axis. Fix an axis receiving $k\ge\lfloor m/2\rfloor/d$ pairs. For each of these pairs take the indicator of the union of its two intervals on that axis. Their average $w(x)$ satisfies $0\le w\le1$ and $\int w=2a$.

At coordinate $x$ take the perpendicular slice, and let $B(x)$ be its active $(d-1)$-volume. For almost every $x$ with $w(x)>0$, exactly $kw(x)$ of the selected tiles occur in this slice. Their sections are disjoint, so

$$
                        B(x)\ge k w(x)a^{d-1}. \tag{4}
$$

Within the slice, for each of its $d-1$ axes take the volume of active points on lines of active length one. Write $G(x)$ for the sum of these volumes. By integration over $x$ and the line estimate in Section 1,

$$
                    \int G(x)\,dx\le 2(d-1)pV. \tag{5}
$$

For a nonempty slice, line entropy applied in dimension $d-1$ gives

$$
 \log B(x)\ge (d-1)\log2-(\log2)\,G(x)/B(x).
$$

Indeed each line length is either one or at least two. Exponentiating and using $e^{-z}\ge1-z$ gives a lower bound on $B(x)$. Multiply by $w(x)$ and integrate where $w>0$. Using (4) to bound $w/B$, we obtain

$$
 V\ \ge\ \int wB
 \ \ge\ a\,2^d-\frac{\log2}{k}(2/a)^{d-1}\int G .
$$

The first inequality uses $w\le1$, even when many pairs project to the same place. Since $V/2^d\to1<a$, the subtracted term must be at least $(a-1)2^{d-1}$ for all sufficiently large $d$. Thus $k a^{d-1}=O(\int G)$. Now $m\le3dk$, so (5) gives (3).

## 4. Counting without an asymptotic loss

Let $I$ count the inactive tiles. In $V-E$, a tile of side $2/3$ occupies one unit of volume $(2/3)^d$, and a tile of side $a$ occupies $2^d$ such units. The $T$ tiles counted separately are in $E$. Thus

$$
 N\ge I+T+(3/2)^d(V-E)-m(2^d-1). \tag{6}
$$

There is an absolute constant $C$ such that, for all sufficiently large $d$,

$$
 (3/2)^d(V-E)\ge3^d-Cd(3/4)^d T, \tag{7}
$$

with strict inequality if $\delta>0$. Here are both cases.

* If $R\le2$, then $2^d-V\le 2^d(2d p\log2)$ by (1) and $1-e^{-z}\le z$. Since $2^d/V\to1$, this is $O(dpV)$. Equation (2) adds at most $KpV$ to the missing volume.
* If $R>2$, let $y=d\delta=\log(V/2^d)=o(1)$. Then $1-2^d/V=1-e^{-y}\ge y/2$ eventually. As $d/2>K$ for large $d$, the excess volume strictly covers $KV\delta$ in (2), leaving a possible loss of only $KpV$.

Multiplying the loss by $(3/2)^d$ uses $(3/2)^d pV=(3/4)^d T$. This proves (7). When $m\ge2$, (3) further gives $m2^d=O(d^2(3/4)^d T)$, again using $a=4/3$. The positive $T$ in (6) absorbs **both** losses for all sufficiently large $d$.

It follows that $m=0$ or $m\ge2$ implies $N\ge3^d$, contradicting the corner construction. Hence $m=1$. Now (6) and (7) give

$$
 N\ge 3^d-2^d+1+I+(1-Cd(3/4)^d)T .
$$

The coefficient of $T$ is strictly positive for large $d$. This proves the value of $m_d$ and forces $I=T=0$. Strictness in (7) precludes $R>2$, while (1) precludes $R<2$. Consequently $R=2$ and (2) gives $E=0$.

## 5. Equality and the cutoff

With no inactive tiles, the magnified ambient cube itself has side two. Only sizes $2/3$ and $4/3$ occur, with a single larger tile. In each coordinate direction a generic line through that tile has just one remaining interval of length $2/3$. The large tile must therefore touch a boundary in that direction. It is at a corner. Along all generic coordinate lines the endpoints are multiples of $2/3$ by summing the tile lengths from zero. This forces the remaining grid. Scaling back proves uniqueness up to symmetries.

All smaller tile counts use only sides $2^{-j}$. The [volume congruence](README.md#4-from-the-geometric-statement-to-the-cutoff) forces every such count to be one modulo $2^d-1$. At least one of $m_d-2,m_d-1$ is impossible, giving $c(d)\ge m_d-1$.

## Provenance and limits

This candidate proof is a joint OpenAI Codex derivation. It extends [Ivaj's scaling and projection argument](sources.md) using entropy, rigid planar sections and a weighted count over disjoint pairs. The proof gives no numerical starting dimension. The [finite grids](verify.py) and [entropy tests](check_residues.py) support some earlier lemmas, and cannot certify the asymptotic or exact theorems. The result requires external review.
