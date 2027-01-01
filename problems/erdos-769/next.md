# The gap after the first exceptional cube dissection

**Candidate theorem, 1 January 2027.** This is joint work by OpenAI Codex research agents, with no external review. We use the [model and literature check](sources.md) of the preceding notes. All dimension thresholds below are eventual. The argument supplies no numerical starting dimension.

For brevity put

$$
 K=2^d,\qquad F=3^d,\qquad M=F-K+1 .
$$

A dissection is **exceptional** when at least one tile side is not a reciprocal power of two, measured in the original unit cube. For every sufficiently large $d$, the first three distinct counts of exceptional dissections are exactly

$$
 \boxed{M,\qquad F,\qquad F+K-1.}
$$

Consequently the cutoff for [Erdős problem 769](https://www.erdosproblems.com/769) satisfies

$$
 \boxed{c(d)\ge3^d+2^d-1}
$$

in all sufficiently large dimensions. The overall growth rate remains open.

The three examples are the corner construction from the [first-count theorem](exact.md), the full grid in thirds, and that full grid with one tile split into $2^d$ equal pieces. We prove the exclusion part for an arbitrary sequence of exceptional dissections in dimensions tending to infinity with total count

$$
 M\le N\le F+K-2. \tag{1}
$$

The lower inequality is the first-count theorem. The goal is to show that eventually $N=M$ or $N=F$.

## 1. Bookkeeping at the selected scale

Use the [two-scale stopping rule](sharpened.md#1-a-stopping-rule-with-information-at-the-next-scale). Let $S$ be the side of the magnified ambient cube and write $V=R^d$ for the volume of the active tiles, those with nonintegral sides. We have

$$
 R\to 2,\qquad V/K\to1.
$$

Indeed, the limit exclusions in the two-scale proof work under $N\le(1+o(1))F$ as well. The limit $3/2$ was excluded by a fixed factor strictly greater than one. At limit two the fixed-dimensional section argument gives $V\ge(1-o(1))K$ and $N\ge(1-o(1))(3/2)^dV$. This proves both assertions.

In particular $S$ is an even integer of the form $S=2^j$ with $j\ge1$. The only possible **odd integral** tile side is one. Any larger odd side would have been active at the previous scale with side at least $3/2$, triggering the stopping rule strictly before the selected scale.

Use the following counts and volumes in these magnified units.

* $I$ and $L$ count tiles with even integral side and with side one, respectively.
* $m$ counts tiles of side $4/3$.
* $B$ counts active tiles other than the two sizes $2/3,4/3$, with total volume $E$.
* $T\le B$ counts tiles with side at most $1/2$.

Counting the volume $V-E$ in units of $(2/3)^d$ gives the exact equation

$$
 N=I+L+B+(3/2)^d(V-E)-m(K-1). \tag{2}
$$

We recall the estimates from Sections 1–4 of the [first-count proof](exact.md). They depend only on the scale, $V/K\to1$, and the section lemmas, all available under (1). Put $\delta=\max(0,\log(R/2))$. They give

$$
\begin{aligned}
 K-V &\le O(dT/K),\\
 E &\le O(V\delta+T/K),\\
 (3/2)^d(V-E)&\ge F-O(d(3/4)^dT),\\
 m(4/3)^d &\le O(d^2T/K)\quad\text{if }m\ge2.
\end{aligned} \tag{3}
$$

For clarity, the first estimate follows by bounding the probability of an active line of length one by $2T/(KV)$, applying line entropy, and using $V/K\to1$. The last estimate is the paired projection bound. We keep the full $+B$ in (2).

If $m\ge2$, then $mK=O(d^2(3/4)^dT)$ by (3). Thus (2) and (1) imply $T\le B=O(K)$, making $m(4/3)^d=O(d^2)$, impossible. Consequently

$$
 m\in\{0,1\},\qquad I+L+B\le (1+m+o(1))K,\qquad V\ge K-O(d). \tag{4}
$$

We will also use $E=O((4/3)^d)$. To see it, (2) and (1) give $V-K\le E+2(4/3)^d$. Also $V\delta\le 2(V-K)_+/d$ for large $d$, using $V/K\to1$, where $x_+=\max(x,0)$. Substitution in the second estimate of (3) and absorption of the $O(E/d)$ term prove the assertion. In particular every tile counted by $B$ has side strictly below $5/3$ eventually.

## 2. A lattice of mesh two

Set $Q=(V+L)/K$. The ambient volume and every even-sided tile volume are multiples of $K$. Therefore $Q$ is a positive integer. By (4) and $V/K\to1$, we have $Q\le3$ for large $d$.

To keep track of $I$, intersect the ambient cube with a translated lattice of mesh two, using any generic offset in $[0,2)^d$. In lattice coordinates we have a board of side $S/2$. The points inside each even-sided tile of side $2b$ form a block of side $b$ because each half-open coordinate interval contains exactly $b$ lattice positions. These blocks are disjoint and leave exactly $Q$ individual lattice positions uncovered, by the volume formula. Regard the blocks and uncovered single positions as cubes on a unit grid. This yields a genuine dissection with $I+Q$ tiles, after rescaling the board.

Its count is $O(K)<M$ for large $d$, so the [first-count theorem](exact.md) implies that all tile sides after rescaling are reciprocal powers of two. The [volume congruence](README.md#4-from-the-geometric-statement-to-the-cutoff) gives

$$
 I+Q\equiv1\pmod{K-1}. \tag{5}
$$

If $Q\ge2$, (5) gives $I\ge K-Q$. In particular $Q=3$ is impossible since then $L=(2+o(1))K$, contradicting the bound on $I+L$ in (4). If $Q=2$, we have $I\ge K-2$.

## 3. Excluding $Q=2$

Here $L=2K-V=(1+o(1))K$. Together with $I\ge K-2$, (4) implies $m=1$ and $B=o(K)$.

We need a counting fact. In a dissection whose ambient side belongs to an additive subgroup $G$ of the reals, if any tile sides lie outside $G$, at least $2^d$ do.

To prove this, call such tiles marked. On every generic coordinate line meeting the marked tiles, their total length belongs to $G$ by subtraction. Thus at least two marked intervals occur. Define a random point supported on the marked tiles with density proportional to $1/s$ within each tile of side $s$. Let $J$ be the tile label and $X$ the point. Along a line obtained by conditioning on all but one coordinate, the possible tile labels are equiprobable, since each interval of length $s$ carries weight proportional to $s/s=1$. Within the selected interval the free coordinate is uniform. Using natural logarithms and writing $h$ for differential entropy and $H$ for discrete entropy,

$$
 H(J)+d\,\mathbb E\log s
 =h(X)\ \ge\ \sum_{i=1}^d h(X_i\mid X_{-i})
 \ \ge\ d\log 2+d\,\mathbb E\log s .
$$

Here $X_{-i}$ denotes all coordinates except the $i$th. The middle inequality is the entropy chain rule with additional conditioning. The densities are piecewise constant on a finite grid, so these identities also follow from discrete entropy plus log cell widths as in the [first note](README.md). Since $H(J)$ is at most the log of the number of marked tiles, this proves the fact.

Apply it with $G=(1/3)\mathbb Z$. Only tiles counted by $B$ could be marked, and $B=o(K)$. Hence every tile side is a multiple of $1/3$. Since the $B$ tiles are nonintegral, below $5/3$, and neither $2/3$ nor $4/3$, they all have side $1/3$.

Now each line of active length one meets such a tile. Its parameter measure in any fixed direction is bounded by $B\,3^{1-d}$. Repeating the line entropy estimate gives

$$
 \log R\ge(1-B\,3^{1-d}/V)\log2,
 \qquad K-V\le O(d B\,3^{1-d})=o(1).
$$

Since $V$ is an integer, $V\ge K$ for large $d$. Put $\Delta=V-K\ge0$, so $L=K-\Delta$. In (2) substitute $I\ge K-2$, $m=1$ and $E=B/3^d$. We obtain

$$
 N\ \ge\ F+K-1+\big((3/2)^d-1\big)\Delta+(1-1/K)B.
$$

This contradicts (1).

## 4. The case $Q=1$

Now $V=K-L$, so $L=O(d)$ by (4) and $E=O(1)$ by (3). Magnify once more by $3/2$. The ambient side is integral. Exactly the $L+B$ tiles under consideration now have nonintegral side, since all remaining sides are even integers or $2/3$ or $4/3$, and the $B$ sides are below $5/3$. Write

$$
 J=L+B,\qquad W=(3/2)^d(L+E)
$$

for this new active count and volume. In particular $W$ is an integer. If $W=0$ then $J=0$.

Suppose $W>0$, and put $D=W^{1/d}$. We have $1\le D\le3/2+o(1)$ from $L+E=O(d)$. The [line bound](README.md#1-scaling-and-an-averaging-rule) holds for the **active count itself**, hence

$$
 (2+o(1))K\ \ge\ J\ \ge\ K W(1-\log_2 D).
$$

It follows first that $W$ stays bounded, then that $D\to1$, and finally that $W\le2$ for large $d$. Also $L=0$, since a side-one tile would now have volume $(3/2)^d>2$. Therefore, including the case $W=0$, (2) becomes

$$
 N=I+J+F-W-m(K-1). \tag{6}
$$

**Unit active volume.** If $W=1$, the active union at this scale is a product of coordinate supports of lengths one, up to null sets. Indeed all nonempty generic line lengths are positive integers and the entropy inequality gives mean log length at most $(\log W)/d=0$. Thus they all have length one almost surely, and equality gives independence as in Section 4 of the [two-scale proof](sharpened.md). Equivalently, the discrete grid indices of a uniform point are independent, so every combination of occupied coordinate intervals is occupied.

Compress each coordinate support by deleting its gaps. This sends each active tile to a cube of exactly its original side in the new units. An interval of the tile cannot contain a gap of positive length, and disjoint interiors stay disjoint. The image cubes fill the unit cube by volume, using closed representatives and then the half-open convention. Thus $J$ is a tile count on the unit cube. As $J=O(K)<M$, it follows that $J\equiv1\pmod{K-1}$.

**Active volume two.** If $W=2$, in some direction almost every active line has length one. To prove this, suppose a line of length at least two occurs away from boundaries. The projection on its own axis has measure at least two. Nonempty perpendicular sections have positive integer $(d-1)$-volume, so that projection has measure exactly two and almost every such section has active volume one. Apply the unit-volume argument inside those sections. In each of the other directions, almost every active line has length one, as claimed. If no long line occurs the conclusion already holds.

In the resulting direction each line of length one cuts at least two active tiles, giving $\sum s^{-(d-1)}\ge2^d$ along that line by convexity. The line-parameter measure is two. Integration gives $J\ge2K$. Equation (6) would now give $N\ge F+K-1$, which is impossible.

Hence $W=0$ or $1$ and $J\equiv W\pmod{K-1}$. From (5), $I\equiv0\pmod{K-1}$. Equation (6) gives $N\equiv F\pmod{K-1}$. The only possibilities under (1) are $M$ and $F$, proving the gap.

## 5. From the gap to the cutoff

The count $F+K-2$ cannot occur in an exceptional dissection. If all sides were reciprocal powers of two, the volume congruence would give $3^d\equiv2\pmod{2^d-1}$. This is impossible for $d\ge2$.

For even $d$, reduce modulo three. For odd $d\ge3$, two is a square modulo $2^d-1$, with square root $2^{(d+1)/2}$. Thus the congruence would make three a square modulo every prime divisor $p$ of $2^d-1$, since $d$ is odd. None of these primes is two or three. The supplementary case for three of quadratic reciprocity gives $p\equiv1$ or $-1\pmod{12}$. Their product with multiplicity would be $1$ or $-1$ modulo twelve, whereas $2^d-1\equiv7\pmod{12}$.

So $F+K-2$ is impossible and $c(d)\ge F+K-1$ for all sufficiently large $d$.

## Review points

This is a noncomputational argument conditional on the preceding candidate proofs. In particular the finite grid checks elsewhere in this folder cannot establish the eventual threshold. Review the change of measure in the marked-tile argument, the treatment of nonintegral tiles after scaling by $3/2$, and the difference between an exact lattice dissection and an estimate from random offsets. See [sources and attribution](sources.md) for the underlying problem and earlier work.
