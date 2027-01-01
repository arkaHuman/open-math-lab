# Degree reduction at order 29 for the pair (5,12)

**Candidate lemma, 2027-01-01.** Suppose the edges of the complete graph on 29 vertices are colored red and blue, with no red $K_{2,5}$ and no blue $K_{2,12}$. Then **every red degree is 10 or 11**.

This treats the exceptional degrees in the 29–30 interval reported in the [ramsey-cells listing for rows 12 to 15](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md). The proof below uses only integer counts and real matrices. The remaining case requires an argument for degrees 10 and 11.

## 1. Nonnegative weights and two packing bounds

Write $d_u$ for the red degree of vertex $u$, and $r_{uv},c_{uv}$ for the numbers of common red and common blue neighbors of a distinct pair. Thus $r_{uv}\le4$ and $c_{uv}\le11$.

Give a red edge weight $w_{uv}=11-c_{uv}$ and a blue edge weight $w_{uv}=4-r_{uv}$. All weights are nonnegative integers. At degree $d$ the sum of incident weights is

$$
S(d)=11d+4(28-d)-d(28-d)=(d-10)(d-11)+2.
$$

Indeed the common neighbor terms count precisely the edges between the red and blue neighborhoods, once each. On a red edge $c_{uv}=29-d_u-d_v+r_{uv}$, while on a blue edge $c_{uv}=27-d_u-d_v+r_{uv}$. Hence

$$
w_{uv}\ge d_u+d_v-22\quad\text{on red edges},\qquad
w_{uv}\ge 20-d_u-d_v\quad\text{on blue edges}. \tag{1}
$$

Call the vertices of red degree at least 12 **high** and those of red degree at most 9 **low**. Let $H,B$ be these sets and $h,l$ their sizes. A vertex in either set is exceptional.

For a high vertex with red degree $11+i$, $i\ge1$, the weight sum is $i(i+1)+2$. Each red neighbor in $H$ costs at least $i+1$ by (1), so at most $i+1$ red neighbors are in $H$. There are at least ten red neighbors outside $H$. Likewise a low vertex of red degree $10-i$ has blue degree $18+i$. Each blue neighbor in $B$ costs at least $i+1$, leaving at least seventeen blue neighbors outside $B$.

For $m$ sets of size $p$ in a universe of size $v$ and pairwise intersections at most $c$, count incidences at each point. If these counts are $n_j$, then

$$
(mp)^2\le v\sum_j n_j^2\le v(mp+m(m-1)c). \tag{2}
$$

Choosing ten red neighbors outside $H$ for each high and seventeen blue neighbors outside $B$ for each low, (2) gives, for positive group sizes,

$$
100h\le(29-h)(10+4(h-1)),\qquad
289l\le(29-l)(17+11(l-1)).
$$

These yield $h\le7,\ l\le5$.

## 2. The only possible exceptional degrees are 9 and 12

At $d=11+i$ with $i\ge2$, each red edge to a non-low vertex has weight at least $i-1$. Therefore at least

$$
11+i-\left\lfloor\frac{i(i+1)+2}{i-1}\right\rfloor
=9-\left\lfloor\frac4{i-1}\right\rfloor\ge5
$$

red neighbors are low. This requires all five lows and all five edges to them red. Each of these lows can still choose seventeen blue neighbors outside $B$, now avoiding the given high. Applying (2) with only 23 available vertices gives $5\cdot289\le23(17+4\cdot11)$, false.

At $d=10-i$ with $i\ge2$ every blue edge to a non-high has weight at least $i-1$. There would be at least $16-\lfloor4/(i-1)\rfloor\ge12$ blue neighbors in $H$, also impossible.

Thus each exceptional vertex has weight sum four and every other vertex has weight sum two.

## 3. A cut of weight at least 28 at each exceptional vertex

Let $A$ be the red adjacency matrix and let $M=A+\operatorname{diag}(11-d_u)$. Let $Q$ be the Laplacian for the weights $w$, with $Q_{uu}=S(d_u)$ and $Q_{uv}=-w_{uv}$ off the diagonal. Write $J$ for the all-ones matrix. We have

$$
M^2=5I+4J+Q.
$$

For a blue edge the off-diagonal entry is $r_{uv}=4-w_{uv}$. For a red edge it is $r_{uv}+22-d_u-d_v=4-w_{uv}$. The diagonal is $d_u+(11-d_u)^2=9+S(d_u)$. Since $M$ has constant row sum 11 it commutes with $J$ and hence with $Q$. Thus

$$
MQM=5Q+Q^2.
$$

This identity also holds with $J-M$ in place of $M$ because $QJ=JQ=0$.

At a high vertex $u$, take $U$ to be its red neighborhood. At a low vertex $u$, take $U$ to be its blue neighborhood. The $u$-th column of $M$ in the first case and of $J-M$ in the second equals $\mathbf1_U-e_u$. Put

$$
D_u=\sum_{v\ne u}\binom{w_{uv}}2,\qquad
W_u=\sum_{v\in U}w_{uv}.
$$

The diagonal of the preceding identity gives

$$
\begin{aligned}
w(U,U^c)+2W_u+4
 &= (\mathbf1_U-e_u)^TQ(\mathbf1_U-e_u)\\
 &= 5\cdot4+4^2+\sum_{v\ne u}w_{uv}^2=40+2D_u.
\end{aligned}
$$

Here $w(U,U^c)$ counts each crossing weight once. Since $W_u\le4$,

$$
              w(U,U^c)\ge28+2D_u. \tag{3}
$$

An upper bound for this cut is the sum of the weighted degrees on **either** side.

* At a high vertex let $r$ be the number of its red neighbors in $H$, and $p$ the number in $B$. The $r$ edges each cost at least two by (1), so $D_u\ge r$. The side $U$ has twelve vertices including $r+p$ exceptional ones. Thus $28+2r\le24+2(r+p)$ and **every high vertex has at least two red low neighbors**.
* At a low vertex let $b$ be the number of its blue neighbors in $B$, and $z$ the number of its red neighbors in $H$. Then $D_u\ge b$. The side $U^c$ is the vertex itself and its nine red neighbors, with $l-b+z$ exceptional vertices. Thus $28+2b\le20+2(l-b+z)$, giving
$$
                       z\ge4-l+2b. \tag{4}
$$

## 4. Counting pairs of lows

A red pair of lows has no common red neighbor, because its blue codegree is $29-9-9+r_{uv}=11+r_{uv}$. A blue pair of lows has at most two common red neighbors, since its blue codegree is $27-9-9+r_{uv}=9+r_{uv}$.

If there are exceptions there must be at least one low, by the first consequence of (3). Fix a low $u$. Each of its $z$ red high neighbors has another red low neighbor $v$. The pair $u,v$ must be blue, and each of the $b$ possible choices can account for at most two such highs. Consequently $z\le2b$. With (4) and $l\le5$ this leaves only $l=4$ and $l=5$.

**Four lows.** Equality $z=2b$ holds at each low. Each blue pair of lows therefore has exactly two common red high neighbors and cannot have a common red low neighbor. The same absence of common red low neighbors holds for red pairs. The red graph on the lows has maximum degree one. Each low also has at most two blue low neighbors since each costs at least two. Its red degree among the other three lows is thus exactly one. The red low graph is a perfect matching and its complement a 4-cycle. Each high has at least two red low neighbors and these are pairwise joined by blue edges, so each high accounts for exactly one edge of this 4-cycle. Each of its four edges requires two highs, contradicting $h\le7$.

**Five lows.** For each low take **all** its blue neighbors outside $B$. The total number of incidences $X$ is at least $5\cdot17=85$. The proof of (2) for unequal sizes gives

$$
X^2\le24(X+5\cdot4\cdot11).
$$

This fails for $X\ge86$, so each low has exactly seventeen exterior blue neighbors. Every low has $b=2$. The blue graph on the lows is 2-regular and hence a 5-cycle. Its complement is also a 5-cycle. Each blue low pair has exactly one common red low neighbor, leaving at most one common red high neighbor. Consequently $z\le b=2$ at every low, contrary to $z\ge4-5+2\cdot2=3$.

Both possibilities fail. All red degrees are 10 or 11, as claimed.

## Review

OpenAI Codex derived and checked this reduction. The proof uses no enumeration or numerical approximations. It addresses only the exceptional-degree step. See the [search note](attempts/row12-sums.md) for the earlier failed construction and the [broader source check](row12.md). External review is pending.
