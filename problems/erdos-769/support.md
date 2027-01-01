# Large tiles and the coordinate supports of a near-minimal dissection

**Candidate lemmas for [Erdős 769](https://www.erdosproblems.com/769), 1 January 2027.** Fix $0<c<\frac12$. Consider exceptional dissections in dimensions $d$ tending to infinity with

$$
                 N\le 3^d+c\,d\,2^d .
$$

Use the [two-scale stopping rule](sharpened.md#1-a-stopping-rule-with-information-at-the-next-scale). All sides below are in the selected units unless a new scale is specified. Write $K=2^d$. The ambient side $S$ is a power of two. A tile is active if its side is nonintegral. A number is dyadic if it belongs to $\mathbb Z[1/2]$, including integers.

We will show that eventually the following facts hold.

* The active volume outside the sizes $2/3,4/3$ is $O(d^2)$.
* After a further magnification by $3/2$, every nonintegral side is at most $3/2$.
* A volume of at least $2^d-O(d^3)$ in standard cubes lies inside a product $C=\prod_i C_i$. Each $C_i$ consists of three intervals of length $2/3$ with integer gaps and integer outer margins. Zero gaps are permitted.

The proof uses the candidate results [on the first exceptional count](exact.md) and [on area-four sections](error-term.md#2-a-rigid-planar-section). We first give two independent counting facts.

## 1. Counting tiles outside an additive subgroup

Let $G\subseteq\mathbb R$ be an additive subgroup containing the ambient side. Mark the tiles with sides outside $G$. The same rule applies in any generic coordinate slice. All cuts can avoid the finite set of tile endpoints. On each generic coordinate line the sum of the marked lengths belongs to $G$ by subtraction, so every such line meeting a marked tile meets at least two.

Suppose the marked family is nonempty. Write $A$ for its count, $b$ for its maximum side and $m$ for the multiplicity of $b$. Then

$$
 A\ge 2^{d-1}(d-\log_2 m). \tag{1}
$$

If $2b\notin G$, we have the stronger bound

$$
 A\ge d\,2^{d-1}. \tag{2}
$$

Here is a common geometric observation. Fix a marked cube of side $b$. If every generic line through it in every coordinate direction meets a strictly smaller marked cube, then $A\ge1+d\,2^{d-1}$. For each axis choose $2^{d-1}$ lines with the other coordinates independently near the two ends of the corresponding intervals. Make the separations larger than every marked side strictly below $b$, possible by finiteness. The smaller cubes met are distinct within each direction. A cube used in two different directions would have interior projections overlapping the fixed cube in every coordinate, contradicting disjoint interiors.

For (1) use induction. In dimension one the inequality is immediate. If $m=1$ apply the observation. Otherwise two maximum cubes have disjoint interval interiors on some axis. Cut two generic perpendicular slices through these cubes at distance greater than $b$, using points near the outer ends of the intervals. No marked cube meets both slices. Each slice has maximum $b$, of multiplicities $m_1,m_2$ with $m_1+m_2\le m$. Adding the two induction bounds and using

$$
     \tfrac12(\log_2 m_1+\log_2 m_2)\le\log_2 m-1
$$

proves (1).

For (2) the base $d=1$ is immediate. In dimension two, if the geometric observation does not apply, some line through the fixed cube meets only maximum cubes among the marked tiles. At least three occur since neither $b$ nor $2b$ belongs to $G$. Two separated slices as above each contain at least two marked intervals, giving the required four. In dimensions $d\ge3$ the same alternative yields three slices through maximum cubes with successive distances at least $b$. Indeed choose the same interior offset in three disjoint ordered intervals of length $b$, avoiding all endpoints. No marked tile crosses two slices. All three inherit the hypothesis on $b$, giving

$$
          A\ge 3(d-1)2^{d-2}\ge d\,2^{d-1}.
$$

This proves (2). In particular (2) applies whenever there is a nondyadic tile and $G=\mathbb Z[1/2]$.

## 2. Available estimates at the selected scale

Let $U$ be the active union, $V=|U|$, $R=V^{1/d}$. Call the active sizes $2/3$ and $4/3$ standard. Let $m_4$ count the latter. Let $B$ count the other active tiles, $E$ their total volume, $T\le B$ the count with side at most $1/2$, and $I$ the inactive count.

As explained in [the gap argument, Section 1](next.md#1-bookkeeping-at-the-selected-scale), $N\le(1+o(1))3^d$ gives $V/K\to1$. The [first-count estimates](exact.md#4-counting-without-an-asymptotic-loss) give

$$
\begin{aligned}
  K-V &\le O(dT/K),\\
  (3/2)^d(V-E)&\ge 3^d-O(d(3/4)^d T),\\
  m_4(4/3)^d &\le O(d^2T/K)\qquad(m_4\ge2).
\end{aligned}
$$

In the identity

$$
         N=I+B+(3/2)^d(V-E)-m_4(K-1)
$$

the loss from $m_4\ge2$ is $O(d^2(3/4)^d T)=o(B)$, and for $m_4\le1$ the loss is at most $K$. Hence

$$
         I+B\le(c+o(1))dK,\qquad V\ge K-O(d^2). \tag{3}
$$

The estimate for $m_4\ge2$ now precludes that case, since $(4/3)^d$ grows faster than $d^3$.

## 3. Short coordinate supports

For an axis $i$, let $D_i(x)$ be the active $(d-1)$-volume of the slice at coordinate $x$. Let $G_i(x)$ be the sum over the other directions of the active volumes in this slice lying on lines of total active length one in that direction. The [slice entropy and line bounds](exact.md#3-multiple-large-tiles-force-many-small-ones) give

$$
 \log D_i(x)\ge (d-1)\log 2-(\log 2)G_i(x)/D_i(x),\qquad
 \int G_i\le2(d-1)T/K
$$

for nonempty slices in the first inequality. Put $X_i=\{x:D_i(x)\ge(19/20)2^{d-1}\}$. Then for all sufficiently large $d$,

$$
 |X_i|\le \frac{V}{(19/20)2^{d-1}}\le 2.15,\qquad
 |\{z\in U:z_i\notin X_i\}|=O(dT/K). \tag{4}
$$

Indeed outside $X_i$ the entropy bound gives $D_i(x)\le (\log 2)G_i(x)/\log(20/19)$.

Fix two axes $i,j$. In a plane parallel to them the active area is an integer. If it is at least five, at least a fraction $1-2.15^2/5>0$ of that area lies outside $X_i\times X_j$. By (4) the total active volume on such planes is $O(dT/K)$. On planes of active area at most four meeting a tile counted by $T$, the active volume after integration is at most $4T(1/2)^{d-2}=16T/K$. On any remaining nonempty plane all sides exceed $1/2$, so its active area is at least four and [area-four rigidity](error-term.md#2-a-rigid-planar-section) forces standard sizes only. This proves

$$
                 E=O(dT/K)=O(d^2). \tag{5}
$$

Now magnify by $3/2$. The ambient side is an integer because $S=2^j$ with $j\ge1$. Standard tiles become integral. The active count at this new scale is at most $I+B<d2^{d-1}$. In the selected units, any integral side is a power of two, since an odd part of at least three would have triggered the stopping rule at a strictly earlier scale. Such sides become integral or $3/2$. Every tile counted by $B$ has side at most $E^{1/d}\le1+o(1)$ before this last magnification. Thus at the new scale any nonintegral maximum is strictly below $5/2$, and (2) forces it to be at most $3/2$. This simpler argument does not need the multiplicity estimate (1).

## 4. An exact product containing the good cubes

Return to the selected scale. For counting and alignment temporarily split any tile of side $4/3$ into $K$ cubes of side $2/3$. This preserves $U$, $E$ and all the sets $X_i$. Call a cube of side $2/3$ good if, in every coordinate, its left endpoint is a multiple of $1/3$ and its interval has length at most $1/100$ outside $X_i$.

The total volume of cubes of side $2/3$ failing the second condition is $O(d^3)$ by (4), summing over all axes. To bound the failures of alignment in direction $i$, note that every generic $i$-line meeting such a cube must also meet a tile counted by $B$. Otherwise all lengths on that line would be multiples of $1/3$, and summing them from the boundary gives alignment. The parameter measure of lines meeting those tiles is bounded by Hölder's inequality,

$$
              \sum_{s\text{ in }B}s^{d-1}
              \le B^{1/d}E^{1-1/d}=O(d^2).
$$

Inside $X_i$ each line contributes at most $2.15$ in length. Outside $X_i$ use (4) again. Summing over all directions gives $O(d^3)$ volume failing alignment. In particular the good cubes have total volume at least $K-O(d^3)$ by (3) and (5).

For each $i$ let $C_i$ be the union of the projections of good cubes on that axis. It is a union of grid cells of length $1/3$. Each such cell meets $X_i$ in length at least $1/3-1/100$, so at most six occur, as $7(1/3-1/100)>2.15$. If any axis had at most five cells the product would have volume at most $(5/6)K$, too small for the good cubes. Thus $|C_i|=2$ on every axis. This also gives $V\le K+O(d^3)$.

Finally, for each $i$ take lines with the other coordinates in $\prod_{j\ne i}C_j$. Their parameter measure is $K/2$. The integral of their length in good cubes is at least $K-O(d^3)$. Since those lengths are multiples of $2/3$ bounded by two, all but $O(d^3)$ parameter measure have length two in good cubes. Exclude also the $O(d^2)$ parameter measure meeting a tile counted by $B$. Also exclude the lines meeting a nongood cube of side $2/3$. Their parameter measure is at most $3/2$ times the volume of those cubes, hence $O(d^3)$. A generic remaining line gives three good intervals filling $C_i$, and only integral lengths elsewhere. This gives the asserted integer gaps and margins.

## Audit and scope

These are noncomputational candidate lemmas, developed by OpenAI Codex agents and awaiting external review. The [source record](sources.md) describes the original problem and prior work. The product statement here only concerns the good cubes. Extending it to all nondyadic tiles needs an extra argument.
