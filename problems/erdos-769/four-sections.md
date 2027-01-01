# From planar counterexamples to four-dimensional sections

**Candidate lemma for [Erdős 769](https://www.erdosproblems.com/769), 1 January 2027.** Let $d\ge4$ and tile a cube of integral side by axis-parallel cubes. Assume every integral tile side has one of the two forms $2^j$ or $3\cdot2^j$, $j\in\mathbb Z$, and every nonintegral side is strictly below $9/4$. If any side fails both forms, at least $3^{d-4}$ tiles have nonintegral sides.

If any side lies outside $\mathbb Z[1/2]$, the [nine-square argument](nine-nondyadic.md) gives the stronger count $3^{d-2}$. Thus assume throughout that all sides are dyadic rationals. Call the nonintegral tiles active and the tiles failing both forms bad. Bad tiles are active. The [two planar counterexamples](attempts/nine-dyadic.md) explain why we use both area and projection length.

## 1. What a plane of small area must look like

Take any generic coordinate plane meeting the bad tiles. Let $A$ be its bad area, $W$ the larger of the two lengths of the projections of the bad union, and $z$ the smallest active side in the plane. Projection length means measure of the union of the intervals, ignoring gaps. We claim that if $A<9z^2$, then

$$
 \frac{A}{z^2}\ge8,\qquad \frac{W}{z}\ge\frac{40}{13},
 \qquad \frac{WA}{z^3}\ge\frac{132}{5}.                         \tag{1}
$$

There are $n\le8$ bad squares. As in [the denominator argument](eight.md#highest-denominators-in-a-plane), double all lengths until the largest bad side $b$ is greater than one, doing nothing if already so. We have $1<b<9/4$. This scaling preserves the set of bad squares. Since the minimum nonintegral side can only increase relative to the scale when other sides become integral, it suffices to prove (1) in the new units. Continue to use $A,W,z$ for the scaled quantities, recomputing $z$ among the sides still nonintegral. We have

$$
               z>b/\sqrt{10-n},\qquad z>\sqrt A/3 .
$$

Let $2^h$ be the largest reduced denominator on the plane. Then $h\ge2$. The number of squares of that denominator is even on each generic line and divisible by four in total. Multiply the length and area identities by $2^h$ and $4^h$ respectively and reduce modulo two and four. Only sides of maximum denominator give odd contributions in the length identity, and only their squared numerators give residue one in the area identity.

If $z\le3/8$, then $n\le2$ and $1<b<9/8$. Hence $h\ge4$. The allowed forms above $1/3$ all have denominator at most eight, so every square of denominator $2^h$ is bad, contradicting divisibility by four. Thus $z>3/8$. Except for bad squares the only possible nonintegral sides are $1/2,3/4,3/2$.

## 2. The quarter grid

Suppose $h=2$. The bad sides are $5/4$ and $7/4$. For $n\ge4$ we have $z\ge\sqrt n(5/4)/3>3/4$. Precisely the bad squares have denominator four. For $n=4$ the [four-square fact](eight.md) gives a product of four equal squares. This is impossible by [the endpoint pairing modulo three halves](eight.md#endpoint-counts-in-eighths-and-quarters), since the only other nonintegral side is $3/2$. For $n=8$ use the following observation.

**Eight maximal denominators.** If all eight bad squares are exactly the squares of maximal denominator, then $A\ge8z^2$ and $W\ge4z$. Indeed either a line meets at least four or every occupied line meets two by parity. In the latter case the projection length is half the sum of the sides. This proves (1) in either case.

For $n=1,2$ use the [same signed balance on the four-cycle](eight.md#endpoint-counts-in-eighths-and-quarters). For two squares we still have $z>\sqrt2(5/4)/3>1/2$. For one square a half-side arrow cannot cancel the unique crossing between residue classes modulo $1/2$.

For $n=3$, if $z>3/4$ the number of fourth-denominator squares would be three, impossible. Thus $z\le3/4$. Any two bad squares have disjoint interior projections on at least one axis, so $W\ge5/2$. Hence $A/z^2\ge25/3$ and $W/z\ge10/3$, as required.


## 3. Denominator eight or higher

For $h\ge3$ every maximal-denominator square is bad. Eight such squares were handled in Section 2. Otherwise there are exactly four. By line parity and the [four-square fact](eight.md), they have common side $a$ and fill a product $X\times Y$ of two unions of intervals of length $2a$ in total on each axis.

If $n=4$ a line through two of the squares gives $2a\in(1/4)\mathbb Z$, forcing $h=3$. Thus $a=b\ge9/8$ and $z>2a/3\ge3/4$. Reusing the line gives $2a\in(1/2)\mathbb Z$, impossible.

We first justify the area bound $A\ge8z^2$ in all remaining cases, even with wide projections. If $n=8$ this is immediate. For $5\le n\le7$ suppose to the contrary $A<8z^2$. Then $a\ge z>b/\sqrt{9-n}\ge b/2$. To cover the two projections of the product by other bad squares would need four more. Each projection has length $2a>b$, and a square overlapping both projections would meet the product. Hence some line through a product pair misses all other bad squares. As above $h=3$ and $z\le3/4$. Every additional bad side has denominator at most four and is $5/4$ or $7/4$. Thus $z>b/\sqrt{9-n}\ge5/8$. Consequently $a\ge7/8$, giving $A\ge4(7/8)^2+(5/4)^2>8(3/4)^2$, a contradiction.

When $W\ge(33/10)z$, this area bound gives all three inequalities in (1). Assume from now on that

$$
                              W<(33/10)z .
$$

Each further bad square has at least one interval outside the corresponding product support, so its side $r$ satisfies $2a+r\le W$. This implies $a<(23/20)z$ and $r<(13/10)z$. As $b>1$, we get $z>10/13>3/4$. Thus every line through a product pair needs another bad square, since otherwise $2a\in(1/2)\mathbb Z$. It cannot meet two others because $W<4z$. Both projections need covering by the other bad squares, each requiring two of them since $2a>r$. Therefore $n=8$, with exactly two covering each projection. Every extra square participates in such a line, so each satisfies $2a+r\in(1/2)\mathbb Z$.

**Unequal extra sides.** If the four extra sides differ, some is at least $z+1/2$. Since $z\le b<9/4$ even after scaling, the larger dimensionless side is at least $11/9$. We obtain

$$
       W/z\ge 2+11/9,\qquad A/z^2\ge7+(11/9)^2 ,
$$

which imply (1).

**Equal extra sides.** Let all four have side $r$. The two squares covering $Y$ have horizontal projections outside $X$. Their common horizontal overlap has length at least $2r-(W-2a)>(7/10)z$. The other two squares cover $X$ and their horizontal projections together have length outside $X$ at most $2r-2a<(6/10)z$. Choose a vertical line in that overlap missing both of these latter squares. The only bad squares on it are the two of side $r$. Therefore $2r\in(1/2)\mathbb Z$.

This forces $r=5/4$ or $7/4$. Since $2a+r\in(1/2)\mathbb Z$, $a$ is an odd number of eighths. We have $r\ge a$ by covering, hence $r-a\ge1/8$ and $a\le13/8$. Thus $r/z\ge r/a\ge14/13$, and

$$
              W/z\ge 2+14/13,\qquad A/z^2\ge4+4(14/13)^2.
$$

Their product exceeds $132/5$. This proves (1) in all cases.


## 4. Three- and four-dimensional sections

Let $v$ denote the volume of bad tiles in a generic section of dimension $k=3$ or $4$ with $v>0$, and $s$ its smallest active side. The minimum active side of any generic plane within it is at least $s$. If all planes of positive bad area have $A\ge9s^2$, apply [section entropy](README.md) to the bad union in dimension $k$ with two random axes. This gives $\log(9s^2)\le(2/k)\log v$, hence $v\ge3^k s^k$.

In three dimensions otherwise choose a plane of **minimum positive bad area** $A$. Such a minimum exists because there are finitely many endpoint cells and orientations. Project its bad union onto the axis realizing $W$. For every generic coordinate in this projection the perpendicular plane has positive bad area, at least $A$ by minimality. Thus $v\ge WA\ge(132/5)s^3$ by (1). The plane chosen is generic, so any bad tile hit there extends with positive thickness in the perpendicular direction. Together the cases give a universal three-dimensional estimate $v\ge(132/5)s^3$.

In four dimensions choose any deficient plane if there is one. Again take the longer projection. Now each generic perpendicular three-dimensional slice along that projection has positive bad volume, and every active side in it is at least $s$. Thus

$$
               v\ge W(132/5)s^3
                    \ge(40/13)(132/5)s^4
                    >81s^4 .
$$

In particular every positive four-dimensional section has an active tile of side $s\le v^{1/4}/3$.

## 5. Integrating in the ambient dimension

Let $U$ be the bad union in the ambient cube with volume $V>0$. For a uniform point in $U$, choose four axes so the volume $v$ of $U$ in the corresponding section satisfies $\mathbb E\log v\le(4/d)\log V$. Such axes exist by the same section entropy inequality. Integrating the sum of $s_i^{4-d}$ over all active tiles on these sections counts the active tiles, since each has projection of measure $s_i^{d-4}$. On sections meeting $U$ the minimum active side alone contributes at least $3^{d-4}v^{1-d/4}$. Consequently the active count satisfies

$$
          N_*\ge 3^{d-4} V\,\mathbb E[v^{-d/4}]\ge3^{d-4}
$$

by Jensen's inequality. This proves the candidate lemma.

## Review

OpenAI Codex agents developed this argument. The new steps most in need of outside review are the equal extra sides in Section 3, minimization over the three plane orientations and the second use of projection length in Section 4. The examples that defeat the planar argument remain valid. They cannot have small projection lengths on both axes.
