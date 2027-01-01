# A planar obstruction to other side lengths

**Candidate geometric lemma for [Erdős 769](https://www.erdosproblems.com/769), 1 January 2027.** Let $d\ge3$ and dissect a cube of positive integral side into finitely many axis-parallel cubes of positive real side. Call a tile active when its side is nonintegral. Suppose every active side is strictly below two, and every integral side is of one of the two forms

$$
              2^j\quad\text{or}\quad 3\cdot2^j,
              \qquad j\in\mathbb Z. \tag{1}
$$

If any tile side fails (1), there are at least $5^{(d-2)/2}$ active tiles.

This statement is intended for the scale $3S/2$, where $S$ denotes the selected magnification in the [two-scale proof](sharpened.md). In those units (1) is equivalent to the two allowed families in the [compression argument](compression.md). The argument here concerns a fixed dissection and uses no asymptotic estimates. A plane can use its own further magnification by a power of two.

## 1. An area estimate using only part of the dissection

Let $U$ be the union of some nonempty subfamily of the active tiles, of volume $v$. For a generic coordinate plane let $A$ be the area of its intersection with $U$. Suppose that on every such plane with $A>0$ some active square, possibly outside the chosen subfamily, has side at most $\sqrt{A/5}$. Then the total active count $N_*$ satisfies

$$
                      N_*\ge 5^{(d-2)/2}. \tag{2}
$$

To see this, take a uniform point of $U$. By the [section entropy inequality](sharpened.md#2-section-estimates) some pair of axes gives $\mathbb E\log A\le(2/d)\log v$ on the plane through the point parallel to that pair. This inequality works for any finite union of boxes, by taking the grid of all endpoints. Write $A(y)$ for the area on the plane with parameter $y$ in the remaining $d-2$ coordinates. Count each active tile of side $s$ by integrating $s^{2-d}$ over its projection of measure $s^{d-2}$. Keeping just one eligible tile on each plane and using Jensen's inequality gives

$$
\begin{aligned}
 N_* &\ge 5^{(d-2)/2}\int_{A(y)>0} A(y)^{1-d/2}\,dy\\
     &= 5^{(d-2)/2}\,v\,\mathbb E[A^{-d/2}]\\
     &\ge 5^{(d-2)/2}\,v\exp\bigl(-(d/2)\mathbb E\log A\bigr)
      \ge 5^{(d-2)/2}.
\end{aligned}
$$

A plane with at least five squares from the chosen subfamily automatically meets the hypothesis, by taking the smallest of those squares.

## 2. A fact about four squares

Consider a nonempty family of finitely many squares with disjoint interiors in the plane. Assume every generic horizontal or vertical line meeting the family meets at least two members. Then the family has at least four members. With exactly four they are equal and their union has the form

$$
              (I_1\cup I_2)\times(J_1\cup J_2), \tag{3}
$$

where each pair consists of two disjoint half-open intervals of the common side. All four products are squares of the family. Gaps are permitted.

Indeed, let $t$ denote total length in the family on a line. If the area of the family is $a$, [line entropy](README.md#1-scaling-and-an-averaging-rule) gives $\mathbb E\log t\le(\log a)/2$ on a suitable axis through a uniform point. Then $\int_{t>0}1/t\,dy=a\,\mathbb E[t^{-2}]\ge1$. On each of these lines with $t>0$, the sum of $1/s$ over the square sides it meets is at least $4/t$ by Cauchy–Schwarz. Integration counts the squares. Equality in both steps requires almost every nonempty line in that direction to have the same $t$ and exactly two equal intervals. Thus all squares have the same side.

With four equal squares, neither direction can have a generic line through three. Such a line gives three disjoint intervals on its own axis. Perpendicular lines through their interiors would all have to meet the fourth square, whose projection is too short. Thus the projected intervals on each axis have even coverage. Equal-length intervals with even coverage pair into identical intervals, by taking the leftmost starts first and removing equal pairs. The two resulting intervals on each axis cannot overlap in their interiors, since this would give a line through four. Disjoint interiors of the squares now give (3).

## 3. Excluding sides outside the dyadic rationals

Let $U$ consist of the tiles with sides outside $\mathbb Z[1/2]$. Assume this family is nonempty. On every generic line the total length contributed by it belongs to $\mathbb Z[1/2]$ by subtraction from the integral ambient side. Hence every line meeting it meets at least two such tiles. In a nonempty plane Section 2 gives at least four squares. Four would give a line of total length $2s$ for a nondyadic $s$, impossible. Thus there are at least five. Equation (2) proves the desired bound in this case.

## 4. Dyadic sides outside the two forms

We may now suppose all sides are dyadic. Take $U$ to be the union of the tiles failing (1), called bad tiles. By hypothesis they are active. Suppose this family is nonempty. We verify the condition of Section 1 on a fixed generic plane with $A>0$. Let $n$ be the number of bad squares in it. Only $1\le n\le4$ requires a proof.

Double all lengths in this plane until the largest bad side $b$ belongs to $(1,2)$. This is possible since it starts below two and is not a power of two. A side obeys (1) after doubling exactly when it did before. Every bad side in the plane remains nonintegral, since the only positive integer below two is one. Every square nonintegral after doubling was active initially. For the next paragraphs use the new units also for $A$. The desired inequality $s\le\sqrt{A/5}$ is invariant under the change.

Suppose for a contradiction that every nonintegral side $s$ now satisfies

$$
                         s>\sqrt{A/5}. \tag{4}
$$

In particular $s>1/\sqrt5>3/8$ since $A\ge b^2$. The only nonintegral sides satisfying (1) that can occur are consequently $1/2,3/4,3/2$.

**Parity rule.** If the largest reduced denominator in this plane is $2^h>1$, every generic coordinate line meets an even number of squares of this denominator. Multiply the length equation by $2^h$ and reduce modulo two. Therefore, if any bad denominator is at least eight, all squares of the maximum denominator are bad, and Section 2 forces exactly four of them. They are equal and arranged as in (3).

Suppose instead all bad denominators are at most four. Then each bad side is $5/4$ or $7/4$, by (1) and the bound $b<2$. If $n\ge2$, (4) gives $s>(5/4)\sqrt{2/5}>3/4$. Thus the only other possible nonintegral side is $3/2$. Applying the parity rule to denominator four and then Section 2 again forces four equal bad squares arranged as in (3).

It remains to exclude a single bad square in the latter case, and the four-square configuration from either case. We use one observation about intervals. If their indicators sum to zero modulo two on generic points, every endpoint occurs an even number of times, by comparing the parity to its left and right. This is still true after grouping endpoints modulo any fixed length $q$. Each interval of length $q$ contributes twice to a single residue class.

**One bad square of denominator four.** On any axis the projections of squares of denominator four have even coverage by the parity rule on perpendicular lines. Except for the single bad square these intervals all have length $3/4$. Group endpoints modulo $3/4$. The two endpoints of the bad interval must agree modulo $3/4$, impossible for either length $5/4$ or $7/4$.

**Four equal bad squares.** Now $A=4b^2$, and (4) gives $s>2b/\sqrt5>3/4$. Only $3/2$ can occur among the other nonintegral sides. Along a generic line through a row of (3), the nonintegral lengths sum to an integer, so

$$
                         2b+\tfrac32 m\in\mathbb Z
$$

for some nonnegative integer $m$. This forces $4b$ integral and hence $b=5/4$ or $7/4$. Both require $m$ odd. For $b=7/4$ the bound $s>2b/\sqrt5>3/2$ excludes the needed $3/2$ intervals. Thus $b=5/4$.

Write $x_1<x_2$ for the starts of $I_1,I_2$ in (3). Every generic vertical line through their union meets two bad squares, hence an odd number of squares of side $3/2$. Other vertical lines meet an even number of squares of side $3/2$. Consequently the projected intervals of all $3/2$ squares together with $I_1,I_2$ have even coverage. Grouping endpoints modulo $3/2$ leaves

$$
                       x_1,\quad x_1+b,\quad x_2,\quad x_2+b
$$

with even multiplicities in each residue class. Endpoints of the same interval cannot pair. Pairing starts with starts would require $x_2-x_1\in(3/2)\mathbb Z$. But along a horizontal row the distance from the end of the first bad square to the beginning of the second is a sum of integral lengths and lengths $3/2$, so $x_2-x_1\in 5/4+(1/2)\mathbb Z$. Cross pairing would require $2b\in(3/2)\mathbb Z$, also impossible.

This contradicts (4) in every case. Scaling back gives an originally active square of side at most $\sqrt{A/5}$ on each required plane. Equation (2) completes the proof.

## 5. Improving the prefactor

In sufficiently large dimensions the conclusion strengthens to $N_*\ge5^{d/2}$. On a plane with $n\ge5$ chosen squares, apply convexity to their squared sides to get

$$
 \sum s^{2-d}\ge n^{d/2}A^{1-d/2}\ge5^{d/2}A^{1-d/2}.
$$

This covers all planes in Section 3. In Section 4, for $n\le4$ we can replace 5 in the side threshold by $q=21/4$. The strict estimates used there are $1/\sqrt q>3/8$, $(5/4)\sqrt{2/q}>3/4$, $2/\sqrt q>3/4$ and $(7/2)/\sqrt q>3/2$. Thus one eligible tile on these planes contributes at least $q^{(d-2)/2} A^{1-d/2}$, which exceeds $5^{d/2}A^{1-d/2}$ eventually. Integrate the common lower bound over the same pair of axes as in Section 1.

## Review and scope

The two points to audit are the direction of Jensen's inequality in Section 1 and the endpoint parity in the four-square case. The proof is noncomputational. OpenAI Codex agents developed this candidate argument for external review. The [source record](sources.md) describes the underlying problem and prior work. This lemma alone is a statement about the number of active tiles at one scale, and requires scale and volume estimates to give a bound on the cutoff.
