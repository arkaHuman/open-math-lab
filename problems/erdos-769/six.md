# A six-square threshold for the planar argument

**Candidate strengthening for [Erdős 769](https://www.erdosproblems.com/769), 1 January 2027.** In the setting of [the planar side-length lemma](plane-charge.md), if a tile fails the two allowed forms then for all sufficiently large $d$ the number $N_*$ of active tiles satisfies

$$
                              N_*\ge 6^{d/2}. \tag{1}
$$

Recall the hypotheses. The ambient cube has integral side, the tiles have arbitrary positive real sides, all nonintegral sides are below two, and all integral sides are of the forms $2^j,3\cdot2^j$ with $j\in\mathbb Z$. Active means nonintegral in these units. We use the entropy argument and the four-square fact from [Sections 1 and 2 of the earlier lemma](plane-charge.md#1-an-area-estimate-using-only-part-of-the-dissection).

## 1. The target in a plane

As in that argument, take a subfamily of active tiles of positive volume $v$. On each generic coordinate plane let $A$ be the area of the subfamily in that plane and $n$ its square count. To prove (1) it suffices to have

$$
        \sum_{\text{all active squares}} s^{2-d}
           \ge 6^{d/2} A^{1-d/2}\qquad(A>0), \tag{2}
$$

where $s$ runs over the active sides with multiplicity. Indeed for the pair of axes with $\mathbb E\log A\le (2/d)\log v$ through a uniform point of the subfamily, integration over the other coordinates gives $N_*\ge6^{d/2}v\,\mathbb E[A^{-d/2}]\ge6^{d/2}$.

For $n\ge6$ convexity of $x^{1-d/2}$ applied to the $n$ squared sides gives a lower bound $n^{d/2}A^{1-d/2}$ for their contribution alone. For $1\le n\le5$, it suffices to find any active square on the plane, even one outside the chosen subfamily, with

$$
                 s\le\sqrt{A/q},\qquad q=49/8. \tag{3}
$$

Indeed $q^{(d-2)/2}\ge6^{d/2}$ for $d\ge 176$, since $49^{174}\ge 8^{174}6^{176}$ and $q>6$.

## 2. Sides outside the dyadic rationals

If there are any tiles of side outside $G=\mathbb Z[1/2]$, take precisely those as the subfamily. On every generic coordinate line their total length belongs to $G$ by subtraction, so every line meeting the family meets at least two of its tiles. In each plane the four-square fact gives $n\ge4$ whenever $n>0$, with equality impossible since it would give a line of length $2b\in G$ for a side $b\notin G$.

Suppose $n=5$ and fix a largest square $Q$ of the family, of side $b$. Every generic line through $Q$ meets a strictly smaller family member. Otherwise it meets at least three squares of side $b$, since $b,2b\notin G$. Take three perpendicular lines through their respective interiors at the same generic offset from their left ends along the original line. The separations are at least $b$, so no family member meets two of the new lines. Each needs at least two squares, impossible.

Take horizontal lines through $Q$ near the bottom and top with separation greater than every smaller side. They meet distinct smaller members $H_1,H_2$. Vertical lines near the left and right give distinct smaller $V_1,V_2$. The two pairs are disjoint, since a square used both ways would overlap $Q$ in both coordinate projections. Thus these are the four remaining squares. The $H$ squares lie horizontally outside $Q$, and the $V$ squares lie vertically outside. Each chosen line meets just $Q$ and its assigned square among the five. In particular the four smaller sides are all congruent to $-b$ modulo $G$.

A generic line through $Q$ cannot meet both members of the relevant pair, since $b-b-b\notin G$. Hence the horizontal projections of $V_1,V_2$ have disjoint interiors inside the horizontal projection of $Q$. They also have disjoint interiors outside it, because both meet its interior and an overlap extending beyond an end would force an overlap inside too.

Now take vertical lines horizontally outside $Q$. Any such line meeting the family must meet at least three members, since neither $-b$ nor $-2b$ belongs to $G$. At most one $V$ square is available. Hence the two $H$ squares have identical horizontal projections, of a common length $h$, and that whole interval must be covered by the projection of a single $V$ square. Indeed at most one $V$ projection can extend beyond the given end of $Q$. This $V$ square also projects inside $Q$, so its side is strictly greater than $h$. Interchanging axes shows that both $V$ squares have a common side $w$, with some $H$ square strictly larger than $w$. This gives $w>h>w$, a contradiction.

Thus every nonempty plane has $n\ge6$. In the rest of the proof all sides may be assumed dyadic.

## 3. Dyadic sides outside the two forms

Call the squares failing the two forms bad, and take the bad tiles as the subfamily. On a plane with $1\le n\le5$ multiply all lengths by a suitable nonnegative power of two so that the largest bad side $b$ lies in $(1,2)$, as in [Section 4 of the earlier lemma](plane-charge.md#4-dyadic-sides-outside-the-two-forms). This works since $b$ was originally strictly below two and is not a power of two. The set of bad squares is unchanged. They are still nonintegral since all are below two. Every nonintegral square in the new units was active initially. Use the scaled area $A$ until the end of the argument.

Suppose for a contradiction that the smallest nonintegral side $z$ satisfies $z>\sqrt{A/q}$. Since $A\ge b^2$ we have $z>1/\sqrt q>3/8$. The nonintegral sides allowed by the two forms are thus restricted to $1/2,3/4,3/2$. More generally $A\ge b^2+(n-1)z^2$ gives

$$
                        z> b/\sqrt{q-n+1}. \tag{4}
$$

**Denominator parity.** Let $2^h$ be the largest reduced denominator among all sides in this plane. Every generic coordinate line meets an even number of squares of this denominator, by multiplying the line length equation by $2^h$ and reducing modulo two. The number of these squares is itself even. Indeed, taking the ambient origin at a corner, every endpoint lies on the mesh $2^{-h}$ by summing lengths on a line from the boundary. The projected intervals of these squares have even coverage and each occupies an odd number of mesh cells. Counting total occupied cells with multiplicity gives the assertion.

### A denominator of at least eight

For $h\ge3$ all squares of denominator $2^h$ are bad. By parity and the four-square fact, exactly four occur. They have a common side $a$ and form the two-by-two product of intervals in (3) of the earlier lemma.

If $n=4$ then $a=b$ and $z>2b/\sqrt q>3/4$. Hence only $3/2$ can occur as another nonintegral side. Every generic line through a row of the product meets two bad squares. Integrality of the total length gives $2a\in(1/2)\mathbb Z$, contradicting $h\ge3$.

If $n=5$ then (4) gives $a\ge z>b/\sqrt{q-4}>b/2$. In either axis the product occupies projection length $2a>b$. The fifth square has projection length at most $b$. Hence there is a generic line through a pair of the four squares missing the fifth. All other sides on it have denominator at most four. Therefore $2a\in(1/4)\mathbb Z$, forcing $h=3$. Now the fifth bad side has denominator at most four, so it is $5/4$ or $7/4$. In particular $b\ge5/4$, and (4) gives $z>(5/4)/\sqrt{q-4}>3/4$. Reusing the same line gives $2a\in(1/2)\mathbb Z$, impossible.

### All denominators at most four

Every bad side is now $5/4$ or $7/4$. We have $z>(5/4)/\sqrt q>1/2$. For $n\ge3$, the stronger inequality $z>(5/4)\sqrt{3/q}>3/4$ holds. In this case precisely the bad squares have denominator four. Parity and the four-square fact force $n=4$ with four equal bad squares of side $b$ arranged in a two-by-two product.

For this product the only other nonintegral side can be $3/2$. Write $x_1<x_2$ for the starts of the two horizontal intervals of length $b$. On generic vertical lines through their union, there are two bad squares and hence an odd number of squares of side $3/2$, since $2b$ is a half-integer. All other generic vertical lines have an even number of squares of side $3/2$. Thus the projections of the squares of side $3/2$, together with the two intervals of length $b$, have even coverage.

Every endpoint of such a family has even multiplicity, by comparing coverage on the two sides of the endpoint. Reduce the endpoints modulo $3/2$. Each interval of length $3/2$ contributes two equal residues. Therefore $x_1,x_1+b,x_2,x_2+b$ must pair modulo $3/2$. Neither single interval has equal endpoint residues. Pairing the two starts would give $x_2-x_1\in(3/2)\mathbb Z$. Yet along a row of the product the gap between the two squares is filled by integral lengths and lengths $3/2$, so $x_2-x_1\in b+(1/2)\mathbb Z$. Cross pairing would give $2b\in(3/2)\mathbb Z$, impossible for both $5/4$ and $7/4$.

### One or two bad squares

Here $z>1/2$ still holds. Besides the bad sides, only $3/4$ and $3/2$ may be nonintegral. On every generic horizontal line, count the starts and ends of intervals at each residue modulo one. These counts agree, since interior endpoints cancel and the two ambient endpoints represent the same residue. The four possible residues are $0,1/4,1/2,3/4$, by the mesh observation above.

Integrate the equalities over the vertical coordinate, multiply by four and reduce modulo three. Each square of side $s$ contributes weight $4s$ on an arrow from its left endpoint residue to its right endpoint residue. At each residue the total entering and leaving weights are equal modulo three. Integral sides contribute loops. Sides $3/4$ and $3/2$ have weight zero modulo three. A square of side $5/4$ advances by $1/4$ with weight $-1$, and a square of side $7/4$ retreats by $1/4$ with weight $1$. Reverse the latter arrows and negate their weights. Thus every bad square contributes one forward edge of weight $-1$ around the four-cycle.

Balance at the vertices forces the four forward edge counts to be equal modulo three. With at most two arrows in total the counts are actually equal. This is impossible for $n=1,2$.

All cases contradict $z>\sqrt{A/q}$. The ratio in (3) is invariant under the plane's change of scale, so (2) follows in the original units. This proves (1).

## Scope and review

This is a noncomputational argument by OpenAI Codex agents for external review. It gives a lower bound at a fixed magnification. To transfer it to a cutoff bound one must still check the magnification hypotheses and control the number of active tiles at that scale. In particular, check the projection argument for five squares in Section 2 and the signed endpoint counts in Section 3. The [source record](sources.md) describes the original question and prior work.
