# A seven-square threshold for the planar obstruction

**Candidate lemma, 1 January 2027.** This is the planar part of [the previous draft](https://github.com/arkaHuman/open-math-lab/blob/b57722d/problems/erdos-769/output/pdf/counts.pdf), Sections 9–13. It improves [the six-square estimate](six.md). The [section entropy inequality](README.md) supplies the averaging step. See [the eight-square argument](eight.md) for the current version.

Assume the ambient cube has integral side, every nonintegral tile side is below two, and every integral side is of one of the two forms $2^j$ and $3\cdot 2^j$ with $j\in\mathbb Z$. If any side fails the two forms we claim the number $N_*$ of nonintegral tiles is at least $Z=7^{d/2}$. This part works in every dimension $d\ge2729$ meeting these hypotheses.

Call tiles of nonintegral side active. Generic sections avoid tile boundaries in the fixed coordinates.

**A planar test.** Take a subfamily of active tiles of positive volume $v$. On each generic coordinate plane let $A$ be the area of the subfamily in that plane and $n$ its square count. To prove $N_*\ge Z$ it suffices to have

$$
        \sum_{\text{all active squares}} s^{2-d}
           \ge 7^{d/2} A^{1-d/2}\qquad(A>0), \tag{9.1}
$$

where $s$ runs over the active sides with multiplicity. Indeed for the pair of axes with $\mathbb E\log A\le (2/d)\log v$ through a uniform point of the subfamily, integration over the other coordinates gives $N_*\ge7^{d/2}v\,\mathbb E[A^{-d/2}]\ge7^{d/2}$.

For $n\ge7$ convexity of $x^{1-d/2}$ applied to the $n$ squared sides gives a lower bound $n^{d/2}A^{1-d/2}$ for their contribution alone. For $1\le n\le6$, it suffices to find any active square on the plane, even one outside the chosen subfamily, with

$$
                 s\le\sqrt{A/q},\qquad q=701/100. \tag{9.2}
$$

Indeed $q^{(d-2)/2}\ge7^{d/2}$ for $d\ge 2729$, since $701^{2727}\ge 100^{2727}7^{2729}$ and $q>7$.

**A four-square fact.** Consider a nonempty family of finitely many squares with disjoint interiors in the plane. Assume every generic horizontal or vertical line meeting the family meets at least two members. Then the family has at least four members. With exactly four they are equal and their union has the form

$$
              (I_1\cup I_2)\times(J_1\cup J_2), \tag{9.3}
$$

where each pair consists of two disjoint half-open intervals of the common side. All four products are squares of the family. Gaps are permitted.

Indeed, let $t$ denote total length in the family on a line. If the area of the family is $a$, line entropy gives $\mathbb E\log t\le(\log a)/2$ on a suitable axis through a uniform point. Then $\int_{t>0}1/t\,dy=a\,\mathbb E[t^{-2}]\ge1$. On each of these lines with $t>0$, the sum of $1/s$ over the square sides it meets is at least $4/t$ by Cauchy–Schwarz. Integration counts the squares. Equality in both steps requires almost every nonempty line in that direction to have the same $t$ and exactly two equal intervals. Thus all squares have the same side.

With four equal squares, neither direction can have a generic line through three. Such a line gives three disjoint intervals on its own axis. Perpendicular lines through their interiors would all have to meet the fourth square, whose projection is too short. Thus the projected intervals on each axis have even coverage. Equal-length intervals with even coverage pair into identical intervals, by taking the leftmost starts first and removing equal pairs. The two resulting intervals on each axis cannot overlap in their interiors, since this would give a line through four. Disjoint interiors of the squares now give (9.3).

## Excluding sides outside the dyadic rationals
If there are any tiles of side outside $G=\mathbb Z[1/2]$, take precisely those as the subfamily. On every generic coordinate line their total length belongs to $G$ by subtraction, so every line meeting the family meets at least two of its tiles. In each plane the four-square fact gives $n\ge4$ whenever $n>0$, with equality impossible since it would give a line of length $2b\in G$ for a side $b\notin G$.

Suppose $n=5$ and fix a largest square $Q$ of the family, of side $b$. Every generic line through $Q$ meets a strictly smaller family member. Otherwise it meets at least three squares of side $b$, since $b,2b\notin G$. Take three perpendicular lines through their respective interiors at the same generic offset from their left ends along the original line. The separations are at least $b$, so no family member meets two of the new lines. Each needs at least two squares, impossible.

Take horizontal lines through $Q$ near the bottom and top with separation greater than every smaller side. They meet distinct smaller members $H_1,H_2$. Vertical lines near the left and right give distinct smaller $V_1,V_2$. The two pairs are disjoint, since a square used both ways would overlap $Q$ in both coordinate projections. Thus these are the four remaining squares. The $H$ squares lie horizontally outside $Q$, and the $V$ squares lie vertically outside. Each chosen line meets just $Q$ and its assigned square among the five. In particular the four smaller sides are all congruent to $-b$ modulo $G$.

A generic line through $Q$ cannot meet both members of the relevant pair, since $b-b-b\notin G$. Hence the horizontal projections of $V_1,V_2$ have disjoint interiors inside the horizontal projection of $Q$. They also have disjoint interiors outside it, because both meet its interior and an overlap extending beyond an end would force an overlap inside too.

Now take vertical lines horizontally outside $Q$. Any such line meeting the family must meet at least three members, since neither $-b$ nor $-2b$ belongs to $G$. At most one $V$ square is available. Hence the two $H$ squares have identical horizontal projections, of a common length $h$, and that whole interval must be covered by the projection of a single $V$ square. Indeed at most one $V$ projection can extend beyond the given end of $Q$. This $V$ square also projects inside $Q$, so its side is strictly greater than $h$. Interchanging axes shows that both $V$ squares have a common side $w$, with some $H$ square strictly larger than $w$. This gives $w>h>w$, a contradiction.

Thus every nonempty plane has $n\ge6$. We still have to handle six when all six sides are large.

## Two projections of six non-dyadic squares
It remains to prove (9.2) for $n=6$ in this subfamily. Suppose every active side exceeds $\sqrt{A/q}$. Let $m,M'$ be the smallest and largest of the six marked sides. Then

$$
    M'\le\sqrt{A-5m^2}<\sqrt{q-5}\,m<1.42m,
    \qquad \sum_{i=1}^6 s_i\le\sqrt{6A}<6.5m.
$$

Every tile, including an inactive one, has side greater than $m/2$, since $m<2$ and $\sqrt{A/q}\ge\sqrt{6/q}\,m$. Each axis projection of the marked squares has length below $3.25m$ by double coverage. Hence each generic line meets at most three marked squares, by disjointness on that line.

**If every occupied line meets two.** Join squares whose horizontal projections overlap in positive length. Each edge joins opposite nonzero classes modulo $G$, since the two sides sum to an element of $G$. Each connected component has at least four vertices. Indeed the projection intervals of a component cover their support exactly twice. Two would be identical, violating $2s\notin G$. With three, one would have length equal to the sum of the other two, impossible since $M'<2m$. This follows by sweeping from the first two coincident starts to the two final ends.

Thus the graph is connected and all classes are $p,-p$ for some $p\ne0$, distinct since $G$ is closed under division by two. The vertical projection graph is also connected. Together the graphs need at least ten different edges, since overlapping in both directions is impossible. There are at most nine opposite-class pairs.

**If a horizontal line meets three.** Interchange axes if necessary. The horizontal support has length at least $3m$. Thus the integral of coverage in excess of two over this support is less than $m/2$. At every endpoint, entering lengths minus leaving lengths sum to an element of $G$ by comparing adjacent vertical lines. A lone start or end is impossible.

Exactly two intervals start at the leftmost point, since three would contribute at least $m$ excess. Their lengths differ by the class rule. From coverage two no starts can occur strictly before the next end, since two starts would give coverage four. Each of the first two ends needs a replacement. They are separated by less than $0.42m$. Three or more replacements across these two ends would coexist for more than $0.58m$, too much. Thus there is one at each.

The middle two ends cannot agree. Otherwise the two remaining intervals would have to coincide to maintain double coverage, violating the class rule. Their separation is less than $0.84m$. If both remaining intervals start at the earlier end, both survive past the later end, leaving a forbidden lone stop there. Thus one replacement is needed at each end. The final two intervals must end together. Thus coverage is exactly two with connected overlap graph, consisting of two chains of three consecutive intervals. At each change the replacement inherits the same class as the leaving interval.

## The two chains and the dyadic reduction
Every overlapping pair in the horizontal projection has one lower square and one upper square on the corresponding vertical lines. The lower square starts at a height in $G$ and the upper ends at a height in $G$, by summing the unmarked lengths from the ambient boundaries. No marked square can play both roles, since then its side would belong to $G$. By connectivity one chain consists entirely of lower squares, the other of upper squares.

The three lower squares must start at a common height. Indeed the lowest occupied horizontal line, taken just inside, meets only lower squares. One or two cannot sum to an element of $G$ because all three are in the same nonzero class modulo $G$. Similarly the upper squares have a common top. Each chain spans the same horizontal distance. If both chains have constant sides, the two lengths agree, contradicting the class rule.

Reflect vertically if necessary so the lower squares have unequal sides. At the lowest of their top edges at least one upper square must start. None starts earlier, since each has a lower partner, and just above that level one or two lower squares remain, which cannot occur alone. All upper starts lie within $M'-m$ of that level since the upper ends agree. Every vertical gap between partners is therefore at most $M'-m<m/2$. No tile fits in a positive gap. Hence the partners touch, and connectivity forces one common interface height. This contradicts unequal lower sides.

We have proved the planar test for all cases with sides outside $G$. Henceforth suppose all sides are dyadic rationals.


**Reduction for the dyadic case.** Call the squares failing the two forms bad, and take the bad tiles as the subfamily. On a plane with $1\le n\le6$ multiply all lengths by a suitable nonnegative power of two so that the largest bad side $b$ lies in $(1,2)$. This works since $b$ was originally strictly below two and is not a power of two. The set of bad squares is unchanged. They are still nonintegral since all are below two. Every nonintegral square in the new units was active initially. Use the scaled area $A$ until the end of the argument.

Suppose for a contradiction that the smallest nonintegral side $z$ satisfies $z>\sqrt{A/q}$. Since $A\ge b^2$ we have $z>1/\sqrt q>3/8$. The nonintegral sides allowed by the two forms are thus restricted to $1/2,3/4,3/2$. More generally $A\ge b^2+(n-1)z^2$ gives

$$
                        z> b/\sqrt{q-n+1}. \tag{12.1}
$$

**Denominator parity.** Let $2^h$ be the largest reduced denominator of any side in the plane. Here $h\ge2$, since $1<b<2$ is bad. Multiplying each generic line equation by $2^h$ gives an even number of squares of denominator $2^h$ on the line. Their total number is divisible by four. Indeed, multiply the full area identity by $4^h$ and reduce modulo four. Exactly these squares contribute odd squares, each congruent to one. Also every endpoint lies on the mesh $2^{-h}$ by summing lengths from the boundary.

## Large denominators and the four-cycle
For $h\ge3$ every square of maximal denominator is bad, since the only permitted nonintegral sides above $3/8$ are $1/2,3/4,3/2$. Thus exactly four have maximal denominator. By line parity and (9.3) they form a product of four squares with a common side $a$.

If $n=4$ then $a=b$ and $z>2b/\sqrt q>3/4$. A generic line through a pair of product squares gives $2a\in(1/2)\mathbb Z$, impossible for $h\ge3$.

For $n=5,6$, (12.1) gives $a\ge z>b/\sqrt{q-n+1}>b/2$. We claim some generic line meets a pair of product squares but no other bad square. The product projects onto length $2a>b$ in each direction. Covering one such projection would need at least two other squares. Covering both would need at least four, since a square overlapping both projections in positive length meets the product. At most two others exist.

All other sides on this line have denominator at most four. Thus $2a\in(1/4)\mathbb Z$, forcing $h=3$. Every remaining bad square has side $5/4$ or $7/4$, hence $b\ge5/4$. For $n=6$ we get $z>(5/4)/\sqrt{q-5}>3/4$. For $n=5$ we have $z>(5/4)/\sqrt{q-4}>5/8$, hence $a\ge7/8$ by its denominator. Now $A\ge4(7/8)^2+(5/4)^2$ also gives $z>3/4$. Reusing the line gives $2a\in(1/2)\mathbb Z$, a contradiction.

**Denominator four.** Every bad side is now $5/4$ or $7/4$. For $n\ge3$ we have $z>(5/4)\sqrt{3/q}>3/4$. Hence precisely the bad squares have denominator four. By the area and line parity tests and (9.3), $n=4$ and the four bad squares form a product of common side $b$.

For this product the only other nonintegral side can be $3/2$. Write $x_1<x_2$ for the starts of the two horizontal intervals of length $b$. On generic vertical lines through their union, there are two bad squares and hence an odd number of squares of side $3/2$, since $2b$ is a half-integer. All other generic vertical lines have an even number of squares of side $3/2$. Thus the projections of the squares of side $3/2$, together with the two intervals of length $b$, have even coverage.

Every endpoint of such a family has even multiplicity, by comparing coverage on the two sides of the endpoint. Reduce the endpoints modulo $3/2$. Each interval of length $3/2$ contributes two equal residues. Therefore $x_1,x_1+b,x_2,x_2+b$ must pair modulo $3/2$. Neither single interval has equal endpoint residues. Pairing the two starts would give $x_2-x_1\in(3/2)\mathbb Z$. Yet along a row of the product the gap between the two squares is filled by integral lengths and lengths $3/2$, so $x_2-x_1\in b+(1/2)\mathbb Z$. Cross pairing would give $2b\in(3/2)\mathbb Z$, impossible for both $5/4$ and $7/4$.

**One or two bad squares.**

For $n=2$ we have $z>(5/4)/\sqrt{q-1}>1/2$ by (12.1). For $n=1$ we must also allow side $1/2$. On every generic horizontal line, count the starts and ends of intervals at each residue modulo one. These counts agree, since interior endpoints cancel and the two ambient endpoints represent the same residue. The four possible residues are $0,1/4,1/2,3/4$, by the mesh observation above.

Integrate the equalities over the vertical coordinate, multiply by four and reduce modulo three. Each square of side $s$ contributes weight $4s$ on an arrow from its left endpoint residue to its right endpoint residue. At each residue the total entering and leaving weights are equal modulo three. Integral sides contribute loops. Sides $3/4$ and $3/2$ have weight zero modulo three. A square of side $5/4$ advances by $1/4$ with weight $-1$, and a square of side $7/4$ retreats by $1/4$ with weight $1$. Reverse the latter arrows and negate their weights. Thus every bad square contributes one forward edge of weight $-1$ around the four-cycle.

For $n=1$, half-side arrows preserve the two classes of residues modulo $1/2$. The single bad edge crosses between these classes, contradicting balance summed over one class. For $n=2$ there are no half-side arrows. Balance at the vertices forces the four forward edge counts to be equal modulo three. With at most two arrows in total the counts are actually equal. This is impossible for $n=2$.

All cases contradict $z>\sqrt{A/q}$. The ratio in (9.2) is invariant under the plane's change of scale, so (9.1) follows in the original units. This proves $N_*\ge Z$, a contradiction.

The [exact checks](verify.py) verify the numerical thresholds. The projection sweep, common interface and signed endpoint balances require mathematical review. OpenAI Codex agents developed this argument. No claim of priority or external verification is intended.
