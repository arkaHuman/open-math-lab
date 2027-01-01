# An eight-square threshold for the planar obstruction

**Candidate lemma, 1 January 2027.** This is the planar part of [the earlier draft](https://github.com/arkaHuman/open-math-lab/blob/c49aad6/problems/erdos-769/output/pdf/counts.pdf), Sections 9–14. It improves [the seven-square estimate](seven.md). The [section entropy inequality](README.md) supplies the averaging step. The [cutoff argument](exponential.md) uses this lemma at a particular magnification.

Assume the ambient cube has integral side, every nonintegral tile side is below $17/8$, and every integral tile side is of one of the forms $2^j$ and $3\cdot 2^j$ with $j\in\mathbb Z$. If any side fails the two forms then the number $N_*$ of nonintegral tiles is at least $Z=8^{d/2}$. This part works in every dimension $d\ge3332$ meeting these hypotheses.

Call tiles of nonintegral side active. Generic sections avoid tile boundaries in the fixed coordinates.

**A planar test.** Take a subfamily of active tiles of positive volume $v$. On each generic coordinate plane let $A$ be the area of the subfamily in that plane and $n$ its square count. To prove $N_*\ge Z$ it suffices to have

$$
\sum_{\text{all active squares}} s^{2-d}
           \ge 8^{d/2} A^{1-d/2}\qquad(A>0), \tag{9.1}
$$

where $s$ runs over the active sides with multiplicity. Indeed for the pair of axes with $\mathbb E\log A\le (2/d)\log v$ through a uniform point of the subfamily, integration over the other coordinates gives $N_*\ge8^{d/2}v\,\mathbb E[A^{-d/2}]\ge8^{d/2}$.

For $n\ge8$ convexity of $x^{1-d/2}$ applied to the $n$ squared sides gives a lower bound $n^{d/2}A^{1-d/2}$ for their contribution alone. For $1\le n\le7$, it suffices to find any active square on the plane, even one outside the chosen subfamily, with

$$
s\le\sqrt{A/q},\qquad q=801/100. \tag{9.2}
$$

Indeed $q^{(d-2)/2}\ge8^{d/2}$ for $d\ge 3332$, since $801^{3330}\ge 100^{3330}8^{3332}$ and $q>8$.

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

Thus every nonempty plane has $n\ge6$. We still have to handle six and seven when all marked sides are large.

## The three possible roles of a marked square
We verify (9.2) for $n=6,7$ in this subfamily. Suppose every active side exceeds $\sqrt{A/q}$. Write $m$ and $M'$ for the smallest and largest marked sides on the plane. Then

$$
M'\le\sqrt{A-(n-1)m^2}<\sqrt{q-n+1}\,m<1.74m,\qquad
     \sum s_i\le\sqrt{nA}<\sqrt{nq}\,m.
$$

The sum is over the marked squares only. Since $\sqrt{7q}<8$, each axis support has length below $4m$ by double coverage. Thus each occupied generic line has two or three marked squares.

**Roles.** On a vertical line the bottom marked square starts at a height in $G$ and the top one ends at a height in $G$, by summing unmarked lengths from the boundary. Neither of the other endpoints belongs to $G$. When there is a third square, its lower and upper heights both lie outside $G$, since the gaps are sums of unmarked lengths. Hence the role of a square as bottom, top or middle is independent of the line meeting it. The same applies to left, right and middle on horizontal lines.

If $X$ is the horizontal support, the bottom squares partition $X$ by their horizontal projections. The top squares give another partition. The vertical middle squares project disjointly up to boundaries and contribute exactly the coverage above two. Thus

$$
\sum s_i=2|X|+\sum_{\rm vertical\ middle}s_i .
$$

**Six marked squares.** If every occupied line meets two, join squares whose horizontal projections overlap in positive length. Each edge joins opposite nonzero classes modulo $G$, since the two sides sum to an element of $G$. Each component has at least four vertices. Indeed its intervals cover their support exactly twice. Two would be identical, violating $2s\notin G$. With three, one would have length equal to the sum of the other two, impossible since $M'<2m$. This follows by sweeping from the first two coincident starts to the two final ends.

Thus the graph is connected and all classes are $p,-p$ for some $p\ne0$, distinct since $G$ is closed under division by two. The vertical projection graph is also connected. Together the graphs need at least ten different edges, since overlapping in both directions is impossible. There are at most nine opposite-class pairs.

Otherwise suppose a horizontal line meets three, interchanging axes if needed. Then $|X|\ge3m$. Since $\sqrt{6q}<7$, there is no vertical middle square. The horizontal projection graph is connected by the same argument. Each part of its bipartition consists of three squares, since four in one part would give $|X|\ge4m$. The parts are the bottom and top squares and each part has a constant class modulo $G$.

## The common interface and the seventh square
The three bottom squares start at a common height. Indeed the lowest occupied horizontal line, taken just inside, meets only bottom squares. One or two cannot sum to an element of $G$ because all three have the same nonzero class. Similarly the top squares have a common top. Each family spans the same horizontal measure. If both have constant sides, the lengths agree, contradicting the class rule.

Reflect vertically if necessary so the bottom squares have unequal sides. At the lowest of their top edges at least one top square must start. None starts earlier, since each has a bottom partner, and just above that level one or two bottom squares remain, which cannot occur alone. All top starts lie within $M'-m$ of that level since the top ends agree. Every vertical gap between partners is thus at most $M'-m$. This is below $0.74m<\sqrt{6/q}\,m$ and below $(1-1/1.74)(17/8)<1$. Thus neither an active nor an integral tile fits in a positive gap. All partners touch, and connectivity forces one interface height, a contradiction.

**Seven marked squares.** If no vertical line meets three then the bottom and top families exhaust the seven squares. One family has at least four members, impossible since $|X|<4m$. By symmetry there is also a horizontal line meeting three. Thus $|X|\ge3m$. The sum of the seven sides is below $8m$, so there is exactly one vertical middle square. There are three bottom and three top squares. Likewise there is one horizontal middle square and three each on the left and right.

Order the three bottom intervals of $X$ from left to right, and likewise the top intervals. A gap in $X$ must follow the same number of intervals in both partitions. Indeed one interval has length less than two others combined. With no gaps the central interval of each partition starts and ends outside $G$. Its start is the leftmost endpoint of $X$ plus one marked length, and its end is the rightmost endpoint minus one marked length. The two extreme endpoints belong to $G$ by the boundary argument. This would give two horizontal middle squares.

Hence there is a gap. Reflect horizontally so it follows the first interval. The two first intervals coincide, of length $s$. Throughout this interval there must be a vertical middle square, since $2s\notin G$. Its projection therefore fills the first component and cannot cross the gap. There cannot be a second gap, since the same reasoning at the other end would require another vertical middle square.

The three squares over the first component all start at the leftmost endpoint of $X$. These exhaust the three left squares. But now the central interval of each partition ends outside $G$, since the last interval follows it without a gap. Neither is a right square, so both must be horizontal middle squares. This final contradiction proves (9.2) in the remaining cases for the non-dyadic subfamily.

We may now assume that all sides are dyadic rationals.

## Highest denominators in a plane
Call the squares failing the two forms bad, and take the bad tiles as the subfamily. On a plane with $1\le n\le7$, if the largest bad side is below one, double all lengths repeatedly until this side exceeds one. No bad side is a power of two. In either case the largest bad side $b$ is now in $(1,17/8)$. Bad sides remain nonintegral, since the only integers possible below $17/8$ are one and two. Every nonintegral square in these units was active initially. Use the scaled area $A$ until the end of the argument.

Suppose the smallest nonintegral side $z$ satisfies $z>\sqrt{A/q}$. From $A\ge b^2+(n-1)z^2$ we have

$$
z>b/\sqrt{q-n+1}. \tag{13.1}
$$

**Denominator parity.** Let $2^h$ be the largest reduced denominator in the plane. Here $h\ge2$, since $1<b<17/8$ is bad. Multiplying each generic line equation by $2^h$ gives an even number of squares of denominator $2^h$ on that line. Their total number is divisible by four. Indeed, multiply the full area identity by $4^h$ and reduce modulo four. Exactly these squares contribute odd squares, each congruent to one. All endpoints lie on the mesh $2^{-h}$ by summing lengths from the boundary.

We have $z>1/\sqrt q>1/4$. If $z\le3/8$ then (13.1) forces $n=1$ and $1<b<(3/8)\sqrt q<9/8$. Thus $h\ge4$, and every square with that denominator is bad since the permitted forms above $1/4$ have denominator at most eight. This contradicts the count modulo four. Hence $z>3/8$, and only $1/2,3/4,3/2$ can be nonintegral among the permitted forms.

**If $h\ge3$.** Every square of maximal denominator is bad. Exactly four have that denominator. By line parity and (9.3) they form a product of squares of common side $a$.

Some generic line meets a pair of product squares and no other bad square. Indeed a further square cannot overlap both product projections in positive length. Thus covering both projections is impossible with one further square. For $n=6,7$, (13.1) gives $a\ge z>b/2$, so each projection has length $2a>b$ and covering both would need at least four further squares.

All other sides on this line have denominator at most four. Hence $2a\in(1/4)\mathbb Z$, forcing $h=3$. Moreover $z\le3/4$, since otherwise the same line would give $2a\in(1/2)\mathbb Z$. For $n=4$, $a=b\ge9/8$, giving $z>2a/\sqrt q>3/4$. For $n\ge5$, every further bad side is $5/4$ or $7/4$. If $a\ge7/8$, then $A\ge4(7/8)^2+(5/4)^2>q(3/4)^2$, again impossible. The only option is $a=5/8$. The area bound $A<q(5/8)^2$ now forces $n=5$ with fifth side $5/4$.

## Endpoint counts in eighths and quarters
**A balance rule.** Count starts and ends on each generic horizontal line by their residues modulo one. The counts agree, since interior endpoints cancel and the two ambient endpoints have the same residue. Integrate over the vertical coordinate, multiply by $2^h$ and reduce modulo three. Each square of side $s$ gives an arrow of weight $2^h s$ from its left endpoint residue to its right endpoint residue. The entering and leaving weights agree modulo three at each residue. Integral sides give loops. Sides $3/4,3/2$ have weight zero.

**The remaining eighths.** For the four sides $5/8$ and one $5/4$ we have $z>\sqrt{(25/8)/q}>1/2$, so only these five arrows matter. Use the eight residues in cyclic steps of $5/8$, which visits all eight since five is odd. Four arrows move one step with weight $5\equiv-1$. One moves two steps with weight $10\equiv1$. Replace this last arrow by two consecutive single steps of weight one, preserving balance. Balance forces all eight directed edge weights to agree modulo three. Some edge is unused since there are only six steps. Yet the sum of the signed weights is $-4+2=-2$, a contradiction.

**Denominator four.** Every bad side is now $5/4$ or $7/4$. For $n\ge3$ we have $z>(5/4)\sqrt{3/q}>3/4$. Hence precisely the bad squares have denominator four. By the area and line parity tests and (9.3), $n=4$ and the four bad squares form a product of common side $b$.

For this product the only other nonintegral side can be $3/2$. Write $x_1<x_2$ for the starts of the two horizontal intervals of length $b$. On generic vertical lines through their union, there are two bad squares and hence an odd number of squares of side $3/2$, since $2b$ is a half-integer. All other generic vertical lines have an even number of squares of side $3/2$. Thus the projections of the squares of side $3/2$, together with the two intervals of length $b$, have even coverage.

Every endpoint of such a family has even multiplicity, by comparing coverage on the two sides of the endpoint. Reduce the endpoints modulo $3/2$. Each interval of length $3/2$ contributes two equal residues. Therefore $x_1,x_1+b,x_2,x_2+b$ must pair modulo $3/2$. Neither single interval has equal endpoint residues. Pairing the two starts would give $x_2-x_1\in(3/2)\mathbb Z$. Yet along a row of the product the gap between the two squares is filled by integral lengths and lengths $3/2$, so $x_2-x_1\in b+(1/2)\mathbb Z$. Cross pairing would give $2b\in(3/2)\mathbb Z$, impossible for both $5/4$ and $7/4$.

**One or two bad squares.** For $n=2$ we have $z>(5/4)\sqrt{2/q}>1/2$. For $n=1$ also allow side $1/2$. Apply the balance rule. A $5/4$ square advances by $1/4$ with weight $-1$, and a $7/4$ square retreats by $1/4$ with weight one. Reverse the latter arrows and negate their weights. Each bad square now contributes a forward edge of weight $-1$ around the four-cycle.

For $n=1$, half-side arrows preserve the two classes of residues modulo $1/2$. The single bad edge crosses between these classes, contradicting balance summed over one class. For $n=2$ there are no half-side arrows. Balance forces the four forward counts to be equal modulo three, impossible with only two edges.

All cases contradict $z>\sqrt{A/q}$. The ratio in (9.2) is unchanged under the plane's scaling, so (9.1) follows in the original units. This proves $N_*\ge Z$, a contradiction.

The [exact checks](verify.py) verify the numerical thresholds. The two partitions in the seven-square case and the signed flow in eighths need independent review. OpenAI Codex agents developed this argument. No priority or external verification is claimed.
