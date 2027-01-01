# The nine-square test for sides outside the dyadic rationals

**Candidate lemma, 1 January 2027.** Let the ambient cube have integral side and assume all nonintegral sides are less than $9/4$. If some side is outside $G=\mathbb Z[1/2]$, the number of nonintegral tiles is at least $3^d/9$ for $d\ge2$.

Use the [planar test](eight.md) on the subfamily of tiles with sides outside $G$, called marked. The section inequality needed on each plane of positive marked area $A$ is

$$
       \sum_{\text{nonintegral squares}}s^{2-d}
             \ge 9^{d/2-1} A^{1-d/2}.
$$

The integration step is unchanged. With $n\ge9$ marked squares on the plane use convexity. With $n\le5$ the [four-square fact and the five-square argument](eight.md#excluding-sides-outside-the-dyadic-rationals) exclude the section altogether. It remains to find a nonintegral side at most $\sqrt A/3$ whenever $6\le n\le8$.

Assume otherwise. Write $m,M$ for the smallest and largest marked sides, and $P$ for the sum of the marked sides in this plane. Then

$$
           A<9m^2,\qquad P\le\sqrt{n A}<3\sqrt n\,m,
           \qquad M<\sqrt{10-n}\,m .
$$

Let $X,Y$ be the unions of the horizontal and vertical projections of the marked squares. Lengths of these supports ignore gaps. All statements about coverage refer to generic lines, ignoring the finite sets of endpoints. On any line the sum of the marked lengths lies in $G$, by subtraction. Hence every occupied line meets at least two marked squares. Therefore $|X|,|Y|\le P/2$, and no occupied line meets more than four marked squares. Four is possible only for $n=8$.

## 1. Opposite classes and four on a line

At each horizontal coordinate the sum of the marked sides on that vertical line lies in $G$. At any endpoint the sum of the entering sides minus the leaving sides therefore lies in $G$.

When all occupied vertical lines meet two squares, those two sides have opposite classes $r,-r$ modulo $G$. These classes differ, since $2r=0$ would give $r=0$. For each unordered class pair the horizontal intervals of one class and those of the other have identical coverage, counted with multiplicity. Integrating, their summed lengths are equal. Thus if $k$ squares use these two classes then $kr=0$. Also $k\ge4$, since one length cannot equal a sum of two or more by $M<2m$, and a single equal pair cannot have opposite classes. In particular this balance is impossible for $n=8$. The only possible class group sizes are eight or four plus four, and multiplication by a power of two is injective modulo $G$.

Suppose a horizontal line meets four. Then $n=8$, $|X|\ge4m$ and the integral of vertical coverage above two over $X$ is $P-2|X|<m/2$. No vertical line can meet exactly three. The middle square on such a line has both heights outside $G$ by summing the unmarked lengths from either ambient boundary, together with the first or last marked side. Thus it must have a partner both below and above throughout its width, forcing at least $m$ excess.

Each maximal stretch of vertical coverage four has length below $m/4$ and is bordered by coverage at most two. At least two intervals start at the left of this stretch, and they survive past its right end. Any interval starting inside also survives past the right end. At most two can survive there. Thus exactly two start at the left, none starts inside and no interval ends inside. The two new sides are opposite modulo $G$, by subtracting the line equations. So the four sides also pair into opposite classes. We obtain the same impossible integrated balance as above. This excludes four in either direction.


## 2. Roles and the case of six

When only two or three squares occur on each occupied line, a square has fixed roles in both directions. The bottom square on a vertical line starts at height in $G$, and the top one ends at height in $G$. A middle square has neither endpoint in $G$. This follows by summing from the boundaries as above. Hence horizontal projections of the bottom squares partition $X$, and so do those of the top squares. In particular

$$
          P=2|X|+\sum_{\text{vertical middles}}s .
$$

Use the same terminology for left, right and horizontal middle squares.

Let $n=6$. If only pairs occur, [the connected projection graphs](eight.md#the-three-possible-roles-of-a-marked-square) give at least ten edges on at most nine opposite-class pairs. That argument requires only $M<2m$.

Suppose both directions have a triple. Then $|X|,|Y|\ge3m$ and $P<8m$, so there is exactly one middle square in each direction. The two partitions of $X$ have sizes two and three, since no single square spans $3m$. Similarly for $Y$. Reflect so there are two bottom and two left squares. The two bottom squares cannot both be left squares, since the second ends at the rightmost endpoint of $X$, which belongs to $G$. Thus the two pairs share at most one square.

Each pair has total length at least $3m$. For disjoint pairs their squared sides alone sum to at least $9m^2$. With a common side $a$ the three squares contribute at least $a^2+2(3m-a)^2\ge6m^2$. The three others add at least $3m^2$. Both conclusions contradict $A<9m^2$.

It remains to consider a horizontal triple and only vertical pairs, after possibly interchanging axes. The horizontal interval overlap graph is connected by the same component argument as above. Its two parts are the bottom and top families. Each has three members, since $|X|\le P/2<4m$. Each family has constant class modulo $G$, opposite to the other family.

The family containing a square of side $M$ gives $|X|\ge M+2m$. The other family has total length $|X|$. Thus

$$
           9m^2>A\ge M^2+2m^2+(M+2m)^2/3 ,
$$

so $M<(13/8)m$. A positive gap between vertical partners must contain a tile. But $M-m<(5/8)m<\sqrt A/3$ since $A\ge6m^2$, and $M-m<(5/13)(9/4)<1$. Thus a gap of at most $M-m$ is impossible.

To finish, the lowest horizontal line just inside the support meets only bottom squares. Since one or two of the same class cannot sum to zero modulo $G$, all three start at a common height. Similarly the top squares end together. At least one family has unequal sides, since otherwise the equal spans give equal lengths in opposite classes. Reflect to put the unequal family below. At the earliest bottom end a top square must start since one or two bottom squares alone cannot remain. All top starts are within $M-m$ of this level. Every vertical gap is therefore at most $M-m$, so all partners touch. Connectivity forces a single interface height, contradicting unequal bottom sides.

## 3. Seven squares

For $n=7$ we have $P<8m$ and $M<2m$. These are precisely the bounds used in [the seven-square argument](eight.md#the-common-interface-and-the-seventh-square). Each axis has one middle and three squares in each outer role. The two partitions force a gap, which exhausts the left role and then forces a second horizontal middle. Hence this case is impossible.


## 4. Eight squares and two partitions

Both directions have triples by Section 1. Thus $|X|,|Y|\ge3m$. Since $P<8.49m$, there are at most two middles per direction. One vertical middle would leave seven top and bottom squares, so one partition has at least four pieces. This gives $|X|\ge4m$ and $P\ge9m$, impossible. Hence exactly two vertical middles occur. Each partition has three pieces, since four pieces would again require too much length. Likewise there are two horizontal middles, three left and three right squares. Here $M<\sqrt2\,m$.

Consider the two partitions of $X$ into intervals, read from left to right. The first piece of either partition belongs to a left square, since it starts at the leftmost endpoint, in $G$. The last belongs to a right square. We claim both central pieces belong to horizontal middle squares.

* With no gaps each central piece starts at the left extreme plus a marked side and ends at the right extreme minus a marked side, proving the claim.
* A gap comes after the same number of pieces in both partitions, since one length cannot equal the sum of two. At a gap after the first piece, the first two intervals (one in each partition) coincide. They must have a vertical middle throughout their width, since twice their common length is outside $G$. A vertical middle interval cannot cross the gap. Two such intervals cannot fit in this first component since $M<2m$, so a single vertical middle fills it. This gives three left squares, exhausting that role. A gap before the last piece analogously uses a vertical middle and exhausts the right role.
* With just one gap, reflect to put it after the first piece. Both central pieces must now be horizontal middles, since their right endpoints lie outside $G$ and all left squares are used. With two gaps they must also be horizontal middles, but they project identically onto the central component and no vertical middle remains there. This contradicts the line sum.

Swapping axes gives the analogous description for $Y$. Thus all squares have the roles in the following array. The top row is shown first. A letter will also denote that square's side.

$$
\begin{matrix}
 g & h & i\\
 d & \cdot & f\\
 a & b & c
\end{matrix}
$$

For example $d$ is a left square and a vertical middle. The dot means no square is middle in both directions. The array records roles only.

## 5. Where the side intervals start

We show that $d$ starts at the left extreme of $X$, and $f$ ends at the right extreme. The two vertical middles have disjoint horizontal projections. In the partitions of $Y$ they are both central pieces, so their vertical projections overlap. Indeed, deleting gaps in $Y$, each central interval contains the midpoint since $M<1.5m\le |Y|/2$. Thus $d$ lies to the left of $f$ on their common horizontal lines.

The left endpoint of $d$ belongs to $G$. Any endpoint must coincide with another endpoint of a marked projection on the same axis, since a lone change violates the line sums. Here it cannot coincide with an endpoint of $f$ since $f$ is to the right. The internal abutments of the two three-piece partitions lie outside $G$ whenever present. Each is one marked side from the corresponding extreme. An interval starting just before a positive gap would cover part of it. Thus $d$ starts at the left extreme or just after a gap. If there is a gap after the first piece, $d$ was already forced to cover the first component. If the only gap is before the last piece, $f$ fills the last component and $d$ must precede it. In every case $d$ starts at the left extreme. The other three assertions for $f,b,h$ follow by symmetry.

Consequently $d$ equals $a$ or $g$. Its right endpoint must coincide with another endpoint, and $f$ cannot meet it because $d+f\le2M<|X|$. If there is a gap after the first piece we already have $a=g=d$. Otherwise, the first divisions are at distances $a,g$ from the leftmost point. Every later division is at distance at least $2m>M$. Thus the only options are the ends of the first pieces. By symmetry

$$
       b\in\{a,c\},\quad f\in\{c,i\},\quad
       h\in\{g,i\},\quad d\in\{a,g\}.
$$

Taking lines just inside the four extremes gives the four boundary triples, each summing to zero modulo $G$. The two central pieces in each pair of partitions share the midpoint after gaps are removed, while the two outer middle squares miss it since $M<|X|/2,|Y|/2$. Therefore $b+h$ and $d+f$ also belong to $G$.


## 6. The four corner choices

For each side of the array let its middle square choose a corner of equal side from the two neighboring corners. If some corner is chosen twice we may take it to be $a$, so $b=d=a$. Working modulo $G$, the boundary triples give $c=g=-2a$, while the central pairs give $h=f=-a$. Since $-a\ne-2a$, both $h$ and $f$ must choose $i$. The top triple now gives $4a=0$, impossible.

Thus every corner is chosen once and the choices go cyclically around the array. Reflecting if needed, the real lengths satisfy $b=a,f=c,h=i,d=g$. The two spans of $X$ and the two spans of $Y$ yield

$$
                  2a+c=2i+g,\qquad a+2g=2c+i .
$$

They imply $a=i$, hence $b=h$, contradicting $b+h\in G$. This eliminates the last case.

## Scope

This candidate result concerns sides outside the dyadic rationals. It does not exclude dyadic lengths outside the two forms. [Explicit planar counterexamples](attempts/nine-dyadic.md) obstruct that second step. OpenAI Codex agents developed the argument for external review. In particular the progression of roles in Sections 4–5 needs independent scrutiny.
