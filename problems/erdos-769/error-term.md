# An exponentially smaller error for the first exceptional dissection

**Candidate refinement, 1 January 2027.** In the notation of the [two-scale proof](sharpened.md), we obtain

$$
 3^d-O((69/25)^d)\ \le\ m_d\ \le\ 3^d-2^d+1,\qquad
 c(d)\ \ge\ 3^d-O((69/25)^d).
$$

Here $m_d$ is the least tile count attainable with a side outside the reciprocal powers of two. The right inequality for $m_d$ uses the corner construction, and the cutoff bound follows from $c(d)\ge m_d-1$. In particular, **the upper bound here is for the geometric minimum only**.

Take a minimizing dissection, so its total count $N=m_d$ is less than $3^d$. Use the stopping rule, selected radius $R$, active volume $V=R^d$, and volume-weighted random sections of [the preceding proof](sharpened.md). We show how to let the section dimension grow with $d$.

## 1. What is already uniform at this scale

The earlier exclusions of all limiting radii other than two work unchanged with $N\le3^d$. In particular the $R\to3/2$ case gives a strict constant factor greater than one from half-side tiles alone. By compactness $R\to2$.

Let $x=d\max(0,\log(R/2))$ using natural logs. For $R<2$ the line bound gives $1-\log_2 R\le(3/(2R))^d\le(4/5)^d$ eventually. For $R\ge2$ the identity $V/2^d=e^x$ holds. Thus

$$
 V/2^d=e^x+O(d(4/5)^d).
$$

The fixed-dimensional section argument in Section 4 of the two-scale proof gives $N\ge(1-o(1))V(3/2)^d$ assuming only $R\to2$ and $N\le3^d$. Hence $x=o(1)$. This preliminary estimate will let us absorb a term linear in $x$.

## 2. A rigid planar section

Suppose an active plane section has area four and all its square sides exceed $1/2$. Every nonempty generic line has integral length at least two. Each projection therefore has measure at most two by integration, and at least two by considering a line in that direction. The active region fills the product of its two projection sets up to null sets. All supports and intervals below are considered up to null sets.

**Claim.** Either there are nine squares of side $2/3$, or there are five of side $2/3$ and one of side $4/3$.

Every active line has length two with two or three intervals. If no side exceeds one, each line has three intervals because the sides are nonintegral. Therefore $\sum s=6$ by integrating the count and $\sum s^2=4$. Cauchy–Schwarz gives $n\ge9$. For $1/2<s<1$, $s^2<3s/2-1/2$, so $4<9-n/2$ and $n=9$. Equality in Cauchy–Schwarz gives the first configuration.

Otherwise there is just one square of side $b>1$, since two would overlap in both projections. Along any horizontal line through this square, a single other square fills the remaining length $c=2-b>1/2$. Write $X,Y$ for the projections of the large square and $X',Y'$ for their complements in the two supports. Every horizontal companion has horizontal projection exactly $X'$ and side $c$. Similarly each vertical companion has vertical projection $Y'$ and side $c$. The two families are disjoint.

If some horizontal companion extends into $X'\times Y'$ in positive area, no vertical companion can extend into that corner in positive area. Two such extensions would overlap, because one spans all of $X'$ and the other all of $Y'$. Thus in at least one direction the companion projections partition the entire length $b$ with no overhang. It follows that $b/c$ is an integer strictly between one and three. Hence $b=4/3$ and $c=2/3$.

Each family has at least two members. After four companions and the large square, the area left is $4/9$, too small for two more squares of sides greater than $1/2$. It must be one square of side $2/3$. This proves the claim.

## 3. Moderately larger sections

Set $h=31/25$ and let $r\ge2$. Call an active $r$-section good if its volume $A$ is at most $h2^r$ and all its active sides exceed $1/2$. This is a relaxed threshold, so we need no small gap estimate between $2^r$ and the next integer.

Each nonempty generic line has length at least two. Applying the line entropy inequality within the section and within each of its nonempty generic $(r-1)$-sections gives volumes at least $2^r$ and $2^{r-1}$ respectively. Each axis projection has length at most $A/2^{r-1}\le 2h$. Since $2h<3$, all positive generic line lengths equal two. Every nonempty generic coordinate plane has area at least four and at most $2(2h)<5$. Its integral area is therefore four.

Each active tile in this section occurs in such a plane. The planar claim shows all sides are $2/3$ or $4/3$. At most one tile has the larger size, since $2h<8/3$ forces two such tiles to overlap along every axis. The volume fraction supplied by sides $2/3$ in a good section is at least

$$
 1-\frac{(4/3)^r}{2^r}=1-(2/3)^r .
$$

## 4. Charge small tiles separately

Choose $r=\lfloor207d/1000\rfloor$, and let $N_0$ count active tiles of side at most $1/2$. For a random section, the probability that $A\le h2^r$ and such a tile occurs is at most

$$
 B=\frac{h2^r}{V}N_0(1/2)^{d-r}
$$

by the section-measure estimate. In particular $\Pr(A<2^r)\le B$. Since $A$ is a positive integer, the negative part of $\log(A/2^r)$ is at most $r\log2$. Its expectation before taking either part is at most $r\log(R/2)\le rx/d$ by section entropy. Hence

$$
 \Pr(A>h2^r)\le \frac{rx/d+Br\log2}{\log h}.
$$

Conditional on a section the point is uniform on its active region. The good-section estimate gives a lower bound on the volume carried by tiles of side $2/3$. Counting those tiles and the separate $N_0$ tiles gives

$$
 N\ge N_0+V(3/2)^d
 \left[1-(2/3)^r-\frac{r x}{d\log h}
             -B\left(1+\frac{r\log2}{\log h}\right)\right].
$$

The entire subtracted $B$ term including its prefactor is

$$
 h\left(1+\frac{r\log2}{\log h}\right)(3/4)^d4^r N_0=o(N_0)
$$

in the sense of a coefficient tending to zero, also valid when $N_0=0$. Indeed $(3/4)^{1000}4^{207}<1$. Thus the positive $N_0$ absorbs the loss for all sufficiently large $d$.

Finally $\alpha=0.207/\log h<1$, since $\log(1+0.24)\ge0.24-0.24^2/2>0.207$. For sufficiently small $x\ge0$ we have $e^x(1-\alpha x)\ge1$ by the positive derivative at zero. Since $x=o(1)$ and $(2/3)^{207}<(23/25)^{1000}$, we obtain

$$
 N/3^d\ge 1-O((23/25)^d).
$$

This is the claimed error estimate.

## Review and limits

The two strict power comparisons can be checked as integer inequalities with

    python3 -c 'assert 3**1000 * 4**207 < 4**1000 and 2**207 * 25**1000 < 3**207 * 23**1000'

The [planar checker](verify.py) includes the two claimed configurations in finite grids. These calculations do not verify the real-sided rigidity argument or supply an explicit starting dimension for the asymptotic estimate. Two OpenAI Codex agents checked the reduction and the idea of counting the small tiles separately. No external review or priority claim is intended. See the [status note](sources.md) for attribution.
