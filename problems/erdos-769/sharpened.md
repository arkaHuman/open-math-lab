# A sharp asymptotic obstruction to exceptional side lengths

**Follow-up, 1 January 2027.** Candidate proof, developed jointly by OpenAI Codex research agents. It builds on the definitions, scaling argument and planar lemmas in the [first note](README.md). See the [status and attribution check](sources.md), especially the prior work by Ivaj. There is no claim of human review, formal certification or priority.

Let $m_d$ be the least number of tiles in a dissection of the unit $d$-cube into positive homothetic cubes in which **at least one side is not a reciprocal power of two**. For example, $3/4$ counts as exceptional even though it is a dyadic rational. The model, including the extension to closed cubes with arbitrary orientations, is as in the first note.

## Claim

$$
 m_d=(1+o(1))3^d,\qquad \liminf_{d\to\infty} c(d)/3^d\ \ge\ 1.
$$

The [quantitative refinement](error-term.md) gives an exponentially smaller error term. The corner construction from the first note gives $m_d\le 3^d-2^d+1$. The modular argument there gives $c(d)\ge m_d-1$, since all smaller counts are $1$ modulo $2^d-1$. Thus only the lower bound for $m_d$ needs proof. This sharpens the asymptotic coefficient of the geometric obstruction. It leaves open the growth of $c(d)$ above this scale.

Assume to the contrary that for some fixed $\epsilon>0$ there are dissections with an exceptional side and total tile count

$$
 N\le (1-\epsilon)3^d
$$

along a sequence $d\to\infty$. We use natural logarithms unless the base is indicated.

## 1. A stopping rule with information at the next scale

As in the first note, magnify successively by factors of two. Active tiles are those with nonintegral side in current units. Write $U$ for their union, $V=R^d$ for its volume. A doubling can at most double $R$.

Put $u=1-d^{-2}$. Stop the first time **either** $R\ge3u$ **or** some active side is at least $3/2$. Such a time exists by the exceptional side assumption. If $R\ge3u$, select the immediately preceding scale, even in case of simultaneous triggers. Otherwise select the stopping scale. The initial radius is at most one, so the preceding scale always exists when needed. At the selected scale

$$
 3u/2\le R<3u.
$$

Pass to a subsequence on which $R$ converges. The limit must be $3/2$ or $2$. To see this, the first note gives the following inequalities at **any** scale, with $p=d-2$, for $d\ge32$. The total count $N$ dominates the active count.

$$
\begin{aligned}
 N &\ge (2R)^d(1-\log_2 R),\\
 N &\ge \tfrac16(7-R^2)(3R/2)^p,\\
 N &\ge \tfrac18(9-R^2)(4R/3)^p .
\end{aligned}
$$

The first excludes a limit strictly between $3/2$ and $2$. The second excludes limits in $(2,5/2]$. The last excludes limits in $(5/2,3]$ because $9-R^2\ge9(1-u^2)\ge9/d^2$. In each case the ratio of the lower bound to $3^d$ goes to infinity.

## 2. Section estimates

For a finite union of boxes $D$ of positive volume, choose a point uniformly by volume and, independently, a uniformly random set of $r$ coordinate axes. Let $A_r(D)$ be the $r$-volume inside $D$ of the coordinate section through the point, varying those $r$ coordinates. Then

$$
 \mathbb E\log A_r(D)\le\frac{r}{d}\log\operatorname{vol}(D). \tag{1}
$$

Indeed, use the grid entropy calculation in the first note. Conditional on all complementary indices, the uniform point is uniform on the available section in the remaining coordinates. Thus the left side is the full entropy including log widths, minus the average complementary entropy including log widths. The latter is at least $(d-r)\log\operatorname{vol}(D)/d$ by the chain rule and conditioning reducing entropy. This proves (1). The same calculation holds for any fixed ambient dimension, including inside an individual section.

For $D=U$, all $A_r$ are positive integers almost surely. The ambient cube has integral side and all inactive tiles have integral sides. Write $A_r=A_r(U)$. If we mark a family of active tiles of sides $s$, then for any fixed orientation the parameter measure of sections meeting a marked tile is at most $\sum s^{d-r}$ over the marked tiles. Consequently

$$
 \Pr(A_r\le K,\ \text{section meets a marked tile})
 \ \le\ \frac K V\sum_{\rm marked}s^{d-r}. \tag{2}
$$

Here and below boundary sections can be ignored. The factor $K$ matters because sampling by volume weights sections by their active volume.

### A planar finiteness lemma

Fix constants $K<\infty$ and $\eta>0$. In planar sections of active area at most $K$ and smallest active side at least $\eta$, only **finitely many** active side lengths are possible, uniformly over ambient sizes and tilings.

Indeed, the number of active squares is at most $K/\eta^2$. Make a directed multigraph with vertices the heights of their horizontal edges taken modulo one. Use one directed edge for each active square from its lower to its upper height residue. Write $\theta_v\in[0,1)$ for the height residue. On an edge $e:v\to w$ of side $s_e$,

$$
 s_e=\theta_w-\theta_v+b_e
$$

for an integer $b_e$ of absolute value at most $\sqrt K+1$. At every vertex the total entering width equals the total leaving width. Before reduction modulo one this holds at every internal height by comparing horizontal cover lengths immediately above and below that height. The two outer heights coincide modulo one and their contributions cancel. Inactive squares become loops and cancel individually.

For a fixed directed multigraph and fixed integers $b_e$, the side vector is unique if it exists. For two solutions, the difference $z_e$ is a difference of vertex potentials $\psi_w-\psi_v$ and also conserves flow. Hence

$$
 \sum_e z_e^2=\sum_{e:v\to w} z_e(\psi_w-\psi_v)=0.
$$

There are finitely many possible graphs without isolated vertices and finitely many offsets, proving the lemma. No bound on the number of inactive squares is required.

## 3. The limit $R\to3/2$

Here $V\ge(1-o(1))(3/2)^d$ by the stopping rule. Also $V=O((3/2)^d)$ by the first inequality in Section 1 since $1-\log_2 R$ tends to $\gamma=\log_2(4/3)>0$.

The selected scale cannot have an active tile of side $a\ge3/2$ for large $d$. Indeed $a\le R<2$. Every line through its interior parallel to an axis has total active length at least two. Beyond that tile the line contributes at least $2-a$ active length. For different axes these extra portions are disjoint up to boundaries, since a point in such a portion lies outside the tile's coordinate intervals in just one axis. Thus

$$
 V\ge a^d+d(2-a)a^{d-1},
$$

contradicting the preceding upper bound. By the stopping rule the next scale must have radius at least $3u$. All current active sides are less than $3/2$, so **precisely the active tiles of side $1/2$ disappear** on doubling.

### Sides below one half carry negligible mass

Let $S$ be the volume of current active tiles of side below $1/2$. We claim $S=o(V)$. Take random plane sections as in (1). For fixed $K>1$, $\Pr(A_2>K)\le 2\log R/\log K$ since $A_2\ge1$. By planar finiteness with $\eta=1/4$, a section of area at most $K$ meeting a tile of side below $1/2$ must meet one of side at most $\rho_K$ for some fixed $\rho_K<1/2$. This includes sections with minimum below $1/4$ by choosing $\rho_K\ge1/4$. By (2) the probability of the latter event with $A_2\le K$ is at most

$$
 K N \rho_K^{d-2}/V=o(1).
$$

If the random point lies in a tile counted by $S$, the random section meets that tile. First take a limit superior in $d$, then let $K$ tend to infinity. This proves the claim. Moreover the parameter measure of lines meeting any such tile is, in every direction, at most

$$
 W=\sum_{s<1/2} s^{d-1}\le N(1/4)^{d-1}+4S=o(V).
$$

### Large tiles require too much space on the lines

Let $D$ be the union of active tiles of side greater than $1/2$, let $C$ be its volume and $H$ the volume of active half-side tiles. Since the other tiles surviving the doubling have volume $S$ before doubling,

$$
 C+S\ge(3u/2)^d,\quad
 C\ge(1-o(1))(3/2)^d,\quad V=H+C+S.
$$

In particular $V=O(C)$ and $C^{1/d}\to3/2$.

Choose a random axis and a point uniform in $D$. Let $Y$ be the length inside $D$ on this line. Always $Y>1/2$ almost surely. On lines avoiding tiles of side below $1/2$, the length $Y$ is a multiple of $1/2$ because the total active length is integral. It cannot be one, since a single tile would have integral side and two would have total length greater than one. Therefore $\Pr_D(Y<3/2)\le (3/2)W/C=o(1)$.

Apply (1) to $D$ with $r=1$. It gives $\mathbb E_D\log Y\le(\log C)/d\to\log(3/2)$ in the sense of an upper limit. As $\log Y\ge\log(1/2)$, the lower tail just bounded forces $\Pr_D(Y\ge2)=o(1)$. Lines with $Y<2$ meeting any tile of side below $1/2$ have probability at most $2W/C=o(1)$. Thus with probability $1-o(1)$ a line sampled this way avoids the small tiles and has $Y=3/2$ exactly.

Each such line has integral total length at least two, and so contains at least $1/2$ length of half-side tiles. Integrating over line parameters and averaging over the axes gives at least $(1-o(1))C/3$ half-side volume on these lines, since the half-side length is at least a third of the $D$-length.

Separately, (1) for $U$ gives a probability at least $1-\log_2 R=\gamma+o(1)$ of total active length one. Lines of total length one meeting a small tile contribute at most $W=o(V)$ volume per direction. On the rest the only possibility is two half-side tiles. These lines are disjoint in parameter space from the preceding lines for each direction. We obtain

$$
 H\ \ge\ \gamma V+C/3-o(V)
 \quad\Longrightarrow\quad
 H\ \ge\ \left(\frac{\gamma+1/3}{1-\gamma}-o(1)\right)C.
$$

Since $(4/3)^3>2$, we have $\gamma>1/3$, so the coefficient on $C$ is strictly above one for large $d$. Half-side tiles alone now number $2^dH>3^d$ for large $d$, a contradiction.

## 4. The limit $R\to2$

Here we need the volume estimate $V\ge(1-o(1))2^d$. For $R\ge2$ it is immediate. Otherwise the line bound gives

$$
 0\le 1-\log_2 R\le (3/(2R))^d,
$$

which is exponentially small since $R\to2$. Thus $(R/2)^d\to1$ along such indices.

Fix any positive integer $r$ independent of $d$. We claim that with probability $1-o(1)$ a random $r$-section of $U$ has volume exactly $2^r$ and all its active sides are greater than $1/2$.

First, the probability of meeting a tile of side at most $1/2$ with $A_r\le2^r$ is bounded by $2^rN(1/2)^{d-r}/V=o(1)$ by (2). Second, in a section with all sides greater than $1/2$, each nonempty generic line has active length at least two, by integrality and nonintegrality of individual sides. Applying (1) **inside that section** to lines yields $\log A_r\ge r\log2$. This shows $\Pr(A_r<2^r)=o(1)$. Finally (1) in the ambient dimension gives $\mathbb E\log A_r\le r\log R\to r\log2$. Since $A_r$ is a positive integer, the downward deviations have bounded size and the upward deviations have a fixed positive gap. It follows that $\Pr(A_r>2^r)=o(1)$ as well. This proves the claim.

### Equality in a fixed-dimensional section

In such a good section all generic active lines have length exactly two almost surely, and equality holds in the line version of (1). Indeed all conditional log lengths are at least $\log2$ and their mean is at most $\log2$. The uniform distribution on the active part of the section is a product distribution. To see this, order the $r$ grid indices as in the proof of (1). Each term in the entropy chain rule is at least the corresponding entropy conditioned on all other indices. Equality in the sum forces termwise equality. Placing each coordinate first in turn shows that it is independent of all other indices jointly. This implies joint independence, and the grid widths cause no change because the point is uniform within each occupied cell.

Consequently the active part is a product of its coordinate supports up to null sets. Each of those supports has length two by the conditional lengths. At most one square or higher-dimensional tile in the section has side greater than one, since any two such tiles would have positive overlap on every axis. Its side is less than $3/2$, because on each active line through it there must be another nonintegral side greater than $1/2$ to make length two.

Let $P$ be the volume fraction of $U$ in tiles of side greater than one. Conditional on the chosen axes and section coordinates the random point is uniform in the section. In a good section the proportion in tiles of side greater than one is at most $(3/4)^r$. Hence

$$
 \limsup_{d\to\infty} P\le (3/4)^r.
$$

This holds for **every fixed** $r$, so $P=o(1)$. The order of limits is essential.

### Counting the small tiles

Use the good-section claim with $r=1$. Almost all volume lies on active lines of length two with all sides greater than $1/2$, under random choice of an axis. Among those lines, any one containing a side greater than one has over half its length in such a tile. Hence their probability is at most $2P=o(1)$. The remaining lines have exactly three active intervals, each shorter than one and longer than $1/2$, with lengths summing to two.

By convexity the sum of $s^{-(d-1)}$ on each remaining line is at least $3(3/2)^{d-1}$. Their parameter measure averaged over the axes is $(1-o(1))V/2$. Integrating as in the first note gives

$$
 N\ \ge\ (1-o(1))\,\frac V2\,3(3/2)^{d-1}
 \ \ge\ (1-o(1))3^d.
$$

This contradicts the fixed $\epsilon$ gap. Both possible limits have been excluded, proving the claim.

## Scope of checks

This argument is asymptotic. The [first checker](verify.py) concerns the earlier explicit estimates. It does not test the limit argument. The [additional check](check_residues.py) compares line and section statistics and reconstructs the residue-flow constraints in finite examples. The main review points are the fixed area cap before passing to a limit, the volume weighting of random sections, and the fixed-$r$ equality argument before letting $r$ grow.

Run from the lab root with Python 3.9 or newer, using only its standard library.

    python3 -B problems/erdos-769/check_residues.py

The test covers all axis-parallel tilings on grids with integer corners in units of $1/q$, on boards of side $n/q$. The triples $(n,d,q)$ are $(4,2,2),(6,2,2),(6,2,3),(4,3,2),(4,3,4)$. A recursion chooses the first unfilled cell in lexicographic order and tries each cube that can start there. For the entropy inequality it multiplies integer powers of section volumes in cells, testing the exponentiated inequality exactly. On Python 3.9.6 it checked 25,572 grid tilings across those cases, plus one three-dimensional tiling having sides $2/3$ and $4/3$. This supplies regression tests, not a formal proof.
