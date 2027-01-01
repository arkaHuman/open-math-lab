# Keeping the full planar contribution

**Candidate improvement, 1 January 2027.** In the setting of [the four-dimensional lemma](four-sections.md), a side outside the two permitted forms forces at least $3^{d-2}$ active tiles for all sufficiently large dimensions. The weaker estimate there was $3^{d-4}$.

Here is the point where the factor nine enters. The earlier proof counted one small tile per four-dimensional section. We separate sections that genuinely need the width argument from those on which **every** plane passes the planar test.

## 1. A weighted four-dimensional estimate

The [non-dyadic case](nine-nondyadic.md) already gives $3^{d-2}$. Now suppose all sides are dyadic rationals. In a generic four-dimensional section of positive bad volume $v$, let $s$ be its smallest active side. We claim

$$
                 \sum_{\text{active in the section}}s_i^{4-d}
                    \ge 3^{d-2} v^{1-d/4}.                      \tag{1}
$$

**A deficient plane exists.** This means that some generic plane of positive bad area $A$ has $A<9z^2$ for the least active side $z$ of that plane. Importantly $z$ need not equal $s$. By [the width estimate](four-sections.md) its longer projection has length $W\ge(40/13)z\ge(40/13)s$. Each perpendicular three-dimensional slice along that projection has bad volume at least $(132/5)s^3$, exactly as in Section 4 of that argument. Consequently

$$
               v\ge(1056/13)s^4=81(352/351)s^4.
$$

The term $s^{4-d}$ alone establishes (1) whenever $(352/351)^{(d-4)/4}\ge9$.

**Every plane passes.** Choose a pair of axes within the section such that the plane through a uniform bad point has $\mathbb E\log A\le\frac12\log v$. Every plane with $A>0$ has an active side at most $\sqrt A/3$. Integrate the sum of $s_i^{2-d}$ over these planes. Each active four-dimensional cube contributes its side to the power $2-d$ times the area $s_i^2$ of its projection. Thus

$$
              \sum_i s_i^{4-d}
                 \ge 3^{d-2} v\,\mathbb E[A^{-d/2}]
                 \ge 3^{d-2} v^{1-d/4}
$$

by Jensen. This proves (1) in both cases.

## 2. Returning to the full cube

Write $V$ for the total bad volume. Choose four axes with $\mathbb E\log v\le(4/d)\log V$ for the four-dimensional section through a uniform bad point. Apply (1) separately in each section. The inner pair of axes is free to depend on the section, since (1) bounds a sum independent of that pair. The integral over all four-dimensional sections counts all active tiles. Thus

$$
                 N_*\ge 3^{d-2}V\,\mathbb E[v^{-d/4}]
                      \ge 3^{d-2}.
$$

The argument uses the strict factor $352/351$ only in the deficient branch. The [failed planar examples](attempts/nine-dyadic.md) belong to that branch whenever they occur. The result needs independent review.


## 3. A longer interval for the dissection count

Fix $0<\lambda<1/9$. The [constant-factor argument](constant.md) continues to work up to $(1+\lambda)3^d$, with these changes.

* Use $10/9$ in place of $82/81$. The inequalities $10/9<11/9$ and $10/9<(1+4/3)/2$ preserve the radius exclusion and the weighted pairing estimate. The bound $I+B\le(\lambda+o(1))3^d$ survives.
* Use threshold $0.997$ in the definition of $X_i$. Its length is at most $2.23$ eventually since $2(10/9)/0.997<2.23$. This is less than $\sqrt5$ and $7(1/3-1/100)$, as needed for the high-area planes and the count of grid cells.
* In fact the good cubes have volume at least $V-O(d^2(3/2)^d)$ because the nonstandard volume, the support losses and the misalignment losses were bounded directly. The product containing them has volume $K$. Thus $V/K\to1$. With the same threshold, $|X_i|\le 2/0.997+o(1)$ and $|Y_i|\le2.02$ eventually.

The outside volume bound improves to

$$
              \int_{Y_i^c} D_i(x)\,dx\le(11/2)T/K
                 \le (11/18+o(1))(3/2)^d ,
$$

since $(40/31)^{11}>16$. The count of length-two lines through an active cube of side at least $3/2$ must now be averaged over axes. For each axis take the tiny tiles that occur on any generic line in that direction through the large cube. These $d$ families are disjoint. A tile in two families would overlap the large cube in every coordinate projection in positive length, impossible. Some direction therefore uses at most $T/d$ tiny tiles. In that direction the parameter measure of length-two lines through the cube is at most $2T/(dK)$. The outside volume is at least

$$
             (3-2.02)(2/3-o(1))(3/2)^d ,
$$

contradicting the preceding upper bound since $0.98(2/3)>11/18$. Thus the strict bound $9/4$ after magnification still holds.

The new active count is below $3^{d-2}$, so Sections 1–2 force the two forms. The containment argument needs fewer than $3^{d-2}$ nongood nondyadic tiles, which we have since $B+O(d^2)(9/4)^d\le(\lambda+o(1))3^d$. The last compression step needs only $\lambda<1/3$. This proves the classification through $(1+\lambda)3^d$ and the candidate lower bound

$$
                              \liminf_{d\to\infty} c(d)/3^d\ge10/9 .
$$

OpenAI Codex agents developed this argument. See the [self-contained paper](output/pdf/counts.pdf) and [source record](sources.md). This does not determine the growth rate or give a starting dimension for the full theorem.
