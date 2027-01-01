# A constant factor above the thirds grid

**Candidate theorem, 1 January 2027.** For any fixed $0<\lambda<1/81$, in every sufficiently large dimension $d$, the attainable counts through $(1+\lambda)3^d$ are precisely the members of the two progressions

$$
                  1+j(2^d-1),\qquad 3^d-2^d+1+j(2^d-1),
                  \qquad j=0,1,\ldots
$$

within the interval. In particular

$$
                     \boxed{\liminf_{d\to\infty}\frac{c(d)}{3^d}\ge\frac{82}{81}.}
$$

The following proof tracks the changes needed in the [earlier eight-square draft](https://github.com/arkaHuman/open-math-lab/blob/c49aad6/problems/erdos-769/output/pdf/counts.pdf). It uses the [nine-square argument outside the dyadic rationals](nine-nondyadic.md) and the new [four-dimensional argument](four-sections.md). The [planar counterexamples](attempts/nine-dyadic.md) explain the change of dimension.

## 1. Initial estimates

Use $F=3^d$, $K=2^d$, $M=F-K+1$ and $\tau=3/2$. Consider exceptional dissections with $N\le(1+\lambda)F$. We follow Sections 1–7 of the earlier draft, retaining the fixed multiplier $1+\lambda$ in the upper bound on $N$ throughout.

* The stopping rule and the exclusions of all limiting radii other than $3/2$ and two use exponentially growing factors against $F$, or the polynomial loss $9/d^2$ times such a factor. Thus they apply unchanged.
* To exclude the limit $3/2$, the plane finiteness and small-side estimates still apply. The volume $H$ of the half-side tiles satisfies $2^dH/F\ge(\gamma+1/3)/(1-\gamma)-o(1)$ where $\gamma=\log_2(4/3)>2/5$. The coefficient exceeds $11/9>1+\lambda$. This is still a contradiction.
* As $R\to2$, the line bound gives $V/K\ge1-o(1)$ as before. The estimate on fixed-size sections uses only $N=O(F)$ and this lower bound. The line integral in Section 5 gives $N\ge(1-o(1))(3/2)^d V$, so now
$$
                 1-o(1)\le V/K\le1+\lambda+o(1).
$$
* In Section 6 the weighted pairing estimate needs only $\limsup V/K<4/3$. In Section 7 the case $R>2$ uses $1-e^{-y}\ge y/2$ for $y=\log(V/K)>0$, which still holds since $y<1$ eventually. In the other case $K/V=O(1)$ suffices. Thus the two counting estimates continue to give
$$
 N=I+B+(3/2)^d(V-E)-m(K-1),\qquad
 (3/2)^d(V-E)\ge F-O(d(3/4)^d T).
$$

Here $I$ counts integral sides at the selected scale $S$, $B$ counts active sides outside $2/3,4/3$ and $E$ is their volume. The count $T\le B$ refers to sides at most $1/2$, and $m$ to side $4/3$. If $m\ge2$, then $mK=O(d^2(3/4)^d T)$ by the weighted pairing estimate. Otherwise $mK\le K=o(F)$. Thus

$$
                 I+B\le(\lambda+o(1))F,\qquad V\ge K-O(d\tau^d),
$$

where the second estimate follows from the lower bound for $V-E$. The [minimum and its uniqueness](exact.md) already hold for $N\le M$ without the enlarged interval.


## 2. The support and a strict bound on sides

Use the same slice volumes $D_i(x)$ and line-volume sums $G_i(x)$ as in Section 8. The set $X_i$ of coordinates with $D_i(x)\ge(19/20)2^{d-1}$ still has length at most $2.15$, because $2(82/81)/(19/20)<2.15$. The volume outside each support is $O(dT/K)=O(d\tau^d)$. The area-four, alignment and good-cube estimates give exactly as before

$$
   E=O(d\tau^d),\qquad \text{good volume}\ge K-O(d^2\tau^d).
$$

In the alignment estimate use $B^{1/d}\le3+o(1)$. This gives the same six grid cells in each coordinate, with $C=\prod_i C_i$ of volume $K$. All tiles of side $4/3$ are temporarily split for this construction. Undo those splits.

The volume bound on $E$ alone would give a side bound only of $9/4+o(1)$ after the next magnification. We need a strict inequality. Put

$$
                  Y_i=\{x:D_i(x)\ge(31/20)^{d-1}\}.
$$

By the outside volume bound for $X_i$, $|Y_i\setminus X_i|=O(d(3/2)^d/(31/20)^{d-1})=o(1)$. Hence $|Y_i|\le2.16$ eventually. On nonempty slices outside $Y_i$, the line entropy inequality in Section 6 gives

$$
              D_i(x)\le\frac{\log 2}{(d-1)\log(40/31)}G_i(x).
$$

Integrating and using $\int G_i\le 2(d-1)T/K$ yields

$$
        \int_{Y_i^c} D_i(x)\,dx
        \le \frac{2\log 2}{\log(40/31)}\,T/K
        \le6\,T/K\le(6\lambda+o(1))\tau^d .
$$

The numerical comparison follows from $(40/31)^3>2$.

Suppose an active cube has side at least $3/2$ in the selected units. Its lines in any one direction have parameter measure at least $\tau^{d-1}$. Those with total active length two must meet a side at most $1/2$, since the given cube alone has nonintegral side. Their parameter measure is at most $T(1/2)^{d-1}=2T/K$. Every other such line has active length at least three. It contributes length at least $3-2.16$ outside $Y_i$. Consequently

$$
      \int_{Y_i^c}D_i(x)\,dx
          \ge (3-2.16)(2/3-2\lambda-o(1))\tau^d.
$$

This is impossible since $0.84(2/3-2/81)>6/81$. Thus every active side is strictly below $3/2$.

## 3. Transfer to the count

Magnify the selected configuration by $3/2$. The ambient side is integral. Previously inactive sides were powers of two, hence become $3/2$ or integers of the second permitted form. The standard sides $2/3,4/3$ become one and two. All remaining sides are strictly below $9/4$, so all integral sides have the required forms. The new active count is at most $I+B<3^{d-4}$. By the [four-dimensional lemma](four-sections.md) every side is of one of the permitted forms. The sides in the selected units are thus powers of two and powers of two divided by three.

Apply [containment and compression](compression.md) with the following bounds. In the temporarily split dissection at most $B+O(d^2)(9/4)^d$ nondyadic cubes are not good. This is at most $(\lambda+o(1))F<3^{d-2}$, so none can extend outside $C$ by the slice count. The remaining volume after compression is at most $O(d^2)(9/4)^d=o(F)$. Positive remaining volume would require $B\ge(1-o(1))3^{d-1}$, impossible since $\lambda<1/81$.

The two families separate. The same volume congruences give $N\equiv F\pmod{K-1}$ for exceptional dissections. Together with $N\ge M$ this puts the count on the second progression. All nonexceptional counts lie on the first, and all terms of both progressions are attained by the corner and bisection constructions. At least one of three consecutive counts is missing within this interval when $K-1>2$. Apply this at the right endpoint and let $\lambda$ tend to $1/81$ to obtain the claimed lower limit.

## Scope

This AI-assisted argument addresses the [broader growth question](sources.md). It provides neither an explicit starting dimension nor an asymptotic equivalent for the cutoff. It has no external referee report or formal verification. The four-dimensional projection argument and the two uses of slice entropy are particularly important to check.
