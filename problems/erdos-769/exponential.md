# Two progressions up to an exponential distance beyond the thirds grid

**Candidate theorem for [Erdős 769](https://www.erdosproblems.com/769), 1 January 2027.** Fix $0<\lambda<1$. In every sufficiently large dimension $d$ the attainable dissection counts up to $3^d+\lambda 5^{d/2}$ are exactly the terms in that range of

$$
 1+j(2^d-1),\qquad 3^d-2^d+1+j(2^d-1),\qquad j=0,1,2,\ldots .
$$

Omit one if the trivial tiling is excluded. In particular

$$
                  \boxed{\liminf_{d\to\infty}
                    \frac{c(d)-3^d}{5^{d/2}}\ge1}.
$$

The [earlier argument](window.md) handled a shorter interval using repeated doubling. The stronger result uses [planar parity and an inverse area moment](plane-charge.md). The overall growth rate of the cutoff remains open.

## 1. The larger error budget

Write $K=2^d$, $F=3^d$, $Z=5^{d/2}$ and $\tau=\sqrt5/2$. Take exceptional dissections with $N\le F+\lambda Z$. We have $N\le(1+o(1))F$. As in [the first section of the gap proof](next.md#1-bookkeeping-at-the-selected-scale), the [two-scale argument](sharpened.md) forces $V/K\to1$ at the selected magnification $S$, with active volume $V$.

Use the [support notation](support.md). The inactive count is $I$, the active count outside the standard sizes $2/3,4/3$ is $B$, their volume is $E$, and $T\le B$ counts the sides at most $1/2$. There are $m_4$ tiles of side $4/3$. The [weighted pair estimate and counting inequality](exact.md#4-counting-without-an-asymptotic-loss) still apply. In particular

$$
  N\ge I+B+F-O(d(3/4)^d T)-m_4(K-1).
$$

If $m_4\ge2$, its subtracted term is $O(d^2(3/4)^d T)$, and otherwise it is bounded by $K=o(Z)$. Hence $I+B\le(\lambda+o(1))Z$ and $V\ge K-O(d\tau^d)$. The bound $m_4(4/3)^d=O(d^2 T/K)$ in the multiple-tile case now excludes $m_4\ge2$ since $\tau<4/3$.

## 2. The new size restriction

The high-volume coordinate supports $X_i$ of [Section 3](support.md#3-short-coordinate-supports) still have length at most $2.15$. The volume outside each is $O(dT/K)=O(d\tau^d)$. The same plane argument gives $E=O(d\tau^d)$, since high-area planes spill a fixed fraction of their area outside two supports, low-area planes meeting a tiny tile contribute at most $16T/K$, and the remaining planes have only standard sides by [area-four rigidity](error-term.md#2-a-rigid-planar-section).

Magnify by a further $3/2$. The ambient side $3S/2$ is integral. Standard tiles become integral. Previously inactive sides are powers of two by the stopping rule, so they now are either integral of the form three times a power of two, or $3/2$. Every side from $B$ is now at most

$$
 (3/2) E^{1/d}\le 3\sqrt5/4+o(1)<2.
$$

Consequently the only possible new integral value from $B$ is one. Fewer than $Z$ active tiles remain because $I+B\le(\lambda+o(1))Z$. [The planar obstruction, Section 5](plane-charge.md#5-improving-the-prefactor) now forces every side at this scale to be a power of two or three times a power of two. In the selected units the two forms are $2^j/3$ and $2^j$ with $j\in\mathbb Z$.

## 3. Supports and compression

For clarity we track the changed estimates in [the good cube construction](support.md#4-an-exact-product-containing-the-good-cubes). After temporarily splitting any $4/3$ tile, the loss in volume of $2/3$ cubes from the support test is $O(d^2\tau^d)$. Lines hitting a tile counted by $B$ have parameter measure bounded in each direction by

$$
 \sum_{s\text{ in }B}s^{d-1}\le B^{1/d}E^{1-1/d}=O(d\tau^d).
$$

Inside the support of length at most $2.15$ this bounds the alignment loss in that direction, and the outside volume is already bounded. Thus good cubes fill at least $K-O(d^2\tau^d)$ volume. The argument with six grid cells gives the same product $C$ with each coordinate support of length two.

The [containment and compression proof](compression.md) needs just the following replacements.

* Outside $C$ a slice can meet at most $B+O(d^2)(3\sqrt5/4)^d=o(3^{d-2})$ nondyadic cubes. The inverse line moment requires at least $3^{d-2}$ if any occur.
* After compressing the product, the uncovered volume is at most $O(d^2)(3\sqrt5/4)^d=o(3^d)$. If positive, it would require $B\ge(1-o(1))3^{d-1}$, contrary to $B=O(Z)$.

Thus the two families separate exactly and $N\equiv F\pmod{K-1}$. The [first-count theorem](exact.md) gives $N\ge F-K+1$. Nonexceptional counts, the two constructions and the argument using three consecutive counts are as in [the shorter interval proof](window.md). In particular $c(d)\ge\lfloor F+\lambda Z\rfloor-1$. First take the lower limit in $d$ and then let $\lambda$ tend to one.

## Review

OpenAI Codex agents developed the argument. The added estimates depend on the average of log section areas and the parity tests in small planes. No enumeration establishes the general result. It has no explicit dimension threshold, external referee report or priority claim. See [the sources](sources.md).
