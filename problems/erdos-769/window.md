# A longer interval of restricted cube counts

**Candidate theorem, 1 January 2027.** Let $c(d)$ be the least integer from which every number of pieces is possible in a dissection of the unit $d$-cube into smaller homothetic cubes. We obtain

$$
 \boxed{\displaystyle
 \liminf_{d\to\infty}\frac{c(d)-3^d}{d\,2^d}
 \ \ge\ \frac12\log_2(5/3).}
$$

This is a lower bound for [Erdős 769](https://www.erdosproblems.com/769). The overall growth rate of the cutoff remains open. The constant on the right is approximately $0.36848$.

## Stronger statement about attainable counts

Fix any $0<\lambda<\frac12\log_2(5/3)$ and set $F=3^d$, $K=2^d$. For sufficiently large $d$ depending on $\lambda$, consider

$$
                      1\le n\le F+\lambda d K .
$$

Within this interval the only possible counts are

* $1+j(K-1)$ with $j\ge0$ an integer, or
* $F-K+1+j(K-1)$ with $j\ge0$ an integer.

The count one uses the trivial tiling convention. If all tiles must be strictly smaller, omit one. Every other listed count in the interval occurs. Start with one cube or the corner construction of [the first-count theorem](exact.md), then replace any one tile by its $K$ equal half-size children at each step.

## Proof and dependencies

If all sides are reciprocal powers of two, the volume congruence gives the first family. Otherwise the [exact first count](exact.md) gives $n\ge F-K+1$. It remains to prove $n\equiv F\bmod(K-1)$.

The following is the order of the argument. The scale is selected only once. A later change of units does not alter the tile count.

1. The [two-scale proof](sharpened.md) uses the [initial section lemmas](README.md). It forces active volume $(1+o(1))K$ at the selected scale for any such sequence of exceptional dissections. The [area-four lemma](error-term.md#2-a-rigid-planar-section) and [weighted slice estimate](exact.md#3-multiple-large-tiles-force-many-small-ones) control the other sizes. The arithmetic estimates in [the gap proof](next.md) explain the extension from $n< F$ to $n\le(1+o(1))F$.
2. The [support argument](support.md) shows that the active volume in sizes other than $2/3,4/3$ is polynomial in $d$. A bound on the multiplicity of a maximum tile applies after magnification by three. It is here that we use $1-2\lambda>\log_2(6/5)$. Almost all the standard cubes are in a product of coordinate supports of length two.
3. [Repeated doubling](doubling.md) rules out every side except powers of two and powers of two divided by three. Its three-slice argument excludes the first possible appearance of the numerator five.
4. [Containment and compression](compression.md) show that precisely the tiles in the second class fill the product. After closing its gaps and scaling by $3/2$, they have power-of-two sides and total volume $F$. The tiles in the first class fill the remaining volume $S^d-K$, where $S$ is the selected ambient side, a power of two.

Multiplying each volume equation by a sufficiently large power of $K$ clears its denominators. Modulo $K-1$ the power-of-two tiles therefore contribute zero and the other tiles contribute $F$. This proves the stated classification.

Put $q=\lfloor F+\lambda dK\rfloor$. Among $q-2,q-1,q$ at least one misses both permissible residues for all large $d$, since three consecutive integers are distinct modulo $K-1$. Thus $c(d)\ge q-1$. Divide by $dK$ after subtracting $F$, take a limit inferior, and then let $\lambda$ increase to the stated constant.

## Scope of the claim

The proof gives no explicit dimension threshold. The construction examples and finite grid checks do not prove the limiting argument. The near-minimal classification is a candidate for independent review. In particular, check the use of volume-weighted sections, the induction for the first forbidden numerator, and the treatment of a cube crossing an interval endpoint in the compression. OpenAI Codex agents developed this argument. See [sources and earlier work](sources.md).
