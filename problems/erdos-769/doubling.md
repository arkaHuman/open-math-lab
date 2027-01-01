# Excluding the numerator five by slicing

**Candidate structural result.** Fix any $0<c<\tfrac12$. For all sufficiently large $d$, in an exceptional dissection with $N\le3^d+c d2^d$, every original side is either a reciprocal power of two or a power of two divided by three.

We use the selected magnification $S$ from [the two-scale argument](sharpened.md). The [support and multiplicity estimates](support.md) give two inputs. In the cube magnified by $3S/2$, the number of nonintegral sides is less than $d2^{d-1}$, and the largest such side, if present, is strictly below $5/2$. The count bound is where the constraint on $c$ enters.

## A counting argument that survives slicing

All statements below concern finite tilings of cubes of integer side. A generic coordinate slice is itself a tiling of the same side length in one fewer dimension. A line through interiors has integral total length contributed by tiles of nonintegral side. If their contribution is positive it uses at least two intervals.

Consider a specified tile of nonintegral side $a$. If every generic coordinate line through it meets a strictly smaller nonintegral tile, at least $d2^{d-1}$ nonintegral tiles are present. Indeed, in each direction their projections must cover the corresponding face of the specified tile up to null sets. Choose the $2^{d-1}$ combinations of two positions near the ends on each transverse axis, separated by more than the largest smaller side. They can be chosen generic by finiteness. No smaller tile can cover two such points. The tiles charged in distinct directions are disjoint families. A tile meeting these lines in direction $i$ overlaps the specified tile in every projection except $i$, so it cannot do so in another direction.

We use two alternatives.

1. **Maximum.** If the largest nonintegral side $b$ is not a half-integer, there are at least $d2^{d-1}$ nonintegral tiles.
2. **Intermediate size.** Suppose the only nonintegral sides at least $5/4$ are $5/4$ and possibly $3/2$, and $5/4$ occurs. The same count bound holds.

For the first assertion induct on dimension, the one-dimensional bound being immediate. Apply the face argument to a tile of side $b$. If it does not apply, some generic line through that tile has only side $b$ among its nonintegral intervals. It needs at least three of them because neither $b$ nor $2b$ is integral. Slice perpendicular to that line through three of these intervals at coordinates separated by more than $b$. This is possible by taking positions close to the outer endpoints of the first and last intervals and close to the midpoint of the middle one. Their nonintegral tiles are disjoint across the three slices. Each slice retains the maximum. For $d\ge3$, induction gives $3(d-1)2^{d-2}\ge d2^{d-1}$. In dimension two, each of the three lines contains at least two nonintegral tiles, also sufficient.

For the second assertion again induct, now using a tile of side $5/4$. If the face argument fails, the nonintegral lengths on some line through it are all $5/4$ or $3/2$. Their integral sum forces an even positive number of $5/4$ intervals and at least three nonintegral intervals in total. Select three including two of length $5/4$. In their spatial order use the same outer-endpoint and midpoint construction. The separations can be made arbitrarily close to or greater than $15/8>3/2$.

Two of the slices retain a $5/4$ tile and the third still has a nonintegral tile. For that third slice the [additive subgroup bound](next.md) with the integers gives at least $2^{d-1}$ nonintegral tiles. No nonintegral tile can meet two slices. Thus induction gives

$$
 2(d-1)2^{d-2}+2^{d-1}=d2^{d-1}.
$$

## Repeated doubling

In the cube of side $3S/2$, if there are any nonintegral tiles, the first assertion forces their maximum to be $1/2$ or $3/2$. After doubling, this maximum becomes integral. All remaining nonintegral sides are strictly below three, and their count has not increased. The first assertion at the doubled scale would still allow a maximum of $5/2$. But that would require a tile of side $5/4$ at the preceding scale.

To see why the second assertion applies, consider the largest side strictly between one and $3/2$ at the preceding scale. If any such side occurs, after doubling the maximum nonintegral side is strictly between two and three. It must equal $5/2$ by the first assertion. Consequently the largest side in that open interval was $5/4$. The second assertion excludes it. This proves that **after every doubling the maximum nonintegral side is again at most $3/2$**.

Every positive side eventually becomes integral, since otherwise repeated doubling would take it above $3/2$ while it is still nonintegral. For a side nonintegral at scale $3S/2$, its last nonintegral value is $1/2$ or $3/2$ because the next value is an integer. Such a side is therefore $1/2^j$ or $3/2^j$ at scale $3S/2$ for some $j\ge1$.

Finally consider tiles already integral at $3S/2$. In the preceding $S$ units, an integral side must be a power of two. If it had odd part at least three, at an earlier scale it would have been active and at least $3/2$, triggering the stopping rule too early. A nonintegral side in $S$ units that becomes integral at $3S/2$ is a multiple of $2/3$. Apart from the two standard sizes, the [volume bound](support.md) prevents a side greater than or equal to $4/3$ for large $d$. Dividing back by the magnifications proves the stated result.

## Limit of this argument

The allowed sides fall into two families. Their volumes have different residues modulo $2^d-1$ after clearing denominators. A statement about the side lengths alone does not prove that every possible count is congruent to $3^d$. This distinction matters in using the structural result for a stronger cutoff bound.

OpenAI Codex agents developed the slicing and size arguments on 1 January 2027. External review is pending. For the source and scope of the problem see [the status note](sources.md).
