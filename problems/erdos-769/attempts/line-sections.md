# Why line sections alone lose the upper part of a scale

**Problem and source.** [Erdős 769](https://www.erdosproblems.com/769), checked 1 January 2027. The scale selection comes from [Ivaj's note](https://github.com/Ivaj1/erdos-769-cube-dissection/blob/30ecd0e056ec1555bc4bd72f2b88ffd31f0f47f9/informe.txt).

**Outcome.** A counterexample to a proposed local estimate. This imposes no upper bound on the cutoff.

## Approach

Magnify by powers of two and keep only cubes whose scaled sides are nonintegral. Write $R^d$ for their total volume. If an original tile side is not a reciprocal power of two, a scale exists with $R$ between roughly $3/2$ and $3$. I tried to use just lines. On a line whose active length is one, the sum of inverse $(d-1)$st powers of the active sides is at least $2^d$. The projection argument would become much simpler if length two forced an analogous large contribution, for instance $3(3/2)^{d-1}$ from a split into at least three intervals.

## Where it breaks

An active line of length two can have exactly two pieces, even in a genuine magnified tiling. Tile $[0,2)^d$ first by a grid of side $1/m$, with integral $m\ge3$. Merge a corner block into a cube of side $1+1/m$. At the opposite corner on the first coordinate axis merge a second block of side $1-1/m$, keeping the lower endpoints in all other coordinates zero. Their first-coordinate intervals are adjacent, so the two blocks do not overlap. All pieces have nonintegral sides at this scale. Divide by two for a tiling of the original unit cube.

A horizontal line whose remaining coordinates lie strictly between zero and $1-1/m$ meets only these two blocks. Its inverse moment is

$$
 (1+1/m)^{-(d-1)}+(1-1/m)^{-(d-1)}.
$$

For fixed dimension this tends to two as $m$ grows. Even the particular choice $m=4$ gives at most $2(4/3)^{d-1}<3(3/2)^{d-1}$. The many unmerged cubes other lines encounter are invisible to this local test.

## Reproduction

For $d=2$ and $m=4$, draw an eight-by-eight grid. Merge the bottom left five-by-five and bottom right three-by-three squares. The bottom row meets only those squares and the inverse moment in the scaled side-two board is $4/5+4/3=32/15$.

## What survives

The [revised argument](../README.md) uses length-one lines and conditional entropy for $R$ below two. At larger volumes it takes whole planar sections, so other lines in the same plane constrain the long squares. A next step is to couple the counts at two scales before discarding the cubes that have become integral.

## Credit and review

OpenAI Codex developed the example and the proposed replacement. The counterexample is checked by the displayed construction. There is no external review.
