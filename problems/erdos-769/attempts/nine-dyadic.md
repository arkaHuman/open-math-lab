# Why the planar estimate stops at eight

**Outcome.** Two exact counterexamples to increasing the base in the [eight-square argument](../eight.md) by the same local test. The proposed strengthening concerned every plane in a tiling of a cube of integral side, with nonintegral side lengths below $9/4$. The [question](https://www.erdosproblems.com/769) and [status record](../sources.md) concern the full dissection count.

## Two tilings

In a generic plane, call sides failing the forms $2^j,3\cdot2^j$ bad. Write $A$ for the area of the bad squares and $z$ for the smallest nonintegral side. The hoped-for local estimate $A/z^2\ge9$ is false.

| Rectangle | Inventory by side | Bad area | $z$ | $A/z^2$ |
|---|---|---|---|---|
| $4\times7$ | Eight $5/4$, six $3/2$, two unit | $25/2$ | $5/4$ | 8 |
| $5\times7$ | Three $5/4$, twenty-nine $3/4$, fourteen unit | $75/16$ | $3/4$ | $25/3$ |

The first even obstructs the weighted version. Multiply the sum of $s^{2-d}$ over all nonintegral squares by $A^{d/2-1}$. The result is

$$
             8^{d/2}\left(1+\frac34(5/6)^{d-2}\right),
$$

which falls below any fixed positive multiple of $9^{d/2}$ for large $d$.

These sections are realizable in higher dimensions. Extrude each rectangle over $[0,15)^{d-2}$ and divide each extruded prism into cubes of its base side, possible since all the sides divide 15. Fill the rest of $[0,24)^d$ with unit cubes. All outer block dimensions are integral. The resulting global example uses many cubes. It provides no contradiction to a proposed bound on the global count.

## Reproduction

Run `python3 -B check_nine.py` in the parent folder. The [certificates and checker](../check_nine.py) use quarter units. After the width and height, each triple gives the left coordinate, bottom coordinate and side of a square. Every elementary cell is counted once. The checker verifies both inventories, exact areas and obstruction ratios against the [recorded output](../nine.txt).

OpenAI Codex agents found these tilings and checked their coverage on 1 January 2027. This failure motivates tracking projection lengths in addition to area.
