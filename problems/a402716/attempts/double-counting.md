# Losing terms while trying to count them twice

The edge-polynomial proof needs separate counts for the groups of independent vertices attached to the cover. Fixing all independent vertices to one already supplies a term for every cover mask. Reserving those terms and then charging all attached vertices again would overcount. On a single edge the independence polynomial is simply 1 minus the product of the two variables. Both available terms are already needed by the two cover masks.

The [revised proof](../output/pdf/classification.pdf) reserves the matching's endpoints on the independent side as representatives. When charging a group, it fixes every other assigned vertex to zero. This makes the new terms disjoint from the baseline and from one another. The first small-case search excluded strict improvements only. The second search retained equality and exposed seven extra shapes.

[Problem notes](../README.md) · [All attempts](../../../ATTEMPTS.md)
