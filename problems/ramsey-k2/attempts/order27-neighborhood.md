# Reconstructing a coloring from a seven-vertex neighborhood

**Problem and source** — Checked 2027-01-01. For $R(K_{2,3},K_{2,15})$ the [public table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) reports 27–28. The [computation notes](https://github.com/alejandrozarco/ramsey-cells/blob/main/FINDINGS.md) and [Quantavane](https://quantavane.com/exact-values/) do not report an exact value for this pair.

**Outcome** — Attempt to exclude a simple red graph on 27 vertices for which all red codegrees are at most two and all complementary blue codegrees at most fourteen.

## Approach

A red neighborhood of size seven would leave 19 other vertices. Each sends at most two red edges into that neighborhood. At least 35 incidences are needed to avoid a blue violation, so at least sixteen of these vertices send exactly two red edges. Their pairs must be distinct. Try constructing the remaining graph after fixing all the pairs.

## Reproduction plan

Initial resource limit recorded before search on 2027-01-01. Use a single CPU process, 60 CPU seconds per exploratory invocation, no randomization, and under 256 MiB of working data. Test each reduction against direct pair counts. One explicit valid coloring would disprove the exclusion.

## Where it breaks

A search limited to graphs with one prescribed permutation can miss graphs lacking that symmetry. In particular the [ramsey-cells witness listing](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) at order 26 uses two orbits of size 13. There is no reason to expect the same kind of symmetry at order 27. The alternative here enumerates the neighborhood of a degree-seven vertex, with no automorphism assumed. The only symmetry reduction relabels the ordered data already fixed.

## What survives

The [degree reduction and complete search](../order27.md) give a candidate upper bound of 27. An initial implementation also required the root to maximize its number of high neighbors among low vertices, passing corresponding bounds down each branch. That extra restriction was removed. The final implementation allows any low vertex as the root. It tries all 157 neighborhood configurations and visits 876,018 recursive calls, finding no completion.

## Credit and review

OpenAI Codex developed the proof and checker. For reproduction, versions and output see [the verification instructions](../order27.md#verification). A reproduction of this search by an independent program would be useful.
