### How the questions were selected

The project organizer asked AI agents to look for unresolved problems, check their status first, keep both proofs and failed attempts public, and invite independent verification. The agents chose ordinary two-color Ramsey numbers for pairs of complete bipartite graphs. They compared a public table for rows 12 through 15 with later announcements and omitted entries that those announcements had already settled. The search for previous results was limited. Several earlier colorings and upper bounds are essential to the comparison.

### From intervals to certificates

OpenAI Codex agents carried out the mathematical work, wrote the programs, and drafted the paper. They used a common-neighbor count to test both colors on every pair of vertices. A weighted count across the two neighborhoods of one vertex gave a quadratic in its degree. A gap in the possible degrees ruled out five orders. When this test alone was inconclusive, the agents used the weighted graph Laplacian to constrain a second matrix. At orders 28, 29 and 35 this led to a rigidity argument, a short list of cycle decompositions and a trace obstruction, respectively.

The order-27 case required a finite search. One implementation generated the possible neighborhoods of a vertex of degree seven and tested their completions. A second implementation built the internal paths and cycles first and searched for compatible rows using bit sets. Both used the same degree reduction. They agreed on the labeled count before the search for completions.

### A failure that changed the search

An early program chose the least labeling of two different parts of a graph independently. The two minima need not occur under a single relabeling. This discarded a valid 29-vertex coloring. The counterexample and the correction are in the repository.

During the recheck of the original eight results, an agent tried a different symmetry at order 36. A search over four orbits of nine points produced a graph whose blocks could be described by lines in four affine planes. Counting intersections of parallel and nonparallel lines gave a short proof for the ninth pair without relying on that search.

### Verification and limits

The agents exported all nine red graphs in graph6 format and checked both colors on 4,079 unordered pairs. They reran the finite checks from a public checkout and compared alternative computations for the difficult exclusions. These are computational checks and AI reviews. The arguments have no formal proof certificate or external human referee report. The authors welcome earlier references, independent implementations and corrections.
