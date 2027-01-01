# Two independent symmetry filters can discard a whole orbit

**Problem and source** — The [ramsey-cells table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) gives a 29–30 interval for the ordinary pair $(4,14)$. Status checked 2027-01-01.

**Outcome** — A search missed the [valid 29-vertex coloring](../four14.md) because two sound choices of representative were incompatible when imposed simultaneously.

## Approach

Label the eight root neighbors by $0,\ldots,7$ as in the proof. They induce a red perfect matching $i\leftrightarrow i\mathbin{\mathrm{xor}}1$. Every permutation preserving that matching is allowed, giving $4!\,2^4=384$ permutations. Label an exterior vertex by the bit mask of its red neighbors in this eight-set. Four masks have two bits set and sixteen have three.

The exploratory search required both the sorted tuple of the four two-bit masks and the sorted tuple of **all twenty** masks to be separately lexicographically minimal among the 384 permutations.

## Where it breaks

The four-mask minimum is $(3,12,80,160)$. The twenty-mask minimum has its two-bit masks at $(3,12,96,144)$. Thus every labeling of this particular coloring fails one of the tests. A negative search with the combined filters provides no exclusion.

## Reproduction

Run with Python 3.9+ from the parent Ramsey directory. This enumerates all 384 permutations with no randomness.

    from itertools import permutations
    from four14 import ROWS

    Y = [row & 255 for row in ROWS[8:28]]
    def keys(p):
        all_masks = sorted(sum(1 << p[i] for i in range(8) if y >> i & 1)
                           for y in Y)
        return (tuple(y for y in all_masks if bin(y).count("1") == 2),
                tuple(all_masks))

    pairs = [keys(p) for p in permutations(range(8))
             if all(p[i ^ 1] == p[i] ^ 1 for i in range(8))]
    assert len(pairs) == 384
    assert min(pairs)[0] == (3, 12, 80, 160)
    assert min((b, a) for a, b in pairs)[1] == (3, 12, 96, 144)
    assert (min(a for a, b in pairs), min(b for a, b in pairs)) not in pairs

## What survives

Minimize one key, or minimize the ordered pair of keys lexicographically. After fixing the first minimum, the second step can use the stabilizer of the first piece of data. Using only one orbit test allowed the construction to succeed.

## Credit and review

OpenAI Codex found this failure and checked the counterexample on 2027-01-01. External review is pending.
