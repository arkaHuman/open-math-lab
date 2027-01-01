"""Finite checks for maxima.md. Exhaust finite identities, not asymptotics."""
from collections import defaultdict
from itertools import permutations
from math import comb

from check import deletions, insert, reduce_word


def verify(word):
    n = len(word)
    peak = word.index(n)
    patterns = {}
    ranks = [defaultdict(set) for _ in range(n+1)]
    uses_peak = set()
    occurrences = defaultdict(list)
    for mask in range(1 << n):
        s = tuple(i for i in range(n) if mask >> i & 1)
        p = reduce_word(tuple(word[i] for i in s))
        patterns[s] = p
        occurrences[p].append(s)
        if peak in s:
            uses_peak.add(p)
        for g in range(n+1):
            ranks[g][p].add(sum(i < g for i in s))
    old = set(occurrences)
    size = len(old)
    loss = size - len(uses_peak)
    excess = [sum(len(z)-1 for z in row.values()) for row in ranks]

    # Only one new family can survive insertion beside the maximum.
    for direction in (0, 1):
        expanded = deletions(insert(word, peak + direction))
        images = {insert(p, p.index(len(p)) + direction) for p in uses_peak}
        assert expanded == old | images and len(images) == len(uses_peak)
        duplicate = {p for p in old if len(p) >= 2 and
                     p.index(len(p)) == p.index(len(p)-1) + 2*direction - 1}
        assert len(duplicate - images) <= loss
        assert len(duplicate) <= 2*size - len(expanded)

    # Force a specified peak by editing only an initial set of largest labels.
    forced = 0
    for j in range(1, n):
        top = [i for i, a in enumerate(word) if a >= n-j]
        radius = max(abs(i-peak) for i in top)
        target = word.index(n-j)
        if abs(target-peak) != radius:
            continue
        forced += 1
        fibers = defaultdict(set)
        for s in patterns:
            edited = tuple(sorted([i for i in s if i not in top] + [target]))
            fibers[patterns[edited]].add(patterns[s])
        bound = 2**(j+1) * sum(comb(4*radius+1, k) for k in range(j+2))
        assert max(map(len, fibers.values())) <= bound
        for g in range(min(peak, target)+1, max(peak, target)+1):
            assert all(len(ranks[g][p]) >= 2 for p in set(fibers) & uses_peak)
            assert len(fibers) <= loss + excess[g]

    # If the parent has one rank at the other cut, both masks agree there.
    charges = 0
    for g, row in enumerate(ranks):
        for h in range(n+1):
            ambiguous = 0
            for p, values in row.items():
                for j in values:
                    q = insert(p, j)
                    if q not in uses_peak:
                        continue
                    charges += 1
                    if len(ranks[h][p]) > 1:
                        ambiguous += 1
                    else:
                        t = next(s for s in occurrences[q] if peak in s)
                        u = tuple(i for i in t if i != peak)
                        assert patterns[u] == p
                        assert sum(i < peak for i in u) == j
                        assert {sum(i < h for i in u)} == ranks[h][p]
            assert ambiguous <= 2*(abs(h-g)+1)*excess[h]
    return forced, charges


if __name__ == "__main__":
    cases = edits = transfers = 0
    for n in range(1, 7):
        for word in permutations(range(1, n+1)):
            a, b = verify(word)
            cases += 1
            edits += a
            transfers += b
    print(cases, "permutations,", 2*cases, "insertions beside maximum")
    print(edits, "outermost-label edits,", transfers, "overlap transfers")
