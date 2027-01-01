"""Independently count the pre-symmetry neighborhoods of a low vertex.

Usage: pipe the output of order27 --audit to this script. Python 3.9+.
"""
from itertools import combinations, permutations, product
from math import comb
import sys

V = range(7)
EDGES = tuple(combinations(V, 2))
DEG = tuple(bin(i).count("1") for i in range(128))


def require(ok, context):
    if not ok:
        raise ValueError(context)


def internal_graphs(g):
    """Decide all edges from i to higher-numbered labels in one step."""
    rows = [0] * 7
    capacity = [1 + (i < g) for i in V]

    def visit(i):
        if i == 7:
            yield tuple(rows)
            return
        free = [j for j in range(i+1, 7) if DEG[rows[j]] < capacity[j]]
        for n in range(1 + min(len(free), capacity[i]-DEG[rows[i]])):
            for chosen in combinations(free, n):
                for j in chosen:
                    rows[j] += 1 << i
                    rows[i] += 1 << j
                yield from visit(i+1)
                for j in chosen:
                    rows[j] -= 1 << i
                    rows[i] -= 1 << j
    yield from visit(0)


def before_symmetry(g):
    """For each A count its missing-pair graphs by inclusion-exclusion."""
    count = 0
    for a in internal_graphs(g):
        m = sum(DEG[row] for row in a) - 4 - g
        if m < 0:
            continue
        required = {i for i in V if DEG[a[i]] > (i < g)}
        forced = 0
        for i, j in EDGES:
            # At most one unit of slack after accounting for the root.
            cap = 1 - (int(i >= g and (a[i] >> j) & 1))
            room = cap - DEG[a[i] & a[j]]
            if room < 0:
                break
            if room == 0:
                forced += 1
                required.discard(i)
                required.discard(j)
        else:
            r = len(required)
            for empty in range(m//2 + 1):
                more = 2 + m - empty - forced
                if more >= 0:
                    count += sum((-1)**k * comb(r,k) *
                                 comb(comb(7-k,2)-forced,more)
                                 for k in range(r+1))
    return count


def check_representative(g, a, c):
    """Construct all 19 columns, then recount all relevant common neighbors."""
    for matrix in (a,c):
        require(len(matrix) == 7 and all(0 <= x < 128 for x in matrix), matrix)
        for i in V:
            require(not matrix[i] & (1 << i), (i,matrix))
        for i,j in EDGES:
            require((matrix[i] >> j) & 1 == (matrix[j] >> i) & 1, (i,j,matrix))
    nb = [{j for j in V if a[i] & (1 << j)} for i in V]
    cols = [{i,j} for i,j in EDGES if not c[i] & (1 << j)]
    for i in V:
        deg = 7 + (i < g)
        require(len(nb[i]) <= deg - 6, (i, a))
        singles = deg - 1 - len(nb[i]) - sum(i in col for col in cols)
        require(singles >= 0, (i, a, c))
        cols.extend([{i}] * singles)
    require(len(cols) <= 19, (a,c))
    for i,j in EDGES:
        common = 1 + len(nb[i] & nb[j]) + sum({i,j} <= col for col in cols)
        require(common <= 2 - (i >= g and j >= g and j in nb[i]), (i,j,a,c))


def orbit(g, a, c):
    """Relabel both graphs together. No sequential minimum filters."""
    labels = product(permutations(range(g)), permutations(range(g,7)))
    result = set()
    for left,right in labels:
        p = left + right
        edges = tuple(((a[i] >> j) & 1) + 2*((c[i] >> j) & 1)
                      for i,j in combinations(p, 2))
        result.add(edges)
    return result


def main():
    groups = [[] for _ in range(8)]
    for line in sys.stdin:
        g, *raw = map(int,line.split())
        require(0 <= g <= 7 and len(raw) == 14, line)
        groups[g].append((raw[:7],raw[7:]))
    total = reps = 0
    for g, shapes in enumerate(groups):
        seen = set()
        covered = 0
        for a,c in shapes:
            check_representative(g, a, c)
            images = orbit(g,a,c)
            key = min(images)
            require(key not in seen, ("repeated orbit",g,a,c))
            seen.add(key)
            covered += len(images)
        wanted = before_symmetry(g)
        require(covered == wanted, ("coverage",g,covered,wanted))
        print(f"g={g} orbits={len(seen)} labeled={wanted}")
        total += wanted
        reps += len(seen)
    print(f"Total representatives={reps} labeled templates={total}")


if __name__ == "__main__":
    main()
