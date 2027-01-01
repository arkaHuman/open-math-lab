"""Independent arithmetic checks for review29.md. Python 3.9+, standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path
from sys import argv


def count_wedges(n, red, expected):
    """Count paths of length two by center, then check all possible endpoints."""
    pairs = set(combinations(range(n), 2))
    assert red <= pairs
    maxima = []
    for edges in (red, pairs - red):
        common = Counter()
        for w in range(n):
            neighbors = sorted(u + v - w for u, v in edges if w in (u, v))
            common.update(combinations(neighbors, 2))
        assert set(common) <= pairs
        maxima.append(max(common.values()))
    assert tuple(maxima) == expected
    print(n, "vertices,", len(red), "red edges,", len(pairs), "pairs, maxima", *maxima)


def certificates():
    # Upper triangle of difference sets for the four orbits, read from
    # color 2 in alejandrozarco's witness. Orbit coordinates are zero-based.
    sets = ((1, 6), (0, 2, 5, 6), (1, 5), (3, 4),
            (2, 5), (0, 6), (0, 1), (2, 3, 4, 5), (1, 3), (1, 3, 4, 6))
    red = set()
    for (i, j), offsets in zip(((i, j) for i in range(4) for j in range(i, 4)), sets):
        for x, d in product(range(7), offsets):
            red.add(tuple(sorted((7*i + x, 7*j + (x+d) % 7))))
    if len(argv) > 1:
        lines = Path(argv[1]).read_text(encoding='utf-8').splitlines()
        entries = [tuple(map(int, r.split())) for r in lines if r and not r.startswith('#')]
        assert sorted(entries) == [(u+1, v+1, 1 + int((u, v) in red))
                                   for u, v in combinations(range(28), 2)]
    count_wedges(28, red, (4, 11))
    sums = {0, 1, 2, 3, 4, 6, 9, 12, 16, 17, 21, 28, 30}
    for points, cap in [(sums, 5), (set(range(34))-sums, 13)]:
        differences = Counter((x-y) % 34 for x in points for y in points if x != y)
        assert max(differences.values()) == cap
    red = {tuple(sorted((u, (s-u) % 34))) for s in sums for u in range(34)
           if 2*u % 34 != s}
    count_wedges(34, red, (5, 13))


def degrees():
    for n, a, b, center, slack in ((29, 4, 11, 11, 2), (35, 5, 13, 13, 1)):
        for d in range(n):
            x = d-center
            S = a*(n-1-d)+b*d-d*(n-1-d)
            assert S == slack + x*x + (x if n == 29 else 0)
            if n == 29:
                assert d+(11-d)**2 == 9+S
            else:
                assert d+(13-d)**2+(13-d) == 12+S
        for cap, p, bound, outside in (
                [(4, 10, 7, 5), (11, 17, 5, 12)] if n == 29 else
                [(5, 12, 9, 10), (13, 20, 6, 18)]):
            other = (a+b)-cap
            # Interchange colors for the second tuple.
            k = (n+cap-other)//2
            for d in range(k+1, n):
                S = cap*(n-1-d)+other*d-d*(n-1-d)
                assert d-S//(d+k+1-(n+cap-other)) >= p
                if d >= k+2:
                    cost = d+(k-1 if n == 29 else k) - (n+cap-other)
                    assert cost > 0 and d-S//cost >= outside
            assert max(r for r in range(1, n+1)
                       if r*p*p <= (n-r)*(p+(r-1)*cap)) == bound
    assert 5*289 > 23*(17+4*11)
    assert all(x*x > 24*(x+220) for x in range(86, 96))
    print("Degree and packing inequalities passed")


def partitions():
    # Build unordered partitions by adding parts of a given size in one pass.
    table = [[] for _ in range(30)]
    table[0] = [()]
    for q in range(2, 30):
        for total in range(q, 30):
            table[total].extend(t + (q,) for t in table[total-q])
    return [t for t in table[29] if len(t) % 2]


@lru_cache(None)
def choices(t, q):
    return [(x, t*x*x//q) for x in range(q+1) if t*x % q == 0]


def feasible(t, sizes):
    accum = {(0, 0)}
    for q in sizes:
        accum = {(x+a, y+b) for x, y in accum for a, b in choices(t, q)
                 if x+a <= 11 and y+b <= 5+4*t}
    return (11, 5+4*t) in accum


def patterns(t, sizes):
    for pairs in product(*(choices(t, q) for q in sizes)):
        x, y = zip(*pairs)
        if sum(x) == 11 and sum(y) == 5+4*t:
            yield x


def profiles():
    parts = partitions()
    assert len(parts) == len(set(parts)) == 424
    A, B, C = (2, 3, 3, 3, 6, 6, 6), (2, 9, 18), (4, 5, 20)
    good = [p for p in parts if all(feasible(t, p) for t in p)]
    assert sorted(good) == [A, B, C, (29,)]
    assert list(patterns(4, C)) == [(1, 0, 10)]
    assert list(patterns(18, B)) == [(1, 4, 6)]
    assert list(patterns(2, A)) == [(2, 0, 0, 0, 3, 3, 3)]
    third = list(patterns(3, A))
    assert third and min(min(row[4:]) for row in third) >= 2
    six = {(tuple(sorted(row[1:4])), tuple(sorted(row[4:]))) for row in patterns(6, A)
           if row[0] == 1 and min(row[1:4]) >= 1}
    assert six == {((1, 1, 2), (1, 2, 3))}
    print("Odd partitions:", len(parts), "survivors:", sorted(good))


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def cycle29():
    p, q = 19489, 514229
    X, Y = (5928, 13568), (135037, 379199)
    for r, roots in ((p, X), (q, Y)):
        assert prime(r) and prod(roots) % r == 1 and sum(roots) % r == 7
        assert all(z != 1 and pow(z, 29, r) == 1 for z in roots)

    def residues(indices, x, y):
        states = [(0, 0, 0)]
        for i in indices:
            u, v = pow(x, i, p), pow(y, i, q)
            states += [(k+1, (a+u) % p, (b+v) % q) for k, a, b in states]
        return states

    for x, y in product(X, Y):
        left = set(residues(range(14), x, y))
        right = residues(range(14, 29), x, y)
        assert all((11-k, -a % p, -b % q) not in left for k, a, b in right)
    print("29-cycle: no root pair admits an 11-subset")


def cycle18():
    def overlaps(S, n, h):
        return sum((u+h) % n in S for u in S)
    diffs = (0, -1, 1, -1)
    survivors = [T for T in combinations(range(9), 3)
                 if all((overlaps(T, 9, h)+3-diffs[h-1]) % 2 == 0 for h in range(1, 5))]
    assert len(survivors) == 9
    assert all(any({(x+j) % 9 for x in T} == {0, 1, 5} for j in range(9))
               for T in survivors)
    for signs in product((0, 9), repeat=6):
        S = {x + y for x, y in zip((2, 3, 4, 6, 7, 8), signs)}
        assert any(overlaps(S, 18, h)-overlaps(S, 18, h+9) != diffs[h-1]
                   for h in range(1, 5))
    print("18-cycle: 9 possible missing triples, one rotation class, 64 lifts excluded")


def nonsquare_norms():
    witnesses = []
    for m in range(1, 35):
        for p in range(2*m+1, 1104, m):
            if not prime(p):
                continue
            z = next(x for x in range(1, p) if pow(x, m, p) == 1
                     and all(pow(x, j, p) != 1 for j in range(1, m)))
            units = [j for j in range(1, m+1) if gcd(m, j) == 1]
            pairs = {(pow(z, j, p)+pow(z, -j, p)) % p for j in units}
            assert len(pairs) == (1 if m <= 2 else len(units)//2)
            norm = prod(37-4*a for a in pairs) % p
            if all(j*j % p != norm for j in range(p)):
                witnesses.append(p)
                break
    assert len(witnesses) == 34
    print("35 vertices: nonsquare residues for orders 1..34 modulo", *witnesses)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    certificates()
    degrees()
    profiles()
    cycle29()
    cycle18()
    nonsquare_norms()
