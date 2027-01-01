"""Finite checks in order29.md. The single 29-cycle also uses sums.cpp."""
from itertools import combinations
from math import gcd

from row12 import blocks, check


def partitions(n, least=2):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for tail in partitions(n-k, k):
            yield (k,) + tail


def profiles(t, sizes):
    # x ones per row in a t by q block, so t*x/q ones per column.
    def extend(j, remaining, moment):
        if j == len(sizes):
            if remaining == moment == 0:
                yield ()
            return
        q = sizes[j]
        for x in range(0, min(q, remaining)+1, q//gcd(t, q)):
            cost = t*x*x//q
            if cost > moment:
                break
            for rest in extend(j+1, remaining-x, moment-cost):
                yield (x,) + rest
    return extend(0, 11, 5+4*t)


def correlations(q, k):
    # Independent rotations within each column cycle do not change this vector.
    for others in combinations(range(1, q), k-1):
        S = {0, *others}
        yield tuple(sum((x+h) % q in S for x in S) for h in range(1, 10))


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    # Color 2 in alejandrozarco/ramsey-cells, k2-rows-12-15, n28_semireg7.
    check(5, 12, 28, blocks(7, [50901698, 7361063, 21955012, 190062744]))
    candidates = [L for L in partitions(29) if len(L) % 2 and
                  all(next(profiles(t, L), None) is not None for t in set(L))]
    print('Surviving partitions:', candidates)
    A = (2, 3, 3, 3, 6, 6, 6)
    B = (2, 9, 18)
    C = (4, 5, 20)
    assert candidates == [A, B, C, (29,)]
    assert list(profiles(4, C)) == [(1, 0, 10)]
    assert list(profiles(18, B)) == [(1, 4, 6)]
    target = (3,) + (4,)*8
    needed = {tuple(v-u-w for v, u, w in zip(target, a, b))
              for a in correlations(2, 1) for b in correlations(9, 4)}
    assert all(c not in needed for c in correlations(18, 6))
    print('No 18-cycle row has the required shift counts.')
    assert list(profiles(2, A)) == [(2, 0, 0, 0, 3, 3, 3)]
    assert all(min(r[4:]) >= 2 for r in profiles(3, A))
    six = {tuple(sorted(row[1:4]) + sorted(row[4:])) for row in profiles(6, A)
           if row[0] == 1 and min(row[1:4]) >= 1}
    assert six == {(1, 1, 2, 1, 2, 3)}
    print('Six-cycle row counts into triples and sextuples:', sorted(six))


if __name__ == '__main__':
    main()
