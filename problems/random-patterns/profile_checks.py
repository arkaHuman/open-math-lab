"""Finite checks for sections 1, 2 and 4 of profile.md. Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, perm


def require(condition):
    if not condition:
        raise ValueError("Finite identity failed")


def swap_checks():
    # Relabel columns so u=0, v=1. Try every ordered pair of rows, since
    # swapping rows i,j reverses which constraint is imposed first.
    total = 0
    for n in range(2, 8):
        for i, j in permutations(range(n), 2):
            codes = set()
            for original in permutations(range(n)):
                row = list(original)
                a = row.index(0)
                row[i], row[a] = row[a], row[i]
                b = row.index(1)
                row[j], row[b] = row[b], row[j]
                require(b != i and row[i] == 0 and row[j] == 1)
                codes.add((tuple(row), a, b))
                for t in range(n):
                    if original[t] != row[t]:
                        require(t in (i, j, a, b))
                        require(t in (i, j) or original[t] in (0, 1))
                total += 1
            require(len(codes) == n*(n-1)*factorial(n-2))
    print("Two-swap codes and touched positions:", total)


def prefix_checks():
    # Given a fixed prefix of 2a points, any subset that includes the
    # designated upper corner can exchange it for the outside point.
    # Test this stronger property in lieu of enumerating all label orders.
    checks = 0
    for n in range(3, 8):
        for p in permutations(range(n)):
            for tail in range(n):
                # All remaining points constitute the block of earlier points.
                # It need not have even size for this deterministic check.
                if tail + 1 == n or p[tail] == n-1:
                    continue
                top = tail+1
                if p[top] != p[tail]+1:
                    continue
                rest = set(range(n)) - {top,tail}
                for k in range(n-1):
                    for picked in combinations(rest,k):
                        first, second = sorted(picked+(top,)), sorted(picked+(tail,))
                        require(second < first)
                        require(all((p[x]<p[top]) == (p[x]<p[tail]) for x in picked))
                        checks += 1
    print("Prefix substitutions with one outside point:", checks)


def mask_checks():
    total = 0
    for n in range(2, 13):
        for m in range(1, n):
            for h in range(n+1):
                dist = Counter(sum(i < h for i in mask)
                               for mask in combinations(range(n),m))
                moment = Fraction()
                for s, ways in dist.items():
                    prob = Fraction(ways, comb(n,m))
                    require(prob == Fraction(comb(h,s)*perm(m,s)*perm(n-m,h-s),perm(n,h)))
                    moment += 2**s * prob
                    total += 1
                require(moment <= (1+Fraction(m,n))**h)
    print("Hypergeometric weights and exponential moment:", total)


if __name__ == "__main__":
    swap_checks()
    prefix_checks()
    mask_checks()
