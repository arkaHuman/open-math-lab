"""Check the symmetry obstruction for (5,15) on 33 vertices. See attempts/review29-symmetry.md."""
from itertools import combinations, product
from math import isqrt
from functools import lru_cache


def degree_bounds():
    possible = []
    for d in range(33):
        for h, a, b in [(d, 4, 14), (32-d, 14, 4)]:
            X = max(0, 31*h-32*a)
            if X*X > 32*(X + b*h*(h-1)):
                break
        else:
            possible.append(d)
    assert possible == [9, 10, 11, 12, 13]
    print("Possible red degrees:", possible)


def moving_cycles():
    possible = []
    for p in range(5, 34):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        for k in range(1, 33//p+1):
            f = 33-k*p
            if f > 15 or (f-k >= 2 and k*p > 14):
                continue
            if f > k and f-1 < 9:
                continue
            possible.append((p, k, f))
    assert possible == [(5, 6, 3), (11, 3, 0)]
    print("Remaining (prime, cycles, fixed):", possible)


# Cycle i has one red fixed neighbor, numbered i//2.
def quotient_rows(i):
    for x in product(range(6), repeat=6):
        if x[i] % 2 or not 8 <= sum(x) <= 12:
            continue
        y = tuple(5-int(t == i)-x[t] for t in range(6))
        if sum(a*(a-1) for a in x) > 12 or sum(a*(a-1) for a in y) > 48:
            continue
        yield x, y


def match_fixed(i, x, y, F):
    for a in range(3):
        r = x[2*a] + x[2*a+1] + F[a][i//2]
        b = sum(y) - y[2*a] - y[2*a+1]
        b += sum(1-F[a][t] for t in range(3) if t != a and t != i//2)
        if r > 4 or b > 14:
            return False
    return True


def match_pair(i, j, x, y, u, v):
    same = int(i//2 == j//2)
    return (x[j] == u[i] and sum(a*b for a, b in zip(x, u)) <= 5*(4-same)
            and sum(a*b for a, b in zip(y, v)) <= 5*(13-same))


def quotients(rows, edges):
    E = list(combinations(range(3), 2))[:edges]
    F = [[int(tuple(sorted((a, b))) in E) for b in range(3)] for a in range(3)]
    valid = [[(x, y) for x, y in rows[i] if match_fixed(i, x, y, F)] for i in range(6)]

    def extend(previous):
        i = len(previous)
        if i == 6:
            yield tuple(x for x, y in previous)
            return
        for x, y in valid[i]:
            if all(match_pair(i, j, x, y, u, v) for j, (u, v) in enumerate(previous)):
                yield from extend(previous + [(x, y)])
    yield from extend([])


def rotate(mask, shift):
    return ((mask << shift) | (mask >> (5-shift))) & 31


def negate(mask):
    return sum(1 << (-h % 5) for h in range(5) if (mask >> h) & 1)


@lru_cache(None)
def allowed(i, j, count):
    possibilities = []
    for mask in range(32):
        if bin(mask).count('1') != count:
            continue
        if i == j:
            if mask & 1 or mask != negate(mask):
                continue
        elif i == 0 and any(rotate(mask, h) < mask for h in range(1, 5)):
            continue
        possibilities.append(mask)
    return possibilities


OVERLAP = [[[bin(a & rotate(b, h)).count('1') for h in range(5)]
            for b in range(32)] for a in range(32)]


def lift(K, visits):
    degrees = [sum(row)+1 for row in K]

    def compatible(i, j, v, w):
        for h in range(int(i == j), 5):
            r = int(i//2 == j//2) + sum(OVERLAP[a][b][h] for a, b in zip(v, w))
            edge = (v[j] >> h) & 1
            blue = 31-degrees[i]-degrees[j]+r+2*edge
            if r > 4 or blue > 14:
                return False
        return True

    def search(previous):
        i = len(previous)
        visits[i] += 1
        if i == 6:
            raise AssertionError(("possible lift", K, previous))
        choices = [(negate(previous[j][i]),) if j < i else allowed(i, j, K[i][j])
                   for j in range(6)]
        for v in product(*choices):
            if compatible(i, i, v, v) and all(compatible(i, j, v, w)
                                            for j, w in enumerate(previous)):
                search(previous+[v])
    search([])


def main():
    degree_bounds()
    moving_cycles()
    rows = [list(quotient_rows(i)) for i in range(6)]
    for e in range(4):
        candidates = list(quotients(rows, e))
        assert len(candidates) == [0, 16, 8, 0][e]
        visits = [0]*7
        for K in candidates:
            lift(K, visits)
        print(e, "fixed red edges,", len(candidates), "quotients, prefix counts", visits)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
