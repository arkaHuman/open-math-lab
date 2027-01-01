"""Generate candidate block sizes for all order-nine actions at 33."""
from itertools import permutations, product
from math import gcd
import sys


def options(i, sizes, kernel):
    ranges = [(0, q) if kernel[i]*kernel[j] and kernel[i] != kernel[j] else
              range(0, q if i == j else q+1, 2 if i == j else q//gcd(q, sizes[i]))
              for j, q in enumerate(sizes)]
    for x in product(*ranges):
        if not 9 <= sum(x) <= 13:
            continue
        if sum(c*(c*sizes[i]//q-1) for c, q in zip(x, sizes)) > 4*(sizes[i]-1):
            continue
        y = tuple(q-c-int(i == j) for j, (c, q) in enumerate(zip(x, sizes)))
        if sum(c*(c*sizes[i]//q-1) for c, q in zip(y, sizes)) > 14*(sizes[i]-1):
            continue
        yield x, y


def compatible(i, j, sizes, x, y, u, v):
    if x[j]*sizes[i] != u[i]*sizes[j]:
        return False
    if sum(a*b*sizes[i]//q for a, b, q in zip(x, u, sizes)) > 4*sizes[i]:
        return False
    return sum(a*b*sizes[i]//q for a, b, q in zip(y, v, sizes)) <= 14*sizes[i]


def quotients(sizes, kernel=None):
    kernel = kernel or [0]*len(sizes)
    rows = [list(options(i, sizes, kernel)) for i in range(len(sizes))]

    def dfs(previous):
        i = len(previous)
        if i == len(sizes):
            yield tuple(x for x, y in previous)
            return
        for x, y in rows[i]:
            if all(compatible(i, j, sizes, x, y, u, v) for j, (u, v) in enumerate(previous)):
                yield from dfs(previous+[(x, y)])
    yield from dfs([])


def block(K, order):
    return tuple(tuple(K[i][j] for j in order) for i in order)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert not list(quotients((1, 1, 1, 3, 9, 9, 9)))
    matrices = list(quotients((3, 3, 9, 9, 9)))
    assert len(matrices) == 336
    reps = {min(block(K, a+b) for a in permutations(range(2))
                for b in permutations(range(2, 5))) for K in matrices}
    assert len(reps) == 47
    print("0 quotients for 1+1+1+3+9+9+9. 336 for 3+3+9+9+9, 47 classes.", file=sys.stderr)
    print(len(reps))
    for K in sorted(reps):
        for row in block(K, (2, 3, 4, 0, 1)):
            print(*row)

    assert not list(quotients((1,)*3 + (3,)*4 + (9,)*2, (0,0,0,1,1,2,2,0,0)))
    mixed = list(quotients((3,)*5 + (9,)*2, (1,1,2,2,2,0,0)))
    assert len(mixed) == 540
    reps = {min(block(K, a+b+c) for a in permutations(range(2))
                for b in permutations(range(2, 5)) for c in permutations(range(5, 7)))
            for K in mixed}
    assert len(reps) == 55
    print("0 quotients for 1+1+1+3+3+3+3+9+9. 540 for 3+3+3+3+3+9+9,",
          len(reps), "classes.", file=sys.stderr)
    print(len(reps))
    for K in sorted(reps):
        for row in block(K, (5, 6, 0, 1, 2, 3, 4)):
            print(*row)


if __name__ == '__main__':
    main()
