"""Check exact local deficit polynomials on every permutation of sizes 1 through 7."""
from itertools import combinations, permutations
from math import comb


def support(p, k):
    n = len(p)
    inverse = [0] * n
    for i, x in enumerate(p):
        inverse[x] = i
    h = set()
    for i in range(n):
        for j in range(i + 1, min(n, i + k + 1)):
            lo, hi = sorted((p[i], p[j]))
            if hi - lo <= k:
                h.update(range(i, j + 1))
                h.update(inverse[lo:hi + 1])
    return sorted(h)


def coefficients(p, k):
    h = support(p, k)
    outside_left = {x: x - i for i, x in enumerate(h)}
    outside_below = {x: p[x] - i for i, x in enumerate(sorted(h, key=p.__getitem__))}
    def signature(deleted):
        keep = [x for x in h if x not in deleted]
        rank = {x:i for i,x in enumerate(sorted(keep, key=p.__getitem__))}
        return tuple((outside_left[x], outside_below[x], rank[x]) for x in keep)
    e = []
    for j in range(k + 1):
        signatures = {signature(block) for block in combinations(h, j)}
        e.append(comb(len(h), j) - len(signatures))
    return len(h), e


def brute(p, k):
    n = len(p)
    patterns = set()
    for a in combinations(p, n - k):
        patterns.add(tuple(x < y for x, y in combinations(a, 2)))
    return comb(n, k) - len(patterns)


def check(limit=7):
    count = tests = 0
    for n in range(1, limit + 1):
        for p in permutations(range(n)):
            count += 1
            a = sum(abs(x-y) == 1 for x,y in zip(p, p[1:]))
            truth = [brute(p, k) for k in range(min(3, n) + 1)]
            for k in range(1, len(truth)):
                h, e = coefficients(p, k)
                assert e[0] == 0 and e[1] == a
                for r in range(k + 1):
                    prediction = sum(e[j] * comb(n-h, r-j) for j in range(r+1))
                    assert truth[r] == prediction, (p,k,r,h,e,prediction,truth[r])
                    tests += 1
    print(count, "permutations,", tests, "deficit comparisons")


if __name__ == "__main__":
    check()
