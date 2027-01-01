"""Exact finite checks for the uniform-permutation pattern count note."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import comb, factorial, perm


def check_path_counts():
    checked = 0
    for n in range(1, 8):
        for m in range(1, n + 1):
            counts = Counter()
            for images in permutations(range(n), m):
                checked += 1
                roots = set(range(m)).difference(images)
                r = sum(x != y for x, y in enumerate(images))
                t = len(roots)
                if not r:
                    continue
                steps = 0
                for x in roots:
                    while x < m:
                        steps += 1
                        x = images[x]
                if steps == r:
                    counts[r, t] += 1
            for r in range(1, m + 1):
                for t in range(1, r + 1):
                    expected = perm(m,r) * perm(n-m,t) * comb(r-1,t-1) // factorial(t)
                    assert expected == counts[r,t]
    return checked


def partitions(n, smallest=2):
    yield ()
    for x in range(smallest, n+1):
        for rest in partitions(n-x, x):
            yield (x,) + rest


def check_order_code():
    types = valid = 0
    for n in range(2, 9):
        for sizes in partitions(n):
            if not sizes:
                continue
            types += 1
            anchors = set(range(n - sum(sizes)))
            paths = []
            base = len(anchors)
            for x in sizes:
                paths.append(tuple(range(base, base+x)))
                base += x
            edges = {x:x for x in anchors}
            for path in paths:
                edges.update(zip(path, path[1:]))
            codes = set()
            for order in permutations(range(n)):
                if [edges[x] for x in order if x in edges] != [x for x in order if x in edges.values()]:
                    continue
                valid += 1
                tags = {}
                orientation = []
                for path in paths:
                    forward = order.index(path[0]) < order.index(path[-1])
                    orientation.append(forward)
                    if not forward:
                        path = path[::-1]
                    tags[path[0]] = 0
                    for x in path[1:]:
                        tags[x] = 1 if forward else 2
                skeleton = tuple(x for x in order if x in anchors or not tags[x])
                letters = tuple(tags[x] for x in order if x not in anchors)
                key = tuple(orientation), skeleton, letters
                assert key not in codes, (paths, anchors, order, key)
                codes.add(key)
            assert len(codes) <= 2**len(paths)*3**sum(sizes)*factorial(len(anchors)+len(paths))
    return types,valid


def check_designation():
    total = obstructed = 0
    for n in range(1,7):
        for p in permutations(range(n)):
            groups = defaultdict(list)
            for m in range(n+1):
                for s in combinations(range(n), m):
                    groups[tuple(sorted(range(m), key=lambda j:p[s[j]]))].append(s)
            for radius in range(1,n+1):
                blocks = []
                mask = set()
                okay = True
                for i,j in combinations(range(n), 2):
                    lo,hi = sorted((p[i], p[j]))
                    if max(j-i, hi-lo) > radius:
                        continue
                    b = {x for x in range(n) if i <= x <= j or lo <= p[x] <= hi}
                    if b & mask:
                        okay = False
                        break
                    blocks.append((i,j,b))
                    mask.update(b)
                if not okay:
                    continue
                for i,j,b in blocks:
                    assert len(b)==abs(i-j)+abs(p[i]-p[j])
                for occurrences in groups.values():
                    for s in occurrences:
                        if any(max(abs(x-y),abs(p[x]-p[y])) > radius
                               for t in occurrences for x,y in zip(s,t)):
                            continue
                        total += 1
                        forbidden = any(set(s)&b == {j} for i,j,b in blocks)
                        available = sum(set(s)&b in ({i},{j}) for i,j,b in blocks)
                        assert len(occurrences) == 2**available
                        obstructed += forbidden
                        assert forbidden == (s != occurrences[0])
    return total,obstructed


if __name__ == '__main__':
    print("Injections",check_path_counts())
    print("Map types and compatible linear orders",check_order_code())
    print("Eligible masks with radii and forbidden masks",check_designation())
