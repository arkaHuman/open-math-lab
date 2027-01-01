"""Finite checks for adjacencies.md. Run from the lab root with Python 3.9+."""
from collections import defaultdict
from itertools import combinations, permutations
from math import factorial
from check import deletions, insert, reduce_word


def test(p):
    n = len(p)
    ranks = {g: defaultdict(set) for g in range(1,n)
             if abs(p[g-1]-p[g]) == 1}
    masks = {}
    for m in range(n+1):
        for pos in combinations(range(n),m):
            q = reduce_word(tuple(p[i] for i in pos))
            masks.setdefault(q,set()).add(pos)
            for g in ranks:
                ranks[g][q].add(sum(i<g for i in pos))
    size = len(masks)
    maximum = p.index(n)
    marked = sum(any(maximum in s for s in reps) for reps in masks.values())
    assert marked <= min(size,2**(n-1))
    for g in (maximum,maximum+1):
        assert len(deletions(insert(p,g))) <= size+marked
    for g,r in ranks.items():
        excess = sum(len(s)-1 for s in r.values())
        assert size <= 4*excess
        families = [set() for _ in range(3)]
        for q,reps in masks.items():
            for s in reps:
                families[int(g-1 in s)+int(g in s)].add(q)
        assert len(families[0]) <= 2*excess
        assert max(map(len,families[1:])) <= excess
        overlap = 0
        for q,possible in r.items():
            for j in possible:
                peak = insert(q,j)
                if peak not in masks:
                    continue
                overlap += 1
                for s in masks[peak]:
                    i = s[j]  # zero-based position of the peak
                    rank = sum(h<g and h!=i for h in s)
                    assert rank in possible
                    distance = sum(g<=h<i or i<h<g for h in s)
                    assert abs(rank-j) == distance
        assert len(deletions(insert(p,g))) == 2*size+excess-overlap
    return len(ranks)


if __name__ == "__main__":
    count = gaps = 0
    for n in range(2,8):
        for p in permutations(range(1,n+1)):
            gaps += test(p)
            count += 1
    assert count == sum(factorial(n) for n in range(2,8))
    print("Permutations",count,"adjacency gaps",gaps,"peak insertions",2*count)
