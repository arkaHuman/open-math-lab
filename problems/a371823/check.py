"""Exact finite regressions for the arguments in README.md. Python 3.9+."""
from itertools import combinations, permutations
from math import comb, factorial


def reduce_word(s):
    rank = {x: i for i, x in enumerate(sorted(s), 1)}
    return tuple(rank[x] for x in s)


def deck(p):
    """One positional occurrence per distinct pattern, including the empty one."""
    reps = {}
    for r in range(len(p)+1):
        for pos in combinations(range(len(p)), r):
            reps.setdefault(reduce_word(tuple(p[i] for i in pos)), pos)
    return reps


def deletions(p):
    """A separate computation via all sequences of single deletions."""
    layer = {p}
    result = set()
    while layer:
        result.update(layer)
        layer = {tuple(x - (x > v) for x in q if x != v)
                 for q in layer for v in q}
    return result


def insert(p, i):
    return p[:i] + (len(p)+1,) + p[i:]


def rotations(p):
    return {p[i:] + p[:i] for i in range(len(p))}


def gap_check(p, reps):
    n = len(p)
    size = len(reps)
    d = n.bit_length()
    marked = {q: set() for q in reps}
    for q in reps:
        if q:
            i = q.index(len(q))
            marked[q[:i]+q[i+1:]].add(i)
    assert sum(map(len, marked.values())) == size-1

    def binary(i):
        return format(i, '0' + str(d) + 'b')

    codes = []
    missed = [0]*(n+1)
    for q, pos in reps.items():
        j = marked[q]
        bounds = (-1,) + pos + (n,)
        outside = set(range(n))
        gaps = []
        for i in sorted(j):
            start, end = bounds[i]+1, bounds[i+1]
            gaps.append((start, end))
            outside.difference_update(range(start, end))
        code = binary(len(j)) + ''.join(binary(a)+binary(b) for a,b in gaps)
        code += ''.join(str(int(i in pos)) for i in sorted(outside))
        codes.append(code)
        for g in range(n+1):
            peak = insert(q, sum(i < g for i in pos))
            collision = peak in reps
            assert collision == any(a <= g <= b for a,b in gaps)
            missed[g] += collision

    codes.sort()
    assert all(not b.startswith(a) for a,b in zip(codes,codes[1:]))
    assert sum(map(len,codes)) == size*(n+d)+(2*d+1)*(size-1)-sum(missed)
    # Integer equivalents of the two bounds on the sum of missed gaps.
    assert sum(missed) <= (n+1)*size-sum(map(len,reps.values()))-1
    assert size**size <= 2**sum(map(len,codes))
    if n <= 5:
        for g,count in enumerate(missed):
            direct = deletions(insert(p,g))
            assert len(direct) >= 2*size-count
    return n+1


def close_check(p, reps, k):
    n = len(p)
    bad = set()
    disjoint = []
    used = set()
    for i,x in enumerate(p):
        choices = [j for j,y in enumerate(p)
                   if i != j and abs(i-j) <= k and abs(x-y) <= k]
        if not choices:
            continue
        bad.add(i)
        j = choices[0]
        block = {h for h,z in enumerate(p)
                 if min(i,j) <= h <= max(i,j) or min(x,p[j]) <= z <= max(x,p[j])}
        assert len(block) <= 2*k
        if not block & used:
            disjoint.append((i,j,block))
            used |= block
    assert len(bad) <= 2*k*(4*k+1)*len(disjoint)
    avoid = set()
    for removed in combinations(set(range(n))-bad,k):
        q = reduce_word(tuple(y for i,y in enumerate(p) if i not in removed))
        assert q not in avoid
        avoid.add(q)
    assert len(avoid) == comb(n-len(bad),k)
    upper = 2**(n-len(used))
    for i,j,block in disjoint:
        upper *= 2**len(block)-1
    assert len(reps) <= upper


def greedy(seed):
    rows = [(1,), (1,2), seed]
    sizes = [len(deck(p)) for p in rows]
    for n in range(4,11):
        old = rows[-1]
        candidates = set().union(*(rotations(insert(old,i)) for i in range(n)))
        score = {p: len(deck(p)) for p in candidates}
        p = min(candidates, key=lambda q: (-score[q],q))
        assert len(deletions(p)) == score[p]
        for m,q in enumerate(rows,1):
            cut = tuple(x for x in p if x <= m)
            assert cut in rotations(q)
            if m >= 4:
                assert len(deck(cut)) <= sizes[m-1]
        rows.append(p)
        sizes.append(score[p])
    # An insertion beside the old maximum, without requiring optimality.
    for p,size in zip(rows[2:],sizes[2:]):
        q = insert(p,p.index(max(p))+1)
        ds = deck(q)
        assert len(ds) >= size
        n = len(q)
        assert sum(len(z)==n-2 for z in ds) <= comb(n,2)-(n-2)
    assert sizes == [2,3,5,9,16,29,56,110,222,453]
    two = [sum(len(q)==n-2 for q in deck(p))
           for n,p in enumerate(rows,1) if n>=7]
    assert two == [comb(n,2) for n in range(7,11)]
    if seed == (3,1,2):
        assert rows[3] == (3,1,4,2)
        assert rows[-1] == (7,2,10,5,8,3,6,1,9,4)
    print("Seed",seed,"D",sizes,"two deletions",two)


if __name__ == "__main__":
    tested = gaps = 0
    for n in range(1,8):
        for p in permutations(range(1,n+1)):
            reps = deck(p)
            gaps += gap_check(p,reps)
            for k in range(1,min(n,3)+1):
                close_check(p,reps,k)
            tested += 1
    assert tested == sum(factorial(n) for n in range(1,8))
    print("Permutations",tested,"gaps",gaps)
    greedy((3,1,2))
    greedy((1,3,2))
