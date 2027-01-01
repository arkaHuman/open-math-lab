"""Test the cut identity for all small labeled graphs and check the two orders."""
from itertools import combinations


def identity(n):
    pairs = list(combinations(range(n), 2))
    # Root at vertex 0. Label symmetry covers all roots.
    checks = 0
    for graph in range(1 << len(pairs)):
        rows = [set() for _ in range(n)]
        for k, (x, y) in enumerate(pairs):
            if graph >> k & 1:
                rows[x].add(y)
                rows[y].add(x)
        opposite = [set(range(n)) - row - {i} for i, row in enumerate(rows)]
        S, d = rows[0], len(rows[0])
        a = max(len(rows[i] & rows[j]) for i, j in pairs)
        b = max(len(opposite[i] & opposite[j]) for i, j in pairs)
        r = [len(S & row) for row in rows]
        X = sum(len(opposite[v]) for v in S)
        assert X == (n-2)*d-sum(r[1:])
        k, l = divmod(X,n-1)
        total = sum(len(opposite[v] & opposite[w]) for v in S for w in S if v != w)
        assert (n-1)*k*(k-1)+2*k*l <= total <= b*d*(d-1)
        for v in S:
            lhs = sum(len(opposite[v] & opposite[w]) for w in S-{v})
            rhs = (d-a-1)*len(opposite[v])-(d-1-r[v])+sum(a-r[z] for z in opposite[v])
            assert lhs == rhs <= b*(d-1)
            checks += 1
    return 1 << len(pairs), checks


def feasible(q, a, b, d, X):
    k, l = divmod(X, q)
    return (q-1)*d-q*a <= X and q*k*(k-1)+2*k*l <= b*d*(d-1)


def possible(q, a, b, d):
    return any(feasible(q,a,b,d,X) for X in range(d*(q-1)+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("Orders 2 to 6, labeled graphs and rooted incidences",
          [identity(n) for n in range(2,7)])
    for q,b in [(31,13),(32,14)]:
        degrees = [d for d in range(q+1)
                   if possible(q,4,b,d) and possible(q,b,4,q-d)]
        assert degrees == list(range(41-q,14))
        print("Starting red degrees at",q+1,degrees)
    assert [X for X in range(13*30+1) if feasible(31,4,13,13,X)] == [266]
    assert 13*31-266 < 13*11
    cases = [(13,4,13,21,4), (13,4,14,23,0), (23,14,4,13,9)]
    for d,a,b,h,r in cases:
        upper, lower = b*(d-1), (d-a-1)*h-(d-1-r)
        assert lower > upper
        print("First-color degree", d, "other-color counts", lower, ">", upper)
