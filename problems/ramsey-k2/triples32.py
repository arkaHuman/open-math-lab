"""Lift order-three quotients by first moments over F_3. Read output of triples32.cpp."""
from itertools import combinations, product
import sys


def pop(n):
    return bin(n).count("1")


def phase_candidates(M, P, loose):
    t = len(M)
    d = [sum(row)+pop(p) for row, p in zip(M, P)]
    # Shifts of origins normalize all tree edges to zero first moment.
    labels = list(range(t))
    edges = []
    pairs = list(combinations(range(t), 2))
    if loose:
        pairs.reverse()
    for i, j in pairs:
        if M[i][j] in (1, 2):
            if labels[i] == labels[j]:
                edges.append((i, j))
            else:
                labels = [labels[i] if x == labels[j] else x for x in labels]
    basis = {}
    tight = 0
    for i, j in combinations(range(t), 2):
        s = d[i]+d[j]
        red, blue = min(4, s-19), min(4, s-17)
        r = sum(x*y for x, y in zip(M[i], M[j]))+3*pop(P[i] & P[j])
        assert r <= 3*blue + (red-blue)*M[i][j]
        if r != 3*blue + (red-blue)*M[i][j]:
            continue
        tight += 1
        # Sum over h of h times the tight red codegree equations.
        row = [((i == u)*M[j][v] - (i == v)*M[j][u]
                - (j == u)*M[i][v] + (j == v)*M[i][u]
                - (red-blue)*((u, v) == (i, j))) % 3 for u, v in edges]
        for k, _ in enumerate(edges):
            if row[k] == 0:
                continue
            if k not in basis:
                basis[k] = [x*row[k] % 3 for x in row]
                break
            row = [(x-row[k]*y) % 3 for x, y in zip(row, basis[k])]
    free = [k for k in range(len(edges)) if k not in basis]
    assert (len(edges), tight, len(basis), len(free)) == (27, 32, 22, 5)
    for assignment in product(range(3), repeat=len(free)):
        z = [0]*len(edges)
        for k, value in zip(free, assignment):
            z[k] = value
        for k in sorted(basis, reverse=True):
            z[k] = -sum(a*b for a, b in zip(z, basis[k])) % 3
        T = [[0]*t for _ in range(t)]
        for (u, v), x in zip(edges, z):
            T[u][v] = x
            T[v][u] = -x % 3
        yield T


def check(F, M, P, T):
    # Construct all 32 neighborhoods, with the fixed vertices first.
    f = len(F)
    g = F[:]
    for i, row in enumerate(M):
        for a in range(3):
            mask = P[i]
            for u in range(f):
                if (mask >> u) & 1:
                    g[u] |= 1 << len(g)
            for j, m in enumerate(row):
                for h in range(3):
                    if [False, h == T[i][j], h != (-T[i][j]) % 3, True][m]:
                        mask |= 1 << (f + 3*j + (a+h) % 3)
            g.append(mask)
    assert len(g) == 32
    assert all((x >> i) & 1 == 0 for i, x in enumerate(g))
    b = [((1 << 32)-1) ^ x ^ (1 << i) for i, x in enumerate(g)]
    for i, j in combinations(range(32), 2):
        if pop(g[i] & g[j]) > 4 or pop(b[i] & b[j]) > 13:
            return False
    assert all((g[i] >> j) & 1 == (g[j] >> i) & 1 for i, j in combinations(range(32), 2))
    print("valid graph", g)
    return True


def main():
    loose = sys.argv[1:] == ["--loose"]
    if len(sys.argv) > 1 and not loose:
        raise SystemExit("usage: triples32.py [--loose]")
    tried = found = count = 0
    for line in sys.stdin:
        if line.strip() != "surviving matrix":
            continue
        F = list(map(int, next(sys.stdin).split()))
        M, P = [], []
        for _ in range((32-len(F))//3):
            p, row = next(sys.stdin).split()
            M.append(list(map(int, row)))
            P.append(int(p))
        count += 1
        for T in phase_candidates(M, P, loose):
            tried += 1
            found += check(F, M, P, T)
    print("matrices", count, "tried", tried, "valid", found)
    expected = 1080 if loose else 10
    assert (count, tried, found) == (expected, 243*expected, 0)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
