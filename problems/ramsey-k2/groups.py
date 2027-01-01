"""Index-two extensions of abelian groups of order eight or nine.
Output a representative multiplication table for each isomorphism class found.
"""
from itertools import permutations, product


def abelian(sizes):
    v = list(product(*(range(m) for m in sizes)))
    return [[v.index(tuple((a+b) % m for a, b, m in zip(x, y, sizes)))
             for y in v] for x in v]


def extend(A):
    # Normal form x s^i, with s x s^{-1} = f(x) and s^2 = c.
    n = len(A)
    for tail in permutations(range(1, n)):
        f = (0,) + tail
        if not all(f[f[x]] == x for x in range(n)):
            continue
        if not all(f[A[x][y]] == A[f[x]][f[y]]
                   for x in range(n) for y in range(n)):
            continue
        for c in range(n):
            if f[c] != c:
                continue
            def mul(u, v):
                i, x = divmod(u, n)
                j, y = divmod(v, n)
                z = A[x][f[y] if i else y]
                return (i ^ j)*n + (A[z][c] if i and j else z)
            yield [[mul(u, v) for v in range(2*n)] for u in range(2*n)]


def labels(G):
    # Element order and centralizer size are preserved by isomorphisms.
    def label(x):
        y, d = x, 1
        while y:
            y, d = G[y][x], d+1
        return d, sum(G[x][y] == G[y][x] for y in range(len(G)))
    return list(map(label, range(len(G))))


def same(G, a, H, b):
    if sorted(a) != sorted(b):
        return False
    def step(p):
        if len(p) == len(G):
            return all(p[G[x][y]] == H[p[x]][p[y]] for x in p for y in p)
        x = next(v for v in range(len(G)) if v not in p)
        for y in range(len(H)):
            if y in p.values() or a[x] != b[y]:
                continue
            q, todo = p.copy(), [(x, y)]
            while todo:
                u, v = todo.pop()
                if u in q:
                    if q[u] != v:
                        break
                    continue
                if v in q.values() or a[u] != b[v]:
                    break
                q[u] = v
                for i, j in q.items():
                    todo.extend(((G[i][u], H[j][v]), (G[u][i], H[v][j])))
            else:
                if step(q):
                    return True
        return False
    return step({0: 0})


if __name__ == "__main__":
    for shapes in ([(8,), (4, 2), (2, 2, 2)], [(9,), (3, 3)]):
        reps = []
        for shape in shapes:
            for G in extend(abelian(shape)):
                a = labels(G)
                if not any(same(G, a, H, b) for H, b in reps):
                    reps.append((G, a))
                    print(len(G), *(z for row in G for z in row))
