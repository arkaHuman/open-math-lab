"""Finite certificates for row12.md. Run with Python 3.9+ and assertions on."""
from itertools import combinations
from math import isqrt


def cyclic(n, values):
    """Red adjacency off the diagonal is membership of i+j mod n."""
    S = set(values)
    assert len(S) == len(values) and S <= set(range(n))
    return [[(i+j) % n in S for j in range(n)] for i in range(n)]


def blocks(m, masks):
    """Offset x in orbit i has the neighbors of vertex im translated by x."""
    n = len(masks)*m
    return [[(r >> (j*m+(y-x) % m)) & 1
             for j in range(len(masks)) for y in range(m)]
            for r in masks for x in range(m)]


def design31():
    sizes = ("0020111112", "0201111120", "2002111101", "0122111200",
             "1111013011", "1111130011", "1111301011", "1112000122",
             "1200111202", "2010111220")
    shifts = ("0000000000", "0000012000", "0000102000", "0000012000",
              "0020000020", "0202000000", "0111000010", "0000000000",
              "0000102000", "0000000000")

    def entry(u, v):
        if u == 30 or v == 30:
            return min(u, v) < 9 or u == v
        i, x = divmod(u, 3)
        j, y = divmod(v, 3)
        size = int(sizes[i][j])
        hit = (y-x) % 3 == int(shifts[i][j])
        return (False, hit, not hit, True)[size]

    rows = [[entry(i, j) for j in range(31)] for i in range(31)]
    assert all(sum(row) == 10 for row in rows)
    assert all(sum(a*b for a, b in zip(u, v)) == 3
               for u, v in combinations(rows, 2))
    return rows


def check(s, t, n, M):
    """Directly recount all pairs in the simple graph, ignoring the diagonal."""
    assert len(M) == n and all(len(r) == n for r in M)
    assert all(z in (0, 1) for r in M for z in r)
    red, blue = [], []
    for u, v in combinations(range(n), 2):
        assert M[u][v] == M[v][u]
        others = set(range(n))-{u, v}
        red.append(sum(M[u][w] and M[v][w] for w in others))
        blue.append(sum(not M[u][w] and not M[v][w] for w in others))
    assert max(red) < s and max(blue) < t
    print(f'({s},{t}): lower {n+1}, {len(red)} pairs, maxima {max(red)} {max(blue)}')


def degree_gap(s, t, n, low, high):
    a, b = s-1, t-1
    assert 0 <= low and low+1 < high < n and low+high == n-1+a-b
    for d in range(n):
        slack = a*(n-1-d)+b*d-d*(n-1-d)
        assert slack < (d-low-1)*(d-high+1)
        if slack < 0:
            continue
        if d <= low:
            assert 1+d+slack//(high-1-d) <= low+1
        else:
            assert d >= high and d-slack//(d-low-1) >= high
    print(f'({s},{t}): upper {n} by degree gap {low} to {high}')


def packing(n, size, cap):
    return max(r for r in range(1, n+1)
               if size*size*r <= (n-r)*(size+(r-1)*cap))


def check_norms():
    # Product of 37-4(z+1/z) over primitive m-th roots, then fold
    # inverse pairs. Each norm must lie strictly between successive squares.
    x, y = 2, 37
    primitive = {}
    for m in range(1, 35):
        v = y-2*4**m
        for j in primitive:
            if m % j == 0:
                assert v % primitive[j] == 0
                v //= primitive[j]
        primitive[m] = v
        norm = v if m < 3 else isqrt(v)
        if m >= 3:
            assert norm*norm == v
        assert isqrt(norm)**2 < norm
        x, y = y, 37*y-16*x
    print('Order 35: nonsquare norms for m = 1 through 34')


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    check(3, 15, 26, blocks(13, [2728128, 16813217]))
    check(4, 13, 27, blocks(9, [28052016, 50436225, 67639641]))
    check(5, 13, 30, blocks(10, [76577872, 170009537, 812163217]))
    check(6, 13, 33, cyclic(33, [0,1,2,3,4,6,8,13,16,19,23,27,28]))
    check(5, 14, 31, cyclic(31, [0,1,2,3,4,7,9,12,16,20,26]))
    check(6, 14, 34, cyclic(34, [0,1,2,3,4,6,9,12,16,17,21,28,30]))
    check(4, 15, 31, design31())
    check(5, 15, 32, blocks(16, [292356992, 2164419857]))
    check(6, 15, 35, cyclic(35, [0,1,2,3,4,5,9,11,15,18,21,26,31]))
    degree_gap(5, 13, 31, 10, 12)
    degree_gap(6, 13, 34, 11, 15)
    degree_gap(5, 14, 33, 9, 14)
    degree_gap(4, 15, 32, 7, 13)
    degree_gap(6, 15, 37, 12, 15)
    assert packing(28, 9, 3) == 7 and packing(28, 18, 12) == 4
    assert packing(28, 10, 3) == 5
    assert packing(35, 12, 5) == 9 and packing(35, 20, 13) == 6
    print('Packing bounds at orders 28 and 35 checked')
    check_norms()


if __name__ == '__main__':
    main()
