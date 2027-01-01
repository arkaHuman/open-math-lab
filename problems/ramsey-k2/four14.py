"""Positive certificate for ordinary R(K_{2,4}, K_{2,14}) >= 30."""
from collections import Counter
from itertools import combinations

# Bit j of row i is 1 for the red edge ij. The diagonal is zero.
ROWS = [
    268693762, 391381249, 272380424, 448872964, 487085088,
    296945680, 281969792, 505456704, 145230851, 84053004,
    33889104, 5269408, 168961045, 25450629, 71903257,
    152634049, 35963945, 81793633, 23143494, 76595540,
    38311974, 201785764, 135678026, 50995560, 142910002,
    76616842, 36323986, 23105944, 255,
]


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    vertices = range(29)
    assert len(ROWS) == 29
    assert all(0 <= x < 2**29 for x in ROWS)
    red = [[(x >> j) & 1 for j in vertices] for x in ROWS]
    assert all(red[i][i] == 0 for i in vertices)
    assert all(red[i][j] == red[j][i] for i, j in combinations(vertices, 2))
    hist = Counter()
    for i, j in combinations(vertices, 2):
        r = b = 0
        for w in vertices:
            if w == i or w == j:
                continue
            r += red[i][w] == red[j][w] == 1
            b += red[i][w] == red[j][w] == 0
        assert r <= 3 and b <= 13, (i, j, r, b)
        hist[r, b] += 1
    print('Red degrees:', sorted(Counter(map(sum, red)).items()))
    print('Pairs checked:', sum(hist.values()))
    print('Codegrees (red, blue) and multiplicities:', sorted(hist.items()))


if __name__ == '__main__':
    main()
