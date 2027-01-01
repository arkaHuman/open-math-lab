"""Verify two failures of the proposed nine-square test on quarter grids."""
from collections import Counter
from fractions import Fraction

EIGHT = """\
16 28
11 23 5
6 23 5
0 22 6
11 18 5
6 18 5
0 16 6
6 14 4
10 12 6
6 10 4
0 10 6
10 6 6
5 5 5
0 5 5
10 0 6
5 0 5
0 0 5
"""

THREE = """\
20 28
17 25 3
10 25 3
7 25 3
4 25 3
13 24 4
0 24 4
17 22 3
4 21 4
13 20 4
8 20 5
0 20 4
17 19 3
14 17 3
11 17 3
8 17 3
4 17 4
17 16 3
0 16 4
17 13 3
13 13 4
9 13 4
4 12 5
0 12 4
9 10 3
16 9 4
12 9 4
6 9 3
3 9 3
0 9 3
9 7 3
17 6 3
6 6 3
3 6 3
0 6 3
12 4 5
9 4 3
17 3 3
6 3 3
3 3 3
0 3 3
17 0 3
13 0 4
9 0 4
6 0 3
3 0 3
0 0 3
"""

def check(text, expected):
    head, *rows = text.splitlines()
    w, h = map(int, head.split())
    assert w % 4 == h % 4 == 0 and w <= h and 60 % 4 == 0
    tiles = [tuple(map(int, row.split())) for row in rows]
    histogram = Counter(s for x, y, s in tiles)
    assert histogram == expected
    board = [[0]*w for _ in range(h)]
    for x, y, s in tiles:
        assert 0 <= x <= w-s and 0 <= y <= h-s
        assert s in (3, 4, 5, 6) and 60 % s == 0
        for i in range(x, x+s):
            for j in range(y, y+s):
                board[j][i] += 1
    assert all(c == 1 for row in board for c in row)
    area = Fraction(25*histogram[5], 16)
    smallest = Fraction(min(s for s in histogram if s % 4), 4)
    ratio = area / smallest**2
    assert ratio < 9
    print(f"{w}x{h} cells, {len(tiles)} squares, A={area}, z={smallest}, A/z^2={ratio}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(EIGHT, {4:2, 5:8, 6:6})
    check(THREE, {3:29, 4:14, 5:3})
