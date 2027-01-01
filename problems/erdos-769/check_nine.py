"""Check both the failed planar test and the replacement projection inequalities."""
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
    proj = [set(), set()]
    for x, y, s in tiles:
        if s == 5:
            proj[0].update(range(x, x+s))
            proj[1].update(range(y, y+s))
    width = Fraction(max(map(len,proj)),4)
    assert ratio >= 8 and width / smallest >= Fraction(40,13)
    assert ratio*width / smallest >= Fraction(132,5)
    print(f"{w}x{h} cells, {len(tiles)} squares, A={area}, z={smallest}, A/z^2={ratio}, W={width}, WA/z^3={ratio*width/smallest}")


def constants():
    f = Fraction
    assert 2*f(82,81)/f(19,20) < f(215,100)
    assert f(40,31)**3 > 2 and f(84,100)*(f(2,3)-f(2,81)) > f(6,81)
    assert (f(13,8)**2+2+(f(13,8)+2)**2/3) > 9
    assert f(5,13)*f(9,4) < 1 and f(5,8)**2 < f(6,9)
    assert 9*8 < f(17,2)**2 and 9*7 < 8**2
    # Larger interval in weighted.md and counts.tex.
    assert 2*f(10,9)/f(997,1000) < f(223,100) < 7*(f(1,3)-f(1,100))
    assert f(223,100)**2 < 5 and 2/f(997,1000) < f(202,100)
    assert f(40,31)**11 > 16 and f(98,100)*f(2,3) > f(11,18)
    assert f(1056,13) == 81*f(352,351)
    assert 352**3090 >= 9**4*351**3090 and 352**3089 < 9**4*351**3089
    print("Weighted section threshold 3094 and transfer to the coefficient 10/9")
    cases = [
        (f(4), f(8)), (f(10,3), f(25,3)), (f(33,10), f(8)),
        (2+f(11,9), 7+f(11,9)**2), (f(40,13),4+4*f(14,13)**2),
    ]
    for width, area in cases:
        assert width >= f(40,13) and area >= 8 and width*area >= f(132,5)
    assert f(40,13)*f(132,5) == f(1056,13) > 81
    print("Five projection estimates and four-dimensional coefficient 1056/13 > 81")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    constants()
    check(EIGHT, {4:2, 5:8, 6:6})
    check(THREE, {3:29, 4:14, 5:3})
