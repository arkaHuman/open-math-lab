"""Produce portable graph6 certificates for the nine lower bounds."""
from four14 import ROWS
from row12 import blocks, cyclic, design31
from six15 import points, red


def encode(matrix):
    n = len(matrix)
    assert 0 < n < 63
    assert all(len(row) == n for row in matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
    # Only off-diagonal entries define edges in the simple graph.
    bits = "".join(str(int(matrix[i][j])) for j in range(n) for i in range(j))
    bits += "0" * (-len(bits) % 6)
    return chr(63+n) + "".join(chr(63+int(bits[k:k+6], 2))
                               for k in range(0, len(bits), 6))


def matrices():
    # (5,12), (4,13), (5,13), (6,13), (4,14), (6,14), (3,15), (4,15), (6,15).
    # Earlier witnesses are credited in REVIEW.md, review29.md, reviewfive.md
    # and review27.md. The order-28 certificate is from ramsey-cells.
    yield blocks(7, [50901698, 7361063, 21955012, 190062744])
    yield blocks(9, [28052016, 50436225, 67639641])
    yield blocks(10, [76577872, 170009537, 812163217])
    yield cyclic(33, [0,1,2,3,4,6,8,13,16,19,23,27,28])
    yield [[(r >> i) & 1 for i in range(29)] for r in ROWS]
    yield cyclic(34, [0,1,2,3,4,6,9,12,16,17,21,28,30])
    yield blocks(13, [2728128, 16813217])
    yield design31()
    yield [[red(u,v) for v in points] for u in points]


if __name__ == "__main__":
    for graph in matrices():
        print(encode(graph))
