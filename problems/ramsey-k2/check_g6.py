"""Check all nine portable lower bounds. Takes just this file and nine.g6."""
from pathlib import Path
from itertools import combinations
import sys

# (smaller parameter, larger parameter, proposed Ramsey value)
CLAIMS = [(5,12,29), (4,13,28), (5,13,31), (6,13,34), (4,14,30),
          (6,14,35), (3,15,27), (4,15,32), (6,15,37)]


def decode(line, n):
    length = n*(n-1)//2
    if len(line) != 1+(length+5)//6 or line[0] != n+63:
        raise ValueError("Wrong order or length")
    if any(c < 63 or c > 126 for c in line):
        raise ValueError("Invalid graph6 character")
    bits = [(c-63) >> j & 1 for c in line[1:] for j in range(5, -1, -1)]
    if any(bits[length:]):
        raise ValueError("Invalid graph6 padding")
    rows = [[0]*n for _ in range(n)]
    for j in range(n):
        for i in range(j):
            rows[i][j] = rows[j][i] = bits[j*(j-1)//2+i]
    return rows


def check(path):
    lines = path.read_bytes().splitlines()
    if len(lines) != len(CLAIMS):
        raise ValueError("Expected nine graph6 lines")
    total = 0
    for line, (s,t,r) in zip(lines, CLAIMS):
        n = r-1
        rows = decode(line, n)
        maxima = [0,0]
        for i,j in combinations(range(n),2):
            total += 1
            for c,limit in [(1,s),(0,t)]:
                common = [k for k in range(n)
                          if k != i and k != j and rows[i][k] == rows[j][k] == c]
                if len(common) >= limit:
                    raise ValueError((s,t,"red" if c else "blue",i,j,common))
                maxima[c] = max(maxima[c],len(common))
        print((s,t), "lower bound", r, "red and blue maxima", *maxima[::-1])
    print(total, "unordered pairs passed. This checks only the lower bounds.")


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("nine.g6"))
