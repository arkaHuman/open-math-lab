"""Exact checks for the five-line extension in README.md. Python 3.9+, no packages.

Run python3 verify.py. The local tables are checked exhaustively. The global
checks are finite examples verifying the construction, independently deriving
all edge adjacencies from rational coordinates. No floating-point arithmetic.
"""

from fractions import Fraction
from itertools import combinations, product
from random import Random

# The local line j is v = B[j] - A[j]*u, up to a common affine function.
A = (-14, -4, -1, 5, 7)
B = (-1, 2, -3, 7, -9)
WORD = (3, 1, 2, 1, 0, 1, 2, 3, 2, 1)
TABLE = ("2210212102", "2210212010", "2210120121")


def require(pred, message):
    if not pred:
        raise ValueError(message)


def seam_pairs():
    """Return the actual pairs of line labels in chronological crossing order."""
    events = sorted((Fraction(B[k] - B[j], A[k] - A[j]), j, k)
                    for j, k in combinations(range(5), 2))
    require(len(set(t for t, _, _ in events)) == 10, "non-simple wiring")
    order = list(range(5))
    pairs = []
    for position, (t, j, k) in zip(WORD, events):
        require(t != 0, "crossing at affine infinity")
        require(order[position:position + 2] == [j, k], "incorrect swap word")
        pairs.append((j, k))
        order[position:position + 2] = [k, j]
    require(order == [4, 3, 2, 1, 0], "not a complete reversal")
    return pairs


def grid(d, target, j, k):
    """Use d on even cells, d+1 on odd cells, with a central modification."""
    distance = abs(j - 2) + abs(k - 2)
    if distance == 0:
        return target
    if distance == 1 and target == (d + 1) % 3:
        return (d + 2) % 3
    return (d + (distance % 2)) % 3


def check_local():
    pairs = seam_pairs()
    for a, b in product(range(3), repeat=2):
        prev = [(a + j % 2) % 3 for j in range(5)]
        row = TABLE[(b - a) % 3]
        require(len(row) == 10 and set(row) <= set("012"), "bad table format")
        for (j, k), symbol in zip(pairs, row):
            c = (int(symbol) + a) % 3
            require(c != prev[j] and c != prev[k], "wire color clash")
            prev[j] = prev[k] = c
        for j in range(5):
            require(prev[j] != (b + j % 2) % 3, "exit color clash")
    for d, t in product(range(3), repeat=2):
        for j, k in product(range(5), repeat=2):
            c = grid(d, t, j, k)
            if j == k == 2:
                require(c == t, "wrong original color")
            if j in (0, 4) or k in (0, 4):
                require(c == (d + (j + k) % 2) % 3, "wrong boundary")
            if j:
                require(c != grid(d, t, j - 1, k), "horizontal clash")
            if k:
                require(c != grid(d, t, j, k - 1), "vertical clash")
    print("Verified the ten geometric swaps, nine seam cases and nine grid cases.")


def affine_sweep(lines):
    """Greedy coloring in the chart z=1. Each input pair is (slope, intercept)."""
    n = len(lines)
    events = []
    for i, h in combinations(range(n), 2):
        m, b = lines[i]
        r, s = lines[h]
        require(m != r, "old parallel lines")
        events.append((Fraction(s - b, m - r), i, h))
    first, last, colors = {}, {}, {}
    for x, i, h in sorted(events):
        forbidden = {last[k][1] for k in (i, h) if k in last}
        d = min({0, 1, 2} - forbidden)
        colors[i, h] = d
        for k in (i, h):
            require(k not in last or last[k][0] < x, "triple old crossing")
            first.setdefault(k, d)
            last[k] = (x, d)
    return colors, first, {k: last[k][1] for k in last}


def verify_example(lines, symmetric, rng):
    n = len(lines)
    colors, left, right = affine_sweep(lines)
    targets = {}
    for i, h in combinations(range(n), 2):
        targets[i, h, 0] = rng.randrange(3)
        targets[i, h, 1] = targets[i, h, 0] if symmetric else rng.randrange(3)

    # Integer coefficients of y = (M*x + C)/H^2. The scale is chosen generously
    # for these examples. The general existence proof uses sufficiently small eps.
    H = 10**8
    coeffs = {}
    for i, (m, b) in enumerate(lines):
        for j in range(5):
            coeffs[i, j] = (m * H**2 + B[j] - B[2], b * H**2 - H * (A[j] - A[2]))
        require(coeffs[i, 2] == (m * H**2, b * H**2), "original line moved")

    seam_index = {p: t for t, p in enumerate(seam_pairs())}
    incidences = {line: [] for line in coeffs}
    for f, g in combinations(coeffs, 2):
        i, j = f
        h, k = g
        M, C = coeffs[f]
        N, D = coeffs[g]
        require(M != N, "crossing at infinity")
        x = Fraction(D - C, M - N)
        if i == h:
            a, b = left[i], right[i]
            delta = int(TABLE[(b - a) % 3][seam_index[j, k]])
            pair = ((a + delta) % 3,) * 2
        else:
            pair = tuple(grid(colors[i, h], targets[i, h, z], j, k) for z in (0, 1))
            if j == k == 2:
                require(pair == (targets[i, h, 0], targets[i, h, 1]), "precolor lost")
        if symmetric:
            require(pair[0] == pair[1], "not antipodally symmetric")
        for line in (f, g):
            incidences[line].append((x, pair))

    checked = 0
    for line, entries in incidences.items():
        entries.sort()
        require(len({x for x, _ in entries}) == 5 * n - 1, "triple crossing")
        # In one hemisphere the intersections appear in increasing affine x.
        # The next hemisphere repeats that order on their antipodes.
        circle = [pair[z] for z in (0, 1) for _, pair in entries]
        for a, b in zip(circle, circle[1:] + circle[:1]):
            require(a != b, f"monochromatic edge on {line}")
            checked += 1
    require(checked == 2 * (5 * n) * (5 * n - 1), "incorrect edge count")
    return checked


def sample(n, rng):
    """Random integer lines, rejecting a new line through any old crossing."""
    result = []
    for m in rng.sample(range(-1000, 1001), n):
        while True:
            b = rng.randint(-1000, 1000)
            if len({Fraction(b - c, a - m) for a, c in result}) == len(result):
                result.append((m, b))
                break
    return result


if __name__ == "__main__":
    check_local()
    rng = Random(4405)
    for n in (2, 3, 7, 13, 26, 50):
        cases = [[(j, j*j) for j in range(n)], sample(n, rng)]
        total = sum(verify_example(lines, symmetric, rng) for lines in cases
                    for symmetric in (False, True))
        print(f"n={n:2}: four tests of {5*n:3} circles, {total:6} edges checked")
