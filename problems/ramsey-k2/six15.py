"""Check the order-36 affine construction in six15.md. No local imports."""
from collections import Counter
from itertools import combinations, product


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# Nonzero direction vectors. Scalar multiples represent the same line.
U, V, D, E = (1, 0), (0, 1), (1, 1), (1, 2)
lines = [(U,V), (V,E), (U,D), (D,E)]
between = {(0,1):U, (2,3):U, (0,2):V, (1,3):V, (0,3):E, (1,2):E}
points = list(product(range(4), range(3), range(3)))


def red(u, v):
    i, x, y = u
    j, a, b = v
    if u == v:
        return False
    choices = lines[i] if i == j else (between[min(i,j), max(i,j)],)
    return any(((a-x)*dy-(b-y)*dx) % 3 == 0 for dx, dy in choices)


# Search output. Change the origins in blocks 2 and 3 to (0,2).
masks = ((78, 7, 73, 84), (7, 232, 84, 73),
         (73, 266, 278, 7), (266, 73, 7, 432))


def from_search(u, v):
    i, x, y = u
    j, a, b = v
    y += 2*(i >= 2)
    b += 2*(j >= 2)
    return (masks[i][j] >> ((a-x) % 3 + 3*((b-y) % 3))) & 1


def main():
    for u, v in product(points, repeat=2):
        require(red(u,v) == red(v,u) == from_search(u,v), (u,v))
    require(all(not red(u,u) for u in points), "loop")
    degrees = Counter(sum(red(u,v) for v in points) for u in points)
    require(degrees == {13:36}, degrees)
    print("Vertices", len(points), "red degree histogram", sorted(degrees.items()))
    print("Search masks agree on all 1296 entries after change of origins")
    counts = Counter()
    for u,v in combinations(points, 2):
        r = b = 0
        for w in points:
            if w != u and w != v:
                r += red(u,w) and red(v,w)
                b += not red(u,w) and not red(v,w)
        require(r <= 5 and b <= 14, (u,v,r,b))
        counts[("red" if red(u,v) else "blue"), r, b] += 1
    print("Pairs", sum(counts.values()))
    for pair, count in sorted(counts.items()):
        print(*pair, count)
    # Optional arithmetic check for the degree gap at 37.
    for d in range(37):
        slack = 14*d + 5*(36-d) - d*(36-d)
        require(slack == (d-12)*(d-15) < (d-13)*(d-14), d)
        if d <= 12:
            require(1+d+slack//(14-d) <= 13, d)
        elif d >= 15:
            require(d-slack//(d-13) >= 15, d)
        else:
            require(slack < 0, d)
    print("Order 37 degree estimates checked for 0 through 36")


if __name__ == "__main__":
    main()
