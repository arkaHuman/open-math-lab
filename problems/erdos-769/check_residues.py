"""Finite checks for sharpened.md, using integer arithmetic. Python 3.9+, stdlib.

Run python3 -B problems/erdos-769/check_residues.py from the lab root.
All finite tilings in the listed grids are enumerated by a cell bitmask.
These checks do not verify the asymptotic proof.
"""

from collections import Counter
from itertools import combinations, product
from math import comb


def require(ok, info):
    if not ok:
        raise AssertionError(info)


def tilings(n, d):
    """Every tiling of [0,n)^d with integer corners and positive integer sides."""
    points = list(product(range(n), repeat=d))
    labels = {pt: i for i, pt in enumerate(points)}
    candidates = []
    for lower in points:
        row = []
        for side in range(1, n-max(lower)+1):
            members = product(*(range(x, x+side) for x in lower))
            mask = sum(1 << labels[pt] for pt in members)
            row.append((lower, side, mask))
        candidates.append(row)

    def visit(unfilled, tiles):
        if unfilled == 0:
            yield tiles
            return
        cell = (unfilled & -unfilled).bit_length() - 1
        for tile in candidates[cell]:
            mask = tile[2]
            if mask & unfilled == mask:
                yield from visit(unfilled ^ mask, tiles + (tile,))

    yield from visit((1 << len(points))-1, ())


def plane_flow(squares, q):
    # Units are 1/q. Read the directed graph in both coordinate orientations.
    for axis in range(2):
        balance = Counter()
        for lower, side in squares:
            if side % q == 0:
                continue
            u = lower[axis] % q
            v = (lower[axis] + side) % q
            offset, residual = divmod(side - v + u, q)
            require(residual == 0 and 0 <= offset <= 1 + side//q, "offset")
            balance[u] += side
            balance[v] -= side
        require(not any(balance.values()), "flow conservation")


def sections(tiles, d, q):
    active = [(a, s) for a, s, _ in tiles if s % q]
    volume = sum(s**d for a, s in active)
    if not volume:
        return
    for r in range(1, d):
        # A uniform point chooses a section with probability proportional to
        # its r-volume m. Products of m**m check the log inequality exactly.
        lhs = 1
        equal_case = False
        for moving in combinations(range(d), r):
            fixed = tuple(j for j in range(d) if j not in moving)
            groups = {}
            for lower, side in active:
                for at in product(*(range(lower[j], lower[j]+side) for j in fixed)):
                    groups.setdefault(at, []).append((tuple(lower[j] for j in moving), side))
            total = 0
            for region in groups.values():
                m = sum(s**r for a, s in region)
                total += m
                require(m % q**r == 0, "integral section")
                lhs *= m**m
                if r == 2:
                    plane_flow(region, q)
                if all(2*s > q for _, s in region):
                    require(m >= (2*q)**r, "short section")
                    if m == (2*q)**r:
                        equal_case = True
                        widths = [len({u for a, s in region for u in range(a[j], a[j]+s)})
                                  for j in range(r)]
                        require(widths == [2*q]*r, "product supports")
                        require(sum(s>q for _,s in region) <= 1, "two large tiles")
                        require(all(2*s < 3*q for _,s in region), "oversized tile")
            require(total == volume, "wrong parameter weights")
        require(lhs <= volume**(volume * comb(d-1, r-1)), "entropy")
        if equal_case:
            stats["product"] += 1


stats = Counter()
if __name__ == "__main__":
    for n, d, q in [(4, 2, 2), (6, 2, 2), (6, 2, 3), (4, 3, 2), (4, 3, 4)]:
        count = 0
        for tiles in tilings(n, d):
            count += 1
            if d == 2:
                plane_flow([(a,s) for a,s,_ in tiles], q)
            sections(tiles, d, q)
        print(f"Side {n}/{q}, dimension {d}: {count} tilings")
        stats["tilings"] += count
    # An aligned side-2 cube tiled with sides 2/3 and 4/3. This tests the
    # equality case in both line and plane sections, with a large tile.
    example = [((0,0,0),4,None)]
    for a in product((0,2,4), repeat=3):
        if max(a) == 4:
            example.append((a,2,None))
    sections(example,3,3)
    require(stats["product"] >= 2, "equality not tested")
    print("All checks passed on", stats["tilings"], "grid tilings and one additional example")
