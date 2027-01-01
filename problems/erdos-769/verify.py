"""Exact, deterministic checks of the cube dissection note. Python 3.9+, stdlib."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil


def require(condition, data):
    if not condition:
        raise ValueError(data)


def constants():
    # Earlier seven-square version. Check squared inequalities exactly.
    q = F(701, 100)
    require(q**2727 >= 7**2729 and q**2726 < 7**2728, "local threshold")
    require(6*q < F(13, 2)**2 and q-5 < F(142, 100)**2, "six-square sweep")
    require(6/q > F(1, 2)**2 and F(42, 100) < F(1, 2), "gap exclusion")
    require(1/q > F(3, 8)**2 and 4/q > F(3, 4)**2, "smallest sides")
    require(q-4 < 4 and F(5, 4)**2/(q-4) > F(5, 8)**2, "five squares")
    require((4*F(7, 8)**2 + F(5, 4)**2)/q > F(3, 4)**2, "eighths")
    require(F(5, 4)**2/(q-5) > F(3, 4)**2, "six squares")
    require(3*F(5, 4)**2/q > F(3, 4)**2, "quarter denominator")
    require(F(5, 4)**2/(q-1) > F(1, 2)**2, "two arrows")
    require(F(7, 4) < F(4, 3)**2 and F(63, 16) < 4, "scale transfer")
    print("Seven-square argument: rational thresholds and d = 2729 local estimate")
    # Stronger estimate in the current draft, Sections 7 through 14.
    q = F(801, 100)
    require(q**3330 >= 8**3332 and q**3329 < 8**3331, "local threshold")
    require(F(9*8, 16) < F(17, 8)**2 and 8 < 9, "magnification and compression")
    require(6*q < 49 and 7*q < 64 and q-5 < F(174, 100)**2, "projection lengths")
    require(F(74, 100)**2 < 6/q and (1-F(100,174))*F(17,8)<1, "gap exclusion")
    require(1/q > F(1,4)**2 and 1/(q-1)>F(3,8)**2, "eighth denominator")
    require(F(3,8)**2*q < F(9,8)**2 and q-5<4, "four maximal denominators")
    require(4*F(9,8)**2/q > F(3,4)**2, "four bad squares")
    require(4*F(7,8)**2+F(5,4)**2 > q*F(3,4)**2, "fifth square")
    require(4*F(5,8)**2+F(5,4)**2 < q*F(5,8)**2, "exception requiring arrows")
    require(q*F(5,8)**2 < 4*F(5,8)**2+min(F(7,4)**2,2*F(5,4)**2), "one extra")
    require(F(25,8)/q>F(1,2)**2 and (-4+2)%3!=0, "eighths flow")
    require(3*F(5,4)**2/q > F(3,4)**2 and 2*F(5,4)**2/q > F(1,2)**2,
            "quarter denominator")
    print("Eight-square argument: rational thresholds and d = 3332 local estimate")
    # Bound the logarithm via integer powers. No floating-point logarithms.
    require(2**83 < F(4, 3)**200 and F(4, 3)**7 < 8, "gamma bounds")
    # Section dimension and error rate in error-term.md.
    require(3**1000 * 4**207 < 4**1000, "small-tile charge")
    require(2**207 * 25**1000 < 3**207 * 23**1000, "large-tile fraction")
    for d in range(32, 201):
        p = d - 2
        t = 1 - 2 * F(3, 4)**p
        target = F(3, 7) * (3*t)**d  # above gamma * (3t)^d
        require(t > F(99, 100), t)
        require(F(10, 9)**p >= 5 and F(4, 3)**p >= 20, p)
        # At the left endpoint 1-log2(3t/2) >= gamma by monotonicity.
        require(2*(3*t/2) == 3*t and 3*t/2 <= F(3, 2), d)
        # At the right endpoint -log2(t) >= 1-t.
        require((4*t)**d * (1-t) >= target, d)
        rows = [
            (2, 5, 5*F(3, 2)**p, 2*t, F(54, 25)),
            (2, 7, F(3, 2)**p / 6, F(54, 25), F(5, 2)),
            (2, 9, F(4, 3)**p / 8, F(5, 2), 3*t),
        ]
        for r, threshold, cost, lo, hi in rows:
            require(lo < hi, (d, lo, hi))
            for radius in (lo, hi):
                count = cost * (threshold - radius**r) * radius**(d-r)
                require(count >= target, (d, r, radius, count))
                if radius in (F(54, 25), F(5, 2)):
                    require(count > F(3, 7)*3**d, (d, radius, count))
    print("Section bounds at 1352 endpoints, dimensions 32 through 200")


def inventories(n, minimum):
    """Count all square tilings of the n by n cell board with sides >= minimum.

    A height in each column records the number of filled cells starting at the
    bottom. The next square must start at the leftmost lowest unfilled cell.
    Its base can use only columns currently at exactly that height. This fixes
    the order for any given tiling. Counts include rotations and reflections.
    """
    @lru_cache(maxsize=None)
    def visit(heights):
        y = min(heights)
        if y == n:
            return Counter({(): 1})
        x = heights.index(y)
        counts = Counter()
        for size in range(minimum, min(n-y, n-x)+1):
            if max(heights[x:x+size]) != y:
                break
            new = heights[:x] + (y+size,)*size + heights[x+size:]
            for inv, ways in visit(new).items():
                counts[tuple(sorted((size,) + inv))] += ways
        return counts

    result = visit((0,)*n)
    visit.cache_clear()
    return result


def planar():
    # (board side measured in denominator units, denominator, minimum side in units)
    cases = [(4, 2, 1), (6, 2, 1), (6, 3, 1)]
    cases += [(3*q, q, ceil(F(3*q, 4))) for q in range(3, 9)]
    checked = total = 0
    seen = set()
    for n, q, minimum in cases:
        counts = inventories(n, minimum)
        require(counts[(n,)] == 1, (n, "trivial tiling"))
        if minimum == 1:
            require(counts[(1,)*(n*n)] == 1, (n, "fine grid"))
        for inventory, ways in counts.items():
            require(sum(s*s for s in inventory) == n*n, inventory)
            checked += 1
            total += ways
            sides = [F(s, q) for s in inventory if s % q]
            area = sum((s*s for s in sides), F(0))
            require(area.denominator == 1, area)
            seen.add(int(area))
            if 1 <= area <= 8:
                limit = F(1, 2) if area < 4 else F(2, 3) if area <= 6 else F(3, 4)
                require(min(sides) <= limit, (area, inventory, q))
                if area == 4:
                    if min(sides) > F(1, 2):
                        small, big = F(2, 3), F(4, 3)
                        require(sorted(sides) in ([small]*9, [small]*5+[big]), inventory)
                    require(sum(s**(-30) for s in sides) >= 5*F(3, 2)**30, inventory)
        print(f"Grid {n}x{n} / {q}, minimum {minimum}/{q}: "
              f"{len(counts)} inventories, {sum(counts.values())} tilings")
    require(seen == set(range(10)), seen)
    print(f"Checked {checked} inventories across {total} planar grid tilings")


if __name__ == "__main__":
    constants()
    planar()
