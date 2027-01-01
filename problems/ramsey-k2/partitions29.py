"""Audit the 424 cycle partitions in section 6 of aiXiv 2701.00060v1."""
from collections import Counter
from itertools import product

import order29
import review29


# Distinct cycle lengths t give different tests. The ordered profile coordinates
# distinguish the cycles even when some lengths repeat.
def moments(parts, t):
    states = Counter({(0, 0): 1})
    for q in parts:
        counts = Counter()
        for (weight, moment), multiplicity in states.items():
            for x in range(min(11 - weight, q) + 1):
                if (t * x) % q == 0:
                    counts[weight + x, moment + t * x * x // q] += multiplicity
        states = counts
    return {m: n for (weight, m), n in states.items() if weight == 11}


def single_cycle():
    # Rebuild both half-lists without relying on the subset code in review29.
    def half(indices, x, y):
        values = [(0, 0, 0)]
        for i in indices:
            u, v = pow(x, i, p), pow(y, i, q)
            values.extend([(k + 1, (a + u) % p, (b + v) % q)
                           for k, a, b in values])
        return values

    p, q = 19489, 514229
    for x, y in product((5928, 13568), (135037, 379199)):
        assert all(z != 1 and pow(z, 29, r) == 1 and (z*z-7*z+1) % r == 0
                   for z, r in [(x, p), (y, q)])
        left = Counter(half(range(14), x, y))
        right = half(range(14, 29), x, y)
        matches = sum(left[11-k, -a % p, -b % q] for k, a, b in right)
        assert sum(left.values()) == 16384 and len(right) == 32768
        assert matches == 0
        print(f"roots {x} {y} | subsets 16384 32768 | matches {matches}")


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    partitions = [p for p in order29.partitions(29) if len(p) % 2 == 1]
    assert partitions == sorted(review29.partitions())
    assert len(partitions) == len(set(partitions)) == 424
    endings = {(2, 3, 3, 3, 6, 6, 6): "square-zero contradiction over F2",
               (2, 9, 18): "inconsistent shift differences for the 18-cycle",
               (4, 5, 20): "shift-one overlap is divisible by 5 but must be 3",
               (29,): "no common subset for the two prime fields (see below)"}
    survivors = {}
    print("id | cycle lengths | ordered profiles by t | exclusion")
    for i, parts in enumerate(partitions, 1):
        counts = {}
        failures = []
        for t in sorted(set(parts)):
            target = 5 + 4*t
            attainable = moments(parts, t)
            counts[t] = attainable.get(target, 0)
            assert bool(counts[t]) == review29.feasible(t, parts)
            if not counts[t]:
                lower = max((m for m in attainable if m < target), default="none")
                upper = min((m for m in attainable if m > target), default="none")
                failures.append(f"t={t} needs {target}, nearest below/above {lower}/{upper}")
        if failures:
            reason = failures[0]
        else:
            survivors[parts] = list(counts.values())
            assert all(sum(1 for _ in order29.profiles(t, parts)) == n
                       for t, n in counts.items())
            reason = "passes (10), then " + endings[parts]
        text = " ".join(f"{t}={n}" for t, n in counts.items())
        print(f"{i:03} | {','.join(map(str, parts))} | {text} | {reason}")
    assert survivors == {(2, 3, 3, 3, 6, 6, 6): [1, 27, 36],
                         (2, 9, 18): [1, 1, 1], (4, 5, 20): [1, 1, 2], (29,): [1]}
    print("424 partitions | 420 fail (10) | 4 require section 6.3")
    single_cycle()


if __name__ == "__main__":
    main()
