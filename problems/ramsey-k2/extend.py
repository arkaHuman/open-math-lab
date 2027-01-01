"""Exact obstructions to reusing three specific lower-bound colorings."""
from itertools import combinations
from row12 import blocks, cyclic


def maximal(neighbors, clique=0, choices=None, excluded=0):
    # Maximal cliques by branching over the neighbors missed by a pivot.
    if choices is None:
        choices = (1 << len(neighbors)) - 1
    if not choices:
        if not excluded:
            yield clique
        return
    pivot = ((choices | excluded) & -(choices | excluded)).bit_length()-1
    branch = choices & ~neighbors[pivot]
    while branch:
        bit = branch & -branch
        allowed = neighbors[bit.bit_length()-1]
        yield from maximal(neighbors, clique | bit, choices & allowed,
                           excluded & allowed)
        branch ^= bit
        choices ^= bit
        excluded |= bit


def compute(graph, a, b):
    n = len(graph)
    sides = []
    for color, cap in [(1, a), (0, b)]:
        rows = [{j for j in range(n) if i != j and graph[i][j] == color}
                for i in range(n)]
        compat = [0]*n
        for i,j in combinations(range(n), 2):
            common = len(rows[i] & rows[j])
            assert common <= cap
            if common < cap:
                compat[i] |= 1 << j
                compat[j] |= 1 << i
        sides.append(list(maximal(compat)))
    red, blue = sides
    best = max((bin(r | s).count("1"), r, s) for r in red for s in blue)
    print((a+1,b+1), "order", n, "maximal sets", len(red), len(blue),
          "max union, red, blue", best, "edits at least", (n-best[0]+1)//2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    compute(cyclic(31,[0,1,2,3,4,7,9,12,16,20,26]),4,13)
    compute(blocks(16,[292356992,2164419857]),4,14)
    compute(cyclic(35,[0,1,2,3,4,5,9,11,15,18,21,26,31]),5,14)
