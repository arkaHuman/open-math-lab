"""Alternative checks for five pairs. Standard library only, no local imports."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def digits(x, n):
    require(0 <= x < 2 ** n, x)
    return {j for j, b in enumerate(reversed(f"{x:0{n}b}")) if b == "1"}


def translated(m, seeds):
    """Generate directed edge orbits from the first vertices of each part."""
    n = m * len(seeds)
    graph = [set() for _ in range(n)]
    for block, seed in enumerate(seeds):
        for vertex in digits(seed, n):
            part, shift = divmod(vertex, m)
            for i in range(m):
                graph[block*m+i].add(part*m+(i+shift) % m)
    return graph


def sums(n, residues):
    """Add each full matching for 2-colour sums, omitting loops."""
    graph = [set() for _ in range(n)]
    for c in residues:
        for i in range(n):
            j = (c-i) % n
            if i < j:
                graph[i].add(j)
                graph[j].add(i)
    return graph


def polarity():
    # Transcribed from design31 in row12.py. Build complete block orbits,
    # deleting a matching in the size-two blocks. Keep the diagonal first.
    sizes = ("0020111112", "0201111120", "2002111101", "0122111200",
             "1111013011", "1111130011", "1111301011", "1112000122",
             "1200111202", "2010111220")
    shifts = ("0000000000", "0000012000", "0000102000", "0000012000",
              "0020000020", "0202000000", "0111000010", "0000000000",
              "0000102000", "0000000000")
    graph = [set() for _ in range(31)]
    graph[30] = set(range(9)) | {30}
    for v in range(9):
        graph[v].add(30)
    for i, row in enumerate(sizes):
        for j, c in enumerate(row):
            allowed = {0, 1, 2} if c in "23" else set()
            if c in "12":
                allowed ^= {int(shifts[i][j])}
            for step in allowed:
                for a in range(3):
                    graph[3*i+a].add(3*j+(a+step) % 3)
    for i, row in enumerate(graph):
        require(len(row) == 10, (i, row))
        for j, other in enumerate(graph):
            require((i in other) == (j in row), (i, j))
            require(len(row & other) == (10 if i == j else 3), (i, j))
    return [row-{i} for i, row in enumerate(graph)]


def four14():
    rows = [268693762, 391381249, 272380424, 448872964, 487085088,
            296945680, 281969792, 505456704, 145230851, 84053004,
            33889104, 5269408, 168961045, 25450629, 71903257,
            152634049, 35963945, 81793633, 23143494, 76595540,
            38311974, 201785764, 135678026, 50995560, 142910002,
            76616842, 36323986, 23105944, 255]
    return [digits(row, 29) for row in rows]


def recount(name, n, s, t, graph):
    """At each centre count all monochromatic two-edge paths."""
    universe = set(range(n))
    require(len(graph) == n, (name, n))
    counts = [Counter(), Counter()]
    for i, red in enumerate(graph):
        require(red <= universe-{i}, (name, i))
        require(all(i in graph[j] for j in red), (name, i, red))
        for counter, neighbours in zip(counts, (red, universe-red-{i})):
            counter.update(combinations(sorted(neighbours), 2))
    hist = Counter()
    for i, j in combinations(range(n), 2):
        r, b = (counter[i, j] for counter in counts)
        require(r < s and b < t, (name, i, j, r, b))
        hist[r, b] += 1
    require(sum(hist.values()) == comb(n, 2), name)
    print(f"{name} R({s},{t}) >= {n+1}, pairs={sum(hist.values())},",
          f"degrees={sorted(Counter(map(len, graph)).items())}")
    print("   codegrees", sorted(hist.items()))
    return hist


def local_gaps(n, s, t):
    # Determine the strongest bound obtained just by charging each
    # same-class neighbour the smallest possible cost at its class.
    a, b = s-1, t-1
    def slack(d):
        return a*(n-1-d)+b*d-d*(n-1-d)
    possible = [x for x in range(n) if slack(x) >= 0]
    for x, y in zip(possible, possible[1:]):
        if y-x < 2:
            continue
        across_blue = lambda d: n-2-d-x+a-b
        across_red = lambda d: d+y-n-a+b
        if min(across_blue(x), across_red(y)) <= 0:
            continue
        low_max = max(1+d+slack(d)//across_blue(d)
                      for d in possible if d <= x)
        low_min = min(d-slack(d)//across_red(d)
                      for d in possible if d >= y)
        if 0 < low_min and low_max < min(low_min, n):
            print(f"Upper {n} at ({s},{t}), split={x}/{y},",
                  f"low count <= {low_max} vs >= {low_min}")
            return
    raise ArithmeticError((s, t, n))


def packing(p, cap):
    # Sum C(column sum,2) minimized by balancing integer column sums.
    possible = []
    for r in range(1, 29-p):
        q, a = divmod(r*p, 28-r)
        need = a*comb(q+1, 2)+(28-r-a)*comb(q, 2)
        if need <= cap*comb(r, 2):
            possible.append(r)
    return max(possible)


def compare_edges(text, graph):
    """Check a ramsey-cells three-column listing against translated seeds."""
    n = len(graph)
    seen = set()
    for line in text.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        u,v,c = map(int, line.split())
        require(1 <= u < v <= n and c in (1,2), line)
        require((u,v) not in seen, line)
        seen.add((u,v))
        require((v-1 in graph[u-1]) == (c == 2), line)
    require(len(seen) == comb(n,2), (n, len(seen)))
    print("Matched prior edges", n, len(seen))


def relabel(i):
    part,x = divmod(i,10)
    return 10*(2,0,1)[part]+(3*x+(0,1,8)[part])%10


def main():
    local27 = translated(9,[28052016,50436225,67639641])
    local30 = translated(10,[76577872,170009537,812163217])
    h27 = recount("local",27,4,13,local27)
    recount("local",30,5,13,local30)
    recount("local",33,6,13,sums(33,[0,1,2,3,4,6,8,13,16,19,23,27,28]))
    hist = recount("local",29,4,14,four14())
    require(hist == {(1,12):24,(1,13):24,(2,11):12,(2,12):6,
                     (2,13):84,(3,12):208,(3,13):48}, "four14.md")
    recount("local",31,4,15,polarity())
    # Colour 2 at 1, m+1, 2m+1 in the earlier ramsey-cells witnesses.
    old27 = translated(9,[23173378,23200972,12636264])
    old30 = translated(10,[747902466,29581573,273088667])
    h_old = recount("prior",27,4,13,old27)
    recount("prior",30,5,13,old30)
    require(h27 != h_old, "distinct 27 histograms")
    require({relabel(i) for i in range(30)} == set(range(30)), "bijection")
    require(all({relabel(j) for j in local30[i]} == old30[relabel(i)]
                for i in range(30)), "isomorphism")
    print("Local vs prior orders 27 and 30 respectively nonisomorphic and isomorphic")
    for n,s,t in [(31,5,13),(34,6,13),(30,4,14),(32,4,15)]:
        local_gaps(n,s,t)
    bounds = [packing(p,c) for p,c in [(9,3),(18,12),(10,3)]]
    print("Order 28 integer packing bounds",bounds)
    require(bounds == [7,4,4],bounds)
    require(all(9 + 2*m - 3*(27-m) != 0 for m in range(28)), "trace")
    print("Order 28 no admissible multiplicity for trace zero")
    if len(argv) != 1:
        require(len(argv)==3 and argv[1]=="--prior","expected --prior DIR")
        for s,m,g in [(4,9,old27),(5,10,old30)]:
            file = f"witness_k2x13k2x{s}_n{3*m}_semireg{m}.txt"
            compare_edges((Path(argv[2])/file).read_text(),g)


if __name__ == "__main__":
    main()
