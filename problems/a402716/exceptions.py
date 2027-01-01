"""Group the small exceptions by graph isomorphism and check their forms.

S(t1,...,tr) is a star with r arms. Its ith neighbor has ti extra
pendant vertices attached. A zero denotes an unsubdivided single edge.
"""
from itertools import groupby, permutations, product
from pathlib import Path

def canonical(adj):
    n = len(adj)
    def degree(i):
        return bin(adj[i]).count("1")
    ordered = sorted(range(n), key=degree)
    blocks = [list(items) for _,items in groupby(ordered,key=degree)]
    return min(tuple((i,j) for i in range(n) for j in range(i)
                     if adj[p[i]] >> p[j] & 1)
               for parts in product(*(permutations(g) for g in blocks))
               for p in [sum(parts,())])

def star(arms):
    a = [0]
    def extend(v):
        a[v] |= 1 << len(a)
        a.append(1 << v)
        return len(a)-1
    for t in arms:
        b = extend(0)
        for _ in range(t):
            extend(b)
    return a

forms={5:[(1,1)],6:[(1,1,0)],7:[(1,1,1),(1,1,0,0),(2,1,0)],
       8:[(1,1,1,0),(2,1,0,0)]}
found={n:set() for n in range(2,12)}
summary={}
for line in Path(__file__).with_name("classify.txt").read_text().splitlines():
    if " masks" in line:
        adj=list(map(int,line.split(" masks")[1].split()))
        found[len(adj)].add(canonical(adj))
    elif line.startswith("n="):
        summary[int(line.split()[0][2:])]=int(line.split("exceptions=")[-1])
for n,result in found.items():
    expected={canonical(star(arms)) for arms in forms.get(n,[])}
    if result!=expected or len(expected)!=len(forms.get(n,[])) or bool(summary[n])!=bool(result):
        raise RuntimeError((n,result,expected))
    print(n, len(result), "additional isomorphism classes",forms.get(n,[]))
