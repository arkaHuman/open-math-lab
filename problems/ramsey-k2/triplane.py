"""Look for a 25 by 25 symmetric design with a permutation of cycle type 3^8 1."""
from itertools import product
from collections import defaultdict

def candidates(i):
    s = int(i < 3)
    for row in product(range(4), repeat=8):
        if sum(row[:3]) != 3 or sum(row) != 9-s: continue
        if sum(k*(k-1) for k in row) != 2*(3-s): continue
        yield row

def matrices():
    c = [list(candidates(i)) for i in (0,3)]
    def walk(A):
        if len(A)==8:
            yield tuple(A)
            return
        i = len(A)
        for r in c[int(i>=3)]:
            if r[:i] != tuple(a[i] for a in A): continue
            if i==0 and (r[1] > r[2] or list(r[3:])!=sorted(r[3:])): continue
            if any(sum(x*y for x,y in zip(r,a)) != 9-3*(i<3) for a in A):continue
            yield from walk(A+[r])
    yield from walk([])

def phases(A):
    def walk(B):
        if len(B)==8:
            yield B
            return
        i = len(B)
        S = [j for j in range(i+1,8) if A[i][j] in (1,2) and any(A[k][j] in (1,2) for k in range(i))]
        for seq in product(range(3),repeat=len(S)):
            ds = {j:-B[j][i]%3 for j in range(i)}
            ds.update(zip(S,seq))
            row = [ds.get(j,0) for j in range(8)]
            for k,b in enumerate(B):
                v = [0]*3
                for j in range(8):
                    if A[i][j] in (1,2) and A[k][j] in (1,2):
                        v[(row[j]-b[j])%3] += 1 if A[i][j]==A[k][j] else -1
                if v[0]!=v[1] or v[0]!=v[2]:break
            else:
                yield from walk(B+[row])
    yield from walk([])

if __name__=='__main__':
    for idx,A in enumerate(matrices()):
        if idx%100==0:print(idx,flush=True)
        B=next(phases(A), None)
        if B:
            print(A)
            print(B)
            break
    else: print('none')
