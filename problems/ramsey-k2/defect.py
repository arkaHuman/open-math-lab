"""Small exact arithmetic checks for the exclusion of order 30.

The proof in order30.md explains the reductions. Run without -O.
"""
from itertools import product
from math import gcd, isqrt

def nonsquares():
    # u_m = alpha^m + beta^m for roots of X^2-33X+16.
    x,y = 2,33
    primitive = {}
    for m in range(1,33):
        val = y-2*4**m
        for k in primitive:
            if m%k==0:
                assert val%primitive[k]==0
                val //= primitive[k]
        primitive[m] = val
        z = val if m<=2 else isqrt(val)
        if m>=3:
            assert z*z==val
        if m>=2:
            assert isqrt(z)**2 < z
            print('m =',m,'norm =',z)
        x,y = y,33*y-16*x

def parts(n,m=1):
    # Nondecreasing partitions of n with each part at least m.
    if n==0: yield []
    for i in range(m,n+1):
        for p in parts(n-i,i):
            yield [i]+p

def possibilities():
    # h high and h low vertices, 15-h paths. Equal-length paths
    # occur in pairs. Cycles of length two are double edges.
    for h in [1,3,5]:
        for a in range(0,2*h+1,2):
            for cycles in parts(a,2):
                if sum(t%2==0 for t in cycles)%2: continue
                for extra in parts((2*h-a)//2):
                    paths = [t+2 for t in extra]*2
                    if len(paths)>15-h: continue
                    paths += [2]*(15-h-len(paths))
                    sizes = paths+cycles
                    assert sum(sizes)==30
                    if any(sum(j for j in sizes if gcd(j,t)==1)>15 for t in sizes):continue
                    yield h,sorted(paths),cycles

def path_matrices(n):
    # Commutation with the path Laplacian (equivalently with 2I-Q)
    # determines all rows from the top row. Endpoints have zero diagonal.
    for bits in product([0,1],repeat=n-1):
        M=[[0]+list(bits)]
        for i in range(n-1):
            old=M[-1]
            M.append([old[max(0,j-1)]+old[min(n-1,j+1)]-M[max(0,i-1)][j]
                      for j in range(n)])
        if all(M[i][j] in ([0] if i==j and i in (0,n-1) else
                           ([-1,1] if i==j else [0,1]))
               for i in range(n) for j in range(n)):
            yield M

def path_check(n):
    B=[[int(abs(i-j)==1)-int(i==j and 0<i<n-1)
        for j in range(n)] for i in range(n)]
    C=[[1-int(i==j)-B[i][j] for j in range(n)] for i in range(n)]
    assert sorted(path_matrices(n))==sorted([B,C])
    print('Path order',n,'allowed internal matrices',B,C)

if __name__=='__main__':
    for size,cap,max_count in ((11,5,8),(16,10,6)):
        counts=[r for r in range(1,31)
                if size**2*r <= (size+cap*(r-1))*(30-r)]
        assert max(counts)==max_count
        print('Subset size',size,'possible counts',counts)
    nonsquares()
    configs=list(possibilities())
    print('Remaining component multisets',len(configs))
    for h,paths,cycles in configs: print('h =',h,'paths',paths,'cycles',cycles)
    assert len(configs)==7
    path_check(3)
    path_check(6)
