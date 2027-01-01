"""Necessary constraints for prime-order symmetries at (5,14), order 32."""
from itertools import product
from math import isqrt


from review29sym import allowed, negate, OVERLAP


def lift(K, visits):
    degrees = [sum(row)+int(i<4) for i,row in enumerate(K)]

    def compatible(i, j, v, w):
        for h in range(int(i == j), 5):
            r = int(i//2 == j//2 and i < 4) + sum(OVERLAP[a][b][h] for a, b in zip(v, w))
            edge = (v[j] >> h) & 1
            blue = 30-degrees[i]-degrees[j]+r+2*edge
            if r > 4 or blue > 13:
                return False
        return True

    def search(previous):
        i = len(previous)
        visits[i] += 1
        if i == 6:
            raise AssertionError(("possible lift", K, previous))
        choices = [(negate(previous[j][i]),) if j < i else allowed(i, j, K[i][j])
                   for j in range(6)]
        for v in product(*choices):
            if compatible(i, i, v, v) and all(compatible(i, j, v, w)
                                            for j, w in enumerate(previous)):
                search(previous+[v])
    search([])


def sizes():
    for p in range(5, 33):
        if any(p % k == 0 for k in range(2, isqrt(p)+1)):
            continue
        for m in range(1, 32//p+1):
            f = 32-m*p
            if f > 14 or f > m+1:
                continue
            lo = max(0, (10-(f-1)+p-1)//p)
            hi = min(m, 13//p)
            if lo > hi or f*lo > m or (f >= 2 and p*(m-2*hi) > 13):
                continue
            yield p, m, f


def rows(i, edge):
    # cycles 0,1 red to fixed point A, 2,3 to B, and 4,5 to neither
    h = int(i < 4)
    for x in product(range(6), repeat=6):
        d = sum(x)+h
        if x[i] % 2 or not 10 <= d <= 13:
            continue
        if sum(q*(q-1) for q in x) + 4*h > 4*4-x[i]*max(0,23-2*d)-(4-x[i])*max(0,21-2*d):
            continue
        for t in (0,1):
            # Pair of fixed point t and any member of cycle i.
            r = x[2*t]+x[2*t+1]+edge*(i//2 == 1-t)
            blue = 30-d-(10+edge)+2*(i//2 == t)+r
            if r > 4 or blue > 13:
                break
        else:
            yield x, d


def match(x, d, i, y, e, j):
    if x[j] != y[i]:
        return False
    red = sum(q*p for q,p in zip(x,y)) + 5*(i//2 == j//2 and i < 4)
    return red <= 20-x[j]*max(0,23-d-e)-(5-x[j])*max(0,21-d-e)


def enumerate_rows(options, prev, counts, visits):
    i = len(prev)
    counts[i] += 1
    if i == 6:
        lift([x for x,d in prev],visits)
        return
    for x, d in options[i]:
        if all(match(x,d,i,y,e,j) for j,(y,e) in enumerate(prev)):
            enumerate_rows(options,prev+[(x,d)],counts,visits)


if __name__ == "__main__":
    assert list(sizes()) == [(5,6,2)]
    for edge in (0,1):
        options = [list(rows(i,edge)) for i in range(6)]
        counts = [0]*7
        visits = [0]*7
        enumerate_rows(options,[],counts,visits)
        print(edge, list(map(len,options)), counts, visits)
