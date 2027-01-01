"""Integer-only regression tests for the estimates in README.md.

All counts in the script concern 2x + z = 3y with x != y, both orientations.
The proof in the note does not rely on finite enumeration.
"""
from itertools import combinations, product


def check_cell():
    """Check the chain estimate, including the 1/4 rounding term."""
    tests = 0
    for u, w, v in product(range(13), repeat=3):
        # The kth nested chain (zero-indexed) has length u+w-1-2*k.
        count = sum(min(v, u+w-1-2*k) for k in range(min(u,w)))
        for l in range(6*min(u,w)+1):
            # lambda = l/6. Multiply by 36.
            assert 36*count <= (6*u-l)*(6*w-l)+6*l*v+9
            tests += 1
    return tests


def rows(limit):
    """Generate all six-cell nonnegative integer profiles through given size."""
    def compositions(n, k):
        if k == 1:
            yield (n,)
        else:
            for i in range(n+1):
                for tail in compositions(n-i, k-1):
                    yield (i,) + tail
    for n in range(1,limit+1):
        yield from compositions(n,6)


def check_rows(limit):
    """Check the chosen chain cutoffs, prior to adding rounding errors."""
    tests = [0,0]
    for v in rows(limit):
        # v[i,h] is the number of z values paired to x in grandchild i.
        z = [v[2*i]+v[2*i+1] for i in range(3)]
        u = z[-1:]+z[:-1]
        a = sum(u)
        source_bias = sum(v[::2])-sum(v[1::2])
        for b in range(1,a+1):
            for small in range(b//2+1):
                w = [b-small,small]
                if 3*small >= b:
                    case = 0
                    # Use denominator 12 for the optimal cutoff.
                    cut = [min(12*small,a+3*b)]*2
                    target = 144*a*b-12*(a+3*b)*cut[0]+6*cut[0]**2
                else:
                    case = 1
                    cut = [8*b-12*small,12*small]
                    target = 48*(2*a*b-b*b+(b-3*small)*max(0,source_bias))
                total = 0
                for i in range(3):
                    for h in range(2):
                        l = min(12*u[i],cut[h])
                        assert 0 <= l <= 12*w[h]
                        total += 12*l*v[2*i+h]+(12*u[i]-l)*(12*w[h]-l)
                assert total <= target, (u,v,b,w,total,target)
                if case == 0:
                    assert target <= 48*(2*a*b-b*b)
                tests[case] += 1
    return tests


def bias(a):
    return sum(1 if x%2==0 else -1 for x in a)


def defect(a,b):
    """Three times the possible error from aligned parity biases."""
    if len(a)<len(b):
        a,b = b,a
    if len(a) == len(b) or bias(a)*bias(b)<=0:
        return 0
    small = (len(b)-abs(bias(b)))//2
    return max(0,len(b)-3*small)*abs(bias(a))


def recurse(a):
    if len(a) < 2:
        return 0,0,0
    children = [{x for x in a if x%3==r} for r in range(3)]
    children = [c for c in children if c]
    count, pairs, loss = 0,0,0
    for c in children:
        t,p,l = recurse({x//3 for x in c})
        count,pairs,loss = count+t,pairs+p,loss+l
    for x,y in combinations(children,2):
        n = sum(3*j-2*i in x for i in x for j in y)
        n += sum(3*i-2*j in y for i in x for j in y)
        d = defect(x,y)
        assert 6*n <= 4*len(x)*len(y)+2*d+9
        count,pairs,loss = count+n,pairs+1,loss+d
    return count,pairs,loss


def check_sets(diameter):
    tests = 0
    for mask in range(1,2**(diameter+1)):
        a = {x for x in range(diameter+1) if mask >> x & 1}
        n = len(a)
        t,p,l = recurse(a)
        assert t == sum(3*y-2*x in a for x in a for y in a if x!=y)
        assert 2*p <= 3*(n-1)
        assert 6*t <= 2*n*(n-1)+9*p+2*l
        tests += 1
    return tests


def check_layers():
    """Count both directions directly in the local counterexample."""
    tests = 0
    for k,b in product(range(2,7),range(1,6)):
        m = 3*2**(k-1)*b
        x = {(-2)**j*(1+6*i) for j in range(k) for i in range(m)}
        y = {3*2**k*j for j in range(b)}
        assert len(x) == k*m and len(y) == b
        assert all(i%3 == 1 for i in x) and all(j%3 == 0 for j in y)
        forward = sum(3*j-2*i in x for i in x for j in y)
        reverse = sum(3*i-2*j in y for i in x for j in y)
        assert forward == (k-1)*m*b - 3*(2**(k-1)-1)*b*(b-1)//2
        assert reverse == 0
        assert 2*k*forward >= (2*k-3)*len(x)*len(y)
        if k == 6:
            assert 4*forward >= 3*len(x)*len(y)
            assert 6*forward > 4*len(x)*len(y)+9
        tests += 1
    return tests


if __name__=="__main__":
    print("Rounded single-cell checks",check_cell())
    print("Cutoff checks (moderate, skewed)",check_rows(12))
    print("Nonempty subsets of {0,...,14}",check_sets(14))
    print("Layered counterexamples and boundary cases",check_layers())
