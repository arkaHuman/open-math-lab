"""Exact arithmetic for the finite inequalities in the proof of A402716.

No third-party packages. Compares F, including the constant of the
independence indicator. Subtract one for the OEIS sequence.
"""
def g(total, groups):
    q, r = divmod(total, groups)
    return (groups+r) * 2**q - groups

def construction(n, k):
    return 2**k - k + 2**(k-1)*g(n-k, k)

def target(n):
    return min(construction(n, k) for k in range(1, n+1))

def verify():
    small = [target(n) for n in range(1, 12)]
    if small != [1, 2, 4, 6, 10, 14, 22, 30, 41, 57, 73]:
        raise ValueError(small)
    print("Small targets for F:", small)
    print("Predicted OEIS values:", [target(n)-1 for n in range(1, 26)])
    balanced, cases = [], 0
    for n in range(4, 1024):
        costs = [construction(n,k) for k in range(1,n+1)]
        t = min(costs)
        if costs.count(t) != 1:
            raise ValueError((n, "tied clique sizes"))
        if n < 12:
            continue
        # k=1 is a star. k >= t.bit_length() has F >= 2^k > t.
        for k in range(2, t.bit_length()):
            if 2**k > t:
                continue
            x = n - 2*k
            if x < 0:
                raise ValueError((n,k,"negative x"))
            if not x:
                balanced.append((n,k))
                if 3 * 2**(k-1) <= t:
                    raise ValueError((n,k,t))
                continue
            cases += 1
            bound = 2**k * (1 + g(x, k-1))
            if bound <= t:
                raise ValueError((n,k,t,bound))
    print("Balanced cases needing the deletion argument:", balanced)
    print("Checked", cases, "positive-excess (n,k) pairs.")
    print("Unique minimizing size for 4 <= n < 1024. Strict bounds for 12 <= n < 1024 hold.")

if __name__ == "__main__":
    verify()
