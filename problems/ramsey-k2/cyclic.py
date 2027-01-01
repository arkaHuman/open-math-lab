def cyclic(n):
    for i in range(1<<(n//2)):
        r = sum(1<<a for a in range(1,n) if (i>>(min(a,n-a)-1)) & 1)
        b = ((1<<n)-2)^r
        def codeg(x): return max(bin(x&((x<<k)|(x>>(n-k)))).count('1') for k in range(1,n//2+1))
        yield codeg(r),codeg(b),r
if __name__ == '__main__':
  for n in [22,25,27,28,29,30,33]:
    target=[(s,t) for s,t,m in [(3,11,22),(4,11,25),(5,11,28),(6,11,29),(7,11,33),(5,8,22),(6,10,27),(7,10,29)] if n>=m]
    best={s:(n,0) for s,t in target}
    for a,b,r in cyclic(n):
      for s,t in target:
        if a<s: best[s]=min(best[s],(b,r))
    print(n,[(s,t,best[s]) for s,t in target],flush=True)
