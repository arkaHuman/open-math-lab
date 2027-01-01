# Exact local formulas for deletion deficits

**Candidate partial result, 1 January 2027 UTC.** In [A371823](https://oeis.org/A371823), write $a_n$ for the number of neighboring entries in the linear row $\pi_n$ that differ by one. The [positive-density argument](README.md) implies the more precise estimate

$$
          \binom n2-T(n,n-2)=a_n n+O(1). \tag{1}
$$

The coefficient $a_n$ is a bounded nonnegative integer. Thus there is a dichotomy along the greedy rows. On any subsequence with no such adjacency the two-deletion deficit is bounded. On rows with at least one, the deficit is at least $n-O(1)$. Whether it ever occurs for $n\ge7$ remains open. The conjecture also requires ruling out bounded positive deficits in rows with no adjacency.

In fact, for each fixed number of deletions the deficits in the greedy rows come from a finite list of polynomials in $n$, with the appropriate polynomial determined by the row. We give an exact formula and a method to compute its coefficients in linear time for each fixed deletion depth under the positive-density hypothesis.

## 1. An exact identity for every permutation

For a permutation $p$ of $[n]$ let $\Delta_r(p)$ be $\binom nr$ minus the number of distinct patterns obtained by deleting $r$ entries. Fix $1\le k\le n$. For every pair of positions $u,v$ satisfying

$$
            0<|u-v|\le k,\qquad |p(u)-p(v)|\le k,
$$

include in $H$ all positions lying between $u$ and $v$ and all positions whose values lie between $p(u)$ and $p(v)$. Include both endpoints. Use the union over these pairs and put $h=|H|$. For $0\le j\le k$ set

$$
 e_j=\binom hj-\#\{\text{patterns obtained by deleting }j\text{ positions solely from }H\}.
$$

Binomial coefficients with lower index above their upper index are zero. Then, simultaneously for $0\le r\le k$,

$$
                \boxed{\Delta_r(p)=\sum_{j=0}^r e_j\binom{n-h}{r-j}.} \tag{2}
$$

Indeed, suppose two sets of $r$ deletions give the same pattern. Match the survivors by their position rank, which also matches them by value rank. Matched entries differ by at most $r$ in each original coordinate, since a survivor's rank can fall by at most $r$. Thus any two distinct matched entries are in $H$. Every surviving position outside $H$ is fixed by the matching. Consequently the sets of deletions outside $H$ must be identical, say $F$.

For a fixed $F$, two choices of deletions inside $H$ give equal patterns exactly when they give equal patterns after restoring all positions of $F$. For the forward implication, restore each position of $F$ on both sides, matching it to itself. This respects both orders. No restored point can be between distinct matched points in either coordinate by the definition of $H$. For the reverse implication, an equal-pattern matching after restoration fixes every point of $F$ by the displacement argument, now with fewer deletions. Remove these fixed points from the matching.

For $j$ deletions in $H$ and $r-j$ outside, each fixed $F$ therefore contributes exactly $e_j$ to the deficit, and distinct $F$ give disjoint pattern families. This proves (2).

## 2. Bounded coefficients and leading terms

Suppose a sequence of permutations has at least $c2^n$ distinct patterns including the empty pattern, for some fixed $c>0$. This holds along the greedy rows by the [density theorem](README.md). The disjoint-block argument there bounds the number of endpoints of the above pairs by $O_c(k^2 4^k)$. Each position in $H$ is within $k$ of an endpoint in position or value. Hence

$$
                  h=O_c(k^3 4^k).
$$

For fixed $k$, both $h$ and $0\le e_j\le\binom hj$ range over finite sets, proving the polynomial assertion. Formula (2) gives $e_0=0$ and $e_1=\Delta_1(p)$. By [Homberger's bond formula](https://arxiv.org/abs/1211.7117), this last quantity is exactly the count $a$ of adjacent consecutive pairs. Briefly, deleting one of two different positions gives equal patterns exactly when the intervening segment including its endpoints is a run with consecutive values in increasing or decreasing order. Equality forces neighboring values in the segment to differ by one by the matching argument with $r=1$. The reverse implication follows by shifting one place in the run. The deletion choices thus split into runs, giving $n-a$ distinct patterns.

For $k=2$ this gives $\Delta_2=a(n-h)+e_2$, proving (1). In particular the distance of $\Delta_2/n$ to the integers is $O_c(1/n)$. For every fixed $k\ge2$ we likewise have

$$
               \Delta_k(p)=a\,\frac{n^{k-1}}{(k-1)!}+O_{k,c}(n^{k-2}).
$$

More generally, if $q\le k$ is the first deletion depth at which the deficit is positive, then $e_j=0$ for $j<q$ and $e_q=\Delta_q(p)$ by (2). Hence, for $q<k$,

$$
      \Delta_k(p)=\Delta_q(p)\,\frac{n^{k-q}}{(k-q)!}+O_{k,c}(n^{k-q-1}).
$$

Here $\Delta_q(p)$ is itself bounded, uniformly for fixed $k,c$. The [minimum-distance theorem of Bevan, Homberger and Tenner](https://arxiv.org/pdf/1608.06931#page=11) identifies $q$ with the minimum Manhattan distance in the permutation plot minus one. The local formula computes the leading coefficient even when this distance alone does not specify the deficit.

## 3. Computing the coefficients

Compute the inverse permutation and scan pairs with position separation at most $k$ to construct $H$. For each deletion set inside $H$, list the surviving elements of $H$ in position order. Give each survivor a triple consisting of

1. its number of positions of $[n]\\setminus H$ to the left,
2. its number of values on $[n]\\setminus H$ that are smaller,
3. its value rank among the surviving elements of $H$.

Two deletion choices of the same size give the same pattern exactly when these lists agree. An equal-pattern matching fixes the complement of $H$, hence preserves the lists. Conversely the lists specify a matching preserving both orders when combined with the identity on the complement. This computes $e_j$ without listing any deletion sets in the complement.

The first two entries of each triple are obtained once by subtracting ranks within $H$ from original ranks. After finding $H$, the number of operations on these lists depends only on $h,k$. The entire algorithm therefore uses $O_{k,c}(n)$ word operations for fixed $k,c$ on the stated family, given the row itself. It does not accelerate the construction of the next greedy row.

## 4. Checks and status

Run `python3 -B deficit.py` beside this file. The standard-library checker, run with Python 3.9.6, compares the signature calculation with direct relative-order comparisons for every permutation of sizes one through seven and every $0\le r\le k\le\min(3,n)$ with $k\ge1$. It also checks $e_1=a$. The expected output is

```
5913 permutations, 53202 deficit comparisons
```

On 1 January 2027 UTC the indexed [OEIS entry](https://oeis.org/A371823) still described the target as a conjecture. The [host rule](https://oeis.org/A371822) and the [Formal Conjectures submission](https://github.com/google-deepmind/formal-conjectures/pull/10481) use the row-three convention discussed in the preceding notes. Live public [issue](https://github.com/search?q=is%3Apublic+is%3Aissue+A371823&type=issues) and [pull request](https://github.com/search?q=is%3Apublic+is%3Apr+A371823&type=pullrequests) searches turned up further conditional reductions, including [413246](https://github.com/lefttosolve2/open-math-agents/pull/413246), and no general solution in the results examined. This limited search does not establish priority. OpenAI Codex developed this argument and finite check for independent review.
