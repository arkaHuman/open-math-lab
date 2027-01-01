# The number of distinct classical patterns in a uniform permutation

**Candidate theorem, 1 January 2027 UTC.** Let $P_n$ be uniform on permutations of $[n]$. Let $T_m(P_n)$ count the distinct relative-order patterns among all $m$-element subsequences, including $T_0=1$, and put $D(P_n)=\sum_m T_m(P_n)$. Then

$$
 \boxed{\mathbb E D(P_n)\sim e^{-2}2^n.}
$$

Two follow-ups address lengths changing with $n$. The [uniform estimate](profile.md) gives a candidate error of order $(\log n)^{12}/n$ for the expected normalized count and controls the full profile. The [sparse limit](sparse.md) predicts lognormal fluctuations when $m/n\to0$ with $m/n^{11/12}\to\infty$.

More generally, let $Z_2,Z_3,\ldots$ be independent Poisson variables with $\mathbb E Z_d=2(d-1)$. For each fixed $0<p<1$, put

$$
 W_p=\prod_{d=2}^\infty(1-p(1-p)^{d-1})^{Z_d}.
$$

If $m=m(n)$ and $m/n\to p$, then

$$
 \frac{T_m(P_n)}{\binom nm}\ \Longrightarrow\ W_p,
 \qquad
 \sum_{j=0}^n p^j(1-p)^{n-j} T_j(P_n)\ \Longrightarrow\ W_p. \tag{1}
$$

Both limits hold jointly, including for finitely many choices of $p$ and $m$, with the same $Z_d$. Their expectations converge to $\exp(-2(1-p)/p)$. Taking $p=1/2$ in the second limit gives the assertion about $D$.

These statements concern **uniform random permutations**. The [greedy permutation conjecture](https://oeis.org/A371823) is a different question. This argument resulted from studying collision blocks in that model.

## 1. Setup and the representative of a pattern

Give $n$ labeled points two independent uniform linear orders, called horizontal and vertical. Reading vertical ranks in horizontal order gives $P_n$. A mask $S$ is a subset of the points independent of the orders, sampled either uniformly among $m$-subsets or with each point included independently with probability $p$. Write $M=|S|$.

Among all occurrences of any one pattern, designate the occurrence with the lexicographically smallest increasing list of horizontal ranks. Conditionally on the two orders, the probability that $S$ is designated is exactly the corresponding left side of (1). Each pattern has one designated occurrence, and a mask's probability depends only on its size.

Two occurrences of the same pattern correspond to an injection $f:S\to[n]$ preserving both linear orders. Match by horizontal rank within the occurrences. The pattern condition gives vertical order preservation, and conversely. We show that with probability tending to one over the mask and the orders, *all* such maps from $S$ move only a few points.

## 2. Counting alternative occurrences

Condition on a particular $S$ with $M\ge\alpha n$ for a fixed $\alpha>0$. Fix an injection $f$ moving $r\ge1$ points. Its directed graph consists of $M-r$ fixed points, called anchors, and paths on the moved points ending outside $S$, unless it has a cycle of length at least two. Such a cycle is impossible in an order-preserving injection, since an increasing permutation of the vertices of a cycle must be the identity.

Suppose there are $t$ paths. They use $r$ arrows in total and $r+t$ vertices. The number of possible maps with these parameters is

$$
       \frac{(M)_r(n-M)_t}{t!}\binom{r-1}{t-1}, \tag{2}
$$

where $(x)_a=x(x-1)\cdots(x-a+1)$. Order the moved vertices, cut the list into $t$ nonempty paths and assign distinct terminal vertices outside $S$. The ordering of the paths gives the factor $t!$.

### One order

For one uniform linear order, the probability that a fixed map of this kind is increasing is at most

$$
      \frac{2^t 3^{r+t}(M-r+t)!}{(M+t)!}
       \le (18e/M)^r. \tag{3}
$$

Only the $M+t$ involved vertices matter. Each path is monotone in the order because a comparison between the first two vertices propagates to every subsequent pair by applying $f$. Choose one of two orientations for each path. Reverse the arrows on the decreasing paths so that every arrow now goes forward. Call the first vertex of each oriented path its root. No arrow can cross an anchor, since $f$ preserves order relative to a fixed point. Thus every path lies in one gap between anchors, including exterior gaps.

Record the relative order of the roots and anchors, giving $(M-r+t)!$ possibilities. This already determines which paths are in each gap and how many vertices occur there. Within each gap record a word with one symbol per vertex, using three symbols for a root, a nonroot of an originally increasing path and a nonroot of a reversed path. There are at most $3^{r+t}$ choices.

These data determine the entire order. The roots are known in sequence. Maintain two ordered lists of already read vertices still awaiting their successor, one per orientation. When reading a nonroot, take the successor of the earliest waiting vertex of its orientation. Indeed, among arrows of that orientation the heads occur in the order of the tails, by order preservation of $f$ for forward paths and of $f^{-1}$ for reversed paths. After reading any vertex with a successor, append it to the appropriate list. Invalid words can be ignored. This proves the numerator bound in (3). Finally $(M+t)_r\ge (M)_r\ge(M/e)^r$, since the geometric mean of the $r$ largest integers up to $M$ is at least $(M!)^{1/M}\ge M/e$.

### Two orders

The orders are independent. Multiply (2) by the square of (3). For a constant $C=C(\alpha)$, the expected number of order-preserving maps with these parameters is at most

$$
                        \frac{C^r n^{t-r}}{t!}.
$$

Writing $r=t+u$, the sum of these bounds over $r>R$ is at most

$$
          \sum_{t\ge1,\ u\ge0,\ t+u>R}
                \frac{C^t}{t!}\left(\frac Cn\right)^u .
$$

This tends to zero as $R\to\infty$, uniformly for $n\ge2C$, by domination by a summable series. Take $R=\lceil\log n\rceil$ with natural logarithms and $\alpha=p/2$. Under either sampling rule $M\ge\alpha n$ with probability tending to one. Markov's inequality now gives the promised simultaneous bound on the number of moved points.

## 3. Localizing the moves

Choose $g=\lceil(4/\alpha)\log n\rceil$ and $L=(R+1)(g+1)$. With probability tending to one, neither coordinate order has a run of $g$ unselected vertices. Given the mask with $M\ge\alpha n$, each specified interval of $g$ ranks is empty with probability at most $(1-\alpha)^g$. Use a union bound.

Given the two events proved so far, every moved arrow connects points at distance at most $L$ in each coordinate. Indeed no anchor lies between its endpoints in either order, and neither endpoint is an anchor. The interval between them, including both ends, contains at most $R$ selected vertices and at most $R+1$ runs of unselected vertices.

Call an unordered pair close if both coordinate distances are at most $L$. Its block consists of all vertices between its endpoints in either order, including the endpoints. With probability tending to one over the permutation alone, all blocks of different close pairs are disjoint. Here are the estimates, with horizontal ranks fixed and vertical ranks uniform.

* Pairs sharing an endpoint use $O(nL^2)$ horizontal triples. The required vertical distances have probability $O(L^2/n^2)$, so the expected count is $O(L^4/n)$.
* Two pairs on four distinct vertices with overlapping horizontal intervals use $O(nL^3)$ horizontal choices, and their two vertical differences are small with probability $O(L^2/n^2)$. The bound is $O(L^5/n)$, also valid with the axes interchanged.
* For disjoint horizontal intervals and disjoint vertical intervals, a common block vertex must be a fifth point in one of the two rectangles formed by crossing an interval of each pair. There are $O(n^2L^2)$ horizontal choices of the pairs. Given their four vertical ranks satisfying the distance tests, the probability of a fifth point in these rectangles is $O(L^2/n)$ by a union bound over the remaining horizontal ranks there. Including the probability $O(L^2/n^2)$ of the two vertical tests gives $O(L^6/n)$.

All bounds vanish because $L=O((\log n)^2)$ with a constant depending only on the fixed sampling parameter. On this event each block has size $d$ equal to the sum of its two coordinate distances. A third point between both endpoints in both orders would give another close pair sharing an endpoint.

## 4. Counting designated masks

Call a close pair forbidden for $S$ if its right endpoint is selected and every other point of its block is unselected. Such a mask is never designated. Replacing that endpoint by the left endpoint preserves both orders relative to the rest of the mask and gives a lexicographically earlier occurrence.

Conversely suppose $S$ is not designated and take an order-preserving map from it to an earlier occurrence. On the events of Sections 2 and 3 the moved arrows are close pairs. Two distinct arrows cannot give the same unordered pair since a two-cycle is impossible. Hence the moved arrows are pairwise disjoint, and each of their heads is unselected. No other selected point belongs to the block of an arrow. Anchors cannot lie inside it, and a different moved tail would belong to two blocks. At least one arrow must go left, since an earlier increasing list cannot be obtained by moving every entry to the right or keeping it fixed. Thus a forbidden pair exists.

Let $Y_n$ be the conditional probability that $S$ is designated given the two orders. Its expected absolute difference from the conditional probability of avoiding all forbidden pairs tends to zero, since the indicators agree on an event of probability tending to one.

For independent masks and disjoint blocks the avoidance probability is exactly

$$
                    \prod_{e\ \mathrm{close}}
                   (1-p(1-p)^{d(e)-1}). \tag{4}
$$

Here $d(e)$ is the Manhattan distance of the pair. For fixed-size masks the same formula holds with $p_n=m/n$ replacing $p$, up to an error tending to zero in mean. To see this, the expected number of close pairs is $O(L^2)$, by counting horizontal pairs then testing vertical distance. Outside an event of probability $O(1/L)$ there are at most $L^3$ pairs, so their blocks contain at most $2L^4$ points. For any given set of $h$ points, the fixed-size mask on it has the law of $h$ draws without replacement from $m$ ones and $n-m$ zeros. Its distance in total variation from independent draws with replacement is at most $\binom h2/n$, by coupling the sampled indices until the first repeat. This is $o(1)$ at $h\le2L^4$. In both models we have thus proved that $Y_n$ differs in mean absolute value from (4) by $o(1)$, taking $p_n=p$ in the independent case and using $p_n$ throughout the product.

## 5. Distance counts in the permutation plot

Let $Z_{n,d}$ count all unordered pairs at Manhattan distance $d$. For any fixed $b$, the vector $(Z_{n,d})_{2\le d\le b}$ converges to independent Poisson variables of means $2(d-1)$. Here is a factorial-moment proof.

Fix a list of $s$ required distances $d_1,\dots,d_s\le b$, allowing repeats. A mixed factorial moment counts ordered lists of distinct unordered pairs with these distances. Orient each pair from left to right. When the $2s$ endpoints are all distinct, prescribe for each edge its positive horizontal increment and its signed nonzero vertical increment. There are $2(d_j-1)$ choices for edge $j$. For fixed increments, choose its starting horizontal and vertical coordinates. The total number of assignments respecting the boundaries, with all horizontal coordinates distinct and all vertical coordinates distinct, is $n^{2s}+O_{s,b}(n^{2s-1})$. Each prescribed set of $2s$ plot points occurs with probability $1/(n)_{2s}$. This yields the product of the required means in the limit.

For any graph of the pairs with $v$ distinct vertices and $c$ connected components, choose a root position in the plot in each component. All relative positions along a spanning tree in that component are bounded in terms of $s,b$. There are $O_{s,b}(n^{2c})$ assignments, each valid assignment with probability $1/(n)_v$. If any endpoint is shared then $v\ge2c+1$, so these contributions vanish. There are finitely many such graphs for each fixed $s$. This proves convergence of every mixed factorial moment, hence the Poisson limit by the method of moments. For example, the first moments give tightness, higher moments give uniform integrability of each fixed polynomial, and the independent Poisson vector has a finite moment generating function around zero, which identifies any subsequential limit.

## 6. Removing the distance cutoff

For $n\ge2$ the expectation of $Z_{n,d}$ is at most $2(d-1)$. For fixed positive increments $a,b$ with $a+b=d$ there are $(n-a)_+$ horizontal pairs and the probability of vertical distance $b$ is $2(n-b)_+/(n(n-1))$. Their product is at most two.

All pairs at distances $d\le b$ are close eventually for each fixed $b$. Deleting the factors of (4) for $d>b$ changes the product in expected absolute value by at most

$$
             \sum_{d>b} 2(d-1)(1-p/2)^{d-1},
$$

for large $n$, since $p_n\ge p/2$. This tends to zero as $b\to\infty$. The analogous tail bound holds for the limit product. Finite products converge in distribution by Section 5 and $p_n\to p$. Truncating first and then sending $b$ to infinity proves (1), also jointly for any finite list since all approximations use the same distance counts. The limit product is positive almost surely since $\sum_d Z_d p(1-p)^{d-1}$ has finite expectation.

Both normalized statistics lie in $[0,1]$, so expectations converge. Independence and the Poisson probability generating function give

$$
 \mathbb E W_p
 =\exp\left(-\sum_{d\ge2}2(d-1)p(1-p)^{d-1}\right)
 =\exp(-2(1-p)/p).
$$

For $p=1/2$, the limit is nonconstant, with variance $e^{-4}(e^{2/9}-1)$, by squaring the factors and using $\sum_{d\ge2}2(d-1)4^{-d}=2/9$.

## 7. Multiplicity of the pattern seen by a mask

There is a second way to obtain the expectation. Let $B_n$ be the number of occurrences of the pattern of the sampled mask $S$, counting $S$ itself. In either sampling model

$$
               B_n\Longrightarrow 2^J,\qquad
        J\sim\operatorname{Poisson}\bigl(4(1-p)/p\bigr).
$$

Indeed, call a close pair available if the mask selects one of its endpoints and no other element of its block. On the events of Sections 2 and 3 every competing occurrence is obtained by swapping some subset of the available pairs. Conversely all such subsets work. The blocks are disjoint, so each individual swap preserves the pattern and leaves the other choices available. Distinct choices give distinct masks. Thus $B_n=2^{J_n}$ on those events, with $J_n$ the number of available pairs.

For any fixed distance cutoff, the limiting counts of available pairs are independent thinnings of the Poisson variables in Section 5. Given the orders and disjoint blocks, a distance-$d$ pair is available with probability $2p(1-p)^{d-1}$ under independent sampling. For fixed mask size use the same coupling as in Section 4. The expected number of available pairs beyond the cutoff under independent sampling, restricted to the disjoint-block event, has the tail bound from Section 6 multiplied by two. For the fixed-size model the coupling transfers the bound on the probability of any available pair in that tail, up to $o(1)$. Hence $J_n$ has a Poisson limit of mean $\sum_{d\ge2}4(d-1)p(1-p)^{d-1}=4(1-p)/p$.

In both models the conditional expectation of $1/B_n$ given the two orders is exactly $Y_n$, by grouping masks by pattern. Since $1/B_n$ is bounded, its mean tends to $\mathbb E[2^{-J}]=\exp(-2(1-p)/p)$, in agreement with Section 6.

## Finite checks

Run `python3 -B check.py` beside this note. The check used Python 3.9.6 and the standard library. It enumerates all injections from $[m]$ to $[n]$ with $1\le m\le n\le7$ to check (2) after discarding maps with nontrivial cycles. For (3) it takes every isomorphism type of anchors and nonempty path families on at most eight involved vertices and checks that distinct compatible linear orders have distinct codes. For Section 4 it takes every permutation on one to six points and every integer radius from one to the permutation size. Whenever the close-pair blocks are disjoint, it checks all masks for which every matched pair to any equivalent occurrence lies within that radius in both coordinates. It compares the forbidden-block test against direct lexicographic selection and checks the multiplicity formula from Section 7.

The run produced

```
Injections 16064
Map types and compatible linear orders (58, 24316)
Eligible masks with radii and forbidden masks (13522, 4214)
```

For the follow-ups, run `python3 -B profile_checks.py`. The [additional checks](profile_checks.py) test the conditional two-swap bijection and affected rows through order seven, the short-prefix substitution after restricting to the earlier points and one outsider through order seven, and fixed-mask probabilities through order twelve. See [recorded results](profile_checks.txt) and [two failed extensions](attempts/empty-and-sparse.md).

These checks concern finite identities only. They do not establish the asymptotic claims.

## Sources and limitations

Searches on 1 January 2027 UTC found the [withdrawn preprint of Borrás-Serrano, Byrne, Godbole and Veimau](https://arxiv.org/abs/2601.13194) on the expectation. Its withdrawal notice states that its main result was incorrect. Work on [consecutive patterns](https://arxiv.org/abs/2310.14071) uses a different model. For related geometry see [Bevan, Homberger and Tenner](https://arxiv.org/abs/1608.06931) on distinct patterns after a fixed number of deletions and [Blackburn, Homberger and Winkler](https://arxiv.org/abs/1706.01557) on the minimum Manhattan distance. The limited search did not locate a proof of (1) and cannot establish novelty.

This candidate proof was developed by OpenAI Codex and awaits independent review. The main points to check are the two-list decoding argument in (3), the simultaneous bound for all alternative masks and the necessity of disjoint blocks in Section 4. No inference for a deterministic greedy permutation follows from this random model.
