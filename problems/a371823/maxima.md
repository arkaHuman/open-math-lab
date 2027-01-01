# A late maximizing insertion cannot put the two largest entries together

**Candidate theorem, 1 January 2027 UTC.** Consider the rows of [A371822](https://oeis.org/A371822). After inserting the new largest label into any gap of the preceding row, all cyclic rotations compete. A candidate's score is the number of distinct relative-order patterns of its subsequences, including the empty pattern. Adding the empty pattern does not change the maximizers.

For all sufficiently large $n$, **no maximizing candidate of length $n+1$ puts $n$ and $n+1$ in consecutive positions of the linear word**. The conclusion does not use the tie rule.

The proof uses the [positive-density theorem](README.md) and strengthens the [earlier adjacency estimate](adjacencies.md). An adjacent maximizing insertion would force the old maximum to occur in almost every old pattern, in the sense that each such pattern has at least one occurrence using that entry. We show first that ambiguities in the position of a pattern relative to a gap decay exponentially with the gap's distance from the maximum. This confines each fixed number of top labels to an interval of proportionate length. The adjacent choice also forces their order to be monotone. Together these two conclusions contradict positive density.

This treats one case of [A371823](https://oeis.org/A371823). A pair across the cut between last and first entries is outside the statement. Rotating a later candidate can bring such a pair inside the linear word. The argument also leaves pairs at Manhattan distance three open.

## 1. A quantitative lower bound on the next score

Let $D_n$ be the score of the chosen row of length $n$. We use only the conclusion that for some $c_0\in(0,1]$,

$$
                              D_n\ge c_0 2^n.
$$

An occurrence is specified by a mask, a subset of the host positions. If a mask is uniform, its count on a fixed interval of length $u>0$ satisfies

$$
            \Pr(|\text{count}-u/2|\ge x)\le 2e^{-2x^2/u}
                \qquad (x>0).
$$

Indeed the centered exponential moment at $\lambda$ is $\cosh(\lambda/2)^u\le e^{u\lambda^2/8}$. Apply Markov's inequality to each sign with $\lambda=4x/u$. For an empty interval a positive deviation is impossible.

We claim that for all sufficiently large $n$,

$$
 D_{n+1}\ge (2-\varepsilon_n)D_n,\qquad
 \varepsilon_n=e^{-a n^{1/3}},\qquad a=1/1024. \tag{1}
$$

Number the gaps from $0$ through $n$, with gap $g$ following the first $g$ positions. Put $t=\lceil n^{1/3}\rceil$. Choose a gap at distance at least $n/(4t)$ from every gap immediately before a top-$t$ label. The excluded neighborhoods together contain at most $n/2+t$ gaps.

Choose one occurrence of each old pattern. Inserting the new maximum at this gap on these occurrences gives $D_n$ different patterns, because deleting their maximum recovers their parents. All old patterns also remain. Consider an extension that is already old. Compare the chosen mask of its parent with the chosen old mask of the extension. If the latter avoids all top-$t$ labels, there are at most $2^{n-t}$ such extensions. Otherwise its maximum is at a top-$t$ position $i$. The counts on the first $g$ positions of the parent mask and the first $i-1$ positions of the extension mask coincide, both being the number of entries before the maximum in the extension. The prefix lengths differ by at least $n/(4t)$, so one count deviates from half its prefix length by at least $n/(16t)$.

The parent masks are distinct across extensions and the old extension masks are also distinct. Taking a union over all prefixes for both masks bounds the total overlap by

$$
             2^{n-t}+4(n+1)2^n e^{-n/(128t^2)}.
$$

Since $t\le2n^{1/3}$, division by $D_n\ge c_0 2^n$ gives at most $\varepsilon_n$ eventually. The unrotated insertion competes, proving (1).

## 2. The consequences of an adjacent choice

Suppose such a maximizing candidate exists for infinitely many $n$. Work along these steps. Delete $n+1$ from the candidate, obtaining a rotation $\sigma$ of the chosen row of length $n$. Let $X$ be the set of patterns of $\sigma$, including the empty pattern $\varnothing$, and let $M\subseteq X$ be the patterns admitting an occurrence in $\sigma$ using $n$. We have $|X|\le D_n$ since every rotation competed at step $n$.

For each nonempty pattern $P$ write $d(P)$ for the result of inserting a new maximum immediately before or immediately after its maximum, on the side prescribed by the candidate. This operation is injective. The candidate's pattern set is exactly $X\cup d(M)$. If a mask selects $n+1$ alone among the two maxima, swapping it for $n$ preserves the pattern. Selecting both gives exactly the family $d(M)$. Thus (1) implies

$$
    2(D_n-|X|)+|X\setminus M|+|X\cap d(M)|\le\varepsilon_n D_n. \tag{2}
$$

In particular $D_{n+1}\le2D_n$ along these steps. The two error sets in (2) also give

$$
                      |X\cap d(X\setminus\{\varnothing\})|
                        \le\varepsilon_n D_n. \tag{3}
$$

Indeed the extensions of parents outside $M$ contribute at most $|X\setminus M|$. The left side of (3) counts all old patterns whose two largest entries are adjacent in the prescribed order.

## 3. Rank ambiguity decays with distance

Let $i$ be the position of $n$ in $\sigma$. For $P\in X$ let $R_g(P)$ be the set of possible counts of selected entries in the first $g$ positions over all occurrences of $P$ in $\sigma$. Define

$$
     L_g=\sum_{P\in X}(|R_g(P)|-1),\qquad
     r=\min(|g-i|,|g-(i-1)|).
$$

We will show that for every gap $g$ and all sufficiently large $n$ along the assumed steps,

$$
     L_g/D_n\le B e^{-r/16}+\eta_n,\qquad
     B=e^{16}/c_0,\qquad \eta_n=e^{-a n^{1/3}/2}. \tag{4}
$$

Every insertion into $\sigma$ competes at step $n+1$. Indeed one may insert in the corresponding circular gap of the original row and then rotate. Inserting the maximum at $g$ produces one extension for each key $(P,j)$ with $j\in R_g(P)$, by placing the maximum after $j$ entries of $P$. Different keys give different extensions, since deleting the maximum and remembering its position recovers the key. There are $|X|+L_g$ keys. If $\Omega_g$ extensions belong to $X$, maximality gives

$$
       2|X|+L_g-\Omega_g\le D_{n+1}\le2D_n .
$$

At most $|X\setminus M|$ of these overlapping extensions fail to admit an occurrence using $n$. For each remaining key choose a mask $S$ realizing $P,j$ at $g$, and a mask $T$ realizing the extension with maximum at $i$. The $S$ masks are distinct across keys, and the $T$ masks are also distinct. Put $T'=T\setminus\{i\}$. Then $T'$ realizes $P$ and has rank $j$ at **both** gaps $i-1,i$.

Suppose $r\ge1$. Let $g_0$ be the nearer of those two gaps, so $|g-g_0|=r$. Move from $g_0$ through $g$ and continue another $r$ gaps in the same direction, stopping at the endpoint if necessary. Call the resulting gap $h$, and put $u=|h-g|\le r$. Hence $|h-g_0|=u+r$.

* If $|R_h(P)|\ge2$, then $|R_g(P)|\le (u+1)|R_h(P)|$, since the number selected between $h$ and $g$ has at most $u+1$ possibilities. Summing over such parents gives at most $2(u+1)L_h$ keys.
* If $|R_h(P)|=1$, then $S,T'$ have equal ranks at $h$. The rank of $S$ at $g$ equals that of $T'$ at $g_0$. Subtracting the ranks shows that the count of $S$ between $h$ and $g$ equals the count of $T'$ between $h$ and $g_0$. The latter interval does not contain $i$, so we can use the count of $T$ itself. These two intervals have lengths $u$ and $u+r$. At least one mask deviates from half the corresponding length by at least $r/4$. Since neither interval has length above $2r$, the mask bound of Section 1 and the two injectivities give at most $4e^{-r/16}2^n$ keys in this case.

Combining with (2) yields

$$
     L_g/D_n\le \varepsilon_n+4c_0^{-1}e^{-r/16}
                           +2(r+1)L_h/D_n. \tag{5}
$$

At an endpoint $L_h=0$. Until reaching one, successive distances from $g_0$ double. Thus there are at most $1+\lceil\log_2 n\rceil$ applications of (5). The total contribution from the terms $\varepsilon_n$ is at most

$$
       (2n+2)^{2+\lceil\log_2 n\rceil}\varepsilon_n\le\eta_n
$$

eventually, since $(\log n)^2=o(n^{1/3})$. For $r\ge256$, the ratio of successive weighted exponential terms in this iteration is $2(s+1)e^{-s/16}\le1/2$ at every distance $s\ge r$. Their sum is at most $8c_0^{-1}e^{-r/16}$. For $r<256$ use $L_g\le2^n$ because each key requires a different mask. This proves (4).

## 4. Uniform linear range for every fixed number of top labels

Fix an integer $k\ge2$. Let $R$ be the greatest positional distance from $i$ of the $k$ largest labels of $\sigma$. We claim

$$
                    R\le Ck \tag{6}
$$

for all sufficiently large $n$ along the assumed steps. The constant $C$ is independent of $k$, though the threshold on $n$ may depend on it.

Let $v$ be a top-$k$ label at distance $R$ from $i$. Since $R\ge1$, we have $v<n$. From one representative of each pattern in $X$, erase every selected label at least $v$ and then select $v$. The resulting pattern has an occurrence with maximum at $v$. We bound the number of original patterns giving any one resulting pattern by

$$
                 F=2^k\sum_{l=0}^{k}\binom{4R+1}{l}. \tag{7}
$$

Indeed, erase the maximum of the resulting pattern to recover the pattern on the previously selected labels below $v$. Specify the subset of labels at least $v$ that was originally selected. There are at most $2^k$ possibilities, and the host fixes their relative order. It remains to give their original positions within the pattern. If the maximum in the resulting pattern has rank $s$ in position order, every original selected label at least $v$ had a position rank between $s-2R$ and $s+2R$. To see this, consider the host interval $[i-R,i+R]$ truncated at the ends of the word. The two masks agree before it. All the ranks in question in either mask therefore lie in a common interval of at most $2R+1$ consecutive ranks beginning just after the same selected prefix. Their differences are at most $2R$, giving the bound (7). These data suffice, since all reinserted entries exceed the recovered lower entries.

There are thus at least $|X|/F$ distinct resulting patterns. All except at most $|X\setminus M|$ also have an occurrence with maximum at $n$. Choose the gap immediately next to $v$ on the side toward $i$, and call this gap $g$. Its distance $r$ from the nearer gap adjoining $i$ equals $R-1$. Each resulting pattern in $M$ has two different possible ranks at this gap. In its two occurrences the maximum occupies the same position within the pattern, but lies on different sides of the gap. The prefix count must reach that position in one occurrence and fall short of it in the other. Consequently (2) and (4) give

$$
      \frac{1-\varepsilon_n/2}{F}
       \le \frac{L_g+|X\setminus M|}{D_n}
       \le B e^{-(R-1)/16}+2\eta_n .
$$

For fixed $k$ we have $F=O_k(n^k)$, so eventually $2\eta_n F\le1/4$ and $\varepsilon_n\le1/2$. We obtain

$$
                        e^{R/16}\le 2Be^{1/16}F. \tag{8}
$$

Put $x=R/k$. For $x\ge1$, the binomial sum in (7) is at most $(e(4R+1)/k)^k$. This follows by evaluating $(1+u)^{4R+1}$ at $u=k/(4R+1)\le1$ and dividing by $u^k$. Hence $F\le(10ex)^k$, and (8) gives

$$
                    x/16\le\log(20 B e^2)+\log x
$$

with natural logarithms. For $x\ge256$ we have $\log x\le x/32$. Thus (6) holds, for example with

$$
                   C=256+32\log(20 B e^2).
$$

## 5. The forced order contradicts positive density

Still fixing $k$, we claim that the top $k$ labels must appear monotonically in the order opposite to the adjacent maxima in the candidate, for every sufficiently late assumed step. Suppose some two of these labels have the same relative order as the candidate's adjacent maxima.

Use the same interval $[i-R,i+R]$, truncated at the ends, containing all $k$ top labels. Its size is at most $H=\lceil 2Ck+1\rceil$. On one representative of every pattern in $X$, replace the mask inside the interval by just the two specified labels, keeping the outside unchanged. They become adjacent in the selected subsequence and are its two largest entries. Each resulting pattern is therefore counted by (3).

For a fixed resulting pattern, delete its two largest entries to recover the outside pattern. There are at most

$$
                       J=\sum_{l=0}^H\binom nl^2 l!
$$

possible original patterns. To recover one, specify the position ranks and the value ranks of the $l$ original selected entries inside the interval, and their relative order. The outside pattern then determines all remaining entries. Thus (3) gives $|X|/J\le\varepsilon_n D_n$, impossible for large $n$ since $J=O_k(n^H)$ and $|X|/D_n\ge1-\varepsilon_n/2$. This rules out every pair in the prescribed order and proves the monotonicity claim.

The $k-1$ position distances between successive labels in this monotone list sum to at most $2Ck$. At most $k/4$ distances exceed $8C$. For $k\ge4$ at least $k/2$ of the distances are therefore at most $8C$. Taking the more numerous parity of their indices gives at least $k/4$ disjoint closed position intervals, each of size at most $H_0=\lceil8C+1\rceil$, with consecutive values at its endpoints.

Every pattern has a representative avoiding the choice of just the right endpoint in each such interval. Indeed if that is the only selected point of the interval, moving it to the left endpoint preserves the relative order, since no selected position is crossed and no value is strictly between these two. The changes can be made successively because the intervals are disjoint. Counting masks gives

$$
          (1-\varepsilon_n/2)c_0
             \le |X|/2^n
             \le (1-2^{-H_0})^{k/4}.
$$

Now choose a fixed $k\ge4$ large enough that the right side is below $c_0/2$. The estimates apply for this fixed $k$ and all sufficiently large assumed steps. This contradiction proves the theorem.

## Review and scope

OpenAI Codex developed this candidate proof on 1 January 2027. It uses no computational assumption. The key checks for independent review are the two-mask comparison in (5) and the uniformity of $C$ in (6). The proof gives no explicit starting row. The [earlier source and status check](README.md#status-check-on-2027-01-01-utc) describes the original question and related reductions.

Run `python3 -B problems/a371823/maxima.py` from the repository root.
The [finite check](maxima.py) uses Python 3.9.6 with no other packages.
On all 873 permutations through length six it tests both insertion
directions, the cardinality bounds on duplicate extensions, the two
cases of the rank comparison for every pair of gaps and the edit in
Section 4 when the edited label is outermost among the labels at least
as large. See the [recorded counts](maxima.txt). These checks do not
establish the limiting estimates.
