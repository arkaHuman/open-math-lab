# A candidate proof of $R(K_{2,3}, K_{2,15})=27$

**Checked 2027-01-01.** The [ramsey-cells table](https://github.com/alejandrozarco/ramsey-cells/blob/main/k2-rows-12-15/README.md) gives 27–28. The [computation record](https://github.com/alejandrozarco/ramsey-cells/blob/main/FINDINGS.md) and [Quantavane's later table](https://quantavane.com/exact-values/) do not report this exact value. The ordinary complete-graph host is essential throughout.

The lower bound is prior work. To check it locally, a graph on two orbits of size 13 has red neighborhood masks 2728128 and 16813217 for the first vertex in each orbit. Translate each mask by the vertex offset simultaneously within both orbits. All 325 pairs have at most two common red neighbors and fourteen common blue neighbors. The commands below check this locally generated example.

## Degrees at order 27

Suppose an avoiding coloring of $K_{27}$ exists. Let $d_i$ be the red degree of vertex $i$ and $r_{ij}$ the red codegree of distinct $i,j$. We have $r_{ij}\le2$. The blue codegree is

$$
25-d_i-d_j+2[ij\text{ red}]+r_{ij}\le14.
$$

In particular $d_i+d_j\ge11$. Summing all red codegrees over **ordered** pairs gives $\sum_i d_i(d_i-1)\le 27\cdot26\cdot2=1404$. A degree at most three would make every other degree at least eight, giving at least $26\cdot8\cdot7=1456$.

For a vertex of degree $d$ let $S$ and $T$ be its red and blue neighborhoods. Every vertex of $S$ has at most fourteen blue neighbors in $T$. Each vertex of $T$ has at most two red neighbors in $S$. Moreover, no two vertices of $T$ can have the same two red neighbors in $S$, since that pair would have three common red neighbors including the original vertex. Thus the number of red edges across this cut satisfies

$$
d(12-d)\le e_R(S,T)\le 26-d+\binom d2.
$$

For $d=4,5,6$ the lower bounds are $32,35,36$ versus upper bounds $28,31,35$. Hence every red degree is at least seven. At vertex $i$, summing $r_{ij}$ over $j\ne i$ gives $\sum_{k\in N_R(i)}(d_k-1)\le52$, so $6d_i\le52$ and $d_i\le8$.

Some vertex has degree seven, as otherwise every term $d_i(d_i-1)$ would be 56. From now on, a **low** vertex has degree seven and a **high** vertex degree eight. The codegree conditions reduce to the single rule

$$
r_{ij}\le 2-[i,j\text{ both low and }ij\text{ red}]. \tag{1}
$$

Indeed, the blue cap can improve the red cap only on a red edge between low vertices, where it requires $r_{ij}\le1$.

## All neighborhoods of a low vertex

Fix any low root. The sets $S,T$ above have sizes seven and nineteen. The following enumeration in [order27.cpp](order27.cpp) uses only relabeling and necessary conditions. It assumes no automorphism of the unknown coloring.

1. For $g=0,\ldots,7$, label the first $g$ vertices of $S$ high and the rest low. Write $h_i$ for this indicator. Enumerate the red graph $A$ on $S$ by including or omitting each of the 21 possible edges. By (1) with the root, $\deg_A(i)\le1+h_i$. The recursion `chooseA` cuts off a branch only on exceeding this bound.
2. Write $Y_j\subset S$ for the red neighbors of $j\in T$ in $S$. These sets have size at most two and their two-element members do not repeat. Each $i\in S$ must occur $6+h_i-\deg_A(i)$ times. Put
$$
m=38-\sum_{i\in S}(6+h_i-\deg_A(i)).
$$
Thus $m$ counts missing incidences compared with nineteen pairs. Discard negative $m$. The degree bound in step 1 gives $m\le3$.
3. Let $C$ consist of the pairs of $S$ absent among the $Y_j$. With $e$ empty sets, the number of singletons is $m-2e$, so $0\le e\le\lfloor m/2\rfloor$ and $|C|=21-(19-m+e)=2+m-e$. For distinct $i,k\in S$ the final codegree is
$$
1+|N_A(i)\cap N_A(k)|+[ik\notin C].
$$
The 1 counts the root. Exclude a graph if the first two terms already exceed (1). Force $ik\in C$ if those terms attain (1). Functions `shape` and `chooseMissing` enumerate all other choices of $C$ at the prescribed sizes.
4. For each $i$, exactly $6-\deg_C(i)$ of the pairs contain $i$, so $h_i+\deg_C(i)-\deg_A(i)$ singleton copies of $i$ are required. Reject negative counts or more than nineteen sets. Fill the remaining positions with empty sets. This fixes all the $Y_j$ up to permutations within $T$, whose high or low labels have **not yet been chosen**.
5. To avoid duplicates, first keep the lexicographically smallest adjacency mask array for $A$ among all permutations of $S$ preserving its high set. Among permutations preserving those labels and $A$ keep the smallest array for $C$. A minimum exists in each orbit. Relabeling the exterior vertices then puts the $Y_j$ in the program's chosen order, preserving every possible completion.

For $g=0$ through 7, this leaves respectively $4,21,50,62,17,3,0,0$ configurations, 157 in total.

## All completions

For each $j\in T$ form a list of candidate rows $(x,Z)$, where $x=0,1$ means total degree $7+x$ and $Z\subset T\setminus\{j\}$ is its set of red neighbors in $T$. Enumerate every subset of the required size $7+x-|Y_j|$. For $i\in S$ the codegree with $j$ is

$$
|N_A(i)\cap Y_j|+|\{k\in Z:i\in Y_k\}|.
$$

Use (1) to filter the list. Function `buildRow` accumulates these seven counts and stops adding elements as soon as a count exceeds two, since counts never decrease under extension. The cap of one for adjacent lows is tested at the completed row.

Rows $(x,Z)$ for $j$ and $(x',Z')$ for $k$ must agree on the color of $jk$, so $[k\in Z]=[j\in Z']$. They must satisfy

$$
 |Y_j\cap Y_k|+|Z\cap Z'|\le 2-[x=x'=0\text{ and }k\in Z].
$$

These tests cover all exterior pairs. Function `solve` selects a remaining vertex with a shortest list and tries each row in it. Each other list is filtered by these two tests before recursing. Initially every row from a valid completion is present. If the chosen row belongs to that completion, the corresponding rows in every other list pass the filters. An empty list therefore certifies failure of that particular branch. Inductively a valid completion must reach a leaf with no remaining vertex, which prints `candidate` and exits with code 2.

No such leaf occurs. The search visits 876,018 recursive nodes across all 157 configurations. Together with the degree argument this excludes an avoiding coloring at order 27.

## Verification

Run in this directory with Python 3.9+ and a C++17 compiler supporting the GCC/Clang bit-count builtins.

    python3 -B -c 'from row12 import blocks, check; check(3,15,26,blocks(13,[2728128,16813217]))'
    work=$(mktemp -d)
    c++ -std=c++17 -O3 order27.cpp -o "$work/order27"
    "$work/order27" > "$work/result"
    diff -u order27.txt "$work/result"

Expect lower bound 27 and maxima 2 and 14, exit code zero and an empty diff against the [recorded transcript](order27.txt). The transcript contains counts, not a formal proof certificate. Verifying the upper argument requires checking that the enumerator covers the stated cases. The lower graph can also be generated with [blocks.cpp](blocks.cpp) using arguments `13 2 2 14`.

OpenAI Codex developed the reduction, implementation and tests. Tested with Apple Clang 21.0.0 and Python 3.9.6. [Search notes and limits](attempts/order27-neighborhood.md). No external review or priority claim.

A second enumeration of the 157 neighborhoods chose the graph of missing pairs first, then singleton counts, degree labels and internal edges. It reproduced the same counts by group. This was a separate calculation of the initial configurations. The completion search still relies on the C++ implementation.

## Checking that the symmetry reductions cover every case

Run the following after compiling the search as above.

    "$work/order27" --audit > "$work/orbits"
    python3 -B audit27.py < "$work/orbits"

The [independent Python count](audit27.py) gives [19,912 labeled templates in 157 orbits](audit27.txt). Labels here fix which $g$ of the seven neighbors are high, and the exterior columns are unordered. The audit checks the templates entering the completion search. It does not independently repeat the completion recursion.

**Counting before symmetry.** Choose every internal graph $A$ with the appropriate degree caps, deciding the edges to all larger labels together at each vertex. After allowing for the common root and the common neighbors within $S$, discard a graph if any pair already exceeds its cap. For the pairs exactly at their cap, put the pair in the forced set $F$ of edges of the missing-pair graph $C$. Write $f=|F|$.

The required number of singleton columns at $i$ is $h_i+\deg_C(i)-\deg_A(i)$. Hence every vertex with $\deg_A(i)>h_i$ must be incident to an edge of $C$. One edge suffices because $\deg_A(i)\le1+h_i$. Let $r$ count such vertices still uncovered by $F$. For each choice of $e$ empty columns, we need $t=2+m-e-f$ additional edges. For $t\ge0$ the number of choices is

$$
            \sum_{k=0}^r(-1)^k\binom rk
                      \binom{\binom{7-k}{2}-f}{t}.
$$

Indeed, excluding any $k$ uncovered vertices leaves all $f$ forced edges on the remaining vertices. Inclusion-exclusion therefore imposes exactly the remaining incidence conditions. The singleton counts are determined and total $m-2e$, so no other choices remain.

**Counting after symmetry.** For every representative emitted by the solver, reconstruct the columns, test nonnegative multiplicities and check the codegree caps directly. Relabel $A$ and $C$ together by all permutations preserving the high labels. Keep the number of distinct images and use a single minimum of the combined edge colors to detect repeated orbits. Distinct valid orbits with total size equal to the pre-symmetry count cover every legal template. In particular, the [incompatible-minima failure](attempts/incompatible-minima.md) cannot have deleted a template orbit here.

As negative controls, omitting the first representative reduced coverage for $g=0$ to 1,995 of 2,100. Duplicating it instead triggered the repeated-orbit check. Both runs correctly failed.
