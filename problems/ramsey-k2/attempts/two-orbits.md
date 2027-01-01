# Looking for a construction in two regular orbits

**Plan recorded on 1 January 2027 UTC.** Try to close the remaining [Ramsey intervals](../row12.md) from [the earlier table](https://github.com/alejandrozarco/ramsey-cells/tree/main/k2-rows-12-15). We test red and blue codegrees on all distinct pairs of the complete graph. A single violating pair disproves a proposed witness.

At orders 32 and 36 prescribe two regular orbits of groups of orders 16 and 18, including nonabelian ones. At order 33 test three cyclic orbits of length 11. The first pass has a limit of 120 CPU seconds per invocation, a single worker and at most 512 MiB of data. A failure here cannot exclude less symmetric graphs.

## Outcome

None of these prescribed actions works. The [transcript](../orbits.txt)
records 58,693 representatives for the cross edges and 5,823,048 pairs
of internal choices at order 32. The counts at order 36 are 73,582
and 2,190. Different choices can give isomorphic graphs. In fact
a different action with **four** orbits works at 36.

## Two orbits of the same group

Identify the vertices with two copies of a group $G$ of size $m$.
Require every simultaneous left multiplication to preserve colors.
Write $L,R$ for the red neighbors of each identity inside its own
orbit and $X$ for the red neighbors of the first identity in the other
orbit. Then $L,R$ are inverse-closed and omit the identity. The reverse
cross set is $Y=X^{-1}$. All red rows are left translates of
$(L,X)$ and $(Y,R)$, and these choices describe every such graph.

In [orbits.cpp](../orbits.cpp) take the numerically least mask of
$X$ under right translations, since relabeling the second orbit by a
right translation commutes with the action. We allow all internal
choices for this one representative, including every conjugate of $R$.
For pairs within one orbit check intersections of the two translated
parts for every nonidentity multiplier, separately in each color.
The preliminary sum bound for red is
$|L|(|L|-1)+|X|(|X|-1)\le (m-1)a$, since across nonidentity
translations each ordered pair of distinct elements contributes once.
Use the analogous bounds for the second orbit and for blue.

Across the orbits, summed over all $m$ translates, the red intersection
is $|X|(|L|+|R|)$. The corresponding blue sum is
$(m-|X|)(2m-2-|L|-|R|)$. If neither exceeds the budget,
check each translate $i$ separately. With
$r=|L\cap iY|+|X\cap iR|$ the blue count is
$2m-2-|L|-|R|-2|X|+2[i\in X]+r$, by inclusion-exclusion.

### Coverage of the groups

[groups.py](../groups.py) builds each group from a normal abelian
subgroup $A$ of index two. An element $s$ outside $A$ acts on it by
an automorphism $f$ with $f^2=1$ and has $s^2=c\in A$ fixed by $f$.
These give the multiplication rule in the two cosets $A,As$.
We enumerate every such pair for each abelian type of the required
order. A table is discarded as a duplicate only under an explicitly
tested bijection preserving all products. The C++ program also checks
associativity, identity and inverses.

* At order 18 a Sylow 3-subgroup has order nine and index two, and
  every group of order nine is abelian.
* At order 16 there is an abelian subgroup of order eight. For an
  abelian group this follows directly. If the center has order four,
  adjoin a lift of an order-two element of the quotient. If the center
  has order two, first take the preimage $B$ of a central order-two
  subgroup of the quotient. It is normal abelian of order four. Its
  centralizer is larger than $B$, since otherwise the quotient by $B$
  of order four would embed in the automorphism group of $B$ of order
  two or six. Adjoin to $B$ a lift of an involution in the quotient
  of the centralizer by $B$. This gives the required abelian subgroup.
  The center of a nonabelian group of this order cannot have index two.

In particular this excludes Cayley graphs at order 32. Every group of
order 32 has an index-two subgroup, and its action by left multiplication
then has two regular orbits. It does not exclude all vertex-transitive
graphs of that order.

## Three orbits of length eleven

The [cyclic search](../blocks.cpp) fixes the first orbit and enumerates
its internal inverse-closed set. Independent rotations in the other
two orbits allow least rotations for the two cross sets from the
first orbit. Interchanging the latter two orbits orders these sets.
All shifts on the last cross set and both remaining internal sets
are still allowed. Pairs are tested on all relative shifts.

In fact no order-33 avoiding graph for $(5,15)$ can have an automorphism
of order eleven. The case with three 11-cycles is excluded by this search.
If there are two cycles, at most two of the eleven fixed vertices have
any red edges to moving points. Otherwise two fixed vertices share
an entire red orbit. Two of the remaining fixed vertices now have
22 common blue neighbors. With one cycle, at most one fixed vertex
meets it in red, so two moving vertices have at least 21 common blue
neighbors. Both cases violate the cap of 14. By orbit-stabilizer and
Cauchy's theorem this excludes vertex-transitive graphs at order 33.

## Reproduction

From the Ramsey directory with Python 3.9+ and a C++17 compiler.
Checked with Python 3.9.6 and Apple Clang 21.0.0.

    work=$(mktemp -d)
    python3 -B groups.py > "$work/groups"
    c++ -O3 -std=c++17 orbits.cpp -o "$work/orbits"
    c++ -O3 -std=c++17 blocks.cpp -o "$work/blocks"
    (
      grep '^16 ' "$work/groups" | "$work/orbits" 4 13
      grep '^18 ' "$work/groups" | "$work/orbits" 5 14
      "$work/blocks" 11 3 4 14
    ) > "$work/actual"
    diff -u orbits.txt "$work/actual"

As a positive control, relaxing the first blue cap to 14 immediately
produces a witness in group one with masks $17516,270,27972$.
This is consistent with the [order-32 construction](../row12.md)
for $(5,15)$. OpenAI Codex wrote the searches and arguments.
