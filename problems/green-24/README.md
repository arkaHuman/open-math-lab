# A local parity criterion for Green's Problem 24

## Problem and status

Let $T(A)$ count ordered pairs $(x,d)$ with $d\ne0$ and
$x,x+d,x+3d\in A$, for a finite set of integers $A$. Equivalently
it counts nonconstant triples satisfying $2x+z=3y$. Both signs of
$d$ count. [Ben Green, Problem 24](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
asks for the maximum at $|A|=n$. The predicted asymptotic is
$(1/3+o(1))n^2$. Intervals give the lower bound by summing
$2(n-3d)$ for $1\le d\le(n-1)/3$.

The [September 2026 preprint, Theorem 1.4](https://arxiv.org/abs/2609.02308)
gives an unrestricted upper bound with coefficient $47/122$.
The [aiXiv index](https://aixiv.online/problems/gangulys-question-on-affine-copies-of-0-1-3)
reports partial progress in December 2026. Two pertinent preprint
abstracts describe a [multilevel result with balanced leaves](https://aixiv.online/abs/2612.01488)
and a [one-level result with parity and mod-3 balance conditions](https://aixiv.online/abs/2612.01536).
I checked these abstracts, not their full arguments. The proof below
is self-contained. I have no independent verification of novelty.

## Result

Recursively split $A$ into residue classes modulo 3, replacing each
nonempty class $C_r$ by $(C_r-r)/3$ before the next split. Stop at
singletons. A sibling pair consists of two nonempty classes **before**
their separate rescaling at the same node. Compute both parities in
the common parent coordinates. Write
$D(C)=\#\{\text{even in }C\}-\#\{\text{odd in }C\}$ and
$m(C)=(|C|-|D(C)|)/2$.

**Theorem.** At every unequal-sized sibling pair $X,Y$, ordered by
$a=|X|>b=|Y|$, suppose either

* $m(Y)\ge b/3$, so the smaller class has parity ratio at most two, or
* $D(X)D(Y)\le0$, so either class is balanced or their biases oppose.

Then for $n=|A|\ge1$,

$$
T(A)\le \frac{n(n-1)}3+\frac94(n-1).
$$

There is no condition on the relative sizes of the three children or
grandchildren of any class. At a single split the argument also gives
a bound on the **crossing triples only**, without conditions at any
deeper node. In particular one may stop at leaves where the mod-3
classes are equal in size. Each such leaf of size $s$ contributes
at most $s^2/3-s$ triples, since $x\equiv z\bmod 3$ and $x\ne z$.

For arbitrary nonempty $A$, the same bound holds after adding
$\sum E(X,Y)$ over all sibling pairs. The error $E$ is zero for
equal sizes and for pairs satisfying either condition. For the others set

$$
 E(X,Y)=(b/3-m(Y))\,|D(X)|.
$$

Thus a sequence with total error $o(n^2)$ also satisfies the
conjectured upper asymptotic. The error can be quadratic, so this does
not solve the unrestricted problem.

## Reduction to six cells

At a split, $x,z$ lie in a common class $X=C_r$.
Let $N(X,Y)$ count triples with $x,z\in X$, $y\in Y=C_s$
and $s\ne r$. For every pair of distinct classes we prove

$$
N(X,Y)+N(Y,X)\le 2ab/3+3/2+E(X,Y). \tag{1}
$$

Write $x=r+3i'$, $z=r+3j'$. Then
$y=r+2i'+j'$, so $j'\equiv i'+s-r\bmod3$. The map
$i\mapsto i+s-r$ cycles through all three residues. Order the
residues in this cyclic order and let $u_i$ denote the three
grandchild counts in $X$, with indices now taken cyclically.
The number of possible $(x,z)$ pairs is
$\sum_i u_i u_{i+1}\le a^2/3$, by the sum of squared differences.
In particular $N(Y,X)\le b^2/3$. This also proves (1) immediately if
$a=b$. For the forward direction it suffices to show

$$
N(X,Y)\le B+3/2+E(X,Y),\qquad B=(2ab-b^2)/3. \tag{2}
$$

Label the parity classes $0,1$, with 0 chosen to be the more
numerous in $Y$. Let $w_h$ be their sizes in $Y$, so
$w_0+w_1=b$, $w_1=m(Y)$. Write $v_{ih}$ for the number in
grandchild $i+1$ of $X$ having parity $h$, and $V_h=\sum_i v_{ih}$.
Then $v_{i0}+v_{i1}=u_{i+1}$. Since $y\equiv z\bmod2$, in cell
$(i,h)$ we look for $3y-2x$ in a target set of $v_{ih}$ values,
with $u_i$ choices for $x$ and $w_h$ for $y$.

**Chain estimate.** For $0\le\lambda\le\min(u_i,w_h)$, the count in
this cell is at most

$$
\lambda v_{ih}+(u_i-\lambda)(w_h-\lambda)+1/4. \tag{3}
$$

For integral $\lambda$, order the $-2x$'s and $3y$'s increasingly
along the two axes. Remove the first row followed by the last column
of the remaining rectangle, and repeat $\lambda$ times. Each step
removes one strictly increasing chain of sums and hence at most
$v_{ih}$ hits. Count all remaining entries. For real $\lambda$
linearly interpolate between consecutive integers. The quadratic
coefficient is 1, so the added cost is at most $1/4$.

We budget $6/4=3/2$ once for the rounding in (3). Use raw cutoffs
$L_h\in[0,w_h]$ and put $\lambda=\min(L_h,u_i)$. Relative to the
quadratic evaluated at the raw cutoff, clipping adds exactly

$$
(L_h-u_i)_+ (w_h-L_h-v_{ih}),\qquad t_+=\max(0,t). \tag{4}
$$

This correction can be negative.

## Smaller branch with moderate parity

When $w_1\ge b/3$, set
$L_0=L_1=L=\min(w_1,(a+3b)/12)$. In particular
$b/3\le L\le(a+b)/6$ and $b-2L\le L$.
The sum of (4) is

$$
\sum_i(L-u_i)_+(b-2L-u_{i+1})
\le\sum_i(L-u_i)_+(L-u_{i+1})\le0.
$$

For the last inequality, put $d_i=L-u_i$. Their sum is nonpositive
since $L\le a/3$. With at most one positive $d_i$ the claim is
immediate. With two, order them cyclically as $A,B,-C$, where
$C\ge A+B$. The sum is $AB-BC\le0$.

Summing the raw quadratics gives

$$
La+(a-3L)(b-2L)
=B+6(L-b/3)(L-(a+b)/6)\le B.
$$

This proves (2) and retains the indicated quadratic saving. In
particular when $w_1=b/2$, the saving is $(a-b)^2/24$ for
$a\le3b$ and $b(a-2b)/6$ for $a\ge3b$.

## Smaller branch with strong parity bias

Suppose $w_1<b/3$. Write $t=b/3>0$,
$\sigma=t-w_1$, $w_0=2t+\sigma$. Choose
$L_0=t+\sigma,\ L_1=t-\sigma$. The raw quadratics sum to

$$
B+\sigma(V_0-V_1)-3t\sigma.
$$

We show that adding (4) costs at most $3t\sigma$ whenever
$V_0\ge a/2$. This suffices. Indeed, if $V_0<a/2$, transfer mass
in the *numerical bound* from $v_{i1}$ to $v_{i0}$, preserving
each row sum, until $V_0=a/2$. This cannot decrease the clipped
bound because $\min(u_i,L_0)\ge\min(u_i,L_1)$. Real masses are
allowed in this algebraic comparison. Thus the extra cost beyond
$B$ is at most $\sigma(V_0-V_1)_+=E(X,Y)$.

Here is the bound on (4). Normalize by $t$, setting

$$
r=\sigma/t\in(0,1],\quad d_i=1-u_i/t,\quad z_i=v_{i0}/t,
\quad g_i=(d_i-r)_+,\quad h_i=\min(2r,(d_i+r)_+).
$$

Then $\sum_i d_i\le0,\ \sum_i z_i\ge3/2,\ 0\le z_i\le1-d_{i+1}$.
The sum of (4) divided by $t^2$ becomes

$$
\sum_i g_i d_{i+1}+\sum_i h_i(1-z_i). \tag{5}
$$

To see this, the two clipping multipliers divided by $t$ are
$g_i+h_i$ and $g_i$, while $w_0-L_0=t$ and $w_1-L_1=0$.
We prove (5) is at most $3r$.

* If every $d_i\le0$, then $g_i=0,\ h_i\le r$.
* With one positive entry, write the three entries as $D,-A,-C$.
  Here $A+C\ge D$, so the first sum in (5) is nonpositive, and
  $\sum h_i=3r+\min(r,D)-\min(r,A)-\min(r,C)\le3r$.
* With two positive entries, order them cyclically as
  $A,B',-C$, where $C\ge A+B'$. Put $m=\min(r,A,B')$.
  The first sum in (5) is
  $(A-r)_+ B'-(B'-r)_+ C\le Ar$. For $B'\le r$ this is
  immediate, and for $B'>r$ use $C\ge A$.
  Also
  $$
    \sum h_i=2r+\min(r,A)+\min(r,B')+(r-C)_+\le3r+m.
  $$
  If $C<r$ this follows from $C\ge A+B'$, and otherwise the
  last term vanishes. The first two $h_i$'s are at least $r+m$.
  The last $z_i$ is at most $1-A$, so the other two total at
  least $1/2+A$. Hence
  $$
    \sum h_i z_i\ge(r+m)(1/2+A)\ge m+Ar.
  $$
  Combining the three inequalities gives (5) at most $3r$.

This proves (2), hence (1).

## Summation

Every nonconstant triple first separates at exactly one node. Within
one branch, translation and division by 3 preserve the equation.
Likewise every pair of distinct points first separates at exactly
one node, so $\sum ab=\binom n2$ over all sibling pairs. The tree
is finite since the points are distinct integers and there is a
power of 3 exceeding the diameter. A node with $k\in\{1,2,3\}$
children yields $\binom k2\le 3(k-1)/2$ pairs, and the sum of
$k-1$ over internal nodes equals $n-1$. Now sum (1).

## Why the local parity condition cannot simply be dropped

There is a family where the crossing count for one pair of siblings
approaches $ab$. In fact a fixed choice of the number of layers
already violates the proposed $2ab/3$ bound by a positive multiple
of the square of the total size.

Take integers $K\ge2,\ b\ge1$, put $M=3\cdot 2^{K-1}b$, and define

$$
Y=\{3\cdot2^K j:0\le j<b\},\quad
X_k=\{(-2)^k(1+6i):0\le i<M\},\quad
X=\bigcup_{k=0}^{K-1}X_k .
$$

All indices are integral. The sets $X,Y$ are the residue classes
1 and 0 modulo 3 of $A=X\cup Y$. Each $X_k$ consists of integers
divisible by $2^k$ but not $2^{k+1}$. Thus the layers are disjoint,
$a=|X|=KM$, and $|Y|=b$. For $K\ge3$ both classes favor even
integers, with $Y$ entirely even. The layer $X_0$ contains odd
integers so no common division by 2 removes the skew.

For $x=(-2)^k(1+6i)$, $y=3\cdot2^K j$ and $k\le K-2$,

$$
3y-2x=(-2)^{k+1}\big(1+6(i+\Delta_{kj})\big),
\qquad
\Delta_{kj}=(-1)^{k+1}3\cdot2^{K-k-2}j.
$$

The result belongs to $X$ exactly when $0\le i+\Delta_{kj}<M$,
since the only possible layer is $k+1$. This leaves
$M-|\Delta_{kj}|$ choices of $i$, as $|\Delta_{kj}|<M$.
For $k=K-1$ the result is divisible by $2^K$ and outside $X$.
In the reverse direction $3x-2y$ is never divisible by $2^K$,
so $N(Y,X)=0$. Summing gives the exact formula

$$
N(X,Y)=(K-1)Mb-3(2^{K-1}-1)b(b-1)/2,\qquad
\frac{N(X,Y)}{ab}\ge 1-\frac{3}{2K}.
$$

Already $K=6$ gives $a=576b$ and at least $3ab/4$ crossing
triples. The excess over $2ab/3$ is at least
$ab/12=48(a+b)^2/577^2$. Consequently even an additive error
$o((a+b)^2)$ cannot make that local estimate unconditional.
This calculation concerns only the crossing count. To contradict the
original conjecture one would need sufficiently many triples inside
the classes as well. A proof by this decomposition must allow
compensation between branches or levels.

## Checks and limitations

Running `python3 check.py` uses only the Python standard library. It
checks (3) on 52,897 parameter choices and tests the clipped
quadratic inequalities for 696,270 ordered numerical profiles,
including all six-cell count vectors through $a=12$, all
$1\le b\le a$, and all possible minority sizes in the smaller
class. It also checks (1), the recursion, and direct counting for
all 32,767 nonempty subsets of $\{0,\dots,14\}$. Finally it counts
both directions in the layered example directly for
$2\le K\le6,\ 1\le b\le5$ and checks the formula above. These are
regression tests. The argument above supplies the general proof.

The unresolved configuration is aligned parity bias with the smaller
class more skewed than two to one. Even dividing out common powers of
2 first does not by itself control all local biases. In a pair wholly
of one parity, rescaling just that pair can be useful, but in general
the remaining mixed-parity triples must also be bounded. No argument
here shows that the sum of the exceptional errors is subquadratic in
general.

