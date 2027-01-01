# Excluding order 30 for the pair (6,11)

This gives $R(K_{2,6},K_{2,11})\le30$. The [29-vertex certificate](README.md) therefore gives equality. The short finite calculations below are in [defect.py](defect.py), with [recorded output](defect.txt). No search through the ambient space of colorings is assumed.

## Reduction to a graph of maximum degree two

Assume an avoiding coloring on $N=30$ vertices. Use $a=5,b=10$ and the [cut weights](README.md). Write $d_u=12+x_u$, so the weight sum at $u$ is $1+x_u^2$. On a red edge the weight is at least $x_u+x_v-1$. On a blue edge it is at least $-x_u-x_v-1$.

Let $h$ vertices be high ($x>0$) and $l$ low ($x<0$). Each high has at most $\lfloor(1+x^2)/x\rfloor\le x+1$ red neighbors among the highs. Choose eleven of its red neighbors outside that set. Similarly each low has at least sixteen blue neighbors among the non-lows, as its blue degree is $17-x$.

For $r$ subsets of size $t$ on $30-r$ points having pairwise intersection at most $c$, count the incidences $m_j$ at each point. Cauchy–Schwarz gives

$$
(rt)^2\le(30-r)\sum_j m_j^2\le(30-r)r(t+c(r-1)).
$$

With $(t,c)=(11,5),(16,10)$ this gives $h\le8$ and $l\le6$. If $x\ge2$, every red edge from that vertex to a non-low costs at least $x-1$, requiring at least $12+x-\lfloor(1+x^2)/(x-1)\rfloor\ge9$ low vertices. The case $x\le-2$ similarly requires at least fourteen highs. Therefore $x\in\{-1,0,1\}$.

Make a loopless multigraph with multiplicities $w_{uv}$. Its degrees are one and two, hence it consists of paths of order at least two and cycles, with a double edge treated as a cycle of order two. The $h+l\le14$ vertices of degree two include every cycle vertex and every path interior, so path orders are at most 16 and cycle orders at most 14.

## Matrix restrictions

Let $L$ be the red Laplacian and $Q$ the multigraph Laplacian. Put $M=12I-L$. Its diagonal is $-x_u$ and off the diagonal it records the red edges. It has row sum 12. The cut identity gives

$$
             M^2+M=6I+5J+Q. \tag{1}
$$

In detail, $L^2-25L=5J-150I+Q$ follows off the diagonal by counting common neighbors and on the diagonal by zero row sums. In particular $M$ commutes with $Q$.

Since $M$ preserves the kernel of $Q$, each rectangular block between components has constant row sum, and transposition gives constant column sum. Between components of coprime orders the entire binary block must be constant, by counting its ones. For any two vertices in a component of order $t$, every vertex in a component of order coprime to $t$ is a common red or common blue neighbor. Consequently the total order of those coprime components is at most 15.

For each positive eigenvalue $\lambda$ of $Q$, the restriction of $M$ to its eigenspace satisfies $X^2+X=6+\lambda$. Every such $\lambda$ is $2-\zeta-\zeta^{-1}$ for a root of unity of order $2\le m\le32$. Indeed, a path of order $t$ has eigenvalues $2-2\cos(\pi j/t)$ for $0\le j<t$ from the cosine vectors with entries $\cos(\pi j(i+1/2)/t)$, $0\le i<t$. A cycle gives the same formula with $2\pi$ in place of $\pi$, by the Fourier basis. This includes double edges.

For all these $m$, $25+4\lambda$ is nonsquare in $\mathbb Q(\lambda)$. Here is a small arithmetic check of that fact. Its norm is the product of $33-4(\zeta+\zeta^{-1})$ over primitive $m$th roots up to inversion, by the cyclotomic conjugacy theorem. To compute the product over **all** $m$th roots, use $u_0=2$, $u_1=33$, $u_j=33u_{j-1}-16u_{j-2}$. The product is $u_m-2\cdot4^m$, as is seen by factoring with the roots of $X^2-33X+16$ and multiplying over the roots of unity. Divide by the primitive products for proper divisors of $m$. For $m>2$ take the integer square root to account for inverse pairs. For $m=2$ the norm is 41. The function `nonsquares` in [defect.py](defect.py) verifies that all 31 norms are nonsquares.

An eigenspace of $Q$ has a basis over $\mathbb Q(\lambda)$ by row reduction. Thus the irreducible quadratic in (1) forces each positive eigenvalue of $Q$ to have even multiplicity, with trace of $M$ there equal to minus half the multiplicity. In particular:

* There are evenly many even cycles, using $\lambda=4$.
* Each path order $t$ occurs evenly many times. Use the eigenvalue $2-2\cos(\pi/t)$ in descending order of $t$. It occurs once in each path whose order is a multiple of $t$, and with even multiplicity on each cycle.

Let $c$ be the number of components. It is even since $30-c$ is even. On the kernel of $Q$, $M$ has the all-ones eigenvector of eigenvalue 12. On its orthogonal complement in that kernel its eigenvalues are 2 and $-3$ by (1). Writing $z$ for the multiplicity of 2 yields

$$
l-h=\operatorname{tr}M=12+2z-3(c-1-z)-(30-c)/2=5(z-c/2).
$$

The degree sum gives $l-h$ even. The bounds $h\le8,l\le6$ thus force $h=l$. Since the number $15-h$ of paths is even, $h=1,3$ or 5.

## The seven possibilities

Partition the $2h$ vertices of degree two into cycle sizes and interior path sizes. The latter occur in equal pairs, with the remaining paths of order two. Keep only even counts of even cycles and enforce the coprime restriction above. This tiny enumeration is the function `possibilities` in [defect.py](defect.py). In the following table exponents indicate multiplicities.

| $h$ | Paths | Cycles |
|---:|---|---|
| 3 | $2^{12}$ | 2, 4 |
| 5 | $3^{10}$ | — |
| 5 | $2^6,3^2,6^2$ | — |
| 5 | $2^8,4^2$ | 2, 4 |
| 5 | $2^{10}$ | 2, 2, 2, 4 |
| 5 | $2^{10}$ | 2, 8 |
| 5 | $2^{10}$ | 4, 6 |

### The cases with cycles

On the $\lambda=4$ eigenspace take the alternating sign vectors of the even cycles, of orders $t_i$, as basis. The matrix $T$ for $M$ has integer entries, $t_iT_{ij}=t_jT_{ji}$ and $T^2+T=10I$. Off diagonal $|T_{ij}|\le t_j/2$, since the intercomponent entries of $M$ are binary. On the diagonal $-1-t_i/2\le T_{ii}\le t_i/2$ by the same count with the signed diagonal.

If $t_i=2$ then $(T^2+T)_{ii}\le2+\sum_{j\ne i}t_j/2\le6$ in the displayed cases. For cycles 4 and 6, the off-diagonal product is either zero or six by divisibility and the bounds. The diagonal term $T_{ii}(T_{ii}+1)$ for the 4-cycle is 0, 2 or 6. Their sum cannot be ten.

### The two cases without cycles

For a path of order $t=3$ or $6$ write $Q_t$ for its Laplacian. The corresponding diagonal block of $M$ must be either $B=I-Q_t$ or $J-I-B$. This follows by checking at most $2^{t-1}$ possible first rows, as in `path_matrices`. In fact commuting with $2I-Q_t$ gives the recursion $R_{i+1}=R_i(2I-Q_t)-R_{i-1}$ for successive rows starting with $R_{-1}=R_0$. Require binary off-diagonal entries, endpoint diagonal zero and interior diagonal $\pm1$.

**Two paths of order six.** The eigenvalue $\lambda=2-\sqrt3$ occurs only on these two paths, once on each. Use identical eigenvectors over $\mathbb Q(\sqrt3)$ in the two copies, so the restricted matrix is symmetric over that field. Its first diagonal entry $u$ is either $1-\lambda$ or $\lambda-2$. By (1) the off-diagonal entry has square $6+\lambda-u(u+1)=5$, impossible in $\mathbb Q(\sqrt3)$.

**Ten paths of order three.** Five have high centers and five low centers. Each diagonal block has row sum one. The binary blocks between paths have row sum $k_{ij}\in\{0,1,2,3\}$. For sum one the block is a permutation commuting with the path Laplacian, thus fixing the center. For sum two it is the complement of such a permutation.

On the eigenvalue-three space use copies of $(1,-2,1)$. The symmetric matrix $T$ of $M$ has diagonal $-2$ at a high center and $1$ at a low center. For $k_{ij}=0,1,2,3$ its off-diagonal entries are respectively $0,1,-1,0$. Now $T^2+T=9I$. Each row has exactly seven nonzero off-diagonal entries. If $r$ correspond to sum two and $t$ blocks have sum three, then $1+7+r+3t=12$, giving $(r,t)=(4,0)$ or $(1,1)$. The sum-three blocks therefore form a matching.

The row sums of $T$ are $-3,3$ at unmatched and matched highs, and $0,6$ at unmatched and matched lows. Applying $T^2+T=9I$ between all-ones vectors shows that for $p$ matched highs and $q$ matched lows,

$$
6(5-p)+12p+42q=90.
$$

Hence $p=3,q=1$. There is a matched pair of opposite types. Its entry in $T$ is zero. After omitting those two indices the corresponding two rows each have six positive ones and one negative one among eight coordinates. At least six positions have both entries nonzero, at most two with opposite signs. Their scalar product is strictly positive, contradicting the zero off-diagonal entry of $T^2+T$.

This exhausts the seven possibilities and rules out the coloring.
