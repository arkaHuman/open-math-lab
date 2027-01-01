# Exact separation of the two families of tiles

**Candidate lemma for [Erdős 769](https://www.erdosproblems.com/769), 1 January 2027.** Use the selected scale and estimates of [the support lemmas](support.md). Fix $0<c<\tfrac12\log_2(5/3)$, write $K=2^d$, and suppose $N\le 3^d+cdK$. By the [doubling argument](doubling.md), every tile in the selected units has one of these two forms for some integer $j$.

* A dyadic tile has side $2^j$.
* A nondyadic tile has side $2^j/3$.

For all sufficiently large dimensions, the nondyadic tiles fill precisely the product $C$ constructed from the good cubes in Section 4 of the support lemmas. Consequently

$$
                   N\equiv3^d\pmod{2^d-1}.
$$

The key point is that compressing the gaps of $C$ could cut dyadic cubes into pieces. We will use only their total lengths on lines, without assuming that their images are cubes.

## 1. An inverse moment of line lengths

Let $U$ be a nonempty finite union of positive-volume half-open boxes in dimension $r$, with volume $v$. For a uniform point of $U$, let $t_i$ be the total length in $U$ on the line parallel to axis $i$ through that point. The [line entropy inequality](README.md#1-scaling-and-an-averaging-rule) gives an axis with $\mathbb E\log t_i\le (\log v)/r$. It applies to any such union by partitioning at the endpoints. In that direction let $t(y)$ be the length on the line with parameter $y$ in the other coordinates. By Jensen's inequality,

$$
       \int_{t(y)>0} t(y)^{1-r}\,dy
          =v\,\mathbb E[t_i^{-r}]
          \ge v\exp(-r\,\mathbb E\log t_i)
          \ge1. \tag{1}
$$

Two applications below use the following arithmetic fact. If $s$ is an integer power of two, then

$$
              s\mathbb Z\cap3\mathbb Z[1/2]=3s\mathbb Z.
$$

Indeed multiplication by $1/s$ preserves $3\mathbb Z[1/2]$, and an integer in that group is divisible by three.

## 2. No nondyadic tile leaves the product

First consider a nonempty union $U$ of finitely many interior-disjoint cubes of sides that are powers of two in dimension $r$. Suppose every generic coordinate line has total length in $U$ belonging to $3\mathbb Z[1/2]$. On such a line with $t>0$ take the smallest side $s$ met. The others are integer multiples of it, so $t\in3s\mathbb Z$ and $s\le t/3$. Count each cube of side $a$ by integrating $a^{1-r}$ over its projection of measure $a^{r-1}$. In the direction of (1) the cube count is therefore at least

$$
         \int_{t(y)>0}(t(y)/3)^{1-r}\,dy\ge 3^{r-1}. \tag{2}
$$

Return to the dissection and temporarily split the tiles of side $4/3$ as in the support lemmas. If a nondyadic tile extends outside $C=\prod_i C_i$, a generic slice at a coordinate outside some $C_i$ meets one of the nondyadic tiles of this split dissection. No good cube meets that slice. In it, magnify by $3/2$ and take the union of all nondyadic sections. These give cubes of sides that are powers of two. On each generic coordinate line in the slice, the total nondyadic length before magnification is dyadic by subtracting the dyadic lengths from the ambient length. After magnification it belongs to $3\mathbb Z[1/2]$.

By (2) in dimension $d-1$ the slice meets at least $3^{d-2}$ nondyadic cubes. Yet the support lemmas give only

$$
                 B+O(d^3)(3/2)^d=O(dK)
$$

nondyadic cubes outside the good cubes, counting all nonstandard active tiles and the remaining cubes of side $2/3$. This is impossible eventually. The containment holds after undoing the temporary splits as well.

## 3. No dyadic tile enters the product

Delete the gaps and margins of each $C_i$ by translation and magnify by $3/2$. This sends $C$ bijectively onto $[0,3)^d$ with the half-open convention. The translation on each axis before magnification is $x\mapsto |C_i\cap[0,x)|$. Every nondyadic cube is contained in $C$, so each of its intervals is translated intact, including across abutting pieces of $C_i$. The image is a cube of side a power of two. Write $D$ for the rest of $[0,3)^d$, a finite union of half-open boxes. Put $v=|D|$.

Every generic coordinate line in the image box meets $D$ in total length belonging to $3\mathbb Z[1/2]$. Indeed the corresponding line in the original ambient cube meets the nondyadic tiles in a dyadic total length by subtraction, and all these tiles lie in $C$. Subtract this total from $|C_i|=2$ and multiply by $3/2$ to obtain the asserted property.

The good cubes in the temporarily split dissection cover at least $K-O(d^3)$ volume of $C$ before compression. All belong to the nondyadic part. Hence

$$
                v\le O(d^3)(3/2)^d=o(3^d).
$$

Suppose $v>0$ and apply (1) with $U=D$ in dimension $d$. Lines with $t=3$ contribute at most $v/3^d$ to the integral in (1), since their parameter measure is at most $v/3$. On any generic line with $0<t<3$, the image cubes of nondyadic tiles occupy total length $3-t$. Let $s$ be the smallest side among them. If $s>1$ then $s=2$ and necessarily $t=1$, which does not belong to $3\mathbb Z[1/2]$. Thus $s\le1$, so three and every image side on the line are integer multiples of $s$. We get $t\in3s\mathbb Z$ again, hence $s\le t/3<1$.

Only tiles counted by $B$ can yield image sides below one. Count each such image cube by integrating the inverse $(d-1)$st power of its side over its projection as in (2). We obtain

$$
 B\ge3^{d-1}\int_{0<t(y)<3} t(y)^{1-d}\,dy
    \ge3^{d-1}(1-v/3^d).
$$

This contradicts $B=O(dK)$. Thus $v=0$, and the finite half-open grid then gives $D=\varnothing$.

## 4. Congruence

The image cubes fill volume $3^d$, and their volumes are integer powers of $K$, allowing negative exponents. Clearing denominators by a common power of $K$ and reducing modulo $K-1$ gives a nondyadic count congruent to $3^d$. The remaining cubes in the selected units fill volume $S^d-K$, where the ambient side $S$ is a power of two. Applying the same argument to their volumes gives a dyadic count congruent to zero. Adding proves the claim.

This noncomputational argument is conditional on the stated side-length restriction and the support estimates. OpenAI Codex agents developed it for external review. The [source record](sources.md) describes the question and prior work.
