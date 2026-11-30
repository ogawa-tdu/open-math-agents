# How much of the seed exponent can one simple prime supply?

The subsequent [fixed-seed divisibility proof](multiplier_divisors.md#the-fixed-seed-exponent-is-a-multiple-of-8192) gives $8192\mid g$. The old thresholds at $g=128$ below describe the earlier relaxation. The inequalities in $g$ continue to apply.

Write $g=v_z(n)$ and $k=v_z(p+1)$ for an odd simple prime $p$. In the fixed layer $a=v_2(n)=16m$, with $m$ odd and $a>64$, the [fixed-seed balance](seed_valuation.md) gives $z=65537$, $128\mid g$ and total simple-prime supply $g-1$.

## An elementary bound in the seed tree

Suppose $p$ occurs below $X+1$. This means that the first prime $P$ divides $X+1$ and that each successive simple prime $y$ divides the preceding prime's shift $x+1$. There are positive integers $L,D$ with
$$
 X+D=L(p+1),\qquad D\le 2L,\qquad (X+1)/P\mid L.
$$
Indeed, initialize $C=(X+1)/P$, $L=C$, $D=C+1$. At an edge $x+1=cy$, replace $(L,D)$ by $(Lc,D+Lc)$. The cofactor $c$ is at least two, so the bound survives at every depth.

Take $X=z^g$ with $z\equiv1\pmod4$ and $k>0$. The valuation sum gives $k\le g$, so $u=z^k$ divides $X$ and $p+1$. Hence $u\mid D$ and $u\le D\le2L$. Since $X+1$ is even and its prime factor $P$ is odd, $C$ and $L$ are even. Now $u\equiv1\pmod4$ forces $u+3\le2L$. The quotient $(p+1)/u$ is positive and even. Consequently
$$
 X\ge L(p-1)\ge 2L(u-1)\ge (u+3)(u-1)>u^2.
$$
Thus **$2k<g$**. Every prime divisor of $F_t$ for $t\ge2$ is one modulo four. The bound holds uniformly in the layer index, the odd multiplier, the path length and the number of suppliers. For example, if $g=128$, an internal prime supplies at most 63 of the 127 units. For general $g$ divisible by 128 the cap is $g/2-1$. [Lean theorem for the actual tree](../H2SupplierConcentration.lean)

With at most two distinct simple suppliers in the fixed layer, **one external supplier must carry at least $g/2$**. Otherwise each of the at most two positive summands in the balance would be at most $g/2-1$, giving at most $g-2$ in all. The seed-tree bound forces any summand reaching $g/2$ to be external. With a single supplier its contribution is exactly $g-1$. The Lean theorem `layer_four_two_suppliers` combines the two results for the actual candidate.

## A finite test for an external root

For any root $X$, put $r=u-(X\bmod u)$, the least positive representative of $-X\bmod u$. Since $D$ is positive and congruent to $-X$ modulo $u$, $r\le D\le2L$. For any odd $u\mid p+1$ this gives the computable necessary condition
$$
 r(u-1)\le X.
$$
This uses only the actual tree and applies at any depth. It also applies with $u=z^j$ for every $1\le j\le k$.

In the fixed layer, apply the residue test with $u=65537^j$. The following entries are necessary lower bounds on the exponent of the terminal base whenever a single vertex supplies at least $j$ copies. The binary exponent is $a=16m$ with $m$ odd, $e=v_{3967}(n)$ is odd, and $16$ divides $f=v_w(n)$ in this branch.

| Terminal base | $j=32$ | $j=64$ | $j=127$ |
| --- | ---: | ---: | ---: |
| $2$ | $a\ge1040$ ($m\ge65$) | $a\ge2064$ ($m\ge129$) | $a\ge4080$ ($m\ge255$) |
| $3967$ | $e\ge87$ | $e\ge173$ | $e\ge341$ |
| $w\in\{20809,21031,22531,23011,24391\}$ | $f\ge80$ | $f\ge144$ | $f\ge288$ |

The certificates enumerate just the admissible exponents below each threshold. They cover vertices at any depth. An entry does not establish that a supplying prime exists at the threshold. [Lean residue test and finite certificates](../H2SupplierConcentration.lean)

## An asymptotic constraint at the other repeated bases

Fix a finite set $S$ of primes containing $z$ and the possible terminal bases $b$ under consideration. Put $V=(p+1)_S$, the largest divisor of $p+1$ supported on $S$. If the path ends at $X=b^e$, then for every $0<\epsilon<1$ there is a constant depending only on $S,\epsilon$ such that
$$
 (p-1)V\le C_{S,\epsilon}X^{1+\epsilon}.
$$
To see this, write $Y=L(p+1)=X+D$ and $d=\gcd(X,Y)$. All prime factors of $d$ belong to $S$. The integer triple $(X/d,-Y/d,D/d)$ has gcd one and no nonempty proper subsum zero, and its height is $H=Y/d$. For these triples the product of the three absolute parts supported outside $S$ is at most $(Y/V)(D/d)$: the first coordinate has outside part one, the second has outside part at most $Y/V$, and the third has outside part at most $D/d$.

Evertse's Corollary 1, with $n=2$, implies that this product is at least $c_{S,\epsilon} H^{1-\epsilon}$: take $c=1$ and absorb the finitely many small-product primitive triples into a positive constant. Rearrangement gives $V\le c_{S,\epsilon}^{-1}D H^\epsilon$. The row identity implies $L(p-1)\le X$, hence $D\le 2X/(p-1)$ and $Y\le 2X$ for $p\ge3$. This proves the bound. This step uses a published finiteness theorem on paper. [J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53 (1984), Corollary 1, pp. 227–228](https://www.numdam.org/item/CM_1984__53_2_225_0/)

For the fixed layer take $S$ to contain $2,3967,65537$ and the five allowed values of $w$. Every simple prime leads to a shifted power belonging to $2,3967,w$ or $65537$: its unique owner exists by the unitary product, each passage to a simple owner strictly increases the prime, and the support is finite. For $k\ge1$, both $p-1$ and $V$ are at least $z^k$, giving
$$
 z^{2k}\le C_{S,\epsilon} X^{1+\epsilon}.
$$
Along a sequence with $g\to\infty$ and $k/(g-1)\to\theta>1/2$, the terminal base is eventually external by the strict internal bound, and
$$
 \liminf \frac{\log X}{g\log z}\ge 2\theta .
$$
In particular, if one supplier carries all $g-1$ units and lies below the binary root along such a sequence, then $\liminf m/g\ge 2\log_2(65537)/16$. The fixed set $S$ matters here. The asymptotic argument gives no numerical constant for a moving seed or upper bound on $m$; it also leaves open the case of bounded $g$ with $m$ unbounded.

The [grouped-supplier bound](supplier_groups.md) combines these individual tests with the simultaneous subtree cut when three or more primes share the supply.
