# Supply spread across several simple primes

## At most three suppliers in the fixed layer

Let $z=65537$, $g=v_z(n)$, and $a=v_2(n)=16m>64$ with $m$ odd. Then $128\mid g$ and the simple primes together supply $g-1$ copies of $z$. A supplier is counted once regardless of $k_p=v_z(p+1)$. Call it internal if it lies in the tree of $z^g+1$. At least one supplier is external. [Fixed-layer balance](seed_valuation.md)

The following necessary conditions refer to the **total number** of simple suppliers. They allow their contributions to lie in different trees. Write $e=v_{3967}(n)$ and $f=v_w(n)$. The three exponent bounds in any one row form a disjunction: the relevant bound is the one for the terminal base of a large external supplier.

| Maximum number of suppliers | Minimum contribution of some external supplier | Binary root | Root at $3967$ | Root at $w$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | $g-1\ge127$ | $a\ge4080$ | $e\ge341$ | $f\ge288$ |
| 2 | $g/2\ge64$ | $a\ge2064$ | $e\ge173$ | $f\ge144$ |
| 3 | $g/4\ge32$ | $a\ge1040$ | $e\ge87$ | $f\ge80$ |

For the third row the only new case is two internal suppliers, of weights $k_1\ge k_2$. The [simultaneous cut](../SeedDonorCuts.md) gives $k_1+2k_2\le g$. The [strict individual bound](supplier_concentration.md) gives $k_1\le g/2-1$. Adding gives $2(k_1+k_2)\le3g/2-1$. Since $4\mid g$, at most $3g/4-1$ units are internal; the remaining external supplier accounts for at least $g/4$. With one internal supplier the external ones share at least $g/2$, and with no internal supplier at most three primes share $g-1$. These cases also give the asserted threshold.

More generally, suppose there are at most $r$ simple suppliers, $r\ge2$ and $2^{r-1}\mid g$. Some external supplier then has weight at least $g/2^{r-1}$. To see this, sort the $s$ positive internal weights in descending order, write $W_0=g$ and $W_i=g-\sum_{j\le i}k_j$. The simultaneous cut gives $k_i\le W_i$, hence $2W_i\ge W_{i-1}$; the first inequality is strict by the individual bound. For $s\ge1$, this yields $W_s>g/2^s$. The $d\ge1$ external suppliers share $W_s-1\ge g/2^s$. Now $2^sd\le2^{s+d-1}\le2^{r-1}$. For $s=0$, if all weights were at most $g/2^{r-1}-1$, their sum would be at most $r(g/2^{r-1}-1)<g-1$. In the fixed layer the divisibility assumption is automatic for $2\le r\le8$.

If the number of suppliers is unrestricted, the earlier cut also gives $g\le H z^H$, where $H$ is the supply outside the internal simple rows. The fixed-layer balance identifies $H=1+E$, with $E$ the external simple supply. Thus $E$ must grow along every sequence on this layer with $g\to\infty$, independently of the number of donors. [Simultaneous cut for an odd repeated base](../SeedDonorCuts.md)

The individual root tests for 32, 64 and 127 and the two-supplier result are Lean statements. The third-row counting implication and the general $r$ argument use the archived simultaneous cut on paper.

## A common external root

Let $X=b^e$, with $b\ne z$ a terminal base. Choose any nonempty set of positive simple suppliers in its tree, and credit each with any positive integer $j_p\le v_z(p+1)$. Put $K=\sum j_p$ and $h=\min j_p$. For positive $u$ write $d_u(N)$ for the least absolute value of a **nonzero** integer congruent to $N\bmod u$.

For $N=X+1$, replace the topmost selected vertices by $-1$ in the tree expression for $N$. The new value $N'$ is nonzero: every modified vertex still has odd value and the cofactor of the root product is positive. It satisfies
$$
 N'\equiv N\pmod{z^h},\qquad |N'|<2N/z^K.
$$
For the congruence, each substituted prime is $-1$ modulo $z^h$. For the size bound, use the contraction and packing inequalities from the [simultaneous subtree cut](../SeedDonorCuts.md). Their proofs up to the bound on $|N'|$ apply to any root row. They use the subtree row identities, unique ownership, and a normalized simple-row subproduct at most two. They use neither the parity of the root cofactor nor equality of the root and target bases. The topmost subtrees are disjoint, cover the selected vertices and give at least $K$ credited copies; the possible exceptional leaves $2z^j-1$ are distinct and their product correction exceeds one half. In particular,
$$
 d_{z^h}(X+1) z^K<2(X+1).
$$

For example, suppose up to three primes in a *single* external tree contribute at least 127 units. Allocate exactly 127 units to them, dropping any with zero credit. For each partition into at most three positive parts, test the individual residue bound and this joint bound on its nonempty subsets. The first exponents passing these necessary tests are as follows.

| Terminal base | At most 1 | At most 2 | At most 3 |
| --- | ---: | ---: | ---: |
| $2$ | 4080 | 2736 | 2352 |
| $3967$ | 341 | 229 | 197 |
| Each of the five $w$ | 288 | 192 | 176 |

The rows use $a=16m$ with odd $m$, odd $e$ at $3967$, and $16\mid f$ at $w$. All earlier admissible exponents fail. A passing partition does not assert primality or existence of a candidate. The finite grouped tests are reproducible with [exact Python integer arithmetic](supplier_groups.py); the single-supplier tests also have [Lean certificates](../H2SupplierConcentration.lean).

## An estimate independent of the number of selected vertices

Fix a finite prime set $S$ containing $b,z$. For every $0<\epsilon<1$ there is $C_{S,\epsilon}$, independent of the number of vertices and their depths, such that
$$
 z^{K+h}\le C_{S,\epsilon} X^{1+\epsilon}.
$$
Indeed put $W=N'-1$, $Y=X-W=N-N'$. Since $z^h\mid Y$ and $z\nmid X$, $W\ne0$; also $Y>0$ because $|N'|<N$ for $z\ge3$. From $|N'|\ge1$ and the size bound we get $z^K<2N$, so $|W|<4N/z^K$ and $Y\ll X$. Apply Evertse's primitive triple estimate as in the [single-supplier proof](supplier_concentration.md), to $(X,-Y,-W)/\gcd(X,Y)$. Their sum is zero. The part of $Y$ outside $S$ is at most $Y/z^h$, and $X$ is supported on $S$. This gives $z^h\ll_{S,\epsilon}|W| X^\epsilon$, which proves the assertion. [Evertse, Corollary 1](https://www.numdam.org/item/CM_1984__53_2_225_0/)

In particular, if $s$ positive suppliers at one external root together carry $K$ copies, order them by decreasing weight and apply this bound to each prefix. Set $U=\log_z(C_{S,\epsilon}X^{1+\epsilon})$ and $K_i=\sum_{j\le i}k_j$. Then $k_i\le U-K_i$, whence $U-K_i\ge(U-K_{i-1})/2$. Thus
$$
 K\le (1-2^{-s})U.
$$
For fixed $z,s$ and $K\to\infty$ this requires $\liminf \log_z X/K\ge (1-2^{-s})^{-1}$. Three suppliers, for example, give the factor $8/7$ without any assumption on their relative weights. These necessary growth estimates leave open a uniform upper bound on $m$.
