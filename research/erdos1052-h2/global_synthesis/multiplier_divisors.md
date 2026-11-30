# Divisors of the binary multiplier

Write $a=v_2(n)=2^t m$ with $m$ odd and $B=2^{2^t}$. In the H2 candidate set $16\mid a$, so $t\ge4$. The exceptional prime $z\equiv2\pmod3$ divides $F_t=B+1$.

## All the primes in the moving part are new

Let $D=(B^m+1)/(B+1)$. Every prime factor of $D$ is an odd simple prime of the candidate, occurs exactly once in $D$, and does not divide $F_t$. Moreover $\gcd(m,B^m+1)=1$. This holds for all actual layers, even if the Fermat number is composite.

The 125 possible repeated bases $w$ before specializing the layer, and the base 3967, all pass the same order test. For each $b$ take the odd part $u$ of $b-1$; $65536^u\equiv1\pmod b$. Since $16\mid a$, none can divide $2^a+1$: raising $2^a\equiv-1$ to the odd power $u$ would give both $1$ and $-1$. Every remaining nonseed prime in the binary row is simple and its exponent in that row is at most one by the unitary product. The [stable binary valuation](seed_valuation.md) places all copies of $z$ in $F_t$, which gives the assertion about $D$.

Suppose $p\mid m$ also divides the binary row. The stable valuation theorem excludes $p=z$. Write $x=B^{m/p}$. In the prime field $x^p=x$, so $p\mid x+1$. Lifting the exponent now gives $v_p(x^p+1)=v_p(x+1)+1\ge2$, contradicting simplicity. [Lean proofs for the whole candidate set](../H2MultiplierDivisors.lean)

For each $d\mid m$, $d>1$, the cyclotomic component $\Phi_{2d}(B)$ is greater than one. The identity $B^m+1=\prod_{d\mid m}\Phi_{2d}(B)$ and squarefreeness show that its primes and those of every other component are disjoint. Each prime $p$ in this component has $\operatorname{ord}_p(B)=2d$: since $p\nmid 2d$, $X^{2d}-1$ is separable modulo $p$, and its cyclotomic factors have disjoint roots. It follows that $\operatorname{ord}_p(2)=2^{t+1}d$. Thus there are at least $\tau(m)-1$ distinct simple binary roots, with one nonempty group of exact order for **each** nontrivial divisor. This elementary consequence holds for every divisor of an actual multiplier. [Earlier count using a primitive root for the largest index](primitive_children.md)

### How much the binary roots can contribute to the abundancy product

Put $b=2^t$. In the component indexed by $d$, every prime is $1\bmod 2bd$ by its exact order (also for $d=1$). The component has at most $bd$ distinct primes because it divides $2^{bd}+1<2^{bd+1}$. The $j$-th smallest of them is at least $2bdj+1$. Consequently the whole component satisfies
$$
 \sum_{p\mid\Phi_{2d}(2^b)}\log(1+1/p)
 \le \frac{1+\log(bd)}{2bd}.
$$
For a prime multiplier $m\to\infty$ at fixed $t$, all moving binary roots together therefore contribute a factor tending to one in the unitary abundancy product. The explicit log bound is $(1+\log(16m))/(32m)$ at $t=4$. Descendants of those roots can still contribute.

More generally let $r$ bound the number of distinct prime factors of $m$, and $\ell$ be its least prime factor if $m>1$. Write $A=\prod_{p\mid m}(1-1/p)^{-1}$. Summing the geometric series and its first moment bounds the sum of the displayed log estimates for $d>1$ by
$$
 \frac{(1+\log b)(A-1)+A\sum_{p\mid m}\log(p)/(p-1)}{2b}.
$$
Here $A\le(1-1/\ell)^{-r}$ and the final sum is at most $r\log(\ell)/(\ell-1)$. Thus the same conclusion holds for fixed $t$ whenever $r$ is bounded and $\ell\to\infty$, even if the exponents in $m$ grow. Including $d=1$ also gives an $O_r((1+\log b)/b)$ log bound for the full binary prime support when $t\to\infty$, uniformly in $m$. Using $1+1/p$ upper-bounds the true factor even for a repeated seed. The estimates use only the direct binary roots.

## The fixed layer has no prime multiplier factor below 97

For $t=4$ the seed is $z=65537$. If $d\mid m$, then $m/d$ is odd, so $65536^d+1$ divides $2^a+1$ and divides $2n$. A divisor $q\equiv2\pmod3$ of the former, coprime to $10z$, would have a prime factor two modulo three other than $2,5,z$, impossible in the H2 support. This test does not require primality of $q$. In the remaining rows a certified large simple prime $P$ divides $65536^d+1$ and $P+1$ contains a forbidden factor or one already fully used in the unitary product.

| Test | Odd primes $d$ excluded as divisors of every multiplier |
| --- | --- |
| A factor two modulo three | 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 73 |
| A forbidden factor of a simple prime's shift | 3, 5, 59, 79, 83, 89 |

For example $449\mid65536^7+1$, and $449\equiv2\pmod3$. For $d=3$, the simple prime $22253377$ divides $65536^3+1$ and $7\mid22253378$, which conflicts with the existing owner of 7. The factor data were located using the Cunningham Project's base-two plus tables. The divisibilities, all six required primality certificates, the shifts and completeness for primes below 97 are checked by Lean, using the repository's existing Lucas checker. [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) · [Lean certificates and `layer_four_multiplier_rough`](../H2MultiplierDivisors.lean)

Consequently $m=1$ or $m\ge97$. The existing theorem `Erdos1052H2Two.binary_lower` gives $a\ge22$ from the seven compulsory simple rows, whose shifts supply 23 copies of two in $2n$. This excludes $m=1$, so **$a\ge1552$ in the entire fixed layer**. If $m$ is composite then $m\ge97^2$ and $a\ge150544$. Among positive odd integers, the fraction surviving just these tests is exactly $\prod_{3\le p<97}(1-1/p)=0.24314119\ldots$, with the product over primes. It is an upper bound on the upper density of actual multipliers, not an estimate for their frequency.

## The fixed seed exponent is a multiple of 8192

For every candidate with $a=16m$ and $m$ odd, one has $8192\mid g=v_{65537}(n)$. The seed divides $n$, so $g\ge8192$. This strengthens the earlier $128\mid g$. The fixed-branch balance now gives at least $8191$ units supplied by simple rows, of which at least $8187$ come from $p>65537^2$ by the existing small-supplier count. These are lower bounds on valuations counted with multiplicity.

Put $z=65537$ and $j=v_2(g)$. Since $g/2^j$ is odd, $z^{2^j}+1$ divides $z^g+1$ and hence $2n$. The following factors rule out every $0\le j\le12$.

| $j$ | Factor of $z^{2^j}+1$ | Obstruction |
| ---: | ---: | --- |
| 0 | 11 | Two modulo three |
| 1 | 8681 | Two modulo three |
| 2 | 17 | Two modulo three |
| 3 | 257 | Two modulo three |
| 4 | 4365089 | Two modulo three |
| 5 | 1409 | Two modulo three |
| 6 | 641 | Two modulo three |
| 7 | 14379237889 | Its shift is divisible by 5 |
| 8 | 2478250459649 | Two modulo three |
| 9 | 70657 | Its shift is divisible by 7 |
| 10 | 341114881 | Its shift is divisible by 170557441, whose shift is divisible by 11 |
| 11 | 730882049 | Two modulo three |
| 12 | 4513793 | Two modulo three |

Every direct witness is coprime to $10z$; some prime factor two modulo three would then be absent from the candidate support. The large bases used for shifted rows are certified simple. The small prime 11 is absent, and the contributions to 5 and 7 are already exhausted. The same Lean table also excludes $j=15,17,18,20,21,23$. No factorization of a full seed row is needed. The witness for $j=8$ was found by elliptic-curve factorization; the proof checks only a modular power, residue and gcd. The theorem `layer_four_seed_divisibility` starts at $1\mid g$, without assuming the old lower bound or the five-base list. [Lean proof and full certificate table](../H2SeedExponentDivisors.lean) · [Exact fixed-branch balance and height count](seed_valuation.md)

## What bounded seed exponent buys

Let $K_d$ be the sum of $v_z(p+1)$ over the simple binary roots in the component indexed by $d>1$. In every layer
$$
 v_z(F_t)+\sum_{d\mid m,\ d>1} K_d\le g=v_z(n).
$$
This follows by retaining the binary row and the distinct simple root rows in the global valuation sum. The finite-set version is the Lean lemma `binary_root_budget`. At $t=4$, $v_z(F_4)=1$. Also each such root is $1\bmod 32$ and $1\bmod3$ (the only possible nontrivial exception to the latter is the seed, which is absent from $D$). Its odd half-shift is $1\bmod3$ and has no prime $2\bmod3$ other than $z$: the factor 5 is already used by the row of 19. Therefore $v_z(p+1)$ is even. At most $\lfloor(g-1)/2\rfloor$ noninitial components can contain a direct root supplying $z$.

There is also a bound for *all descendants* of these components. Different simple roots and their complete subtrees have no common vertices, by uniqueness of the owner. The exact fixed-layer total across all simple rows is $g-1$, so at most $g-1$ noninitial components have any descendant or root supplying $z$. If $g$ stays bounded while $\tau(m)\to\infty$, arbitrarily many disjoint, nonempty component forests must be completely free of seed supply. When $m$ is prime, there is only one noninitial component and this argument gives no growth in their number. [Valuation balance](seed_valuation.md) · [Ownership proof](../SeedForestOwnership.lean)

### A multiplier that forces a particular repeated base

Write $R=3967$, $w_*=22531$, $M_j=2^j-1$ and define
$$
 P=2R^{12}w_*^{24}M_{107}M_{127}z^{128}-1,\qquad d=(P-1)/192.
$$
The 2774-bit $P$ is prime, $d$ is an integer coprime to $96!$, and $65536^d\equiv-1\pmod P$. Thus the multiples of $d$ include infinitely many odd multipliers surviving all 23 small-prime tests, for example $d^j$ for $j\ge1$. Whenever an actual fixed-layer multiplier is divisible by $d$, its binary row contains the simple root $P$. Its shift contributes exactly 128 copies of $z$, in addition to the copy in the binary row. The budget gives $g\ge129$, which is subsumed by the independent universal divisibility by 8192 above. The same shift gives $v_{22531}(n)\ge24$, forcing $w=22531$ and then $v_w(n)\ge32$ by $16\mid v_w(n)$. These are necessary conditions on the entire family of multiples.

The [deterministic Python certificate](seed_leaf_certificate.py) computes in the quadratic algebra with $T^2-3T+1=0$. For every prime $r\mid P$, the discriminant is nonzero modulo $r$, so the algebra is a field of size $r^2$ or a product of two fields of size $r$. In either case the order of $T$ divides $r^2-1$. The script verifies $T^{P+1}=1$ and that the two coefficients of $T^{(P+1)/z}-1$ have no common prime factor with $P$. Hence $z^{128}$ divides the order at each $r$. Since $z$ is odd, $z^{128}$ divides $r-1$ or $r+1$. The verified inequality $(z^{128}-1)^2>P$ implies that every prime divisor exceeds $\sqrt P$, proving primality. The same script verifies the multiplier congruence by modular exponentiation; the large certificate is external to Lean.

## Which component forests must spend a repeated odd prime

For each $d\mid m$, $d>1$, let $\mathcal F_d$ comprise the simple roots of $\Phi_{2d}(B)$ and all their simple descendants. For a vertex $p$, children are the simple primes dividing $p+1$. Each child has one owner; distinct roots and components therefore have disjoint forests. Put $L_d=\sum_{p\in\mathcal F_d}v_2(p+1)$, and let $C_d$ be the product of the repeated odd prime factors of all $p+1$ in this forest, counted with multiplicity. Cancelling every simple nonroot once gives the exact identity
$$
 G_d=\prod_{p\in\mathcal F_d}(1+1/p)
     =\frac{2^{L_d}C_d}{\Phi_{2d}(B)} .
$$
The simple prime 31 is owned by the row of $3967$ and lies outside every binary forest. Its factor $32/31$ in the unitary abundancy product gives $1<G_d\le 2\cdot31/32$. [Compulsory support and ownership of 31](two_path_window.md)

**Every $d>1$ with an even number of distinct prime factors has $C_d>1$, in every actual layer.** To prove this let $s=d/\operatorname{rad}(d)$ and $b=2^t$, so $B=2^b$. Möbius inversion gives
$$
 V_d=\log\frac{\Phi_{2d}(B)}{B^{\varphi(d)}}=
 \sum_{j\mid d}\mu(d/j)\log(1+B^{-j}).
$$
The smallest index with nonzero coefficient is $s$, with sign $(-1)^{\omega(d)}$. Its absolute contribution exceeds $B^{-s}/2$, while all larger terms together have absolute sum at most $B^{-s}/(B-1)$. Also $|V_d|\le 1/(B-1)<\log(32/31)$, since $B\ge65536$. Thus for even $\omega(d)$ one has $B^{\varphi(d)}<\Phi_{2d}(B)<(32/31)B^{\varphi(d)}$. If $C_d=1$, then $G_d>1$ forces $L_d\ge b\varphi(d)+1$, giving $G_d>2\cdot31/32$, a contradiction. For odd $\omega(d)$, $C_d=1$ instead forces $L_d=b\varphi(d)$ and $\log G_d=-V_d$.

Writing $e=v_{3967}(n)$, $f=v_w(n)$, $g=v_z(n)$, the disjointness and the global valuation budgets give
$$
 E(m)=\frac{\tau(m)+\prod_{\ell^u\parallel m}(1-u)}{2}-1\ \le\ e+f+g .
$$
Here the product runs over prime powers with exact exponent $u$. Its expansion is the sum of $(-1)^{\omega(d)}$ over divisors, so $E(m)$ counts precisely the nontrivial even groups. At least $E(m)-g$ of them spend $3967$ or $w$. Restricting to squarefree divisors gives $2^{\omega(m)-1}-1\le e+f+g$ for $m>1$.

### The only possible leaf size in a forest of doubling chains

For a simple vertex $q$ consider the following three alternatives.

* Some repeated odd base of the candidate divides $q+1$.
* At least two simple primes divide $q+1$.
* There is a unique simple child $u$ and $q+1\ne2u$.

Start at each binary root in the component at $d>1$ and descend while the current vertex has a unique child $u$ and satisfies $q=2u-1$. If a vertex satisfying an alternative is encountered, its value is $1\bmod d$, since every root is $1\bmod d$ and $d$ is odd. In particular it is at least $2d+1$. Otherwise the entire forest consists of disjoint doubling chains with distinct leaves $2^h-1$. Each $h$ is an odd prime: the leaf 3 cannot be one modulo $d>1$ odd. Every such leaf has $d\mid2^{h-1}-1$.

**More strongly, every forest that spends no repeated odd prime ($C_d=1$) must contain the leaf $2B^s-1$, where $s=d/\operatorname{rad}(d)$.** This assertion allows arbitrary branching and arbitrary dyadic factors. At every vertex that has children, retain one child edge and delete the others. Each resulting path starts at an original leaf: every former nonleaf retained a child, and every simple child had at most one owner. All vertices are still covered exactly once. A leaf is $2^h-1$ with $h$ prime. Along a path each successive prime is at least twice the preceding prime minus one. Thus a path with $k$ further vertices has abundancy at most that of the successive integers $2^i(2^h-2)+1$, $0\le i\le k$. Their factors telescope to $2^{h+k}/(2^k(2^h-2)+1)\le(1-2^{1-h})^{-1}$. Each $h$ occurs at most once across the forest.

Since $C_d=1$, the even case is impossible and $\log G_d=-V_d$. In the Möbius sum every index other than $s$ is an odd multiple of $s$ at least $3s$. With $x=B^s=2^{bs}$ this gives
$$
 \left|\log G_d-\log(1+x^{-1})\right|
 \le \frac{1}{x^2(x-1)} < x^{-2}.
$$
If any $h<bs+1$, then $h\le bs-1$: $bs$ is even and at least 16, and $h$ is prime. Its leaf alone gives $\log G_d>\log(1+2/x)\ge 2/(x+2)>1/x+1/x^2$, a contradiction. If all $h>bs+1$, primality gives $h\ge bs+3$. Summing the path upper bounds with $-\log(1-y)\le y/(1-y)$ over all integers $h\ge bs+3$ yields $\log G_d\le2/(4x-1)$. But $\log G_d\ge1/(x+1)-1/x^2>2/(4x-1)$ for $x\ge16$. Hence a leaf has $h=bs+1$.

If, in addition, the original forest consists only of exact single-child doubling steps, then $d\mid2^{bs}-1=B^s-1$ by transport down the chain. For the least prime $\ell\mid d$, every prime of $s$ is at least $\ell$, so $\gcd(s,\ell-1)=1$. The order of $B$ modulo $\ell$ divides both numbers and must be one. Thus $\ell\mid B-1$.

**Counting the odd factors consumed.** For any actual layer and given $s$, at most one divisor $d>1$ with this $s$ can have $C_d=1$, since two would use the same simple leaf. There are $\tau(m/\operatorname{rad}(m))$ possible $s$ as $d$ runs through the divisors of $m$: a prime of exponent $v$ in $m$ permits exponents $0,\ldots,v-1$ in $s$. Thus
$$
 \tau(m)-1-\tau(m/\operatorname{rad}(m))\le e+f+g,
 \qquad 2^{\omega(m)}-2\le e+f+g .
$$
The second inequality uses only squarefree divisors. At fixed $g$, all but at most $g$ of the forests counted on the left must spend $3967$ or $w$.

**In layer four every component with $s\equiv1\pmod5$ spends a repeated odd prime, even with unrestricted branching.** Suppose otherwise and put $x=65536^s$. Its least leaf is then $L=2x-1$. The first successor on its selected path, if present, is $cL-1$ for a positive even $c$. For $c=2,4,6$ these numbers are composite: $11\mid4x-3$ since $65536\equiv9\pmod{11}$ and $9^5\equiv1$; $3\mid8x-5$ and $5\mid12x-7$ since $x\equiv1\pmod{15}$. Each number exceeds its indicated divisor. The three congruences for all $s$ in this class are in the Lean lemma `layer_four_leaf_successors`. Hence $c\ge8$. The sum of reciprocals from that successor onward is at most $2/(8L-2)$ by geometric growth of $p-1$. Every other leaf has odd exponent $h\ge16s+3$. Summing the earlier path bounds only over odd $h$ gives
$$
 \log G_d\le \frac1{2x-1}+\frac2{16x-10}
             +\frac4{3(4x-1)}
       < \frac1{x+1}-\frac1{x^2},
$$
contradicting the Möbius lower bound. For the strict comparison multiply by $x$: at $x\ge1000$ the three terms on the left are bounded above by $501/1000,126/1000,334/1000$, whereas the right is greater than $998/1000$.

For each $\ell^v\parallel m$ choose the exponent of $\ell$ in $d$ to be zero or a positive integer congruent to one modulo four. Since $5\nmid m$, all such divisors have $s\equiv1\pmod5$. Excluding $d=1$ and summing the disjoint costs proves
$$
 \boxed{\ \prod_{\ell^v\parallel m}\big(1+\lceil v/4\rceil\big)-1\le e+f+g\ }.
$$
In particular every nontrivial squarefree divisor must spend a repeated odd prime, $\Omega(m)\le4(e+f+g)$ counting factors with multiplicity, and $\tau(m)\le(1+e+f+g)^4$. These bounds constrain the shape of $m$ independently of the sizes of its prime factors. They still allow a single arbitrarily large prime divisor.

### All multiplier divisors in the fixed layer

At $t=4$ one has $B-1=65535=3\cdot5\cdot17\cdot257$. The first three primes are excluded by the certified roughness theorem. For $257$ the witness is $82241\mid65536^{257}+1$, with $82241\equiv2\bmod3$ and $\gcd(82241,10\cdot65537)=1$ (Lean theorem `layer_four_no_257`). The necessary condition on the least prime is therefore impossible. **For every $d>1$ dividing an actual multiplier, its forest contains a vertex satisfying an alternative, congruent to one modulo $d$ and at least $2d+1$.** These vertices are distinct for different $d$, even if $m$ is a prime power. In particular the largest such vertex is at least $2m+1$ when $m>1$. This conclusion is independent of $g$. The Möbius sum, forest cancellation and chain estimates in this argument are paper proofs. The discrete comparison with the next power of two is also isolated in Lean as `component_spends_odd`.

### Every odd squarefree component needs 3967 or w at the smallest seed exponent

At $t=4$, take a squarefree divisor $d>1$ of $m$ whose component spends neither $3967$ nor $w$. Then $C_d=z^k$ and $k\ge1$. The possibilities satisfy
$$
 k\ge8192\quad\text{or}\quad (k=1\ \text{and}\ \omega(d)\ \text{is even}).
$$
Thus **when $g\le8192$, every $d$ with odd $\omega(d)$ among the squarefree divisors must spend $3967$ or $w$**. By the seed divisibility, $g=8192$ is the only value in this range that can occur. This applies in particular to every prime divisor of $m$, including when $m$ itself is prime. For $m>1$, writing $r=\omega(m)$, disjointness gives the unconditional fixed-layer bound
$$
       2^{r-1}\le e+f+\left\lfloor (g-1)/8192\right\rfloor .
$$
A component that spends a repeated base is counted once even if its consumption is large.

One can replace $g-1$ in the count by the total seed supply in the moving binary forests. These simple vertices are all exterior to the seed tree. In the historical $H=2$ exterior-supply branch, the binary row itself consumes one of the two units, so at most one is available to these forests. Hence every odd squarefree index must spend $3967$ or $w$, and so must all but at most one of the nontrivial squarefree indices altogether, irrespective of $g$. If the exception occurs, its index has even $\omega(d)$ and it uses the unique available seed unit. [Exterior supply balance](supplier_groups.md)

**Normalization.** The previous result at $s=1$ rules out $k=0$. Suppose $k\le8191$ and put $j=k-(-1)^{\omega(d)}$, so $0\le j\le8192$. By the Möbius formula $\log G_d$ differs from $j\log(1+B^{-1})$ by an integer multiple of $\log2$ and an error smaller than $B^{-2}$. The integer is zero: a negative value would give $G_d<1$ and a positive value would give $G_d\ge2\exp(-B^{-2})>31/16$. Consequently
$$
 jB/(B+1)-1/B<B\log G_d<j+1/B,\qquad \log G_d<1/8+B^{-2}.
$$
Here $B=65536$ and $z=B+1$. Every leaf is $2^u z^v-1$. For $v=0$ no leaf below $8191$ is possible. The leaves 3 and 7 would individually exceed the log bound (already $\log(8/7)\ge 1/7-1/98$); 31 is owned by $3967$, 127 is excluded by small-prime support, and $2^{11}-1$ is composite. For $v>0$ the leaf is larger than $8191$. Every vertex is therefore at least $8191$.

**All vertices through $X=2^{26}$.** Two simple children, or a simple child together with $z$, already make the shift exceed $X+1$. This also holds for $z^2$. Hence each $p\le X$ has $p=2^u c-1$, where $1\le u\le26$ and $c=1,z$, or a smaller simple prime in the same forest. Such primes are $1\bmod3$. If $c=8191$, the compulsory owner gives $p=16381$. Induction in increasing prime order gives the following upper support. The list is allowed to overcount simultaneous membership.

| Type | Possible vertices through $2^{26}$ |
| --- | --- |
| Leaves | 8191, 131071, 262147, 524287 |
| Other vertices | 16381, 1048573, 4194271, 16777183, 33548287, 33554167, 67108351 |

For every listed predecessor and every permitted $u$, a next value passing the necessary conditions either appears in the table or has a checked proper factor. This is the finite closure lemma `seed_only_prefix_closed`. [Lean tables and bounds](../H2MultiplierDivisors.lean) · [Ownership of 8191](high_window.md)

**The whole tail.** Partition the forest into paths by retaining one child per nonleaf. From a first vertex $p$ onward, the reciprocal sum on the path is at most $2/(p-1)$ because successive values of $p-1$ at least double. At most four paths start at leaves through $X$. For higher Mersenne leaves sum over all exponents $u\ge27$. For higher leaves $2^u z-1$, $u$ is even by reduction modulo three and satisfies $u\ge10$. For $v\ge2$ sum over all $u\ge1$, using $1-2/(2^u z^v)\ge1-z^{-2}$. The resulting log tail bound is
$$
 T=\frac8{X-1}+\frac4{2^{27}-2}+\frac8{3(2^{10}z-2)}
        +\frac2{(1-z^{-2})z(z-1)} .
$$
Let $P$ be the sum of reciprocals of all eleven table entries. The exact rational checks give $B(P+T)<12.98$ and $B(P+T-1/8191-1/16381)<0.98$. If 8191 is absent, 16381 is also absent because its shift requires 8191. Then $B\log G_d<0.98$, excluding every $j\ge1$. If 8191 is present, its unique owner 16381 also lies in the forest (8191 cannot be a binary root there). Their factors give $B\log G_d\ge B(1/8192+1/16382)>12+1/B$. This excludes $j\le12$, and the full upper bound $12.98$ excludes $j\ge13$. Therefore only $j=0$ can survive, which gives the stated parity and $k=1$. The closure arithmetic and the rational separation are checked in Lean. The forest induction, geometric tail, and application to $g$ are paper arguments.

The same window also constrains arbitrarily large $k$. Put $r_k$ equal to the least nonnegative residue of $(k-(-1)^{\omega(d)})\log(1+B^{-1})$ modulo $\log2$. If $13/B\le r_k\le1/8$, then $\log G_d$ must be within $B^{-2}$ of $r_k$; adding or subtracting another $\log2$ contradicts $1<G_d\le31/16$. The same eleven-prime bound then gives both $B\log G_d>13-1/B$ and $B\log G_d<12.98$, a contradiction. This condition on the seed multiplicity needs no upper bound on $g$.

### A finiteness criterion for every fixed layer

From each moving binary root keep only the first vertex satisfying an alternative, following single-child doubling steps until that point. Let $Q(n)$ be the maximum of the retained primes, or zero if none is retained. At every *fixed* layer $t$, the multipliers are uniformly bounded if and only if $Q(n)$ is uniformly bounded. One direction follows because all these vertices are bounded by $2^{bm}+1$. The converse has three cases.

1. If $r=\omega(m)\ge2$, take a divisor $d$ with positive even $\omega(d)$. For even $r$ use $d=m$. For odd $r\ge3$ discard the smallest complete prime-power factor of $m$, giving $d\ge m^{1-1/r}$. Its forest spends a repeated odd base and has a first vertex satisfying an alternative. Thus $Q(n)\ge2m^{2/3}+1$ for every mixed multiplier, uniformly even in $t$.
2. For $m=\ell^k$ and $\ell\nmid B-1$, the exact leaf result gives $Q(n)\ge2m+1$.
3. At fixed $t$ only finitely many exceptional primes $\ell\mid B-1$ remain. Set $H=b\ell+1$ and let $P$ be the order of $\ell$ modulo $H$. For $j=2+vP$ with $v\ge1$, the required leaf exponent $b\ell^{j-1}+1$ is a multiple of $H$ larger than $H$, so is composite. The component at $d=\ell^j$ therefore has a first vertex of size at least $2\ell^j+1$. If $k\ge P+2$, the largest such $j\le k$ satisfies $j\ge k-P+1$. Consequently $m\le \ell^{P-1}(Q(n)-1)/2$ in this range; the smaller $k$ are already bounded.

Together with the existing reduction by layers, H2 is equivalent to a uniform bound on the actual layer indices $t$ and a bound on $Q(n)$ in each such layer. Equivalently, one common bound on the two quantities $z(n)$ and $Q(n)$ is necessary and sufficient: $z\ge2^{t+2}+1$ bounds $t$ in one direction, and bounded $t$ gives finitely many $F_t$ (and hence finitely many possible $z$) in the other. This reduces the second part to the first non-doubling vertices reached from the moving binary roots. At $t=4$ the quantitative implication is simply $m\le(Q(n)-1)/2$ for $m>1$. Bounds on these vertices and on all actual layer indices are still open.

## Excluded divisors beyond every finite sieve

Fix any $t\ge2$ and any positive modulus $M$. There exist infinitely many distinct odd $d>1$ coprime to $M$ for which every odd multiplier divisible by $d$ is excluded in layer $t$. This is a paper consequence of the general Lean obstruction and the Chebotarev density theorem.

Let $L$ be the product of the distinct odd prime factors of $3M$, put $A=\mathbb Q(\zeta_{2^{t+3}L})$, and choose the cyclotomic automorphism whose exponent is $1+2^{t+2}$ at the dyadic modulus and $-1$ modulo $L$. It fixes $i$ and $\sqrt 2$. The real fourth root $\alpha=\sqrt[4]2$ is not in $A$: every subfield of an abelian Galois extension is normal over $\mathbb Q$, whereas $\mathbb Q(\alpha)$ omits the nonreal conjugates of $\alpha$. Thus the automorphism lifts to $A(\alpha)$ with $\alpha\mapsto-\alpha$. This field is Galois, since it contains all four roots. Chebotarev supplies infinitely many unramified primes $q$ with that Frobenius conjugacy class. They have $v_2(q-1)=t+2$ and $q\equiv-1\pmod L$. Also $2$ is a square but not a fourth power modulo $q$: on the four fourth roots the chosen Frobenius, and hence each conjugate, has no fixed point, while it fixes the two square roots.

In the cyclic prime-field group $v_2(\operatorname{ord}_q2)=t+1$. Set $d=\operatorname{ord}_q(2)/2^{t+1}$. Then $d$ is odd, $\gcd(d,M)=1$, and $q\mid B^d+1$. Choose $q>\max(F_t,5)$; it is two modulo three and coprime to $10F_t$. Hence `forbidden_multiplier` applies. Each fixed $d$ permits only finitely many $q$, which proves distinctness and unboundedness of the excluded indices. Iterating with the previous indices in the modulus gives pairwise coprime obstructions. [A. Sutherland, Chebotarev density theorem, Theorem 25.9](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf)

In any progression of odd multipliers, take one such obstruction for each of any prescribed number of consecutive terms, all coprime to the step and to each other. The Chinese remainder theorem makes each designated term divisible by its obstruction; the block of excluded terms then recurs periodically. Even without fixing the layer, the same holds for any positive-step arithmetic progression of binary exponents: choose a starting index so the finitely many terms are positive and lock their two-adic valuations by a power-of-two congruence on the index. A term outside $16\mid a$ is already excluded. For each remaining term use a fresh odd obstruction in its assigned layer, coprime to the step and to all previous obstructions. This gives arbitrarily long periodic blocks containing no H2 exponent in every progression. Infinite gaps of this kind do not imply finiteness or density zero.

## Prescribing a seed contribution beyond any finite sieve

For every $h\ge1$ and positive modulus $M$, there are infinitely many odd indices $d>1$ coprime to $M$ paired with distinct primes $q\ne z$ such that $65536^d\equiv-1\pmod q$ and $v_z(q+1)=2h$. An actual fixed-layer multiplier divisible by any such $d$ therefore needs $g\ge 1+2h$. For a family of distinct roots from these constructions whose indices all divide $m$, the costs $2h$ add. This statement prescribes a necessary cost without asserting that a multiple occurs as a candidate.

Take the cyclotomic field $A$ with modulus $128\cdot9\cdot z^{2h+1} L$, where $L$ is the product of the odd primes in $M$ other than $3,z$. Specify its automorphism by the residues $65\bmod128$, $4\bmod9$, $z^{2h}-1\bmod z^{2h+1}$, and $-1\bmod L$. It fixes $i$, $\sqrt2$ and the cube roots of unity. As above, adjoining $\alpha=\sqrt[4]2$ has degree two over $A$. Adjoining $\beta=\sqrt[3]2$ has degree three: a root in $A$ would put the real cube root in $A$, impossible because $\mathbb Q(\beta)$ is nonnormal. The two extensions are linearly disjoint by their coprime degrees. Lift the specified automorphism so it sends $\alpha$ to $-\alpha$ and fixes $\beta$. The compositum is Galois over $\mathbb Q$; its chosen Frobenius acts without fixed points on the fourth roots and fixes every cube root of 2.

Chebotarev now gives infinitely many $q$ with the specified residues at which 2 is a square and a cube but not a fourth power. We have $v_2(q-1)=6$, $v_3(q-1)=1$, hence $v_2(\operatorname{ord}_q 2)=5$ and $3\nmid\operatorname{ord}_q 2$. For $d=\operatorname{ord}_q(2)/32$, all other odd primes of $M$ are also absent since $q\equiv-1$ modulo each of them. This gives the desired congruence, coprimality and exact valuation. Each index admits only finitely many primes. Including earlier indices and the prime factors below 97 in each subsequent modulus gives pairwise coprime indices all surviving the small-prime tests. A bounded $g$ excludes their sufficiently costly multiples, while a prime multiplier outside these families is still possible.
