# Binary supply below a prime divisor of $2^a+1$

Research note for the fixed child H1 of [Left to Solve #92981](https://github.com/lefttosolve2/open-math-agents/pull/92981), descending from [#55857](https://github.com/lefttosolve2/open-math-agents/pull/55857). The elementary path bounds below use fewer hypotheses than that child. The counting application at the end is conditional on the two specified values of the exterior supply. The proof status is on paper; the Python checker tests the identities on a finite set of prime paths. The uniform exponent bound is open in this work.

For an even unitary-perfect candidate, write $a=v_2(n)$. A simple prime is an odd prime of exponent one in $n$. The simple prime divisors $q$ of $2^a+1$ are the binary roots (depth one). The children of a vertex $p$ are the simple prime divisors of $p+1$. The unitary identity $\prod_{t\mid n,\ t\text{ prime}}(1+t^{v_t(n)})=2n$ ensures uniqueness of a simple prime's parent or source. The binary weight of a vertex $p$ is $v_2(p+1)$. Write $D_2$ for the sum of these weights over all proper descendants of binary roots.

The results below address three separate questions. An individual vertex at depth two supplies less than $3a/8+7/4$. At arbitrary depth, trees containing a path with bounded coefficient carry $o(a)$ in total. In the two fixed exterior-supply cases a sequence with $D_2\ge a/4$ must place almost all that lower bound on trees with growing total weight. Each estimate leaves room for distributed supply.

## 1. An elementary depth-two bound

Let $a\ge16$, let $q>1$ be an odd divisor of $2^a+1$, and let $p>1$ be an odd divisor of $q+1$. Write $s=(2^a+1)/q$. Then
$$
 8v_2(p+1)<3a+14.
$$
No assumptions on the other factors of $p+1$ or $q+1$ enter the proof. This is an individual bound at depth two. It does not sum these valuations over the binary forest.

### First reduction

Put $k=v_2(p+1)$, $u=(p+1)/2^k$, and $h=(q+1)/p$. Thus $k\ge1$, $u$ is odd, $h$ is even and $h\ge2$. The exact equations are
$$
 q=h p-1=C2^k-B,\qquad C=hu,\quad B=h+1,\quad 2^a+1=sq.
$$
We first show $a\ge2k$. For $k\le2$ the assertion follows from $a\ge16$. For $k\ge3$ one has $q=h p-1\ge h(2^k-1)-1>h2^{k-1}+1$, since $h(2^{k-1}-1)\ge6$. As $2^a+1=sq\ge q$, this implies $a\ge k+v_2(h)$. Both terms in $sB+1=sC2^k-2^a$ are divisible by $2^{k+v_2(h)}$. Hence $2^{k+1}\le sB+1=s(h+1)+1\le2sh$, or $sh\ge2^k$. Furthermore,
$$
2^a=sh(2^k u-1)-s-1
\ge sh(2^k-2)+s(h-1)-1
\ge2^k(2^k-2)>2^{2k-1}
$$
for $k\ge3$. This proves the claim as $a$ is an integer.

Let $d=a-2k\ge0$. If $k\le d+2$ then $a=2k+d$ directly gives $8k<3a+14$. In the remainder $k\ge d+3$. Write $x=2^d$ and $\tau=(sB+1)/2^k$, a positive integer. Then
$$
sC=2^{k+d}+\tau,\qquad 1\le\tau\le2x.
$$
Indeed $B<2h$ and $q>h(2^k-2)$, whence
$$
\tau<\frac{2^{a+1-k}+1}{2^k-2}
=2x+\frac{4x+1}{2^k-2}<2x+1
$$
because $2^k\ge8x$.

### Two simultaneous congruences

Define $e=\tau C-xB$ and $r=\tau u-x$. Multiplying by $s$ in the first definition gives $se=\tau^2+x$, hence $e>0$. In the second definition one has $hr=e+x$, hence $r>0$. All of $e,r$ are integers. Thus
$$
 se=\tau^2+x,\qquad hr=e+x,\qquad \tau u=r+x.
$$
In particular,
$$
sC=(\tau+x/\tau)(1+x/e)(1+x/r).
$$
Subtract $\tau$ from this identity and use $sC-\tau=2^{k+d}$. Expanding the numerator and cancelling the factor $x=2^d$ yields
$$
 2^k\tau er=(e+x)(r+x)+\tau^2(e+r+x).
$$
Multiply this *integer identity*, before taking residues, by $u^2/(r+x)$, using $r+x=\tau u$. The result is
$$
 2^k u er=u^2(e+x)+(r+x)(e+r+x).
$$
Since $k\ge d$, reduction of these two identities modulo $x$ gives
$$
  x\mid er+\tau^2(e+r),\qquad x\mid u^2 e+r(e+r).
$$
Both right-hand sides are strictly positive, so each is at least $x$.

### Size estimate

We show $sC\le96 x^{5/2}$. If $e>x$ or $r>x$, the product identity for $sC$ immediately gives $sC\le(3x)\,2(1+x)\le12x^2$. Suppose henceforth $e,r\le x$. Then
$$
sC\le4x^2\frac{\tau+x/\tau}{er}.
$$

If $\tau\le\sqrt{x}$, put $Y=\sqrt{x}/\tau\ge1$. The first congruence implies $x\le er(1+2\tau^2)\le3er\tau^2$. Therefore $er\ge Y^2/3\ge Y/3$. Also $\tau+x/\tau\le2\sqrt{x}Y$. This gives $sC\le24x^{5/2}$.

If $\tau\ge\sqrt{x}$, put $Y=\tau/\sqrt{x}\in[1,2\sqrt{x}]$. Then $u=(r+x)/\tau\le2\sqrt{x}/Y$. The second congruence shows that at least one of $u^2e,er,r^2$ is at least $x/3$. The first possibility gives $er\ge e\ge Y^2/12\ge Y/12$. The second gives $er\ge x/3\ge Y/6$, and the third gives $er\ge r\ge\sqrt{x/3}\ge Y/(2\sqrt3)$. In every case $er\ge Y/12$ and $\tau+x/\tau\le2\sqrt{x}Y$. This proves the stated upper bound.

Finally $2^{k+d}=sC-\tau<96 x^{5/2}<2^{7+5d/2}$. Thus $2k<3d+14$; substituting $d=a-2k$ gives $8k<3a+14$.


## 2. Arbitrary depth and bounded path coefficients

Take a chain $q=q_0,q_1,\ldots,q_L=p$ with $L\ge1$. Put $h_i=(q_{i-1}+1)/q_i$, $D_0=1$, $D_j=\prod_{i=1}^j h_i$ and $T_j=\sum_{i=0}^{j-1}D_i$. Each $h_i$ is even and at least 2. Induction gives $q=D_j q_j-T_j$ and $0<T_j<D_j$ for $j\ge1$. If $p+1=2^k u$ with $u$ odd, put $C=uD_L$ and $B=D_L+T_L$. Then
$$
q=C2^k-B,\qquad 3\le B<2D_L\le2C,\qquad B\text{ odd}.
$$
In fact $q=D_L p-T_L>(p-1)D_L\ge 2D_L>B$. Since $q$ is prime, $\gcd(B,C)=1$.

**Theorem.** Fix $M\ge2$. Mark all binary roots that have at least one proper descendant whose path coefficient $C$ is at most $M$. As $a\to\infty$ through candidates, the sum of the binary weights of **all vertices in all marked trees** is $o_M(a)$. The bound includes side branches away from the chosen paths, and depths are unrestricted.

**Proof.** For any fixed pair $(B,C)$ from such a path we have $q\nmid 2BC$, $2^{2a}\equiv1\pmod q$ and $B/C\equiv2^k\pmod q$. The product of distinct roots occurring for this pair therefore divides
$$
\gcd(2^{2a}-1,\ |B^{2a}-C^{2a}|).
$$
The positive rationals $2,B/C$ are multiplicatively independent. Indeed, an odd prime in $B\ge3$ has positive valuation in $B/C$ and zero valuation in 2. For multiplicatively independent positive rationals $2,B/C$ in lowest terms, the logarithm of this gcd is $o_{B,C}(a)$. To see the deduction, apply Corvaja–Zannier, Proposition 4, to the polynomials $X-1$ and the rational $S$-units $(2^{2a},(B/C)^{2a})$, with $S$ containing infinity and the primes of $2BC$. The gcd has no prime factor in $S$. Each of the finitely many exceptional translates meets this sequence in at most one point, since two points on the same translate would imply a multiplicative relation. Both logarithmic heights are $O_{B,C}(a)$. This proves the claimed estimate for any fixed pair. [Corvaja and Zannier, *A lower bound for the height of a rational function at S-unit points*, Proposition 4](https://arxiv.org/pdf/math/0311030)

Only finitely many pairs have $C\le M$ and $B<2C$. Consequently the product of marked roots has binary logarithm $o_M(a)$. Let $V$ be the union of the marked trees and let $Q$ be the product of their roots. All simple factors within $V$ other than its roots cancel, each exactly once, in the product of the shifts:
$$
2^{\sum_{p\in V}v_2(p+1)}\,T = Q\prod_{p\in V}(1+1/p)<2Q
$$
for a positive odd integer $T$. The strict inequality follows because this product of unitary abundancy factors omits at least the factor for 2 from the full product 2. Taking logarithms proves the theorem.

The quantifier on $M$ is fixed before taking $a\to\infty$. The proof gives no rate uniform in a growing $M$.

## 3. Number of binary roots in two fixed cases

For this paragraph assume that the only repeated odd primes are $(R,w,z)=(3967,21031,65537)$, that $16\mid a$, and that the total supply of $z$ from outside its own forest is $H\in\{94,104\}$. The term $2^a+1$ itself uses one of those units in this pair. Each binary root $q$ is $1\pmod{32}$ by the order of 2 modulo $q$, so its own binary weight is one.


Let $q$ be a simple prime dividing $2^a+1$ and write $V(q)$ for its tree. Its total binary weight is $K(q)=\sum_{p\in V(q)}v_2(p+1)$; its deep weight is $K(q)-1$, since $v_2(q+1)=1$. Call the tree $z$-bearing if $z\mid p+1$ for some $p\in V(q)$. The $z$-bearing trees are disjoint, and each accounts for at least one unit of the supply from outside the $z$-forest. Thus there are at most $H$ such trees, or $H-1$ in the fixed pair because the separate factor $2^a+1$ already supplies one $z$.

Let $L\ge1$ be an integer. Each remaining binary root $q<2^L$ has a distinct leaf $u\le q$ with $u+1=2^iR^jw^h$. Its nonnegative exponent triple has at most $(L+1)^3$ possibilities since $u+1\le 2^L$. The number of roots $q\ge2^L$ is at most $(a+1)/L$, as their product divides $2^a+1$. Hence the total number $m$ of binary roots satisfies
$$
m\le H+(1+L)^3+\frac{a+1}{L}.
$$
Taking $L=\lceil a^{1/4}\rceil$ gives $m=O(a^{3/4})$ in the two fixed rows, with a common constant. Consequently, for every fixed $0<\varepsilon<1/4$, all trees with $K(q)\le a^{1/4-\varepsilon}$ together supply only $O(a^{1-\varepsilon})$ units. Along any candidate sequence in those rows with $a\to\infty$ and $D_2\ge a/4$, at least $a/4-O(a^{1-\varepsilon})$ deep units therefore come from the trees with $K(q)>a^{1/4-\varepsilon}$.

There is a complementary dichotomy. If the $z$-bearing trees supply at least $a/8$ deep units, one of the at most $H-1$ such trees supplies at least $a/[8(H-1)]$ deep units. Otherwise $z$-free trees supply more than $a/8$ deep units; $z$-free trees above the same weight threshold still supply at least $a/8-O(a^{1-\varepsilon})$. These are necessary alternatives; either one may persist with the currently available constraints.

Combining Sections 2 and 3, fix $M$ and $0<\varepsilon<1/4$. If $a\to\infty$ and $D_2\ge a/4$ in the two specified cases, trees satisfying **both** of the following conditions carry at least $a/4-o(a)$ deep units: their total binary weight exceeds $a^{1/4-\varepsilon}$, and every proper path in them has $C>M$. Empty sets of proper paths cause no difficulty since singletons contribute zero deep units. The missing step is a bound for the total deep contribution from the remaining trees, which may use growing coefficients and an unbounded number of vertices.

The check file [check_binary_deep_supply.py](check_binary_deep_supply.py) uses Python 3 and integer arithmetic. All finite paths in its input range are enumerated. No assumption is made that an enumerated test path extends to a unitary-perfect number.
