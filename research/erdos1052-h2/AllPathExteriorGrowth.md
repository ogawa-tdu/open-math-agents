# A growing simple prime outside every regular exterior path

Let $a=v_2(n)$ and $z=2^a+1$ be the prime seed of a regular mixed H2 candidate. The repeated odd primes are $R=3967,w,z$, the base $w$ is in the classified list of 125 primes, $w\equiv1\pmod3$, and $z\equiv2\pmod3$. Assume $z\nmid1+w^{v_w(n)}$ and $H=2$. Take the actual path from $q$ to $r$ of any length in [the path construction](H2ActualPath.lean). Its terminal base $b$ is $R$ or $w$. Let $c$ denote the other of these two bases. Put $v=v_b(n)$ and $g=v_c(n)$.

**Theorem (paper).** Write $m$ for the product of the simple odd prime divisors of $A$ and $D$ for the product of the simple odd prime divisors of $1+c^g$. These two products are coprime. Their prime divisors lie outside the selected path and the seed tree. Give $P$ the value of the largest prime divisor of $mD$, or 0 when $mD=1$. Then
$$
\log_2(mD)> 2^{-83}a-\frac{49}{2},\qquad
P>2^{-85}a-\frac{49}{8}.
$$
More generally, after excluding any finite set $S$ of primes, the largest remaining prime (with the same zero convention) satisfies
$$
P_S>2^{-85}a-\frac{49}{8}-\frac14\sum_{p\in S}\log_2 p .
$$
In particular, a genuinely new exterior simple prime grows at least linearly with $a$, for sufficiently large $a$ even after fixing $S$. This applies at $b=3967,d=3968$ and positive path length. The large prime may come from an unused repeated-base row. In that case its simple descendants are disjoint from the entire previously counted cofactor forest.

## Cancelling the terminal base

The exact path identity gives $b^v=A2^a+(A-J-1)$, with $0<A-J-1<A$. The [row divisibility](H2PathPacking.lean) gives $A\mid n$. Set $k=v_b(A)$, $u=v-k$, $B=A/b^k$ and $\alpha=v_2(A)\le a$. Then $u\ge1$ and, because $b^k$ divides both $b^v$ and $A2^a$, it divides their difference. With $M'=B/2^\alpha$, we have
$$
0<\Lambda=\log\frac{b^u}{B2^a}<2^{-a},\qquad
B2^a<b^u<B(2^a+1).
$$
Here $B$ may be smaller than 8. The three-logarithm proof of [odd-cofactor growth](OddCofactorGrowth.md) only uses these last two inequalities, $\alpha\le a$, $M'\ge1$, and $3\le b\le44089$. For $u>2a$, $9^a<b^u<2M'4^a$. For $u\le2a$, use the three bases $b,2,2M'$ with coefficients $u,-(a+\alpha-1),-1$ in Bugeaud's Theorem 2.1. The same constants give
$$
2^{-82}a<\log_2(2M').
$$
This estimate has removed every copy of $b$ from the right-hand side, including copies supplied by simple rows later in the path. [Y. Bugeaud, Theorem 2.1](https://msp.org/cnt/2020/9-4/moscow-v9-n4-s.pdf)

## The unused repeated-base row

Since $z\nmid A$ and $A\mid n$, the prime decomposition is $M'=c^j m$ for $j=v_c(A)\le g$. Every prime in $m$ occurs just once. For the unused row $1+c^g$, the prime $c$ cannot occur. The same is true of $z$. For $c=w$ this is the regular-branch hypothesis. For $c=R$, the exponent $g$ is odd. Raising to the $g$th power is an automorphism of the group modulo $z$ of order $2^a$, so $R^g=-1\pmod z$ would imply $R=-1\pmod z$, impossible as $z>3968$. Every odd prime of the row outside $b$ therefore occurs simply in $n$. It has exponent one in the row too, by the unitary product identity.

The binary part of $1+c^g$ is at most $256$. For odd $g$ it equals the binary part of $c+1$, by the alternating geometric sum, and for even $g$ it is 2. The binary part of $3968$ is 128 and $512\nmid w+1$ for all 125 bases.

For both orderings of every pair $\{3967,w\}$ one has $c^{b-1}\not\equiv1\pmod{b^2}$. Suppose $b\mid1+c^g$ and let $h=\operatorname{ord}_b(c)$. Then $h\mid b-1$ and $h\mid 2g$. Since $c^h-1$ divides $c^{b-1}-1$, its $b$-valuation is 1. Odd-prime lifting of the exponent gives
$$
v_b(1+c^g)\le v_b(c^{2g}-1)
 =1+v_b(2g/h)\le1+v_b(g).
$$
Consequently $b^{v_b(1+c^g)}\le bg$ also when $b\nmid1+c^g$. These bounds show $c^g<256bgD<2^{24}gD$. Since $g^2\le c^g$ for $c\ge 3967$, this gives $c^g<2^{48}D^2$. The arithmetic on the 125 bases is [kernel-checked](H2UnusedRowTable.lean).

## Distinct owners and the lower bound

The simple prime divisors of $A$ have unique supplier in the selected path or at $b$. Each prime of $D$ has the unused repeated base $c$ as its unique supplier. Hence $mD$ is squarefree. Moreover $c$ is outside the selected rows and the seed tree. An upward simple-prime step from a divisor of the $c$-row is impossible since its unique parent $c$ is repeated. Uniqueness of every simple prime's owner extends the separation to descendants: the entire simple subtree of each such divisor is disjoint from the seed tree, the selected path, and the side forest of $A$. [Structural Lean proof](H2UnusedRow.lean)

Putting these observations together yields
$$
2^{-82}a<\log_2(2c^j m)
 \le 1+\log_2(c^g)+\log_2 m
 <49+2\log_2(mD).
$$
Every squarefree product supported on primes at most $P$ has binary logarithm at most $4P$, by the dyadic binomial argument in the [growth proof](OddCofactorGrowth.md). After removing $S$, the binary logarithm of its removed part is at most $\sum_{p\in S}\log_2 p$. These estimates give all three assertions.

The statement guarantees a prime in the union of two actual forests. A large prime can still have $v_2(p+1)=1$. Controlling the total binary cost of its descendants is a further step toward a common upper bound for $a$.
