# Fixed direct-root trees at bounded seed-exponent ratio

**Paper theorem.** Fix a finite labelled simple-prime tree with nonconstant root polynomial $F$. At a vertex the polynomial is $cX^k\prod_j F_j(X)-1$, with fixed even integer $c\ge2$ and fixed integer $k\ge0$. For every fixed positive integer $q$, only finitely many positive integers $a$ can satisfy both
$$
P=F(2^a+1)\text{ is prime},\qquad P\mid(2^a+1)^{qa}+1.
$$
The proof allows every such $a$, including those for which $2^a+1$ is composite.

In the large regular $H=2$ Fermat branch, $a\mid g$ and $g$ is a power of two. Thus any bound on $g/a$ leaves only finitely many values of $q=g/a$. Along a sequence with $a$ tending to infinity and bounded $g/a$, the actual direct roots eventually avoid every fixed finite collection of nonconstant root polynomials. In particular, flat direct trees, if present, must escape every simultaneous fixed bound on their vertex count and their labels. Indeed their retained coefficients are all 2, giving only finitely many such labelled trees under those two bounds. This is a qualitative conclusion with the tree and slope fixed. It gives no uniform cutoff in $a$ for all trees.

## Reduction at the direct prime

The recursion gives $F\equiv1\pmod2$ as a polynomial. It has no algebraic integer root. Otherwise the monic integral minimal polynomial of that root would divide $F$ in $\mathbb Z[X]$ by monic division. Its reduction modulo 2 would be a positive-degree monic divisor of 1. In particular, every root $\alpha$ of $F$ differs from 0 and 1. Its leading coefficient is positive by the recursion.

Suppose that for fixed $F,q$ there are unbounded admissible $a$. Put $z=2^a+1$, take a fixed splitting field $K$ of $F$, and write $d=[K:\mathbb Q]$. Then
$$
\log P=(\deg F)a\log2+O_F(1).
$$
Choose a finite set $S$ of places of $K$, containing the archimedean places and all finite places over the numerator or denominator primes needed to make 2, the leading coefficient of $F$, and every $\alpha,\alpha-1$ units outside $S$. The rational prime $P$ avoids the primes below $S$ for all sufficiently large $a$.

Take a prime ideal $\mathfrak p$ above $P$. In the factorization of $F(z)$ over $K$, the leading coefficient is a unit at $\mathfrak p$, and every $z-\alpha$ is integral there. Since $F(z)=P$, some root satisfies $z\equiv\alpha\bmod\mathfrak p$. There are finitely many roots, so we may fix one such $\alpha$ along an infinite subsequence. The fact that the prime ideal may vary with $a$ is allowed in the following height estimate.

## Multiplicatively independent roots

Suppose that 2 and $\alpha$ are multiplicatively independent. The points
$$
u_a=\frac{2^a}{\alpha-1},\qquad v_a=-\alpha^{qa}
$$
are $S$-units in $K$. Both are congruent to 1 at $\mathfrak p$, using $z^{qa}\equiv-1\bmod P$. Use the absolute values normalized for the absolute logarithmic height, so
$$
|x|_{\mathfrak p}=(\mathrm N\mathfrak p)^{-\operatorname{ord}_{\mathfrak p}(x)/d}.
$$
With $\log^-t=\min(0,\log t)$, the single place $\mathfrak p$ contributes at least $\log P/d$ to
$$
-\sum_{\mu\notin S}\log^-\max(|u_a-1|_\mu,|v_a-1|_\mu).
$$
All the other contributions are nonnegative. On the other hand, $\max(h(u_a),h(v_a))\le Ca$ for all sufficiently large $a$, with a positive constant depending only on $\alpha,q$. Choose $0<\varepsilon<(\deg F)\log2/(2dC)$.

Corvaja and Zannier's Proposition 4, equation (2.23), applies over the number field $K$ to these $S$-units with the two one-variable polynomials both equal to $T-1$. It places all but finitely many pairs whose displayed sum with the minus sign exceeds $\varepsilon\max(h(u_a),h(v_a))$ in finitely many translates of one-dimensional subtori. Each such translate has an equation $u^r v^s=c_0$ with $(r,s)\ne(0,0)$. If two distinct indices lie on it then $(2^r\alpha^{qs})^{a_1-a_2}=1$, contradicting independence. The pairs are distinct since the $u_a$ are distinct. This rules out the supposed subsequence. [Corvaja and Zannier, *A lower bound for the height of a rational function at S-unit points*, Proposition 4](https://arxiv.org/pdf/math/0311030#page=13)

## Multiplicatively dependent roots

In this case $\alpha^s=2^v$ for some $s>0$ and nonzero integer $v$, after raising a relation to clear any root of unity. The case $v=0$ would make $\alpha$ a root of unity, already excluded. Reduce the relation at $\mathfrak p$ and raise it to $2qa$. Since $z^{2qa}\equiv1\bmod P$, it follows that
$$
(z-1)^{2q|v|}\equiv1\pmod P.
$$
The inverses used when $v<0$ exist because $P$ is odd. Thus $P$ divides the integer resultant of $F(X)$ and the fixed monic polynomial $(X-1)^{2q|v|}-1$. This resultant is nonzero since $F$ has no algebraic integer root. A fixed nonzero integer has only finitely many prime divisors, contradicting the growth of $P$.

For actual nonflat trees, the shorter direct argument is also available. The candidate satisfies $2g\mid z-1$, and a direct root has order $2g$ for $z$ modulo $P$. Hence $2g\mid F(1)-1$. If $F(1)>1$ and $F$ is fixed, this bounds $g$. The height argument gives the additional restriction for flat trees, for which $F(1)=1$. A constant direct prime is already bounded by its fixed value and $2g\mid P-1$.

## A single labelled leaf with arbitrarily many unary ancestors

Return to the actual large regular Fermat branch. Suppose a leaf has $p_1+1=2z^k$ with positive even $k$, and its next $m-1$ simple ancestors each have just the preceding prime as a child, retained coefficient 2 and label 0. Thus the primes are
$$
p_j=1+2^j(z^k-1),\qquad 1\le j\le m.
$$
Write $h=2^{v_2(k)}$. If $h<a$, then $2h\mid a$ since both $a$ and $h$ are powers of two. Choose any odd prime $r\mid 2^h+1$. The order of 2 modulo $r$ is $2h$, since it divides $2h$ and fails to divide $h$. We have $r\le2^h+1<z$, $z\equiv2\bmod r$, and $z^k\equiv-1\bmod r$ since $k/h$ is odd. At $j=2h-1$ this gives
$$
p_j\equiv1-2^{2h}\equiv0\pmod r.
$$
Every $p_j$ exceeds $r$ and is prime, so $m\le2h-2$. For example, $k\equiv2\bmod4$ allows at most the original leaf and one such ancestor. This bound uses the actual primality of the chain and holds even if its highest member is internal to the seed forest.

If its highest member is a direct root and $k$ is bounded, then for all sufficiently large $a$ the inequality $h<a$ holds. The unary length bound leaves only finitely many polynomials $1+2^m(X^k-1)$. Hence along an unbounded sequence with bounded $g/a$, every direct flat unary tree of this particular form must have unbounded labels in the precise sense that each fixed bound on $k$ is eventually exceeded whenever such a tree occurs.
