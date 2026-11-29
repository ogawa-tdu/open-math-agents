# The immediate children of a large direct binary prime

This paper proof concerns the fixed pair with odd repeated bases $3967,22531,65537$. Write $S_0=\{2,3967,22531,65537\}$, $a=v_2(n)$, $Z=65537$ and $M=(2^a+1)/Z$. The established fixed-pair factorization makes $M$ a squarefree product of simple primes. Call these direct primes. An immediate child of a direct prime $P$ is a simple odd divisor of $P+1$. All children of all direct primes are distinct, and they differ from their parents. Nothing in the proof requires the odd part $m=a/16$ to be prime. When $m=q$ is prime, every direct prime is a primitive divisor with $\operatorname{ord}_P(2)=32q$.

For a finite set of rational primes $T\supset S_0$, write $b_T(P)$ for the part of $P+1$ outside $T$. It is precisely the product of the immediate children outside $T$, with no multiplicities. Define $B_T=\prod_{P\mid M}b_T(P)$ where the product is over primes.

**Theorem.** For every $\eta>0$ there are $c=c(T,\eta)>0$ and $a_0$ such that every direct prime $P\ge\exp(\eta a)$ with $a\ge a_0$ satisfies
$$
                         b_T(P)\ge\exp(ca).
$$
The product can involve more than one child. The bound does not restrict the number of generations below them.

**Proof.** Otherwise choose $a\to\infty$ with $\log P\ge\eta a$ and $\log b_T(P)=o(a)$. Put $X=2^{2a}$, $Y=P+1$. Both are positive integers, with $\log Y=O(a)$ and $\log X=2a\log2$. The prime $P$ divides both $X-1$ and $Y-1$. Also $v_2(Y)=1$: since $a$ is even, $-1$ is a square modulo $P$, so $P\equiv1\bmod4$.

Take the rational places $T\cup\{\infty\}$. The height outside these places of $(X,Y)$ is $\log b_T(P)=o(a)$, and the affine projective height of $(1,X,Y)$ is $\log X$ for all large $a$. Apply Zheng Xiao's almost-unit gcd theorem with $f(X,Y)=X-1$, $g(X,Y)=Y-1$. These polynomials are relatively prime and neither vanishes at the origin. Choose $\epsilon<\eta/(2\log2)$. The logarithmic gcd is at least $\log P\ge\eta a$, exceeding the permitted $\epsilon\log X$. Thus all large points of this sequence lie in a fixed proper algebraic subset of the two-dimensional torus. Choose a nonzero integer polynomial $F(X,Y)$ vanishing on these rational points and divide out any monomial in $Y$, so $G(X)=F(X,0)$ is not the zero polynomial. If a polynomial defining the exceptional set has algebraic coefficients, expanding in a rational basis of the coefficient field and clearing denominators gives such a nonzero rational polynomial. [Xiao, Theorem 1.3 / Corollary 3.7](https://arxiv.org/pdf/2110.01751)

The outside-$T$ part of $Y$ has log size $o(a)$, the factor of two in $Y$ is exactly two, and $\log Y\ge\eta a$. There is a fixed odd prime $\ell\in T$ whose contribution $v_\ell(Y)\log\ell$ is at least $c_1a$ on a subsequence. Since $F(X,Y)=0$, divisibility gives $Y\mid G(X)$. For large $a$, $G(2^{2a})\ne0$. We would have $|G(X)|_\ell\le\exp(-c_1a)$.

For completeness this last possibility is excluded by the rational $p$-adic Subspace Theorem. For a nonconstant $G$ of degree $D$, use the primitive integral vector $(1,X,\ldots,X^D)$. At $\infty$ and at 2 take the coordinate forms, whose absolute-value products cancel. At $\ell$ take the coordinate forms except for one, replacing a coordinate with a linear form with coefficients those of $G$; choose a nonzero coefficient in the replaced position. The forms are independent and every coordinate is an $\ell$-adic unit. The product at all three places is $|G(X)|_\ell$, which under the displayed bound is at most the height $X^D$ to a fixed negative power. The theorem places these vectors in finitely many proper rational subspaces, an impossibility since a nonzero polynomial of degree at most $D$ has finitely many zeros. Nonzero constant $G$ is immediate. This contradiction proves the theorem. [Evertse's statement of the $p$-adic Subspace Theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

**A restriction that does not assume a bounded number of direct primes.** For all $H\ge1$,
$$
 \sum_{\substack{P\mid M\\P\le e^H}}\log P\ \le\ C_{S_0}(1+H)^5 .
$$
For each direct prime choose one leaf in its subtree. Distinct direct primes have disjoint subtrees. Each chosen leaf $w$ satisfies $w+1=\prod_{s\in S_0}s^{h_s}$, and $w\le P$. The four nonnegative exponents give at most $O_{S_0}((1+H)^4)$ possibilities up to $e^H+1$. This also gives some direct prime of size at least $\exp(c_2 a^{1/5})$, since $\log M=a\log2+O(1)$.

In fact along any sequence with $\log B_T=o(a)$, for every fixed $K>0$ and $\eta>0$,
$$
 \sum_{\substack{P\mid M\\K a^{1/5}<\log P<\eta a}}\log P
        =a\log2+o(a).
$$
For the upper endpoint use the theorem. For the lower endpoint, direct primes with no children have $P+1$ smooth over $S_0$ and $v_2(P+1)=1$. Thus at most $O((1+H)^3)$ such primes are $\le e^H$. Among those with a simple child, at most $|T|$ direct primes have a child in $T$, by unique use. For the rest pick a distinct immediate child $r_i$ and a leaf $w_i\le r_i$ under it. The $w_i$ are distinct, so in order of increasing $w_i$ one has $\log(w_i+1)\gg_{S_0}i^{1/4}$ for sufficiently large $i$ by the four-exponent count. If there are $t$ such direct primes,
$$
 \log B_T\ \ge\ \sum_{i=1}^t\log r_i
       \ \gg_{S_0}\ t^{5/4}\qquad (t\ \text{large}).
$$
Consequently at most $O_T(1+(\log B_T)^{4/5})$ direct primes have children. The complete log-mass up to $e^H$ is at most $O_T((1+H)^4+H(1+(\log B_T)^{4/5}))$. With $H=Ka^{1/5}$ this is $o(a)$ on the specified sequence. This proves the claimed concentration.

In particular a fixed upper bound on the number of direct primes forces an exponential product of immediate simple children outside any prescribed $T$, since some root would have log size at least a fixed fraction of $a$. Conversely, if that total outside product is subexponential, almost all of $\log M$ must be in the stated intermediate interval.

**A root larger than the square root of $M$.** Let $Q=M/P$. For every fixed $\epsilon>0$ and all sufficiently large $a$, the part $C$ of $P+1$ supported on the odd primes in $T$ satisfies
$$
                           C < Q\exp(\epsilon a).
$$
Otherwise take $X=2^a$ and the primitive integral vector $(1,X,Q)$. Use the coordinate forms at $\infty,2$ and at each odd prime $\ell\in T$, except that at every such $\ell$ replace the constant coordinate by the form $1+X+ZQ=ZQ(P+1)$. Its coefficient in the replaced position is one. The product of all coordinate absolute values before replacement is the outside-$T$ part of $Q$, at most $Q$. The replacement gains at least a factor $1/C$ at all these places together. The alleged counterexamples give a product at most $\exp(-\epsilon a)$, a fixed negative power of the vector height $X$. The $p$-adic Subspace Theorem gives finitely many proper rational subspaces. A counterexample sequence forces $P\to\infty$ by $C\le P+1$ and $Q\ge1$. If $Q\to\infty$ as well, the separation of real magnitudes $Q/X\to0$ and $1/Q\to0$ rules out every fixed linear relation on $(1,X,Q)$. If $Q$ stays bounded on a subsequence, pass to constant $Q$. Then the fixed-polynomial estimate above for $G(X)=1+X+ZQ$ at each odd $\ell\in T$ gives $\log C=o(a)$, again impossible. These cases exhaust infinite counterexample sequences.

Since $v_2(P+1)=1$, the estimate implies
$$
                  \log b_T(P)\ \ge\ 2\log P-\log M-o(a)
$$
uniformly. In particular, when $\log P/\log M\to1$, the child log-product satisfies $\log b_T(P)/\log M\to1$. This includes the case where $M$ itself is prime. The estimates give no contradiction for all remaining size distributions and do not yet bound $a$. These new statements have not been checked in Lean.
