# A common-divisor bound on the terminal exponent and the correction

**Paper theorem.** In the regular Fermat branch write $a=v_2(n)$, $z=2^a+1$ prime, and $v=v_b(n)$ for the exponent at the terminal base $b$. The actual path gives $b^v+1+J=Az$, $A\ge8$ and $J<A/2$. The terminal bases are odd primes in the finite set consisting of $3967$ and the possible $w$. Fix a finite set $S$ of primes and a real $C>0$. Among paths satisfying
$$
v\le Ca,\qquad p\mid J+1\ \Longrightarrow\ p\in S\quad (p\text{ prime}),
$$
the exponent $a$ is bounded. This holds at every path length. In particular, if $a$ tends to infinity on paths with $J+1$ supported in $S$, then $v/a$ tends to infinity.

At $b=3967$, $d=3968$ and $q=r$ (zero simple-to-simple edges), the actual recurrence gives $J=d$, hence $J+1=3969=3^4\cdot7^2$. Thus $e=v_{3967}(n)$ satisfies $e/a\to\infty$ on every unbounded sequence with $a\to\infty$ in this case. The assertion gives a bound for each fixed slope $e\le Ca$. The proof gives no numerical cutoff. For a path of arbitrary length, an equivalent consequence on $v\le Ca$ is that the largest prime divisor of $J+1$ tends to infinity as $a$ tends to infinity. Such a prime need not divide $n$.

## Proof

Enlarge $S$ by 2 and all possible $b$. Put $K=J+1$, $u=-2^a$, and $v'=-b^v/K$. Both numbers are rational $S$-units. Since $A\ge8$ and $J<A/2$, we have $K<A$ and
$$
 b^v=A2^a+A-K>A2^a.
$$
Thus $1<K<b^v$, and $b^v/K>1$. The rational numbers $u,v'$ are multiplicatively independent. Indeed, if $u^i(v')^j=1$ with $j\ne0$, valuation at each odd prime implies that $|v'|$ is an integral power of 2. Its ordinary absolute value is greater than 1, while its 2-adic valuation is $-v_2(K)\le0$. This is impossible. When $j=0$, $|u|>1$ gives $i=0$.

For rational $x$ write $h(x)=\log\max(|s|,|t|)$ when $x=s/t$ is in lowest terms. Corvaja and Zannier's Proposition 2 implies the following: for each $\epsilon>0$, all but finitely many multiplicatively independent rational $S$-unit pairs satisfy
$$
-\sum_{\mu}\log^-\max\{|u-1|_\mu,|v'-1|_\mu\}
\le \epsilon\max\{h(u),h(v')\}.
$$
Here $\log^-(x)=\min(0,\log x)$ and the sum is over all places of $\mathbb Q$, with $|p|_p=p^{-1}$. Their exceptional one-dimensional subgroups force multiplicative dependence. [P. Corvaja and U. Zannier, *A lower bound for the height of a rational function at S-unit points*, Monatsh. Math. 144 (2005), 203–224, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7)

The terminal base differs from the seed $z$, so $z\nmid K$ follows from $b^v+K=Az$. At the place $z$,
$$
u-1=-z,\qquad v'-1=-Az/K .
$$
Its contribution to the nonnegative sum is exactly $\log z$. Also $h(u)=a\log2$ and $h(v')\le v\log b$. By $b^v>A2^a$, the latter upper bound exceeds $a\log2$. Thus apart from finitely many pairs,
$$
a\log2<\log z\le\epsilon v\log b .
$$
The uniform bound $b\le44089$ allows us to choose $\epsilon<\log 2/(C\log 44089)$. Every candidate with $v\le Ca$ then gives an exceptional pair, and each such pair fixes $a$ through its first coordinate. The finiteness assertion and the limit follow.

## Simple children that can send all their odd factors to fixed primes

Assume $R=3967$, $d=3968$ and let $p$ be any prime divisor of $r+1$. This time the path length may be positive. The identity $3968(r+1)=R^e+3969$ implies $R\nmid r+1$ and $p\notin\{3,7,R\}$. The [terminal norm theorem](H2TerminalNorm.lean) gives $(p/R)=1$. Since $R\equiv3\pmod4$, $p\not\equiv-1\pmod R$, so $R\nmid p+1$.

For a finite set $S_0$ of primes, restrict to such $p$ for which all prime divisors of $p+1$ belong to $S_0$. In particular this includes the costs $p+1=2^k w^j$, with $S_0$ containing 2 and the finitely many possible $w$. For any fixed $\delta>0$, there are only finitely many pairs $(e,p)$ satisfying these conditions and $\log p\ge\delta e$. To prove this, enlarge $S_0$ by $3,7,R$ and use Proposition 2 on $u=p+1$ and $v'=-R^e/3969$. They are multiplicatively independent because $v_R(u)=0$ and $v_R(v')=e>0$, whereas $u>1$. The place $p$ contributes $\log p$, as $p\mid R^e+3969$ and $p\nmid3969$. Now $h(v')=e\log R$ for $e\ge3$, and $p+1\le r+2\le R^e$ bounds $h(u)$. Taking $\epsilon<\delta/\log R$ proves finiteness. The estimate is uniform in $p$ and requires no assumption on the size of $v_w(n)$.

For $H=2$, a simple child of $r$ outside the distinguished path cannot supply $z$. If its logarithmic size is at least $\delta e$ at sufficiently large $e$, it must therefore have a simple prime child of its own outside any prescribed fixed prime set (include $2,R$ and all possible $w$ in that set). This statement is conditional on a child of that size. The previous lower bound proportional to $a$ for a simple prime implies only $\log p\gg\log a$ and does not suffice to meet the new threshold.

## The part of the correction outside a finite set grows exponentially

Let $S$ be any finite set of primes. Write $K=K_S D$, where $K_S$ is the full part of $K=J+1$ supported on $S$. For each fixed $C>0$ there are constants $\eta>0$ and $a_0$, depending on $S,C$, such that
$$
v\le Ca,\quad a\ge a_0\quad\Longrightarrow\quad \log D\ge\eta a.
$$
We prove the assertion for $S$ enlarged to contain 2 and all possible terminal bases. This proves it for the original $S$ because enlargement only decreases $D$. The conclusion concerns the prime powers in the correction. It does not assert that $D$ divides $n$.

Suppose otherwise. Take a sequence of candidates with $a\to\infty$, $v\le Ca$, and $\log D=o(a)$. Set
$$
X=2^a,\qquad Y=b^v/K_S .
$$
These positive rationals are $S$-units. The path inequalities give $b^v>2^a A$ and $K<A$, so $Y>2^a$. Also $v_2(Y)=-v_2(K_S)\le0$. Write $T=\max(h(X),h(Y))$. Then $a\log 2\le T\le Ca\log44089$.

Apply the moving common-divisor theorem of Grieve and Wang to the $S$-unit coordinates $X,Y$ and the polynomials $F(U,V)=U+1$, $G(U,V)=V+D$. They have fixed degree one, are coprime and have nonzero constant terms. Their heights are zero and $\log D=o(T)$ respectively. For sufficiently large $a$, $z\notin S$, and $z$ divides both values outside $S$, because $G(X,Y)=(b^v+K)/K_S=Az/K_S$. Thus their logarithmic common divisor outside $S$ is at least $\log z$. For $\epsilon<\log2/(C\log44089)$ the small common-divisor alternative cannot hold on any infinite subsequence. [N. Grieve and J. T.-Y. Wang, *Greatest common divisors with moving targets and consequences for linear recurrence sequences*, Theorem 3.1](https://arxiv.org/pdf/1902.09109#page=11)

The other alternative forces a fixed nontrivial monomial $X^iY^j$ of height $o(T)$ on an infinite subsequence. Indeed there are only finitely many proper subgroup components in the theorem. The character defining a component takes a value of height $o(T)$ on its translate by small-height coordinates. But $h(X^iY^j)\ge a\log2$ for every nonzero integer pair $(i,j)$. If $i,j$ are both nonzero of the same sign, use $X,Y\ge2^a$ and the ordinary absolute value, replacing the monomial by its inverse when necessary. For opposite signs, use $|i v_2(X)+j v_2(Y)|\ge a$. When one exponent vanishes, use $h(X),h(Y)\ge a\log2$. This contradicts the second alternative and proves the assertion.

## Forcing a second generation of simple primes

At the minimal $R$ terminal retain $R^e+3969=3968(r+1)$, allowing any path length. Given a fixed $\kappa>0$ and a fixed finite prime set $S$, there exist $e_0$ and $\eta>0$ such that
$$
p\mid r+1,\quad p\text{ prime},\quad e\ge e_0,\quad\log p\ge\kappa e
\quad\Longrightarrow\quad
\log\big((p+1)/(p+1)_S\big)\ge\eta e .
$$
To prove this, enlarge $S$ by $2,3,7,R$ and the possible $w$. Suppose the estimate fails along $e\to\infty$. Write $p+1=XD$ with $X=(p+1)_S$ and $\log D=o(e)$. Thus $h(X)=\log X\ge\kappa e-o(e)$. Take $Y=-R^e/3969$, also an $S$-unit. Since $p\le r+1$ and $e\ge3$, the heights of $X,Y$ are $O(e)$. For the polynomials $D U-1$ and $V-1$ the coefficient heights are $o(e)$, and both evaluations at $X,Y$ vanish modulo $p$, which is outside $S$ eventually. The common divisor is at least $\log p\ge\kappa e$. The moving common-divisor theorem excludes this unless a nontrivial character $X^iY^j$ has height $o(e)$ on a subsequence. For $j\ne0$, $v_R(X)=0$ by the norm obstruction, so the height is at least $|j|e\log R$. For $j=0$ one uses the lower bound for $h(X)$. This proves the estimate.

If $H=2$ and $p$ is a simple prime divisor of $A$ lying among these children of $r$, then $z\nmid p+1$. Each prime outside $S$ dividing $p+1$ is simple in $n$ and occurs in $p+1$ just once: the row $p+1$ divides $2n$. It is a genuine exterior grandchild by the [descendant theorem](H2CofactorDescendants.lean). The squarefree-product bound therefore gives such a grandchild $Q\gg_{\kappa,S}e$.

At the zero-edge path, this size assumption on $p$ follows if the number of simple primes dividing $c_0$ outside $S$ is bounded by a fixed $L\ge1$. Indeed $e/a\to\infty$ when $a\to\infty$. Thus $3968c_0z=R^e+3969$ gives $\log c_0=e\log R-o(e)$. The fixed-prime valuation estimates in [OddCofactorGrowth.md](OddCofactorGrowth.md) give $\log (c_0)_S=O_S(\log(2e))$. Outside $S$ the factorization of $c_0$ is squarefree under $H=2$. A prime $p\mid c_0$ therefore has $\log p\ge e\log R/(2L)$ for all sufficiently large $a$. Some simple grandchild consequently has $Q\gg_{L,S}e$, hence $Q/a\to\infty$ along that family. If the number of simple factors of $c_0$ is unbounded, this last bounded-count implication does not apply.
