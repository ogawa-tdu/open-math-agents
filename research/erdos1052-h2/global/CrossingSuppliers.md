# Unused simple prime factors across component sizes

Assume all the hypotheses of H2 from #55857. Put $a=v_2(n)$, let $T$ be the set of simple odd prime factors, and write $x_p=p^{v_p(n)}$. For each $p\in T$ there is a unique component $o(p)=x_q$ such that $p\mid x_q+1$, since $\prod_q(x_q+1)=2n$ and $v_p(n)=1$. All logarithms below are natural unless a base is displayed. These are paper proofs.

For $5\le Y<2^a$, let
$$
S(Y)=\prod_{p\in T,\;p\le Y<o(p)}p .
$$
The [component-denominator estimate](limit_local.md) gives, for the odd reduced denominator $D_Y$ of $\prod_{x_p\le Y}(1+1/x_p)$,
$$
D_Y\ge\frac{Y}{2400(1+\log_2(Y+1))^4},\qquad
D_Y\le S(Y)\prod_{B\le Y} B ,
$$
where $B$ ranges over the three repeated odd prime powers. The first bound uses both the missing abundance above the cut and the integer gap below 2. The second follows from exact cancellation at all included simple primes.

**Most cuts.** Fix $0<\epsilon<1$. There is an absolute $Y_0(\epsilon)$ such that $S(Y)\ge Y^{1-\epsilon}$ for $Y_0(\epsilon)\le Y<2^a$ outside the three intervals $[B,B^{6/\epsilon})$. Indeed outside these intervals each included $B\le Y^{\epsilon/6}$. Also $2400(1+\log_2(Y+1))^4\le Y^{\epsilon/2}$ above a fixed threshold. The total length removed by the three intervals in the coordinate $\log\log Y$ is at most $3\log(6/\epsilon)$, independently of the candidate. This bound concerns a product. One sufficiently large prime could account for it at a cut.

**An explicit criterion summed over actual suppliers.** Put
$$
E(n)=\sum_{p\in T,\ p<2^a}
 \max\!\left(0,\;1-\frac{\log p}{\log\min\{o(p),2^a\}}\right).
$$
Then every H2 candidate satisfies $\log(a\log2)\le E(n)+C$, where one can take
$$
C=3+\log\log5+
  \frac{\log(2400\cdot 3^4)+4\log\log5+4}{\log5}<15.
$$
For the proof, integrate the logarithm of the two denominator bounds with weight $dY/[Y(\log Y)^2]$ from $5$ to $U<2^a$. The term $\log Y$ integrates to $\log\log U-\log\log5$. Each included $B$ costs at most $\log B/\log\max(5,B)\le1$ over its whole range. For $Y\ge5$ we have $1+\log_2(Y+1)\le3\log Y$. Substituting $s=\log Y$ bounds the integral of the error by the fraction in $C$. Each crossing simple prime has integrated contribution
$$
\log p\left(\frac1{\log\max(5,p)}
       -\frac1{\log\min(U,o(p))}\right)
$$
when the integration interval is nonempty and zero otherwise. Its contribution is at most the summand in $E(n)$. Let $U$ increase to $2^a$. All H2 candidates have $2^a>5$.

In particular, an upper bound $E(n)\le K$ for all candidates gives $a\le e^{K+15}/\log 2$. Conversely the verified equivalence between bounded $a$ and a finite candidate set gives bounded $E$ whenever H2 holds. The summand counts a short multiplicative step from $p$ to a component of comparable size by only its relative change of logarithm. The outstanding step is an **upper** bound on the aggregate, or a subfamily in which the required crossing product cannot be maintained.

**Concrete test for a proposed family.** If all seven compulsory simple primes $3,5,7,19,31,223,607$ and no other component occur below $Y=2^{60}<2^a$, the denominator is $4196191$ since the partial abundance is $8388608/4196191$. This is less than $Y/(2400\cdot62^4)$. Hence this situation is impossible for genuine H2 candidates. The [fixed-seed construction](FixedSeedLocalBalance.md) can have precisely this situation while its abundance is arbitrarily close to 2 and every prescribed prime passes its valuation test.
