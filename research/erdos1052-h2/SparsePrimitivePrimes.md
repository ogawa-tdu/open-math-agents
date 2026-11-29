# Large simple primes from the forbidden residue classes of their shifts

**Paper results.** Write $R=3967$ and use the mixed Fermat branch of the [actual path](README.md#main-result).

1. Suppose the terminal is $R$ with composite exponent $e=v_R(n)$. Define $P$ to be the largest simple prime divisor of $d/3968$ outside the path and seed tree. Along every sequence of these candidates with $e\to\infty$,
$$
P/e\longrightarrow\infty .
$$
No bound is needed on the path length, $e/a$, or the supply from outside the seed tree. A prime exponent has a separate nonminimal-cofactor result in [H2LargeCofactor.lean](H2LargeCofactor.lean).
2. Suppose $a=v_2(n)\to\infty$ and let $P_0$ be the largest directly seeded prime of $(z^{2^h}+1)/2$ which supplies no $z$, with $h=v_2(v_z(n))$. Then $P_0/a^2\to\infty$. In particular this growth persists at every permitted seed-tree depth. An explicit finite bound $P_0>a^2/2$ for $a\ge65536$ is proved in [SeedNondonors.md](SeedNondonors.md).

## Primes excluded from the next row

Let $S$ be a fixed finite set of primes $s>5$ with $s\equiv2\pmod3$. For any large simple prime $p\mid n$, the row $p+1$ divides $2n$. In this branch the only odd primes of $n$ which are $2\bmod3$ are $5$ and $z$, by the [support theorem](PairModThree.lean). Therefore if $s\ne z$, the residue $p\equiv-1\pmod s$ is forbidden. Omit $z$ from $S$ if needed, writing $S'$ for the resulting set, $L=\prod_{s\in S'}s$ and $\rho_{S'}=\prod_{s\in S'}(s-2)/(s-1)$. Omitting one prime changes this product by a factor at most $10/9$.

Suppose $p\equiv1\pmod Q$ and $(Q,L)=1$. Apart from primes actually dividing $L$ (which are absent from $n$ here), the Chinese remainder theorem leaves $\prod_{s\in S'}(s-2)$ possible reduced classes modulo $QL$. For $X>QL$, the Brun–Titchmarsh inequality applied to each class gives
$$
\sum_{\substack{p\le X\text{ eligible}\\p\equiv1\pmod Q}} \log p
\ \le\ \frac{2\rho_{S'}X\log X}{\varphi(Q)\log(X/(QL))}.
$$
For fixed $S$ all bounds are uniform over the finitely many choices of $S'$. [Montgomery–Vaughan inequality, Lemma 10.1](https://math.dartmouth.edu/~carlp/aks0328.pdf)

The products $\rho_S$ can be made arbitrarily small. For completeness, for $s_0>1$ real let $\chi$ be the real character modulo 3. The Euler products give $\log\zeta(s_0)-\log L(s_0,\chi)=2\sum_{p\equiv2\ (3)}p^{-s_0}+O(1)$, since the prime-power tail of the two logarithmic expansions is bounded uniformly for $s_0\ge1$. The character series tends to a finite positive limit at one (pair $1/(3k+1)-1/(3k+2)$ and use a uniform summable bound). The pole of $\zeta$ implies divergence of the prime reciprocal sum. This also gives $\sum 1/(p-1)=\infty$ on those primes.

## Composite exponent at 3967

Let $j>1$ divide $e$, and $C_j=\Phi_{2j}(R)$. It divides $R^e+1=dr$. Its logarithm is at least $\varphi(j)\log 3966$, by the complex-root product. The [primitive-divisor argument](RPrimitiveDivisors.md) shows that the imprimitive part is at most $2j$, the only possible repeated base among primitive divisors is $w\le44089$, and $w$ has exponent at most one when primitive. Every other primitive divisor is a simple prime of $n$, occurs exactly once, and is $1\bmod 6j$. Thus the logarithm of the product of these simple primes is at least
$$
\varphi(j)\log3966-\log(2j\cdot44089).
$$

Let $\ell$ be the least prime divisor of $e$, $m=e/\ell$. Both $m$ and $e$ exceed one. The simple endpoint $r$ occurs only once in $R^e+1$ by the unitary product, so at least one of the two factors $C_m,C_e$ is coprime to $r$. Choose that index $j$. All of its simple primitive primes then divide $d/3968$ and are outside the path and seed tree by simple cofactor ownership. Also $\varphi(j)\ge\varphi(m)$.

For any fixed $K>0$, set $X=K\varphi(j)^2$ and $Q=6j$. We have $\log X/\log(X/(QL))=2+o(1)$ for fixed $S$ as $j\to\infty$. Indeed if $k$ counts the distinct primes of $j$, their increasing order gives $j/\varphi(j)\le k+1\le 1+\log_2 j$. Also $j$ is coprime to 6, so $\varphi(Q)=2\varphi(j)$. With $S$ empty, the progression bound shows that at $K=1$ the sum from primes up to $X$ is at most $(2+o(1))\varphi(j)$. Comparing with the lower bound shows $P>\varphi(j)^2$ for large $j$.

If $P/e$ were bounded along a subsequence with $e\to\infty$, we could pass to a further subsequence on which $\ell$ is constant or tends to infinity. For constant $\ell$, $m=e/\ell$ and $\varphi(m)\ge m/(1+\log_2m)$ already contradict boundedness. For $\ell\to\infty$, $j$ is eventually coprime to every fixed $S$. The same progression bound now gives an upper bound $(2K\rho_{S'}+o(1))\varphi(j)$ for the eligible primes up to $X$. Choose fixed $S$ so that $(20/9)K\rho_S<\log3966$. The logarithmic product of the simple primitive divisors exceeds this, forcing $P>K\varphi(j)^2$. This holds for every fixed $K$. Finally
$$
\frac{\varphi(m)^2}{m}
=\prod_{q^v\parallel m}q^{v-2}(q-1)^2
\ge\frac{(\ell-1)^2}{\ell}.
$$
All factors are at least one since $m$ is odd, and the displayed lower bound applies to any one prime factor $q\ge\ell$. Therefore $\varphi(m)^2\ge (1-1/\ell)^2e$. This proves the first result. No independence between primes or conjecture on prime pairs is used.

## Direct prime supplying no copies to the seed

The product $U$ of the directly seeded non-supplying primes in the selected component satisfies $\log U>(2a-1)\log 2$ and all its factors are distinct primes $1\bmod 6a$. Take $Q=6a$, $X=Ka^2$, with fixed $K>0$. The modulus is coprime to $L$ because $a$ is a power of two, $\varphi(Q)=2a$, and $\log X/\log(X/(QL))=2+o(1)$. Thus all eligible primes up to $Ka^2$ have total logarithmic mass at most $(2K\rho_{S'}+o(1))a$. Choose a fixed $S$ making $(20/9)K\rho_S<2\log2$. The product $U$ must contain a larger factor, as claimed.

## Density of the eligible simple primes

The preceding sieve with $Q=1$ also shows, uniformly over all these candidates,
$$
\sum_{p\le X,\ p\text{ simple in }n}\log p=o(X).
$$
Indeed for fixed $S$, $\log X/\log(X/L)\to1$ and the upper limit of the left side divided by $X$ is at most $(20/9)\rho_S$. Now enlarge the fixed set. Thus whenever a squarefree product of simple primes has logarithm $\gg a$, its largest factor $P$ satisfies $P/a\to\infty$ as $a\to\infty$: if $P\le Ka$ along a subsequence with fixed $K$, that logarithm would be $o(Ka)$.

The squarefree product outside fixed support in the [odd cofactor growth argument](OddCofactorGrowth.md) has logarithm $\gg_C a$ on every exterior path with terminal exponent $v\le Ca$. Its largest exterior prime therefore satisfies $P/a\to\infty$. At the zero-edge $d=3968$ terminal the same conclusion holds with $a$ replaced by $\max(a,e)$: for $e\le2a$ apply the first bound, and for $e>2a$ the proof there gives logarithmic mass $\gg e$. Within the seed tree the [small-vertex boundary product](SeedNondonors.md) similarly yields a simple non-supplying boundary root with $P/a\to\infty$ and $P<z^\delta$ for each fixed $0<\delta\le1$.

The proofs provide growth for actual primes, and the first proof does not apply when $e$ is prime. Neither growth assertion alone makes the binary cost $v_2(p+1)$ large.

## Quantitative version

The same estimates give absolute-constant bounds
$$
P\gg e\sqrt{\log\log e},\qquad P_0\gg a^2\sqrt{\log\log a}
$$
for large composite $e$ and large $a$, respectively. More generally, the sum of $\log p$ over all eligible simple primes $p\le X$ is $O(X/\sqrt{\log\log X})$, uniformly over candidates. Thus a squarefree product of simple primes of logarithm $\gg a$ forces a factor $\gg a\sqrt{\log\log a}$.

To prove the sieve rate, take all primes $5<p\le y$ congruent to $2\bmod3$ for the auxiliary set. With $\sigma=1+1/\log y$ the Euler argument above gives $\sum_{p\equiv2\ (3)}p^{-\sigma}\ge\tfrac12\log\log y-O(1)$, using $\zeta(\sigma)\ge1/(\sigma-1)$ and the bounded character series. The terms with $p>y$ have bounded sum. Indeed Brun–Titchmarsh at modulus 1 gives $\pi(t)\ll t/\log t$, and partial summation bounds that tail by a constant times $\int_y^\infty t^{-\sigma}/\log t\,dt=\int_1^\infty e^{-v}/v\,dv$. Thus $\rho_S\ll1/\sqrt{\log y}$. The same holds if $z$ is omitted. Also $\prod_{p\le y}p\le 2^{4y}$ by the elementary dyadic binomial estimate, so the modulus $L$ remains controlled.

For the composite case take $y=(\log e)/64$, hence $L\le e^{1/16}$ where $e=v_R(n)$. If $\ell\le\log e$, the unsieved bound $P>\varphi(m)^2$ gives $P/e\ge e/(\ell^2(1+\log_2e)^2)$, which dominates $\sqrt{\log\log e}$. Otherwise $(6j,L)=1$. For fixed $c>0$ put $X=c\varphi(j)^2\sqrt{\log\log e}$. Since $j\ge\sqrt e$, $L\le j^{1/8}$ and $\log\varphi(j)=\log j-O(\log\log j)$, the ratio $\log X/\log(X/(6jL))$ is bounded, for instance by 4 for sufficiently large $e$. This bound is absolute (the starting threshold can depend on $c$). The eligible-prime sum is therefore $O(c\varphi(j))$ with an absolute implied constant. Choosing $c$ small contradicts the cyclotomic mass bound unless $P>X$. Use $\varphi(j)^2\ge(1-1/\ell)^2 e$ as above.

For the seed take $y=(\log a)/64$, $Q=6a$, and $X=ca^2\sqrt{\log\log a}$. The same bounded logarithm ratio and $\varphi(Q)=2a$ give an eligible mass $O(ca)$, smaller than $\log U$ when $c$ is small. For the general density estimate take $Q=1$ and $y=(\log X)/64$ to obtain the stated bound directly. If the largest factor of a squarefree product of logarithm $\gg a$ is $P$, then first $P\gg a$, and consequently $\sqrt{\log\log P}\gg\sqrt{\log\log a}$ in the density bound.
