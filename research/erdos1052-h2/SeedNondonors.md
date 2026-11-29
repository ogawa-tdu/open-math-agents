# A directly seeded prime larger than half the square of the binary exponent

Work with a mixed H2 candidate having repeated odd primes $R=3967,w,z$, where $w\equiv1\pmod3$, $z\equiv2\pmod3$, and $z=2^a+1$ is prime. Write $g=v_z(n)$ and assume $a\ge65536$. The cited classification gives $w\le44089$. The following results allow arbitrary seed exponents and lengths of the actual exterior path.

**Direct prime.** There is a simple prime $P$ with
$$
P\mid z^g+1,\qquad z\nmid P+1,\qquad P>a^2/2.
$$
The direct seed row owns $P$, which therefore differs from every prime belonging to an exterior simple subtree. This conclusion also applies when the external supply is different from two.

Write $a=2^t$ and $g=2^h u$, with $u$ odd. The [seed exponent theorem](FermatPrimeSeedGrowth.lean) gives $h\ge t$. Put $C=(z^{2^h}+1)/2$. Since $u$ is odd, $C$ divides the actual seed row. Every prime divisor $p$ of $C$ is odd and has $\operatorname{ord}_p(z)=2^{h+1}$, since $z^{2^h}=-1\pmod p$. Consequently $p\ge2a+1>w,R$, and $p\ne z$. The unitary product shows that $p\mid n$ and that $p$ is simple. In particular $C$ is squarefree. Every such $p$ is $1\bmod3$ by the candidate constraints, hence $p\equiv1\pmod{3\cdot2^{h+1}}$ and $v_2(p+1)=1$.

A supply of exactly one copy of $z$ from a large simple prime needs binary valuation at least two by the [single-supplier cost](FermatShallowLedger.lean). Hence $z\mid p+1$ implies $z^2\mid p+1$ for these primes, even if deeper suppliers exist. Let $U$ be the product of the primes of $C$ which supply no copy of $z$. All other primes of $C$ are $-1$ modulo $z^2$. Thus $2U\equiv\pm1\pmod{z^2}$, using $2C=z^{2^h}+1$. The positive even integer $2U$ is at least $z^2-1$. In particular $U>1$. Its largest prime $P$ and $m=3\cdot2^{h+1}$ satisfy the elementary bound
$$
z^2-1\le 2U\le 2P^{\lfloor(P-1)/m\rfloor}.
$$
The upper bound counts the possible positive multiples of $m$ among $p-1$ for the distinct factors of $U$. This finite inequality and the simple prime with all the indicated divisibilities are kernel-checked in [H2SeedNondonor.lean](H2SeedNondonor.lean). An earlier shallow-case argument in the handoff used the complementary product for $g=a$.

**Quadratic bound (paper proof).** Set $Q=6a$, a divisor of $m$, with $\varphi(Q)=2a$. If $P\le x=a^2/2$, the Brun–Titchmarsh inequality gives
$$
\log U\le\pi(x;Q,1)\log x
\le\frac{2x\log x}{\varphi(Q)\log(x/Q)}
=\frac a2\frac{\log(a^2/2)}{\log(a/12)}\le\frac{5a}{4}.
$$
The last inequality follows from $a\ge12^5/4=62208$. On the other hand $U\ge(z^2-1)/2>2^{2a-1}$, and $(2a-1)\log 2>5a/4$ for $a\ge16$ (use $\log2>2/3$). More precisely, the logarithm of the product of the factors of $U$ exceeding $a^2/2$ is at least $(2a-1)\log 2-5a/4>0$. The prime-counting input in this step is external to Lean. [Montgomery–Vaughan inequality, stated in Lemma 10.1](https://math.dartmouth.edu/~carlp/aks0328.pdf)

## Height inside the complete seed forest when the external supply is two

**Paper proof.** Suppose $H=2$, and let $T$ be the full forest of simple descendants of the seed row. For fixed $0<\delta\le1$, put $S_\delta=\{p\in T:p<z^\delta\}$. Call a vertex of $S_\delta$ a boundary root if its simple parent lies outside $S_\delta$ or if its parent is the seed row. Let $V_\delta$ be the product of these boundary roots. For all sufficiently large $a$, uniformly in $g$,
$$
\log V_\delta\gg_\delta a.
$$
In particular one boundary root is $\gg_\delta a$ and $<z^\delta$. Every such vertex supplies zero copies of $z$. The earlier height bound in the shallow handoff was of order $a/\log a$ and its stated extension assumed $g$ was at most a fixed power of $a$.

Indeed all odd factors of the full seed row are simple: for any such factor $p$, $z^u$ has order $2^{h+1}$ modulo $p$, proving $p>R,w$, and $p\ne z$. The row has binary valuation one. Let $B,E,F,G$ be the total valuations at $2,R,w,z$ in the shifted rows of vertices of $T$. Cancel the simple primes using their unique ownership. The exact identities are
$$
2^{B+1}R^Ew^F z^G=(z^g+1)\prod_{p\in T}(1+1/p),\qquad G=g-2 .
$$
The unitary product bounds the product on the right by $2$. In particular $R^E<2z^2$, since $B\ge0$, $w^F\ge1$, and $1+z^{-g}<2$. Thus $E<(2\log_2z+1)/\log_2R$, and $E/e$ tends to zero on any sequence with $e=v_R(n)$ and $e/a\to\infty$. The seed row itself supplies no copies of $R$. Similarly $B,E,F=O(a)$ uniformly even if $g$ grows arbitrarily fast. Also $|T|\le B$ since all vertex rows are even.

The subset $S_\delta$ is closed under simple children, which strictly decrease. Its vertices have $p+1<2z$ and are odd, so none supplies a copy of $z$. A second cancellation, internal to $S_\delta$, gives
$$
\prod_{p\in S_\delta}(1+1/p)=2^bR^i w^j/V_\delta,
$$
where $b,i,j$ are the sums of the corresponding valuations on $S_\delta$. Put $V=V_\delta$. The nonzero real logarithmic form
$$
\Lambda=(B+1-2a-b)\log2+(E-i)\log R+(F-j)\log w+\log V
$$
equals
$$
2\log(1+2^{-a})+\log(1+z^{-g})+\sum_{p\in T\setminus S_\delta}\log(1+1/p).
$$
Thus $0<\Lambda\le O(a2^{-\delta a})$. Apply the normalized-coefficient Theorem 2.1 of Bugeaud with fixed rational bases $2,R,w$ and distinguished last base $2V$ of coefficient one, subtracting one from the binary coefficient. A logarithmic height bound $L=3\log(2V)$ is admissible, and the normalized coefficient bound is $4+Ca/L$ because all the other coefficients are $O(a)$. Since $w$ ranges over a fixed finite set, the constants are uniform. Comparison gives $\delta a\ll L\log(4+Ca/L)$ for all large $a$, implying $L\gg_\delta a$ because $y/\log(4+Cy)$ tends to infinity. Finally $V$ is squarefree and $\log V\le4(\log2)\max_{p\mid V}p$, by the elementary binomial interval proof in [OddCofactorGrowth.md](OddCofactorGrowth.md). [Bugeaud, Theorem 2.1](https://msp.org/cnt/2020/9-4/moscow-v9-n4-s.pdf)

The quadratic direct prime and the boundary root can coincide. Both belong to the seed forest. An individual root of either kind still can have binary cost one. These statements constrain how much arithmetic mass must pass through primes supplying no copies of $z$; a uniform upper bound on $a$ remains open.
