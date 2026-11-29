# Dyadic divisibility of the repeated exponent at $w$

Let $f=v_w(n)$. On the nonexceptional six-base list in the original H2 finite certificate, **$256\mid f$**. The conclusion holds for all exterior supply amounts $H$ on that list, including $H=2$. On both finite lists in [PR #92981](https://github.com/lefttosolve2/open-math-agents/pull/92981), **$32\mid f$**. These are finite exclusions for $v_2(f)$. They do not give an upper bound on $a=v_2(n)$.

## Hypotheses and provenance

Use the unitary-perfect identity, the repeated odd support $\{3967,w,z\}$ with $w\equiv1$ and $z\equiv2\pmod3$, and the seven simple primes $3,5,7,19,31,223,607$. No other odd prime below 2224 divides $n$. Every simple odd prime $p>5$ in $n$ is $1\bmod3$. In particular $z$ is the only prime divisor of $n$ above 5 that is $2\bmod3$. The pre-existing [Lean theorem](H2MixedExponentEight.lean) gives $8\mid f$.

| Input | Bases $w$ | Conclusion |
|---|---|---|
| Original H2 handoff, nonexceptional $z\ne65537$ | 15391, 15619, 16651, 17029, 17839, 18121 | $256\mid f$ |
| Proposed large-$z$ child in PR #92981 | The preceding six, plus 16519, 21031, 22531 | $32\mid f$ |
| Proposed $z=65537$ child in PR #92981 | 20809, 21031, 22531, 23011, 24391 | $32\mid f$ |

The six-base list uses the separate integer computations documented in the supplied archive $\mathtt{Erdos1052\_H2\_Finite.zip}$, under $\mathtt{independent/joint/audit\_ja.md}$, including the last exclusion in $\mathtt{audit\_regular\_22531.md}$. This input is an external finite certificate. The five- and nine-base lists occur in the [upstream Lean reduction at the reviewed commit](https://github.com/KevinBigham/open-math-agents/blob/b080eff17e56108653d2bf31582be9b8c0dac6b0/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2.R1.lean#L6722). The [upstream check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46266998252/job/141359080297) passed for that reduction.

## Proof

Assume $v_2(f)=s$. Since $f/2^s$ is odd, $w^{2^s}+1\mid w^f+1\mid 2n$. Two forms of finite witness suffice.

* An odd integer $d$ can split $T=(w^{2^s}+1)/2$ into $d$ and $T/d$, both $2\bmod3$, relatively prime, and both coprime to 10. Each part must have a prime divisor $2\bmod3$, larger than 5. These two prime divisors are distinct but the support has only $z$ in this class. The splitting integer needs no primality test.
* A prime $p\equiv1\bmod3$, distinct from $3967,w$, that divides this odd part must be simple. Hence $p+1\mid2n$. This allows descent through further simple primes. A final absent prime below 2224 contradicts the small-prime support. A final 5 or 7 contradicts unique ownership if its source differs from the known sources 19 or 223, respectively.

For example, if $w=17029$ and $s=6$, take $d=4542600901889$. The first test excludes this row. With $w=15391$ and $s=7$, the second test uses $14593\mid w^{128}+1$, then $7297\mid14594$ and $41\mid7298$. The first two primes are simple while 41 is absent. This shows explicitly why merely testing small primes at the first row would miss some exclusions.

The [standalone checker](check_w_dyadic.py) verifies all $12+12+6+6+6=42$ cases by exact integer arithmetic. For $s=3,4$ its twelve inputs are the union of both upstream lists. Together with $8\mid f$, these checks give $32\mid f$. For the six nonexceptional bases it also checks $s=5,6,7$, giving $256\mid f$. Trial division proves primality of the smaller chain entries. For three larger entries the checker verifies partial factorizations $F\mid p-1$ with $F^2>p$ and Pocklington witnesses for every prime dividing $F$. Some divisors suggested by [FactorDB](https://factordb.com/) were used when constructing the data. A run of the checker requires only Python's standard library. The new calculations and the deduction above have not been checked by the Lean kernel.

## Consequences for actual terminal cofactors

If $2^t\mid f$ and $p$ is any odd prime dividing $w^f+1$, then $w^{f/2^t}\bmod p$ has order $2^{t+1}$. In particular $p\equiv1\bmod 2^{t+1}$. On a $w$-terminal path the retained cofactor is $d=\gcd(A,J)=(w^f+1)/r$, where $r$ is an odd prime. The $w$-row has binary valuation one. Since every odd prime factor of the row, with any multiplicity, is $1\bmod 2^{t+1}$, the same is true of $d/2$. Consequently the two sets of estimates are

| Applicable range | Odd prime factors of $w^f+1$ | Actual $w$-terminal cofactor |
|---|---|---|
| Either upstream child | $p\equiv1\pmod{64}$ | $d\equiv2\pmod{128}$ |
| Six nonexceptional bases | $p\equiv1\pmod{512}$ | $d\equiv2\pmod{1024}$ |

A fixed finite collection of these row tests leaves arbitrarily high dyadic valuations of $f$ to consider.

## Cost of a short actual exterior path

Suppose now the regular prime Fermat branch has exterior weight two and an actual exterior path from its unit donor $q=x_0$ to its $w$-terminal prime $r=x_h$, with $x_i+1=c_i x_{i-1}$. We have $q\equiv3\bmod4$ and $h\ge1$ by the [Lean endpoint theorem](H2EndpointShape.lean). If $2^t\mid f$, the terminal congruence above gives $v_2(r-1)\ge t+1$. Therefore either $h\ge t$, or some edge has
$$
c_i=2u,\qquad u>1\ \text{odd},\qquad v_2(u-1)=v_2(x_{i-1}-1).
$$
Indeed the initial valuation is one. If $4\mid c_i$ the next valuation is one. If $c_i=2$ it increases by exactly one. If $c_i=2u$ with $u>1$ odd, then $v_2(x_i-1)=1+v_2(u(x_{i-1}-1)+(u-1))$. To increase by more than one the two summands must have equal valuation. With no such edge the terminal valuation is at most $h+1$. In the six-base case every path with at most seven edges must contain the indicated odd factor.

There is also a bound on the part of $A$ left after dividing out the terminal cofactor. Write $q+1=c_0z$ with $4\mid c_0$; let $C=\prod_{i=1}^h c_i$ and $D_0=1$, $D_i=c_iD_{i-1}+1$, $D=D_h$. The actual coefficients give $A/d=Cc_0$, $r+D=(A/d)z$, $3\le D<2C$. If $2^{t+1}\mid z-1$, the positive integer $A/d-D-1$ is divisible by $2^{t+1}$, since $r\equiv1\bmod 2^{t+1}$. Hence
$$
A/d\ge 2^{t+1}+4,\qquad r\ge(2^{t+1}+4)z-3.
$$
For the six bases one can take $t=8$, giving $A/d\ge516$. These are consequences for the actual exterior path and do not require identifying it with any internal path of the seed forest.
