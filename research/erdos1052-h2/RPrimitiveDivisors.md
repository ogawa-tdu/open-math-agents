# Distinct simple primes forced by the divisors of the R exponent

**Proof and formalization.** Work under the mixed H2 Fermat-seed and actual exterior-path hypotheses. Write $R=3967$, $e=v_R(n)$, $R^e+1=dr$, with $r$ the simple terminal, $3968\mid d\mid A$, and $z=2^a+1$ prime. Here $e>3$ is odd and coprime to $3\cdot31$. The only repeated odd primes are $R,w,z$, with $w\le44089$ in the verified survivor list. Every odd prime factor of the actual $R$-row divides $n$, and each simple prime factor of $n$ greater than 5 is 1 modulo 3. The row and support statements below combine the [Lean support and valuation results](H2LargeCofactor.lean) with the [Lean primitive-divisor and counting lemmas](H2RPrimitive.lean). The cyclotomic estimates are also explained below.

**Proposition.** For every $t>1$ dividing $e$, one can select a simple prime $p_t$ of $n$ such that
$$
 \operatorname{ord}_{p_t}(R)=2t,\qquad 6t\mid p_t-1,\qquad p_t\mid R^t+1.
$$
The primes for different $t$ are distinct. At most one equals $r$. Each of the others divides $d/3968$, divides $A$, and lies outside the actual path and the seed tree. In particular $d/3968$ has at least $\tau(e)-2$ distinct simple prime divisors and
$$
 d\ \ge\ 3968\!\prod_{\substack{t\mid e\\1<t<e}}(6t+1).
$$
This holds for every length of the actual path, including zero. For composite $e$, with least prime divisor $\ell$, one of the exterior primes satisfies $p\ge6(e/\ell)+1\ge6\sqrt e+1$.

**Cyclotomic factor.** Fix $t>1$ dividing $e$, put $N=2t$, and $C=\Phi_N(R)$. Since $e$ is odd, the factorization of $R^e+1$ into the distinct polynomial factors $\Phi_{2j}(R)$, $j\mid e$, shows that $C\mid(R^e+1)/(R+1)$ and $C\mid R^t+1$. The former quotient is odd by the alternating geometric sum. All prime divisors of $C$ are therefore odd and coprime to $R$.

Let $p\mid C$ and $f=\operatorname{ord}_p(R)$. Then $f\mid N$. If $h=N/f>1$, Möbius inversion of the cyclotomic product and odd-prime lifting of the exponent give
$$
 v_p(C)=\sum_{s\mid h}\mu(h/s)
       \bigl(v_p(R^f-1)+v_p(s)\bigr)
       =\begin{cases}1 & h=p^j\ (j\ge1),\\0 & \text{otherwise}.\end{cases}
$$
Indeed, the constant term sums to zero. Write $v_p(s)=\sum_{j\ge1,\ p^j\mid s}1$, and the inner Möbius sum vanishes unless $h=p^j$. As $f\mid p-1$, $p$ is the largest prime divisor of $N=fp^j$. Thus the product of all factors of $C$ contributed by primes of order less than $N$ is at most the largest prime divisor of $N$, and in particular at most $2t$.

**Size and repeated support.** Writing $k=\varphi(t)=\varphi(2t)$, the complex-root product gives $C\ge3966^k$. For every odd prime power $u^j$, $\varphi(u^j)^2\ge u^j$, so multiplicativity yields $k^2\ge t$. For $k\ge2$, $3966^k/k^2>88178$, since this holds at $k=2$ and the successive ratio is $3966(k/(k+1))^2>1$. Consequently $C>44089\cdot 2t$. In particular, a prime of order $N$ divides $C$.

If $w$ has order $N$, then $2t\mid w-1$. Were $w^2\mid C$, the already verified theorem `mixed_R_square_forces_exponent`, applied to the exponent $t$, would give $w\mid t$, because $w^2\mid R^t+1$, $t$ is odd, and $\gcd(t,186)=1$. This contradicts $2t\mid w-1$. As $C>44089\cdot 2t\ge w\cdot 2t$, there must be a prime $p_t\ne w$ of order $N$. The prime $R$ never divides its own row. $p_t=z$ is impossible since $2t\mid z-1=2^a$ and $t>1$ is odd. Thus the selected prime is simple. Since $t\ge5$, $p_t\ge2t+1>5$, whence $3\mid p_t-1$. Together with $2t\mid p_t-1$ and $3\nmid 2t$, this proves $6t\mid p_t-1$.

Distinct orders give distinct primes. Each $p_t\ne r$ divides $d$, since $R^e+1=dr$. Also $p_t\ne2,31$, because $R\equiv-1\pmod{31}$ and $2t>2$. Therefore all surviving primes divide $d/3968$, and so does their product. Each is exterior by the established simple-cofactor ownership theorem. If one index is lost to $r$, its lower bound $6t+1$ is at most the bound $6e+1$ for the largest index. This proves the displayed product inequality. For composite $e$, consider the two indices $e/\ell$ and $e$. At least one survives. For prime $e$ the product is empty. Under $d>3968$ and $a\ge56423$, the separate Lean result `R_residual_prime` and $a+13<12e$ give a simple exterior prime $p\mid d/3968$ with $p\ge\max(30582,6e+1)$.

## Small-prime checks and the shallow budget

In the table, $o$ denotes $\operatorname{ord}_p(R)$. In every row $R^o\bmod p=1$. The last column gives $(s,R^{o/s}\bmod p)$ for each prime $s\mid o$ and proves minimality by repeated squaring.

| $p$ | $R\bmod p$ | $o$ | Proper-power witnesses |
|---:|---:|---:|---|
| 3 | 1 | 1 | none |
| 5 | 2 | 4 | (2, 4) |
| 7 | 5 | 6 | (2, 6), (3, 4) |
| 19 | 15 | 18 | (2, 18), (3, 11) |
| 31 | 30 | 2 | (2, 30) |
| 223 | 176 | 222 | (2, 222), (3, 39), (37, 105) |
| 607 | 325 | 101 | (101, 325) |
| 7933 | 3967 | 7932 | (2, 7932), (3, 2005), (661, 827) |
| 8191 | 3967 | 4095 | (3, 90), (5, 4794), (7, 6763), (13, 16) |
| 16381 | 3967 | 3276 | (2, 16380), (3, 3393), (7, 3745), (13, 15032) |
| 19423 | 3967 | 9711 | (3, 9039), (13, 1515), (83, 6647) |

None of these orders equals $2t$ with $t>1$ and $\gcd(t,6)=1$. The first seven rows exclude the seven fixed primes. The remaining four exclude every other possibility for a simple prime below 30582 by the [Lean theorem `simple_below`](H2CofactorSieve.lean). In particular one may replace $6t+1$ by $\max(30582,6t+1)$ in the product bound.

Suppose $H=2$ and $v_z(x+1)\le2$ for every vertex $x$ in the seed tree. Put $\alpha=v_2(A)$, and let $F$ denote the side forest in the [joint forest budget](H2JointForestBudget.lean). Each $p_t\ne r$ divides $A$ and is simple and outside the seven, so it belongs to $F$ as one of its roots. Its row contributes $v_2(p_t+1)\ge1$. The Lean budget and the paper cardinality estimate give
$$
  a\ \ge\ 2\alpha+2\sum_{p\in F}v_2(p+1)+42
     \ \ge\ 2\alpha+2\bigl(\tau(e)-2\bigr)+42
     \ =\ 2\alpha+2\tau(e)+38.
$$
The estimate counts each selected prime once even if the side forest has additional descendants.

For comparison, the existence of at least one primitive divisor at each index alone follows from K. Zsigmondy, *Zur Theorie der Potenzreste*, Monatsh. Math. Phys. 3 (1892), 265–284. [Original paper](https://doi.org/10.1007/BF01692444). The elementary order and multiplicity calculation above also gives the estimate needed to exclude $w$. See S. P. Glasby, F. Lübeck, A. C. Niemeyer and C. E. Praeger, *Primitive prime divisors and the nth cyclotomic polynomial*, Lemmas 2.1 and 3.1. [Article](https://doi.org/10.1017/S1446788715000269).
