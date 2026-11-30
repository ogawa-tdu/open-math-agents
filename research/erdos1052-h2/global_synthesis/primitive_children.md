# The odd multiplier and the children of a primitive binary factor

These are paper results for the full H2 candidate set. The binary exponent is $a=v_2(n)=2^tm$ with $m$ odd. A primitive binary factor is a prime $P$ of order exactly $2a$ for base two. Thus $P\mid2^a+1$ and $2a\mid P-1$. In particular $P$ determines $a$ uniquely. For large $a$ with $m>1$, the Bang–Zsigmondy theorem applied to $2^{2a}-1$ gives such a prime. It is simple because it exceeds the bounded repeated primes $3967,w$, and $z\mid F_t$ gives the exceptional seed order exactly $2^{t+1}<2a$. Its row is therefore available in the unitary product. Since $16\mid a$, the integer $U=(P+1)/2$ is odd and satisfies $U\equiv1\pmod a$. [Primitive divisor theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf) · [H2 support and the Fermat layer](FermatLayerCuts.lean)

Fix any finite set of primes $T$, possibly empty. Write $W_T(P)$ for the product of all **simple** prime factors of $U$ outside $T$. These are immediate children of $P$; each occurs once. The repeated primes are excluded by the word “simple”, whether or not they lie in $T$.

## One count for all binary layers

Let $X\ge2$ and let $L,B\ge1$. Count **distinct exponents** $a\in[X,2X)$ for which at least one actual candidate has a primitive simple factor $P$ with $\log P\le L$ and $W_T(P)\le B$. Denote this count by $N_T(X;L,B)$ and put $V=B(1+L)^3$. Then

$$
 N_T(X;L,B)\ll_T\min\{X,\sqrt{XV}\}.
$$

At a specified layer $t$ the bound is $\ll_{t,T}\min\{X,V\}$.

**Proof.** Fix the repeated bases $3967,w,z$. The odd half-shift factors as
$$
 (P+1)/2=W_T(P)\,D\,3967^i w^j z^k .
$$
Here $D$ is the squarefree product of the simple factors in $T$. There are at most $2^{|T|}$ choices for $D$, at most $B$ for the positive integer $W_T(P)$, and $O(1+L)$ for each of $i,j,k$. This accounts for the cube in $V$. Each choice determines $P$, and the order of two modulo $P$ determines $a$. Thus one pair $(w,z)$ accounts for $O_T(V)$ distinct exponents, even if many candidates have the same exponent.

There are finitely many allowed $w$ independent of $t$. For a given $t$ there are at most $\log_2 F_t\le 2^t+1$ possibilities for the prime divisor $z$ of $F_t$. This gives the fixed-layer estimate. Sum over $t<K$ and count all multiples of $2^K$ in the interval for the remaining layers:
$$
 N_T(X;L,B)\ll_T 2^K V+X/2^K+1 .
$$
If $V\le X$, choose $2^K$ within a factor two of $\sqrt{X/V}$. For $V>X$ the number of integers in the interval gives the stated bound.

### Two choices of the size bounds

| Restrictions on a primitive simple factor | Bound for distinct exponents in $[X,2X)$ |
| --- | --- |
| $P\le a^C$, $W_T(P)\le a/(\log a)^7$, fixed $C>0$ | $O_{C,T}(X/(\log X)^2)$ |
| $\log P\le a^\gamma$, $W_T(P)\le a^\beta$, fixed $\gamma,\beta>0$ with $3\gamma+\beta<1$ | $O_{T,\gamma,\beta}(X^{(1+3\gamma+\beta)/2})$ |

In the first row take $L=\max(1,C\log(2X))$ and $B=\max(1,2X/(\log X)^7)$, so $V=O_C(X/(\log X)^4)$ as $X\to\infty$. Dyadic summation gives density zero for this exceptional set of exponents. At each fixed $t$ the count is $O_{t,C,T}(X/(\log X)^4)$, so the exceptional set also has relative density zero among $a=2^t\ell$ with $\ell$ an odd prime, by the prime number theorem. Powers of two can be added at a cost of at most one per dyadic interval.

In the second row take $L=(2X)^\gamma$, $B=(2X)^\beta$. The fixed-layer bound is $O_{t,T,\gamma,\beta}(X^{3\gamma+\beta})$. For example, with $\gamma=1/6$ and $\beta=1/4$, outside at most $O_T(X^{7/8})$ integer exponents every primitive simple factor of an actual candidate satisfies $P>\exp(a^{1/6})$ or $W_T(P)>a^{1/4}$. Neither alternative excludes that exponent from H2. The product can consist of a single large prime.

There is also an individual child-size consequence. If $W_T(P)>a^{1/4}$ and $Q$ is its largest prime factor, then $Q>\exp(c(\log a)^{1/5})$ for some absolute $c>0$ and all sufficiently large $a$. For each of the simple children counted by $W_T(P)$, follow smaller simple factors of its shifted rows to a leaf. Different children have disjoint descending subtrees, because a simple prime can be spent only once. The resulting distinct leaves $s\le Q$ have $s+1$ supported on $2,3967,w,z$. Counting four nonnegative exponents bounds their number by $(1+\log_2(Q+1))^4$, independently of the candidate. Thus $\log W_T(P)\le (1+\log_2(Q+1))^4\log Q$, which proves the assertion. [Earlier forest count](../PrimeForestSize.md)

## A uniform bound on a subfamily of the fixed layer

Fix $t$, a finite set $D_0$ of rational primes, $C>0$, and $0<\epsilon<1$. Let $H$ be the part of $a$ supported on $D_0$, including its full prime powers. If some primitive simple factor satisfies
$$
           P\le H^C,\qquad W_T(P)\le H^{1-\epsilon},
$$
then $a$ is bounded in terms of these fixed parameters and $T$. This bound covers every exponent meeting the conditions, including possible sparse sequences. It gives no numerical constant.

**Proof.** At fixed $t$ the possible $w,z$ form finite sets. Take the fixed set $S$ containing these odd bases, $3967$, $T$, and $D_0$. The part of $U$ outside $S$ is at most $W_T(P)$. A sequence with $a\to\infty$ would have $U\to\infty$, since $2a\mid P-1$. Also $U\le H^C$, so $H\to\infty$. Pass to a subsequence on which the subset of $D_0$ dividing $H$ is the same set $D_1$. At these primes $U\equiv1\bmod H$, so they do not divide $U$.

Apply the rational $p$-adic Subspace Theorem in dimension two to the primitive points $(1,U)$. At infinity and at the primes of $S\setminus D_1$ use the two coordinate forms. At primes of $D_1$ use $X,Y-X$. The product of their absolute values is at most
$$
       U_{\mathrm{outside}\ S}\,H^{-1}
          \le H^{-\epsilon}\le U^{-\epsilon/C}.
$$
The coordinate forms cancel exactly the part of $U$ at primes of $S$; the other forms contribute the valuations of $U-1$ at primes of $D_1$. The theorem puts all these points on finitely many proper rational subspaces. A line through the origin contains at most one point of the form $(1,U)$, a contradiction. This uses Theorem 1.1 with $r=n=2$, normalized rational absolute values, and height $U$. [Evertse, The p-adic Subspace Theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

For example, take $a=16\ell^j$ with a fixed odd prime $\ell$. With $D_0=\{2,\ell\}$ one has $H=a$. If for every candidate in this family a primitive factor were of polynomial size and had bounded $W_T(P)$, the whole family would be bounded. Those two size conditions have not been established for arbitrary candidates. The counting result likewise does not bound the number of H2 candidates: even at an exponent outside its exceptional set, a large factor or large simple children are compatible with the hypotheses.
