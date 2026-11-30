# The odd multiplier and the children of a primitive binary factor

These are paper results for the full H2 candidate set. The binary exponent is $a=v_2(n)=2^tm$ with $m$ odd. A primitive binary factor is a prime $P$ of order exactly $2a$ for base two. Thus $P\mid2^a+1$ and $2a\mid P-1$. In particular $P$ determines $a$ uniquely. For large $a$ with $m>1$, the Bang–Zsigmondy theorem applied to $2^{2a}-1$ gives such a prime. It is simple because it exceeds the bounded repeated primes $3967,w$, and $z\mid F_t$ gives the exceptional seed order exactly $2^{t+1}<2a$. Its row is therefore available in the unitary product. Since $16\mid a$, the integer $U=(P+1)/2$ is odd and satisfies $U\equiv1\pmod a$. [Primitive divisor theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf) · [H2 support and the Fermat layer](FermatLayerCuts.lean)

Fix any finite set of primes $T$, possibly empty. Write $W_T(P)$ for the product of all **simple** prime factors of $U$ outside $T$. These are immediate children of $P$; each occurs once. The repeated primes are excluded by the word “simple”, whether or not they lie in $T$.

## A bound uniform over the binary layers

Fix $C>0$. The number of **distinct integer exponents** $a\in[X,2X)$ for which some genuine H2 candidate and some primitive simple factor satisfy both
$$
       P\le a^C,\qquad W_T(P)\le a/(\log a)^7
$$
is $O_{C,T}(X/(\log X)^2)$ as $X\to\infty$. Thus, outside a set of exponents of density zero, every polynomial-size primitive factor that occurs has children outside any prescribed finite set whose product exceeds the stated threshold. The exceptional set may depend on $C,T$. For each fixed $t$ the same exceptional set also has relative density zero among $a=2^t\ell$ with $\ell$ an odd prime, by the prime number theorem.

**Counting proof.** For a specified pair $w,z$, the exact factorization of $U$ has the form
$$
       U=W_T(P)\,D\,3967^i w^j z^k .
$$
Here $D$ is a squarefree product from the fixed set $T$, disjoint from the repeated bases. There are at most $2^{|T|}$ choices for $D$. Each exponent is $O_C(\log X)$, since $U\le(2X)^C+1$. There are $O(X/(\log X)^7)$ choices of $W_T(P)$, even allowing every positive integer. Those choices determine $U$, hence $P$, and therefore at most one $a$. Consequently one fixed pair accounts for $O_{C,T}(X/(\log X)^4)$ exponents.

The list of $w$ is fixed. For each $t$, the number of possibilities for $z$ is at most $\log_2 F_t\le2^t+1$, since $z$ is a prime divisor of $F_t$. Sum over $t<K$, giving $O_{C,T}(2^K X/(\log X)^4)$. The exponents with $t\ge K$ are multiples of $2^K$, at most $X/2^K+1$ in the interval. Taking $2^K$ between $(\log X)^2$ and $2(\log X)^2$ proves the estimate. Dyadic summation gives the density assertion. Powers of two may be added to the exceptional set at a cost of at most one per dyadic interval; this ensures existence of a primitive simple factor at every remaining sufficiently large actual exponent.

## A power saving with much larger primitive factors

The same argument reaches a stretched exponential size interval. Fix positive $\gamma,\beta$ with $3\gamma+\beta<1$. The number of distinct exponents $a\in[X,2X)$ for which an actual candidate has a primitive simple factor satisfying both
$$
    \log P\le a^\gamma,\qquad W_T(P)\le a^\beta
$$
is $O_{T,\gamma,\beta}(X^{(1+3\gamma+\beta)/2})$, uniformly over all layers. Each of the three base exponents in the proof is now $O(X^\gamma)$, and $W_T(P)$ has $O(X^\beta)$ choices. The two contributions to the count are therefore $O(2^K X^{3\gamma+\beta})$ and $O(X/2^K+1)$. Balance them by choosing $2^K$ within a factor two of $X^{(1-3\gamma-\beta)/2}$. At any one fixed layer the stronger bound $O_{t,T,\gamma,\beta}(X^{3\gamma+\beta})$ follows directly.

For example take $\gamma=1/6$, $\beta=1/4$. Outside at most $O_T(X^{7/8})$ exponent values in the interval, every primitive simple factor of an actual candidate has either $P>\exp(a^{1/6})$ or $W_T(P)>a^{1/4}$. The product measures immediate children on the same shifted row. It may contain a single large prime. This result puts no restriction on how many of the ordinary exponents outside the exceptional set can satisfy this alternative.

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
