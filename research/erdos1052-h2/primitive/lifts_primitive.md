# An unbounded family passing the primitive-prime disjointness test

Fix the exceptional seed $z=65537$. Let $S$ be any finite set of primes to inspect, and let $T$ be any finite set of odd primes to exclude from the odd part of $a$. There is a set of primes $P$ of positive lower relative density among the primes with the following properties. Put $2a=\operatorname{ord}_P(2)$, $m=a/16$, $U=(P+1)/2$. Then

1. $m$ is odd, $\gcd(m,\prod_{\ell\in T}\ell)=1$, $P\equiv1\bmod3$, $4a\mid P-1$, $P\mid 2^a+1$, and $P<2^a$.
2. $U$ is odd, squarefree and prime to every prime in $S$. It satisfies $U\equiv1\bmod 2a$ and the **unrestricted** equality $\gcd(U,2^a+1)=1$.
3. Among the inspected odd primes only $65537$ can divide $2^a+1$, and $v_{65537}(2^a+1)=1$.

In particular $a$ is unbounded, since only finitely many $P$ can divide the finitely many binary shifts for bounded $a$. This makes it impossible to bound the primitive $P$ (or $a$) from these conditions alone. The constructed primes are not asserted to extend to H2 candidates. In particular, we do not establish that *all* large prime factors of $U$ are $1\bmod3$, that their shifted rows close in the support, or that the candidate has the required abundance. The conclusion is a paper theorem.

## Small local restrictions together with the exact order

Enlarge $T$ to contain $z$ and every odd prime factor of the odd part of $\operatorname{ord}_r(2)$ for $r\in S$ odd. Choose a fixed cutoff $Y$ larger than $z$ and every member of $S\cup T$. Consider primes $P$ with

* $P\equiv65\bmod128$, $P\equiv4\bmod9$;
* $P\equiv2\bmod\ell$ for each $\ell\in T$ with $\ell\ge5$;
* $P\not\equiv-1\bmod\ell$ for every remaining prime $5\le\ell\le Y$;
* $2$ is a cube and is not a fourth power modulo $P$.

For each fixed $Y$, these primes have natural relative density $\delta_Y\gg_T 1/\log Y$. For detail, let $N=128\cdot9\prod_{5\le\ell\le Y,\ \ell\ {\rm prime}}\ell$, $F=\mathbb Q(\zeta_N)$, $L=F(\alpha,\beta)$ with $\alpha=\sqrt[4]{2}$ and $\beta=\sqrt[3]{2}$ positive real. Since $F$ contains $\sqrt2,i$ and the cube roots of unity, the two extensions over $F$ are Galois of degrees two and three. Indeed neither radical belongs to an abelian extension of $\mathbb Q$: each pure radical field is real and is not normal, by Eisenstein irreducibility and its nonreal conjugates. A reducible cubic would supply a root and hence $\beta$ in $F$. Coprime degrees give $[L:F]=6$, and $L/\mathbb Q$ is Galois.

For each permitted cyclotomic residue $c$, its automorphism fixes $i,\sqrt2,\zeta_3$. It has a unique lift sending $\alpha\mapsto-\alpha,\ \beta\mapsto\beta$. The lift is central: every automorphism sends each radical to a root-of-unity multiple of itself, and the chosen lift fixes these roots of unity. Chebotarev thus gives one class of weight $1/(6\varphi(N))$ per permitted $c$. For $P$ in these classes, reduction of $\alpha^P=-\alpha$ at a prime above $P$ gives $2^{(P-1)/4}\equiv-1\bmod P$, while $\beta$ reduces to a cube root of 2 modulo $P$. The flexible local factors contribute $\prod(1-1/(\ell-1))\gg1/\log Y$ by Mertens' theorem; the other density factors are fixed.

Since $v_2(P-1)=6$, and 2 is a square but not a fourth power, $v_2(\operatorname{ord}_P(2))=5$. The order is prime to 3 since $v_3(P-1)=1$ and 2 is a cube. The other primes in $T$ do not divide $P-1$. Consequently the order is $32m$ as prescribed, and $32m\mid(P-1)/2$ by quadratic residuosity of 2. In particular $P$ is an actual primitive prime for exponent $a=16m$. If $r\in S$ odd divides $2^a+1$, its order has 2-part 32 and odd part dividing $m$. Construction forces the latter part to be 1. The only odd prime of order 32 dividing $2^{16}+1$ is $z$. The lifting-the-exponent lemma gives $v_z(65536^m+1)=1+v_z(m)=1$. Moreover $P\ne z$ and $z$ divides $2^a+1$, so $P<2^a$. Every prime factor of $U$ exceeds $Y$.

## All large common divisors

If a prime $r$ divides both $U$ and $2^a+1$, then $\operatorname{ord}_r(2)=32d$ for some odd $d\mid m$. Hence $r\equiv1\bmod 64$ (Euler's criterion since $r\equiv1\bmod 8$), $r\mid2^{16d}+1$, and $r\equiv1\bmod d$. A candidate $P$ satisfies
$$
 P\equiv-1\bmod r,\qquad P\equiv1\bmod d .
$$
Write $P=kr-1$. Then $k\equiv2\bmod d$. The even integer $k$ cannot be two, since that would give $P\equiv1\bmod128$ instead of $65\bmod128$. Thus $k\ge d+2$ and $rd<P$. This last size restriction is essential for the large moduli.

Let $\mathcal R_d$ denote all primes of order $32d$. Uniformly for odd $d\ge1$,
$$
\#\mathcal R_d=O(d),\qquad \sum_{r\in\mathcal R_d}1/r\ll \log(2d)/d .
$$
The first bound follows from the product dividing $2^{16d}+1$. For the second, order the distinct primes $r=1+32d j$; their reciprocals sum to at most the first $O(d)$ terms of the harmonic series divided by $32d$.

Count $P\le x$. For $rd\le\sqrt x$ the two congruences give a single reduced class mod $rd$, and Brun–Titchmarsh bounds the count by $O(x/(\log x\,r\varphi(d)))$. Summed over $r>Y$, its coefficient is
$$
\sum_d\sum_{r\in\mathcal R_d,\ r>Y}\frac1{r\varphi(d)}
 \ll Y^{-1/2}+Y^{-1/6}\log(2Y).
$$
Indeed for $d\le Y^{1/3}$ use $\#\mathcal R_d=O(d)$ and $\varphi(d)\ge\sqrt d$ for odd $d$. For $d>Y^{1/3}$ sum $\log(2d)/d^{3/2}$. For $rd>\sqrt x$, the constraint $rd<P$ gives at most $2x/(rd)$ integers in the class whenever it can occur. Uniformly in $K\ge2$,
$$
\sum_{rd>K,\ r\in\mathcal R_d}\frac1{rd}\ll K^{-1/3}\log(2K).
$$
For $d\le K^{1/3}$ use $1/r<d/K$ and the cardinality bound; for larger $d$ sum $\log(2d)/d^2$. Take $K=\sqrt x$ to obtain $o(x/\log x)$ candidates lost in the large-modulus range. These estimates are upper bounds over all primes, without presuming independence.

## Squarefreeness

For $r>Y$, a square factor $r^2\mid U$ requires $P\equiv-1\bmod r^2$. For $r^2\le\sqrt x$ Brun–Titchmarsh gives $O(x/(\log x\,Y))$ after summing. In the remaining range $r^2\le(x+1)/2$ because $r^2\mid U$, and elementary progression counting gives $O(x\sum_{r>x^{1/4}}r^{-2})=O(x^{3/4})$. Small square factors were already excluded. Choosing the fixed $Y$ sufficiently large makes the relative upper densities lost to collisions and square factors together smaller than $\delta_Y/2$. Thus a positive lower relative density remains.

References for the analytic inputs: [Chebotarev density theorem in number fields](https://www.jmilne.org/math/CourseNotes/CFT.pdf); [Brun–Titchmarsh inequality, Theorem 4.2](https://ford126.web.illinois.edu/sieve2023.pdf); [Mertens' theorem, Theorem 5](https://mathweb.ucsd.edu/~jverstra/261b-part7.pdf).

## Two consequences for the H2 argument

The primes actually arising in the exceptional H2 branch belong to a set of relative density zero. For every odd prime $r\equiv2\bmod3$ other than $5,65537$, any such $P$ must avoid $-1\bmod r$, because every odd divisor of $P+1$ divides $n$. By the prime number theorem in arithmetic progressions the density after any finite list is at most the product of $1-1/(r-1)$ over the list. These products tend to zero by divergence of the reciprocal-prime sum in this progression. Thus the residue restrictions on *all* factors of $U$ already distinguish this set from the positive-density relaxation. Relative density zero is insufficient for a bound.

There is also a concrete actual exclusion that passes the disjointness test before later shifts intervene. Take $m_0=54361$, $a_0=16m_0$, and
$$
P=10437313,\quad U=(P+1)/2=5218657,\quad V=(U+1)/2=2609329 .
$$
The four numbers $m_0,P,U,V$ are primes, and $P,U,V$ are all $1\bmod 3$. One has $2^{a_0}\equiv-1\bmod P$ and $2^{32}\equiv5231653\bmod P$, which prove $\operatorname{ord}_P(2)=32m_0$ since $m_0$ is prime. Also $\gcd(U,2^{a_0}+1)=1$. For any odd multiple $m$ of $m_0$, the prime $P$ divides $2^{16m}+1$. In a true candidate at the fixed seed it is simple; its shift forces $U$, whose shift forces $V$. Both newcomers are simple, since each lies outside the three repeated odd bases. Now $5\mid V+1$ conflicts with $5\mid 19+1$ and $v_5(n)=1$. It follows that $54361\nmid m$ throughout the exceptional family. Only this divisibility class is removed by this particular chain. The references above concern the infinite theorem; [this elementary certificate](lifts_example.py) checks the finite arithmetic separately.
## Forcing an actual exclusion through arbitrarily large intermediate primes

Given a finite inspected set $S$, forbidden prime divisors $T$ of $m$, a height $h\ge1$, and a size cutoff $M$, choose distinct primes $q_1,\ldots,q_h$ larger than $M,65537$ and every member of $S\cup T$. They can be chosen $1\bmod3$, $3\bmod4$, with $q_1\equiv-1\bmod5$ and $q_i\equiv-1\bmod q_{i-1}$ for $i>1$. This follows recursively from Dirichlet's theorem and the Chinese remainder theorem. Choose them in increasing order, also avoiding any primes added to $T$ in the order argument above. Replace the local exclusion at $q_h$ by $P\equiv q_h-1\bmod q_h^2$, and take $P>q_h$. This forces $q_h\parallel U$. Its square is excluded by construction, and its order at 2 does not have 2-part 32 since $q_h\equiv3\bmod4$. Thus it cannot divide $2^a+1$. In the cyclotomic field include $q_h^2$ in the conductor; the local density changes by a fixed positive factor. All bounds for primes above $Y$ still apply. We recover the preceding theorem with the same restrictions for the original $S,T$ and the prescribed prime divisor of $U$.

Put $d_P=(P-1)/192$. The construction gives $v_2(P-1)=6$, $v_3(P-1)=1$, and $32m\mid (P-1)/6$, so $d_P$ is an odd multiple of $m$ and is prime to $T$. For every odd exponent parameter $m'$ divisible by $d_P$, $P\mid 2^{16m'}+1$. In a candidate at the fixed seed, $P$ is simple, since it is larger than every repeated odd base. Its shift forces $q_h$, and then the shifts of the simple prime inputs $q_h,\ldots,q_2$ force $q_{h-1},\ldots,q_1$. The shift of $q_1$ and the pre-existing shift of 19 both use the single available factor 5. Their distinctness contradicts $v_5(n)=1$. We have produced actual excluded divisibility classes $d_P\mid m'$ avoiding any finite prior list of prime divisors. Distinct $P$ give distinct $d_P$, with counting function $\gg_{S,T,h,M}x/\log x$. This proves a divergent reciprocal sum by partial summation. The size and length of the exhibited path can be prescribed; another, shorter contradiction for the same $P$ is possible.

## A positive-density limitation for every bounded-index search

For every integer $K\ge1$ and finite set $T$ of primes there is a set of odd $m$ of positive natural density, all coprime to the primes in $T$, such that **every prime** $p\mid 2^{16m}+1$, except $65537$, satisfies
$$
\frac{p-1}{\operatorname{ord}_p(2)}>K.
$$
To see this, put $L=32\operatorname{lcm}(1,\ldots,K)$ and define $\mathcal T(x)=\{p\text{ prime}:p-1\mid x\}$. Pomerance and Wagstaff prove that $\{m:\mathcal T(Lm)=\mathcal T(L)\}$ has positive natural density. Their proof, Lemma 1 and Proposition 2, applies also after imposing $\gcd(m,L\prod_{t\in T}t)=1$. In detail, their set of forbidden divisors is $\{(p-1)/\gcd(p-1,L):p-1\nmid L\}$. Adjoining finitely many primes dividing $L\prod_{t\in T}t$ preserves the tail condition and the absence of 1, which are the hypotheses of Proposition 2.

For any $p\mid 2^{16m}+1$ the order is $32d$ with $d\mid m$. If its index $k$ is at most $K$, then $p-1=32dk$ divides $Lm$, hence divides $L$. It follows that $d\mid\gcd(L,m)=1$. Thus $p\mid 2^{16}+1=65537$, as asserted. In particular no fixed palette of bounded indices, even across all prime factors of the binary shift simultaneously, guarantees a nonseed prime that can start an obstruction. This is a paper theorem about the parameter space. The positive-density survivors have not been shown to support H2 candidates. See [Pomerance and Wagstaff, *The denominators of the Bernoulli numbers*, Proposition 2 and Lemma 1](https://math.dartmouth.edu/~carlp/pw2.pdf).
The conclusion holds for relative density **one** among prime exponent parameters $m$ for each fixed $K$. Here every nonseed prime has order $32m$ because the odd part of its order divides the prime $m$ and cannot be 1. A prime of index $k\le K$ would thus equal $32km+1$. For each fixed $k$ and any finite set of odd primes $r\nmid32k$, the primes $m$ satisfying primality of $32km+1$ avoid the one residue $-(32k)^{-1}\bmod r$, up to finitely many exceptions. The prime number theorem in fixed arithmetic progressions bounds the relative upper density by $\prod_r(1-1/(r-1))$. This product tends to zero when the finite set expands over the primes, by divergence of their reciprocal sum. Sum over $k\le K$ to conclude. This last argument needs no theorem on Bernoulli numbers.
