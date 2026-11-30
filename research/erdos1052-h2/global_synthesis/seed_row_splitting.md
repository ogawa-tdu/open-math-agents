# Exterior supply and the odd part of the seed exponent

Write $g=v_z(n)$ for the exponent of an exceptional repeated prime $z\equiv2\pmod3$ of an H2 candidate. Let $T$ contain the simple prime divisors of $z^g+1$, together with the simple descendants obtained by repeatedly factoring $p+1$. Define
$$
 K=\sum_{p\in T}v_z(p+1),\qquad H=g-K .
$$
Thus the binary row is counted in $H$ when it supplies $z$.

## A bound in every layer

Write $g=2^j h$ with $h$ odd. Then
$$
             H\ge 2+2\Omega(h).
$$
Here $\Omega$ counts prime factors with multiplicity and $\Omega(1)=0$. In particular, **if $H=2$ or $H=3$, the exponent $g$ is a power of two**. The result applies to every exceptional seed of an actual H2 candidate. [Lean proof](../H2SeedRowSplitting.lean)

For $u>0$ and an odd $q>1$, write
$$
 z^{uq}+1=(z^u+1)Q,\qquad 0<Q<z^{u(q-1)} .
$$
The strict inequality follows by multiplying its right-hand side by $z^u+1$. Distribute the simple roots over the two factors. For any positive integer $N$, let $W(N)$ denote the total $z$-valuation in the forest below its simple roots, counted with traversal multiplicities. The existing forest contraction gives $z^{W(N)}\le\prod_{p\in\mathrm{roots}(N)}p\le N$. Thus $W(Q)\le u(q-1)-1$. Moreover $W(AB)\le W(A)+W(B)$, since the simple roots of the product are the union of those of its factors. Counting common roots twice on the right is harmless. It follows that each removed odd factor costs at least one unit. In fact it costs two. The alternating quotient satisfies $Q\equiv1\pmod{z-1}$. If its forest degree were $t-1$ for $t=u(q-1)$, contraction would put $dF(1)$ strictly between zero and $z$, where $dF(z)=Q$. The forest congruence gives $dF(1)\equiv1\pmod{z-1}$, hence $F(1)=1$. Compatibility forces the degree to be even, whereas $t-1$ is odd. At the bottom, the compatible-forest theorem gives $W(z^{2^j}+1)\le2^j-2$, because $g$ is even and the seed is two modulo three. Summing the losses proves the claim. This formalizes the [earlier odd-part proof](../SeedExponentOddPart.md). The stronger [cyclotomic bound $H\ge2\tau(h)$](../SeedCyclotomicDeficit.md) is available on paper. The Lean theorem accepts any list of nontrivial odd factors, so listing prime factors with repetition gives the displayed form.

## The fixed layer requires at least five exterior units

Now take $a=v_2(n)=16m$, $m$ odd, and $z=65537$. The [fixed-layer lower bound](../H2SeedExponentDivisors.lean) gives $a\ge1552>64$. The [merged classification](https://github.com/lefttosolve2/open-math-agents/pull/92981) gives exactly three repeated odd primes $3967,w,z$, where $w\in\{20809,21031,22531,23011,24391\}$, together with all twelve simple primes used below.

Form the product of the normalized unitary factors $1+p^{-v_p(n)}$ for the seed and the simple vertices in $T$. Every simple prime in a numerator cancels exactly once with its denominator, by closure and unique ownership. The uncancelled numerator factors are supported on $2,3967,w,z$. Exactly $K$ copies of $z$ occur in those numerators, and $g$ occur in the denominator. Hence
$$
            G=\frac{2^B3967^i w^j}{65537^H},\qquad 1<G<2 .
$$
This identity also allows repeated nonseed primes in the root row. It follows directly by multiplying the actual rows. [Forest cancellation and ownership](../SeedDonorCuts.md)

Each of the following four groups is either wholly inside $T$ or wholly outside it. Adjacent primes in each displayed sequence are linked because the smaller divides one plus the larger. A simple prime has only one owner in the full unitary product, and each row in the forest brings all its simple children with it. The prime $31$ is outside, since its owner is the repeated prime $3967$, whose exponent is odd.

| Group | Simple primes in ownership order |
| --- | --- |
| A | $3,5,19,607,19423$ |
| B | $7,223$ |
| C | $8191,16381$ |
| D | $7933,63463$ |

Write $F$ for these eleven primes together with $31$, $I$ for the union of the groups inside the forest, and $P(S)=\prod_{p\in S}(1+1/p)$. The total unitary abundance is two. The mandatory factors inside and outside the forest therefore give
$$
 P(I)< G \le \frac{2}{P(F)}P(I),\qquad
 \frac{2}{P(F)}=\frac{139586647066106197}{139576404076396544}<1.000074 .
$$
There are sixteen possible choices of $I$. If $2\le H\le4$, the broad bound $G<2$ first gives $i,j<6$ and $B<66$, since $3967^6>2\cdot65537^4$, $w\ge3967$ and $2^{66}>2\cdot65537^4$. For each of the five bases, **none** of the allowed products fits **any** of the sixteen windows, even if both endpoints are included. The Lean theorem `fixed_exterior_gain_gap` proves the exclusion for unrestricted natural $i,j,B$, deriving the search bounds in its proof. In particular the argument uses no bound on the number of suppliers, no factorization of the full seed row, and no assumption on how large $g$ is beyond the fixed-branch hypotheses.

The preexisting lower bound $H\ge2$ now gives **$H\ge5$**. The binary row contributes exactly one unit, while the other repeated odd primes contribute none. Hence at least **four** units come from simple rows outside $T$, counted with multiplicity. For $H=5$, the same windows admit $G=2^{69}3967/65537^5$ with groups A and B inside and groups C and D outside. This exact witness shows where the test stops. Existence of a candidate with this ledger is open. [Exact finite exclusion and first passing witness](../H2SeedRowSplitting.lean) · [Fixed-layer supply balance](seed_valuation.md)

**Verification scope.** The general factor-count inequality and its pure-power corollary use the actual H2 candidate and forest in Lean. For the fixed-layer bound, Lean checks the integer exclusion and the $H=5$ witness. The cancellation identity and the passage from the actual forest to its four whole groups are the paper argument above. The bound on all H2 candidates' binary exponents remains open.
