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

The preexisting lower bound $H\ge2$ now gives **$H\ge5$**. The binary row contributes exactly one unit, while the other repeated odd primes contribute none. Hence at least **four** units come from simple rows outside $T$, counted with multiplicity. If only one exterior simple prime supplies $z$, it supplies all $H-1$ units, so its even shift satisfies $p+1\ge2z^{H-1}\ge2z^4$. For $H=5$, the same windows admit $G=2^{69}3967/65537^5$ with groups A and B inside and groups C and D outside. This exact witness shows where the test stops. The final section rules out this ledger using additional inside primes. [Exact finite exclusion and first passing witness](../H2FixedForestGain.lean) · [Fixed-layer supply balance](seed_valuation.md)

## A large supplier outside the seed forest

There exists a simple prime $p$ satisfying all three conditions
$$
       p\notin T,\qquad p>65537^2,\qquad 65537\mid p+1
$$
simultaneously. The [fixed-height classification](seed_valuation.md#where-the-simple-suppliers-occur) shows on paper that the only possible suppliers at or below $65537^2$ are $262147,1073758207,4159764463,4295032831$. Each can supply only once.

If $H\ge6$, the exterior simple rows supply at least five units and these four primes cannot account for them. If $H=5$, the exact table forces $B=69$, $i=1$, $j=0$ and precisely groups A and B inside. Thus the product $G$ and the compulsory exterior factor $P(O)$ for $O=\{31,8191,16381,7933,63463\}$ are fixed. The exact comparison
$$
     G P(O)(1+1/292897)>2
$$
excludes any additional exterior simple prime of size at most $292897$. In particular $262147$ is unavailable outside, leaving at most three low units for an exterior demand of four. The two cases prove simultaneous existence on paper. The finite table, unique ledger and rational comparison at $292897$ have individual Lean certificates. Since the subsequent inside-product argument eliminates exterior supply five entirely, the general Lean implication `exterior_le_high_mass_add_five` bypasses this special case. Given the low-height screen and fixed-layer balance it proves that the exterior supply exceeds the high exterior simple supply by at most five, for every $H$.

**Verification scope.** The general factor-count inequality and its pure-power corollary use the actual H2 candidate and forest in Lean. For the fixed-layer bound, the repeated support, the five possible values of $w$, and the extra compulsory simple primes are inputs from the merged classification. From these data Lean checks forest cancellation, membership of whole groups, both abundance inequalities, the finite exclusion, and the four units of exterior simple supply. The existing derivation of the low-height four-prime screen is on paper, with its numerical tables checked in Lean. The bound on all H2 candidates' binary exponents remains open.

## Excluding exterior supply five in the fixed layer

The unique ledger at five also fixes the abundance **still needed inside** the forest. Write $I=\{3,5,19,607,19423,7,223\}$ and $U=2^{21}$. At $H=5$,
$$
 R=\frac{2^{69}3967}{65537^5P(I)}
   =(1+65537^{-g})P(T\setminus I)=1.000069971853\ldots .
$$
Every extra inside prime exceeds $14291$, since $R<1+1/14291$. Also $|T|\le69$: each of the $|T|$ simple shifts in the numerator of the forest product is even, all denominators are odd, and $v_2(G)=69$.

For $p\in T\setminus I$, every simple odd divisor of $p+1$ is inside by closure. The primes $3,5,7,19,607$ are already owned by $5,19,223,607,19423$, respectively, so none divides this new shift. Of the other compulsory inside primes, $223$ and $19423$ may still occur. Among the repeated odd primes only $3967$ and $65537$ may occur: $w$ is absent from the reduced $G$, and no denominator in this forest is divisible by $w$. Thus every odd prime divisor of $p+1$ is $223,3967,19423,65537$ or a smaller extra inside prime.

The complete upper list of extra inside primes up to $U$ is
$$
 L=\{126943,131071,155383,262147,524287,1048573,1769281,2031103\}.
$$
For a finite proof, suppose $p\le U$ were the least extra inside prime outside this list. All extra odd factors of $p+1$ are smaller than $p$, hence in $L$. The odd cofactor of $p+1$ is at most $2^{20}<223^3$, so it has at most two prime factors with multiplicity. Write $p=2^bxy-1$ with $1\le b\le21$, taking $x,y$ from $\{1,223,3967,19423,65537\}\cup L$. Exhaustive trial division returns exactly $L$ in the interval $14291<p\le U$, a contradiction. This is an inductive upper list and assumes no listed prime actually occurs.

The seed is repeated, so $g\ge2$. Even including all eight small primes and allowing a further 69 primes larger than $U$, one obtains the strict rational comparison
$$
 R\le(1+65537^{-2})P(L)(1+1/U)^{69}
   =1.000062579798\ldots <1.000069971853\ldots=R .
$$
This eliminates $H=5$. Consequently **$H\ge6$ in the fixed layer**, and at least **five** units come from exterior simple rows. The four-prime low-height screen then gives a large exterior supplier directly. This last exclusion is a paper proof with a [standalone exact certificate](fixed_five_window.py) for the finite list and rational comparisons. Its application to the actual forest has not been checked by Lean.

## The fixed-layer lower bound reaches eight

The same inside-product argument excludes both six and seven. For each of $H=5,6,7$ enumerate $M=2^B3967^iw^j\le2z^H$ for the five upstream bases and the sixteen group choices. Retain the two abundance comparisons and the necessary bound $B\ge1+\sum_{p\in I}v_2(p+1)$ from the seed and the compulsory inside shifts. With $j=0$ the value of $w$ plays no role. The exact enumeration leaves the following rows.

| Exterior supply | Exponents $(B,i,j)$ | Inside groups | Additional restriction |
| --- | --- | --- | --- |
| $5,6,7$ | $(16H-11,1,0)$ | A, B | Any of the five bases |
| $7$ | $(29,1,5)$ | A, D | $w=21031$ |

For the first row, the least of the three required inside ratios is $R_7=1.000039452838\ldots$, and the greatest is below $1+1/14291$. Use the same least-missing-prime argument with $U=2^{24}$. Even here $U/2<223^3$, so only two odd factors need be tested. The exact table has 17 possible primes. Using all of them, at most 101 further factors above $U$, and the seed factor gives an upper bound $1.000036680978\ldots<R_7$.

For the second row take $I=\{3,5,19,607,19423,7933,63463\}$. Its shifts and the seed consume 20 of the 29 factors of two. Every further shift has at most nine factors of two and there are at most nine further vertices. The required ratio is $1.000070415800\ldots<1+1/14201$. The available compulsory odd factors of any additional shift are now $19423$ and $63463$. The repeated factors available are $3967,21031,65537$. All other odd factors are smaller extra inside primes. At $U=2^{21}$, the odd cofactor is at most $U/2<3967^2$. Testing the forms $2^b x-1$, $1\le b\le9$, by the same least-missing-prime argument gives ten possible primes. Including all ten and allowing nine more above $U$ gives at most $1.000067492050\ldots$, below the required ratio.

Consequently **$H\ge8$ for the fixed layer**. At least seven exterior simple valuation units are needed. The four-prime low-height screen accounts for at most four, so at least three units must come from exterior simple primes above $65537^2$. This last count allows repeated contributions from one prime. The [exact certificate](fixed_five_window.py) uses integer primality tests and rational comparisons; the forest-to-window arguments for $H=5,6,7$ are paper proofs.
