# How much of the cofactor must lie outside a fixed prime set?

In the regular Fermat path let $a=v_2(n)$, $z=2^a+1$, $b\in\{3967,w\}$, $v=v_b(n)$, and $h$ be the number of simple-to-simple edges. The path supplies the identity $b^v+1+J=Az$, with $A\ge8$ and $0<J<A/2$. Fix a finite set $S$ containing 2, 3967, every possible $w$, and the seven fixed primes. Set
$$
m=A\Big/\prod_{p\in S}p^{v_p(A)} .
$$

**Paper theorem.** There is an effective constant $C_S$, uniform in the length, both terminal bases, and all candidate exponents, such that
$$
a \le C_S\log(2m)(h+2)\log(h+3).
$$
Under $H=2$ the primes of $m$ are distinct simple primes outside the selected path and the seed tree. Consequently, at any bounded length $h$, for all sufficiently large $a$ there is a prime **in $A$ itself** outside $S$ of size $\gg_{S,h}a$. If $m$ stays bounded on a sequence with $a\to\infty$, the path must instead satisfy $h\gg_{S,m}a/\log a$. This covers, in particular, positive lengths at $d=3968$, with unrestricted $e/a$. No numerical value of $C_S$ is needed here.

## 1. The identity at every cut

Read the $k=h+2$ actual quotients in the order $d,c_h,\ldots,c_1,c_0$; for $h=0$ the list is $d,c_0$. Let $D_i$ be the product of the first $i$ entries, $D_0=1$, and $K_i=\sum_{j=0}^{i-1}D_j$. Then $D_k=A$, $K_k=J+1$, and
$$
D_i\mid b^v+K_i,\qquad D_i\mid A,\qquad K_i<2D_{i-1}\quad(1\le i\le k).
$$
Indeed $K_k-K_i$ is a multiple of $D_i$, and $b^v+K_k=Az$. Each quotient is at least two, giving the strict geometric bound. Also $K_i\le K_k<A<b^v$. The divisibility for every cut and the strict proper-prefix-sum bound are proved for the actual witness in [H2ReversePath.lean](H2ReversePath.lean).

## 2. A normalized bound at a fixed prime

All logarithms below are natural. Given $p\in S$, a terminal prime $b$, and integers $1\le K<b^v$, take $Y\ge\max(1,\log(2K),\log p)$. Uniformly in $K$ and $v$,
$$
v_p(b^v+K)\log p
\ll_S Y\big[1+\log(2+v/Y)\big]^2 .
$$
If $p=b$, then $v_b(K)<v$, so the valuation is $v_b(K)$. If $p\mid K$ and $p\ne b$, it is zero. Suppose now $p\nmid bK$. Unless $K$ is a power of $b$, the rational units $b^2$ and $K^2$ are multiplicatively independent, since $K$ has a prime divisor other than $b$. Because $K<b^v$, the nonzero integer $(b^2)^v-K^2$ is divisible by $b^v+K$. Apply Bugeaud–Laurent's Corollary 1 to this difference with exponents $(v,1)$, a fixed admissible logarithmic height for $b^2$ and a height parameter $2Y$ for $K^2$. The normalized coefficient parameter is $v/(2Y)+1/\log A_1$. When $p=2$, both odd squares are $1\bmod 8$. This yields the stated inequality. For $K=b^j$, $0\le j<v$, the valuation is bounded by $v_p(b^{2(v-j)}-1)$. For odd $p$, if this is positive, use the order of $b$ modulo $p$ and the lifting-the-exponent lemma; at $p=2$ use its even-exponent form. Both give $O_S(\log(2v))$. This fits the bound since $Y\ge1$ and $\log(2v)\le\log(2Y)+\log(2+v/Y)$. [Y. Bugeaud and M. Laurent, J. Number Theory 61 (1996), Corollary 1](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf)

## 3. Iterating the bound

Let $L=\max(2,\log(2m),\max_{p\in S}\log p)$, and $Y_i=\max(L,\log(4D_i))$. The prime-to-$S$ part of each $D_i$ divides $m$. In the valuation estimate take $Y=Y_{i-1}$, which is admissible since $K_i<2D_{i-1}$. Summing over $S$ gives an effective constant $B_S\ge2$ such that
$$
Y_i\le B_S Y_{i-1}\big[1+\log(2+v/L)\big]^2.
$$
In particular $Y_k\le L\{B_S[1+\log(2+v/L)]^2\}^{k}$.

The [real logarithm estimate for $S$](OddCofactorGrowth.md#extracting-a-simple-prime-outside-the-path) gives $a\ll_S L\log(4+C'_S(a+v)/L)$. Its hypotheses follow from $0<\log[b^v/(A2^a)]<2^{-a}$, by using fixed bases $b$ and all $p\in S$, and distinguishing the final base $2m$ with coefficient $-1$. The finite range of $b$ and $2^a<b^v$ give $a\ll v$. Hence, with $x=v/L$,
$$
a/L\ll_S\log(2+x).
$$
On the other hand $b^v<A(2^a+1)$ gives $v\log b<\log A+(a+1)\log2$. Combining with the upper bounds for $a$ and $Y_k$ yields
$$
x\ll_S \{B_S[1+\log(2+x)]^2\}^k+\log(2+x).
$$
Set $y=\log(2+x)$. Taking logarithms gives $y\le C'_S k+2k\log(1+y)$ after increasing $C'_S$. Using $1+y\le(1+k)(1+y/k)$ and $2\log(1+t)\le t/2+O(1)$ gives $y\ll_S k\log(1+k)$. Since $L\asymp_S\log(2m)$ this proves the theorem. The real estimate uses the normalized coefficient parameter in Theorem 2.1 of [Y. Bugeaud, Moscow J. Comb. Number Theory 9 (2020)](https://msp.org/cnt/2020/9-4/moscow-v9-n4-s.pdf).

For the prime-size consequence, if $m>1$ and $P$ is its largest prime, squarefreeness gives $\log m\le\sum_{p\le P}\log p<4P\log2$ by the central binomial coefficient bound. For the length consequence use $2^{h+2}\le A$ through the binary valuations of the quotients: more precisely $h+2\le v_2(A)\le a$. Hence $\log(h+3)=O(\log(2+a))$. The length bound alone is compatible with an unbounded $a$.
