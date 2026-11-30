# The exceptional valuation in the binary row

Write $a=v_2(n)=2^tm$ with $m$ odd, $B=2^{2^t}$, and $F_t=B+1$. Under the H2 candidate hypotheses, for $t\ge2$ the exceptional prime $z$ divides $F_t$ and is two modulo three. Then
$$
 z\nmid m,\qquad v_z(2^a+1)=v_z(F_t).
$$
The first statement rules out an odd multiplier divisible by $z$ at any multiplicity. In particular, the case $z^2\mid m$ is also covered. [Candidate theorem](FermatLayerCuts.lean)

Suppose $z\mid m$. Since $m/z$ is odd, $B^z+1\mid B^m+1\mid 2n$. Set $D=(B^z+1)/(B+1)$. Lifting the exponent at the odd prime $z$ gives $v_z(D)=1$. Also $D$ is odd. Modulo three and five, $B$ is one, hence $2D\equiv2$ in both moduli. In particular $D\equiv1\pmod3$ and $5\nmid D$. The only prime two modulo three allowed in $D$ is $z$. The [square criterion](../PairModThree.lean) now gives a contradiction: $z^2\nmid D$ but the divisor $z$ is two modulo three. Applying the same valuation formula to $B^m+1$ gives the asserted equality.

## An exact balance in the fixed layer

For $t=4$ one has $F_4=z=65537$. In the [merged fixed-seed reduction, PR 92981](https://github.com/lefttosolve2/open-math-agents/pull/92981), above $a=64$ the repeated odd primes are $3967,w,65537$, the five possibilities for $w$ appear below, and $128\mid g$ where $g=v_{65537}(n)$. Let $S_1(n)$ denote the odd primes of exponent one. The balance is
$$
 \sum_{p\in S_1(n)}v_{65537}(p+1)=g-1,\qquad
 \sum_{p\in S_1(n)}v_{65537}(p+1)\ge127 .
$$
The formal balance takes the named repeated support and the five-base list as hypotheses. Only the numerical corollary uses the upstream divisibility of $g$. The general binary theorem above uses the full candidate hypotheses directly.

For each $w$, let $d$ be the first power of two with $w^d\equiv-1\pmod z$. The last column gives the nonzero residue of $(w^d+1)/z$ modulo $z$.

| Base $w$ | Exponent $d$ | Residue |
| ---: | ---: | ---: |
| 20809 | 32768 | 34175 |
| 21031 | 16384 | 28594 |
| 22531 | 32768 | 43638 |
| 23011 | 256 | 11089 |
| 24391 | 32768 | 12789 |

If $z$ divided $w^f+1$, the multiplicative order $2d$ would force $f$ to be an odd multiple of $d$. Thus $w^d+1\mid w^f+1$. Put $U=(w^d+1)/2$. In all five cases $w^d\equiv1\pmod{60}$, so $U\equiv1\pmod{30}$. The modular checks give $z\mid U$ and $z^2\nmid U$. The square criterion therefore rules out $U\mid2n$. This excludes the entire row as a source for every such $f$. No factorization of $w^d+1$ is needed.

The $3967$ row supplies zero as well: its exponent is odd, whereas every exponent giving minus one modulo $65537$ is an odd multiple of $32768$. The row at $65537$ itself contributes zero, and the binary row contributes one. Taking the valuation of the unitary product proves the displayed balance. The lower bound counts multiplicities; the number of distinct supplying primes and their individual valuations remain to be controlled to obtain an upper bound on $m$.
