# Linear bounds for the terminal cofactor

**Verification.** The factor bound and the dichotomy at an actual $R$ terminal are kernel-checked. The full $w$ dichotomy below is a paper proof. [Factor bound](H2PrimeTerminal.lean) · [Actual $R$ terminal](H2RTerminalGap.lean)

The results below apply to the non-direct Fermat path in this package. They give necessary conditions for a candidate.

Let $a=v_2(n)$, $R=3967$, $e=v_R(n)$, and $f=v_w(n)$. The recorded path ends at a simple odd prime $r$, with terminal pair $(b,v)=(R,e)$ or $(w,f)$. Its exact terminal cofactor satisfies
$$
b^v+1=dr,\qquad d=\gcd(A,J),\qquad b^v>2^a.
$$
Here $d$ is even. In this branch $r\ge q$, $q+1=c_0z$, $c_0\ge4$, and $z\ge7756$, so $r>3968$. The last inequality will only be needed for the $R$ terminal.

## A factor bound

For any odd prime $p\mid v$, put $k=v/p$ and $B=b^k$. Then
$$
b^v+1=(B+1)Q,\qquad Q=B^{p-1}-B^{p-2}+\cdots-B+1\ge B+1 .
$$
Indeed $Q\ge B(B-1)+1\ge B+1$ for $B\ge 3$, by grouping the alternating terms in pairs. The prime $r$ divides at least one factor, so the other divides $d$. Therefore
$$
d\ge b^{v/p}+1.
$$

## Terminal at 3967

The H2 assumptions give $e\ge3$ odd and $31\nmid e$. Then one of the following holds.

1. $e$ is prime, $d=3968$, and $r=(3967^e+1)/3968$ is prime.
2. $d\ge3968(2e+1)>(3968/6)a$.

If $e$ is composite, take its least prime divisor $p$. Then $k=e/p\ge p\ge3$ and $e\le k^2$. For every $k\ge3$,
$$
3967^k>3968(2k^2+1).
$$
The inequality holds at $k=3$, and $2(k+1)^2+1<2(2k^2+1)$ for $k\ge3$. The factor bound proves the second alternative.

If $e=p$ is prime, write $3967^p+1=3968Q$ as above. Since $r>3968$, we have $r\mid Q$ and $d=3968(Q/r)$. For every prime $\ell\mid Q$, $\ell$ is odd and $3967^p\equiv-1\pmod\ell$. The order of $3967$ modulo $\ell$ is therefore either $2$ or $2p$. In the first case $3967\equiv-1\pmod\ell$, so the alternating sum gives $Q\equiv p\pmod\ell$. This forces $\ell=p\mid3968=2^7\cdot31$, contrary to $31\nmid e$. Thus $2p\mid\ell-1$. If $Q/r>1$, its prime factors are at least $2e+1$. If $Q/r=1$, the first alternative holds. Finally $3967<2^{12}$ and $3967^e>2^a$ imply $e>a/12$.

## Terminal at $w$

Assume $f$ is positive and even, $z\nmid w^f+1$, and the only repeated odd prime divisors of $n$ are $R,w,z$. The evenness of $f$ is a separate hypothesis here and is used throughout this section. All odd prime factors of $w^f+1$ occur once. Indeed the unitary identity makes this shift a divisor of $2n$, $w$ does not divide its own shift, $R\equiv3\pmod4$ cannot divide a square plus one, and $z$ is excluded. Also $w^f+1\equiv2\pmod4$.

Write $f=2^s m$, $m$ odd, $s\ge1$, and $B=w^{2^s}$. Unless one of the following two exact terminal shapes occurs, $d\ge2(2f+1)$.

1. $m=1$, $d=2$, and $r=(w^f+1)/2$.
2. $m=p$ is an odd prime, $d=B+1$, and $r=(B^p+1)/(B+1)$.

For $m=1$, every odd $\ell\mid w^f+1$ with $\ell$ prime has $\operatorname{ord}_\ell(w)=2f$. The order divides $2f$ and does not divide the power of two $f$. If $d\ne2$, the exact 2-adic valuation of the shift gives an odd prime $\ell\mid d$. Hence $d\ge2\ell\ge2(2f+1)$.

For composite $m$, choose its least prime divisor $p$. Now $k=f/p\ge p\ge3$ and $f\le k^2$. Since $w\ge15292$, the factor bound gives $d\ge w^k+1>4k^2+2\ge 2(2f+1)$. The strict estimate follows already from $32^3>4\cdot3^2+2$ and $4(k+1)^2+2<2(4k^2+2)$ for $k\ge3$.

For $m=p$ prime, set $Q=(B^p+1)/(B+1)>1$. For any prime $\ell\mid Q$ the order of $B$ modulo $\ell$ is $2$ or $2p$. The former would put $\ell$ in both $B+1$ and $Q$, contrary to squarefreeness of the odd part of the shift. Hence $\operatorname{ord}_\ell(B)=2p$, and $\operatorname{ord}_\ell(w)=2^{s+1}p=2f$ by the order formula for a power. All primes of $Q$ are at least $2f+1$. If $Q=r$, we obtain the second exact shape. Otherwise $Q$ has a prime factor in $d$. If $r\nmid Q$, then $Q\mid d$. If $r\mid Q$, then $Q/r>1$ divides $d$. Since $d$ is even, $d\ge2(2f+1)$.

On the large-cofactor alternative, $d>4a/16$ whenever $w\le44089<2^{16}$, since $w^f>2^a$. This strengthens to $d>4a/15$ when $w<2^{15}$. The exact shapes still require primality of the displayed $r$. A uniform upper bound on $a$ remains open.
