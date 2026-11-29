# An explicit gap below half the binary exponent on every actual path

Let $a\ge16$ be even and let $P>3$ be an odd prime divisor of $2^a+1$. In its true simple forest choose any vertex $r$, possibly $P$, and write $h=v_2(r+1)$. The statement uses only the actual path of prime rows; it admits arbitrary branching, arbitrary odd supply, and any other terminals. In particular no assumption that $a/16$ is prime or that $P$ is the sole terminal is needed. All bounds below are paper proofs.

**Theorem.** Setting $k=a/2-h$, one has the uniform bound
$$
 k\ \ge\ \sqrt{(a+2)/2}-3 .
$$
We first show $h\le a/2$ and give a bound on individual ancestor multipliers. With the nonnegative integer $L=a-2h$, the latter gives
$$
 h\ \le\ 2L^2+7L+7 .
$$
Consequently $a\le4L^2+15L+14$, or equivalently
$$
 h\le \frac a2-\frac{\sqrt{16a+1}-15}{16}.
$$
The saving below the half-budget therefore tends to infinity at least on the scale $\sqrt a$, uniformly in the candidate and the selected path.

Number the ancestor multipliers $c_1,\ldots,c_t$ from bottom to top, absorbing the siblings at each step. They are all even positive integers, at least two, and each step sends $x$ to $c_i x-1$. Put $A_0=1,J_0=0$, $A_i=c_i A_{i-1}$, $J_i=c_iJ_{i-1}+1$. Thus $0\le J_i<A_i$ and $J_i/A_i$ is increasing. With $A=A_t,\ J=J_t,\ T=2^h,\ E=(r+1)/T$ (odd), the path gives
$$
 P=Ar-J=KT-C,\qquad K=AE,\qquad C=A+J<2K .
$$
We have $r\le P\le2^a+1$, hence $h\le a$. Since $P\mid2^a+1$, the positive integer $K+C2^{a-h}$ is divisible by $P$. Comparing it with $P=KT-C$ gives $2^h<3+2^{a-h+1}$. If $h\ge a/2+1$, the right side is at most $3+2^{a/2}<2^{a/2+1}$, a contradiction.

Set $b=2^L$, $D=(2^a+1)/P$, an odd positive integer. Then $D(KT-C)=bT^2+1$. Consequently $\ell=(CD+1)/T=KD-bT$ is a positive integer and
$$
 C=(\ell T-1)/D,\qquad K=(bT+\ell)/D.
$$
If $T\le4b+3$, then $h\le L+3$ and the theorem follows. Otherwise $C<2K$ gives $(\ell-2b)(T-2)<4b+1$, so $\ell\le2b$. In particular $v_2(K)=v_2(\ell)\le L+1$, since $D$ is odd and $v_2(bT)>v_2(\ell)$. Every ancestor consumes at least one power of two, so $t\le v_2(A)=v_2(K)\le L+1$.

For every actual prefix define the integer
$$
 H_i=(E\ell-b)A_i-bJ_i .
$$
At the last vertex,
$$
 H_t=\ell K-bC=(\ell^2+b)/D>0 .
$$
Since $J_i/A_i\le J/A$, all $H_i>0$. The recurrence $H_i=c_iH_{i-1}-b$ gives $H_{i-1}\le(H_i+b)/2$. Backward induction bounds every $H_i$ above by $\max(b,H_t)\le5b^2$. Also $D\le\ell^2+b\le5b^2$. Hence every multiplier $c_i=(H_i+b)/H_{i-1}$ is at most $6b^2$, and $A\le(6b^2)^{L+1}$. Finally $T=(CD+1)/\ell\le 2AD+1\le11b^2(6b^2)^{L+1}$. Taking binary logarithms and using $\log_2 11<4$ and $\log_2 6<3$ proves $h\le2L^2+7L+7$.

**Sharper bound by the denominators of the prefixes.** Write $b=2^{2k}$ and assume again $T>4b+3$, the complementary case giving $h\le2k+3$ immediately. Put $s=v_2(\ell)\le2k+1$ and $b'=b/\gcd(b,E\ell)=2^w$ with $w=\max(0,2k-s)$. Every one of the at most $s$ multipliers is even. Put $x_i=1+J_i/A_i=1+\sum_{j=1}^i 1/A_j$ and $d_i=E\ell/b-x_i$. These differences are all positive. Indeed their smallest value equals
$$
 \Delta=d_t=E\left(\frac{\ell}{b}-\frac C K\right)
      =\frac{E(\ell^2+b)}{b(bT+\ell)} .
$$
Since $C<2A$, $E<2K/C=2(bT+\ell)/(\ell T-1)\le4b$. Hence $\Delta\le20b/T$. Each $A_i d_i$ has denominator dividing $b'$, so $A_i d_i\ge1/b'$. At every nonterminal prefix the tail of its sum is at most $2/(A_i c_{i+1})$, giving
$$
 \frac1{b'} \ \le\ A_i d_i\ \le\ A_i\Delta+\frac2{c_{i+1}} .
$$
If $T>40bb'(4b')^s$, inductively $A_i\le(4b')^i$ and $A_i\Delta<1/(2b')$ for every $i$. Indeed the displayed bound gives $c_{i+1}\le4b'$, starting with $A_0=1$. At the last prefix this contradicts $A_t d_t=A_t\Delta\ge1/b'$. Therefore
$$
 h\le\log_2(40)+2k+w+(w+2)s .
$$
If $s\le2k$, the integer expression after the logarithm is $4k+(2k+1)s-s^2\le k^2+5k$ for integer $s$. If $s=2k+1$, it is $6k+2$. Since $\log_2 40<6$, both cases give $h\le k^2+5k+8$. The same holds when $T\le4b+3$. Therefore $a=2h+2k\le2(k+3)^2-2$, proving the theorem.

This bound controls each individual valuation below the binary root. A growing number of small valuations remains compatible with the total budget $a+1$, so the theorem alone gives no upper bound on $a$.
