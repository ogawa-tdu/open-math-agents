# Logarithmic contribution of all direct roots described by a single binary parameter

Fix $R=3967,W=22531,Z=65537$. Let $a=16q$ with $q$ an odd prime, $N=2^{16q}+1$, and let $T$ be the simple prime factors of $N$ in a genuine candidate. Then $\prod_{P\in T}P=M_q=N/Z$ and $\operatorname{ord}_P(2)=32q$. Indeed the odd part of the order divides the prime $q$, and the other possible order, 32, gives only $Z$, which occurs exactly once in $N$.

**Theorem (paper).** Let $\mathcal F$ be any fixed finite family of nonconstant integer polynomials. Collect all $P\in T$ with $P=F(2^t)$ for some $F\in\mathcal F$ and some integer $t\ge0$. Their product satisfies
\[
 \log\prod_{P\ {\rm collected}}P
 \ll_{\mathcal F}\sqrt q+\frac{q}{\operatorname{ord}_q(2)}
 \ll_{\mathcal F}\frac{q}{\log(2q)} .
\]
The complementary direct primes therefore have total logarithm $16q\log2-O_{\mathcal F}(q/\log(2q))$. The number of instances or roots representable by each polynomial need not be fixed.

This remains true for rational-coefficient polynomials, with a single type of exception. For $d\ge1$, $w\in\mathbb Z$, the polynomial $(2^wX^d+1)/65537$ can represent the entire primitive quotient $M_q$ when prime and $dt+w=16q$. Remove that representation from the count if it occurs. The constants are effective.

**Proof.** For one polynomial $F(X)=\sum_{k=0}^d c_k X^k/L$, clear its denominators with $L>0$ and $c_k\in\mathbb Z$, and write $C=\sum|c_k|$. If $P=F(2^t)>0$, the odd prime $P$ divides both $N$ and $\sum_k c_k2^{kt}$.

Suppose first $N\nmid LP$. Use the construction of [the sparse-divisor estimate](sparse_binary_divisors.md), here approximating just the one variable $t$: for an integer $b\ge2$ with $b<q$, take $1\le h\le b$ and $l\ge0$ with $v=ht-ql$ satisfying $|v|\le q/b$. At the exponents $kt$ the construction takes $l_k=kl$ and $v_k=kv$. The proof there only uses $ht_j=ql_j+v_j$, the spread of the $v_j$, $\gcd(h,q)=1$, and $N\nmid LP$. It does not require the individual $v_j$ to be the least residues. It gives
\[
 \log_2 P\le 16h\log_2 C+16d|v|\le16b\log_2 C+16dq/b .
\]
Taking $b=\lceil\sqrt q\rceil$ proves $\log P\ll_F\sqrt q$. The leading-term estimate for $F(2^t)$ at infinity then gives $t\ll_F\sqrt q$ (negative leading coefficient permits only bounded $t$).

Because $32q\mid P-1$, every such $t$ also satisfies $\sum c_k(2^t)^k-L\equiv0\bmod q$. Outside finitely many primes this is a nonzero polynomial over $\mathbb F_q$. Thus the permissible $t$ occur in at most $d$ classes modulo $\operatorname{ord}_q(2)$. In the range just established this gives $O_F(1+\sqrt q/\operatorname{ord}_q(2))$ values of $t$, each yielding at most one prime. Summing $\log P\ll_F\sqrt q$ and using $2^{\operatorname{ord}_q(2)}-1\ge q$ proves the asserted bound in this case.

If $N\mid LP$, then $N/P\mid L$. For all sufficiently large $q$, any simple prime factor of $N$ is bigger than $32q>L$, and $Z$ occurs once. Consequently the fixed divisor $Z$ is the entire cofactor $N/P$, and $P=M_q$. In particular this case never occurs for integer $F$ with $L=1$. For rational $F$, size comparison in $ZF(2^t)=2^{16q}+1$ bounds the integer $w=16q-dt$ in terms of $F$ alone. Fix $w$ in this finite list. Then $2^t$ is a root of the fixed polynomial $ZF(X)-2^wX^d-1$, leaving only finitely many effectively bounded $t$ unless this polynomial vanishes identically. This proves the explicit exception. The conclusion also extends to a fixed list of rational functions: after polynomial division, the polynomial part at integers has a fixed coefficient denominator and the proper remainder tends to zero at infinity. Infinitely many integer values at $2^t$ force the remainder to vanish identically.

**Actual tree application.** Every vertex satisfies $p=c\prod p'-1$ using all its simple children. In a fixed tree template with fixed odd parts of the cofactors and dyadic valuations $h_v+d_vt$ with fixed nonnegative slopes $d_v$, the root has polynomial form $F(2^t)$ with coefficients having only dyadic denominators. Such a polynomial cannot be the displayed exception. The template may also have unary pieces with fixed pure dyadic coefficient $2^h$ and length an affine function of $t$ of nonnegative slope. Accumulating a run introduces the geometric denominator $2^h-1$. Whenever $Z\mid2^h-1$ its length cannot be unbounded: modulo $Z$ every next output is the previous one minus 1, and none of these simple primes is $Z$. Its length is then at most $Z-1$, allowing finitely many expansions. The other possible run denominators are prime to $Z$, so the exception is still impossible. Each unary piece in this assertion has fixed length or fixed coefficient, so its actual expression really is a polynomial in $2^t$.

Almost all logarithmic mass of the primitive roots in any unbounded sequence must lie outside *every fixed finite catalogue* of these singly parametrized forms. This is a restriction on actual terminal values. Such a catalogue has not been shown to cover any positive fraction of the logarithmic mass, and the prime-parameter branch remains open. No new Lean check is asserted.

