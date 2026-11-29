# The exponent of the classified repeated prime

Write $f=v_w(n)$, where $w$ is the repeated odd prime congruent to $1\pmod3$ distinct from $R=3967$. The third repeated prime $z$ is $2\pmod3$ and divides $2^a+1$. The [classification](Erdos1052_H2_FiniteStatement.lean) leaves exactly 125 possible values of $w$. This analysis uses the original mixed candidate assumptions only. In particular the identity $z=2^a+1$, a bound on the exterior supply, and the existence of a selected path are unnecessary.

**Result.** $8\mid f$. Hence every odd prime $p\mid 1+w^f$ satisfies $p\equiv1\pmod{16}$. Indeed, writing $f=8k$, the element $w^k$ modulo $p$ has eighth power $-1$, hence multiplicative order 16. Every simple prime occurring in this row therefore has $v_2(p+1)=1$.

For $s=v_2(f)$, the odd quotient $f/2^s$ shows that $w^{2^s}+1$ divides the actual $w$ row. Check $s=0,1,2$. Starting from that divisor, follow an odd prime factor $p$. If $p$ is simple, continue with the exact row $p+1$. Along the chain, an odd prime factor belongs to $n$, a simple prime has one owner and exponent one in the global product, and the classified simple primes below $30582$ lie in the explicit short list. A prime $p>5$ with $p\equiv2\pmod3$ cannot be simple, since its row would supply 3, whose unique owner is 5. The proof makes no descent through $2,R,w$ or a possible exceptional $z$. In checking the latter one may use $z\ge15292$ and $32\mid z-1$, since $16\mid a$ and $2^a=-1\pmod z$.

[The independent Python checker](check_mixed_exponent.py) verifies the following first obstructions. The outcome can depend on the order chosen for a row's factors. Each classification or divisibility contradiction is sufficient on its own. Factorizations proposed by SymPy are checked by integer multiplication and recursive Lucas primality certificates.

| $s$ | Forbidden small prime | Two owners | Square in a row | Residue modulo 3 | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 0 | 57 | 57 | 11 | 0 | 0 |
| 1 | 112 | 8 | 4 | 1 | 0 |
| 2 | 97 | 12 | 1 | 15 | 0 |

The [Lean theorem and progression corollary](H2MixedExponentEight.lean) cover all 375 rows. The [soundness proof](H2MixedExponentDescent.lean) follows one obstruction chain per row. The 197 prime labels, up to 1,357,341,123,804,288,481, are certified by [Lucas’ criterion](H2ExponentCertificates.lean) using [checked integer arithmetic](H2ExponentArithmetic.lean). The prime-power and progression conclusions use only the usual three Lean/Mathlib axioms.

On an actual $w$-terminal path, $dr=1+w^f$ with odd prime $r$ and $d=\gcd(A,J)$. Thus $r\equiv1\pmod{16}$ and $d\equiv2\pmod{32}$. In detail the odd part of the row is $1\bmod16$, and $v_2(1+w^f)=1$. Dividing by $r$ preserves the odd part's residue. This gives a restriction on the actual cofactor and correction even when their individual prime supports vary. [Lean specialization](H2WTerminalResidue.lean)

The direct proof of $2\mid f$ uses a separate small witness table. [Lean parity proof](H2MixedExponentParity.lean)

A fixed odd prime can divide $w^{2^s}+1$ for at most one $s$, since the order of $w$ modulo that prime is exactly $2^{s+1}$. A finite list of forbidden prime divisors at the initial row can therefore only eliminate finitely many $s$. A further restriction valid for arbitrarily large $s$ would need additional input, such as structure in the descendant rows.
