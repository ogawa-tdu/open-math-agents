# Positive seed labels on a direct leaf in the split case

Assume the hypotheses and use the notation of the [two-root allocation theorem](TwoRootAllocation.md). In particular $P+1=2b^i z^k$, $k>0$ is even, the opposite root $V$ satisfies $c\mid V+1$, and $PV=N=(z^g+1)/2$. Write $s=g/a$, $i=ms2^{t-L_b}$, $t=\log_2 a\ge16$. The allocation theorem leaves 48 parameter choices with $b=3967$ (eight for each $w$) and one choice with $b=15391,c=3967$. This note gives a further finite congruence test; all 49 shapes have some classes left after it.

For example, in the shape $w=18121$, $b=3967$, $g=a$, $i=a/64$, it is necessary that
$$
t\equiv42\pmod{60},\qquad k\equiv3762\pmod{18120}.
$$
Only 24 residues for $k$ modulo 761040 pass the stated test, and all reduce to the displayed residue. This is conditional on the actual leaf. Satisfying either congruence does not produce a factor of the seed.

## The congruences tested

Put $L=5040$. For every odd prime $p$ with $p-1\mid L$, neither $P$ nor $V+1$ is divisible by $p$. First, $P\ge 2g+1>5041$. Second, $p\le5041$ is different from the three repeated odd primes (in particular $3966\nmid5040$). The [classified small simple support](H2MixedExponentDescent.lean) below 30582 consists only of possible primes in $\{3,5,7,19,31,223,607,7933,8191,16381,19423\}$. The condition $p-1\mid L$ leaves only $3,5,7,19,31$ on this list. Their unique owners are $5,19,223,607,3967$ respectively, all different from $V\ge2g+1$. Now $P(V+1)=N+P$. Consequently modulo each such $p$ a possible exponent must pass both tests
$$
2b^i z^k-1\ne0,\qquad N+2b^i z^k-1\ne0.
$$
The full row gives one more congruence, this time modulo the opposite allocated base $c$:
$$
2b^i z^k\equiv1-N\pmod c.
$$
For a fixed $t$, solve the last congruence as a discrete logarithm. If there is a solution, write it as $k\equiv r\pmod d$ with $d=\operatorname{ord}_c(z)$. A surviving even residue $k_0\bmod L$ from the small primes is compatible exactly when $\gcd(d,L)\mid k_0-r$. In every actual branch the seed is a unit modulo these smaller primes.

For each odd prime modulus $p$ in the test the initial power $2^{16-L_b}$ already contains the full binary divisor of $p-1$. Afterwards the exponents modulo $p-1$ repeat with period the order of 2 modulo the odd part of $p-1$. In particular the grid over $L$ repeats after 12 steps. Direct enumeration over the simultaneous period for the grid and $c$ exhausts all $t\ge16$; the integer $s$ and $m$ are held fixed. For the displayed example the joint period is 60. At the surviving index, direct enumeration gives $k\equiv742\pmod{3020}$ modulo the opposite base. Combining this with the grid gives the 24 residues above.

The [standard-library verifier](check_split_positive_leaves.py) prints the period, number of surviving index classes, and first surviving index for each of the 49 choices. It independently replays the discrete logarithm in the displayed example by checking every exponent modulo $c-1$. This is a paper reduction and external finite computation.
