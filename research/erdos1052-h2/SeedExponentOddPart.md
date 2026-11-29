# The odd part of the seed exponent costs at least two units per prime factor

Let $z$ be a distinguished repeated odd prime of an H2 candidate. Assume $z\ge5$, $z\equiv2\pmod3$, and $g=v_z(n)\ge2$ is even. Take the complete forest of the simple odd prime divisors of $z^g+1$ and all of their simple descendants. For a vertex $p$ its label is $k_p=v_z(p+1)$. Write $H$ for the total $z$-valuation supplied by rows outside these simple vertices, including the two-adic row when it supplies $z$. Thus the total internal label sum is $g-H$.

**Paper theorem.** Put $g=s u$ with $s=2^{v_2(g)}$ and $u$ odd. If $\Omega(u)$ counts prime factors with multiplicity, with $\Omega(1)=0$, then
$$
 H\ \ge\ 2+2\Omega(u).
$$
In particular, at $H=2$ or $H=3$ the seed exponent $g$ must be a power of two. The proof needs no upper bound for individual labels, tree depth, the number of donors, or $g/a$. The Fermat form $z=2^a+1$ is needed only for the last large-seed specialization below.

## A partition of the actual prime forest

Factor $u=\ell_1\cdots\ell_h$ into odd primes allowing repetitions. Set $m_0=s$ and $m_i=\ell_i m_{i-1}$. The row $z^g+1$ is the product of
$$
 B_0=z^s+1,\qquad
 B_i=\frac{z^{m_i}+1}{z^{m_{i-1}}+1}\quad (1\le i\le h).
$$
For $m=m_{i-1}$ and $\ell=\ell_i$, the expression $B_i$ is the alternating integer polynomial
$$
 (z^m)^{\ell-1}-(z^m)^{\ell-2}+\cdots-z^m+1.
$$
Thus $1<B_i<z^{t_i}$, where $t_i=m_i-m_{i-1}=m(\ell-1)$, and $B_i\equiv1\pmod{z-1}$. The strict upper inequality follows also from $z^{m\ell}+1<(z^m+1)z^{m(\ell-1)}$.

A simple odd prime $p$ in the full row occurs there with exponent exactly one, since the product of all rows is $2n$. Thus $p$ divides precisely one of the integer factors $B_i$. Call $F_i$ the forest consisting of the entire actual subtrees at these roots. If two full simple subtrees of different roots met, the shared simple vertex would have two paths to the seed row, contrary to unique ownership and strict decrease along simple children. In particular
$$
 \sum_{i=0}^h \deg F_i=g-H,\qquad
 B_i=d_i F_i(z),\quad d_i\in\mathbb Z_{\ge1}.
$$
Here $F_i(x)$ denotes the shifted-row forest value, defined by multiplication at a forest union and $c x^{k_p}\prod F_{\rm child}(x)-1$ at a vertex. The integer $d_i$ comprises all factors of $B_i$ other than its simple odd roots. The cofactor $d_0$ is even since $B_0$ is even and its simple roots are odd. Distinct $B_i$ may share factors at a repeated prime. The construction uses only the uniqueness of the *simple* roots. The empty forest has value 1 and degree 0. Each selected forest inherits compatibility from its complete rooted subtrees in the actual seed forest. [Actual row factorization](SeedForestActual.lean) · [Simple-prime ownership](SeedForestOwnership.lean) · [Distinct traversed vertices](H2SeedVisitsNodup.lean)

## The deficit in each factor

The existing compatible-forest theorem applied with $s$ in place of the row exponent gives $\deg F_0+2\le s$, since $d_0F_0(z)=z^s+1$, $d_0\ge2$ and $s\ge2$ is even. [Forest.outside_two_of_value](SeedForestContraction.lean)

For $i\ge1$ put $F=F_i$, $d=d_i$, $t=t_i$ and $e=\deg F$. Positivity and contraction give
$$
 z^e\le dF(1)z^e\le dF(z)=B_i<z^t .
$$
Hence $e<t$. Suppose that $e=t-1$. Then $1\le dF(1)<z$. Reduction of the forest value modulo $z-1$ yields
$$
 dF(1)\equiv dF(z)=B_i\equiv1\pmod{z-1}.
$$
The only possible integer in this range is 1, so $F(1)=1$. For a compatible forest at $z\equiv2\pmod3$, unit value at 1 forces its total degree to be even. Since $t=m(\ell-1)$ is even, this contradicts $e=t-1$. Consequently $\deg F_i+2\le t_i$. Summing with the first-factor inequality and using $s+\sum_{i=1}^h t_i=g$ proves the theorem. The contraction, congruence, and parity implications are existing kernel-checked lemmas named `Forest.contract`, `Forest.mod_contract`, and `Forest.one_degree_even`. [Lean statements](SeedForestContraction.lean)

## Direct primes when the exterior supply is two

In the large regular Fermat case, $z=2^a+1$ is prime, $a\ge65536$, and the mixed-family assumptions give $a\mid g$. At $H=2$, $g$ is a power of two and $g\ge a$. Every odd prime $p\mid z^g+1$ has
$$
 \operatorname{ord}_p(z)=2g .
$$
Indeed the order divides $2g$ and fails to divide $g$, since $z^g\equiv-1\pmod p$. As $g$ is a power of two, this determines the order. Therefore $2g\mid p-1$, so $p\ge2g+1>44089$. It exceeds the two fixed repeated odd bases, and $p\ne z$, hence it is a simple prime of the candidate. The class constraints give $p\equiv1\pmod3$, and $g$ is a power of two, so altogether $p\equiv1\pmod{6g}$. Also $(z^g+1)/2$ is now exactly the first dyadic component. Every direct non-supplying prime delivered by a bound for the whole row belongs to that component as well. For example the earlier dyadic nondonor theorem already supplies such a prime $>a^2/2$. [Exponent divisibility](FermatPrimeSeedGrowth.lean) · [Direct nondonor theorem](SeedNondonors.md)

**Verification status.** The complete partition argument and the inequality $H\ge2+2\Omega(u)$ above are paper proofs. The named Lean theorems verify the forest ingredients and ownership statements. This result does not bound the dyadic exponent $v_2(g)$ independently of $a$.
