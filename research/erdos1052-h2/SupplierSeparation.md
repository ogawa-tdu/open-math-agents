# Two different growing primes at the minimal zero-edge terminal

Assume the regular mixed Fermat branch, external supply $H=2$, actual terminal $R=3967$, $d=3968$ and zero simple-to-simple edges ($r=q$). Let $a=v_2(n)$ and $e=v_R(n)$. Suppose $f=v_w(n)$ is even. This is the parity condition on the mixed family. All limiting statements below run along a hypothetical sequence of such candidates with $a\to\infty$.

**Paper theorem.** The first side cofactor $c_0=(r+1)/z$ has a simple prime factor $P$ outside the seed tree and the selected path with $P/e\to\infty$. There is a distinct simple prime $Q$ in the same exterior region with
$$
 v_R(Q+1)\ge\frac{e}{2(a+1)},\qquad Q\nmid r+1,\qquad Q\gg_R e\log e .
$$
In contrast every divisor $p$ of $c_0$ satisfies $R\nmid p+1$. One may additionally remove any prescribed finite set of primes in both assertions.

The fixed-correction theorem gives $e/a\to\infty$. Thus $3968zc_0=R^e+3969$ implies $\log c_0=e\log R-o(e)$. For a fixed finite prime set $S$ containing all possible repeated bases other than $z$, the [fixed-shift valuation bounds](OddCofactorGrowth.md) give $\log(c_0)_S=O_S(\log(2e))$, where $(c_0)_S$ is the part supported on $S$. The seed does not divide $A$ when $H=2$. The remaining factors of $c_0$ are distinct simple primes in the exterior. Their product has logarithm asymptotic to $e\log R$. The [sieve for simple primes](SparsePrimitivePrimes.md) gives the assertion for the largest such $P$. The norm obstruction at $d=3968$ shows $R\nmid p+1$ for each divisor of $r+1$, since every such divisor is a quadratic residue modulo $R$ and $-1$ is a nonresidue. [Fixed correction](MovingCorrection.md) · [Lean norm theorem](H2TerminalNorm.lean)

The [global supply identity](OffPathSuppliers.md) gives $e=\sum v_R(s+1)$ over simple $s$. The seed row supplies no $R$, and its complete simple forest contributes only $O_R(a)$ when $H=2$, uniformly in the seed exponent. The sole selected vertex $r$ supplies no $R$ since $R^e+3969=3968(r+1)$ and $R\nmid3969$. Removing any fixed finite set of suppliers costs $O_S(1)$. Thus exterior simple suppliers still contribute $E=e-O_{S,R}(a)\sim e$. The same norm obstruction gives $Q\nmid r+1$ for every such supplier. [Seed forest cancellation](SeedNondonors.md)

Every simple row is even and the entire binary budget is $a+1$, so there are at most $a+1$ simple primes. Discard the remaining suppliers with $v_R(s+1)<e/[2(a+1)]$. This discards at most $e/2$ units of supply. For all sufficiently large $a$, the suppliers left contribute $E'\ge e/3$. In particular a *single* exterior prime supplies unboundedly many copies of $R$ on any such sequence, even after excluding all prime factors of $r+1$ and a fixed finite set. Let $Q$ be the largest prime among these high-multiplicity suppliers. The total of their valuations is bounded by
$$
 E'\le \sum_{j=1}^{\lfloor\log_R(Q+1)\rfloor}\pi(Q;R^j,-1)
 \ll_R Q/\log Q.
$$
For $R^j\le\sqrt Q$ sum the Brun–Titchmarsh bound $4Q/(\varphi(R^j)\log Q)$ over the geometric series of inverse totients. For larger moduli count the positive multiples of $R^j$ up to $Q+1$. Their total count is $O_R(\sqrt Q)$. Since $E'\ge e/3$, this proves the bound for $Q$. [Brun–Titchmarsh inequality, Lemma 10.1](https://math.dartmouth.edu/~carlp/aks0328.pdf)

The side prime and the high-multiplicity supplier are distinct. The supplier can be a deeper descendant of the side prime. The numerical size of an individual simple prime does not give a growing lower bound for $v_2(p+1)$. A possible next target is a lower bound on the sum of these binary valuations over the descendants of all exterior suppliers. The exact partition in [ForestBalance.md](ForestBalance.md) provides the global budget for testing such a bound.

There is a local obstruction to charging binary cost at the supplier alone. For every integer $k\ge1$, Dirichlet's theorem gives arbitrarily large primes $q$ in the residue class $2R^k-1$ modulo $12R^{k+1}$. This is a reduced class since $R=3967\equiv1\pmod3$. Every such prime satisfies $v_R(q+1)=k$, $v_2(q+1)=1$ and $q\equiv1\pmod3$. One can also impose $q\equiv1\pmod s$ at any fixed finite set of additional primes $s\nmid 6R$ by the Chinese remainder theorem. These local examples do not assert that $q$ divides a candidate. A charge proportional to $k$ must use further information about neighboring rows. The progression without the optional extra congruences is [kernel-checked using Mathlib’s Dirichlet theorem](H2SupplierResidues.lean).

## A deeper supplier or a second large repeated exponent

Keep the same unbounded family. For every sufficiently large $a$, at least one of these two statements holds.

1. The other repeated prime satisfies $w^{2f}>R^e$. In particular $f>e\log R/(2\log 44089)$.
2. A genuine descendant $Q$ of a simple prime divisor of $c_0$ lies strictly below that prime, and satisfies $v_R(Q+1)\ge e/[6(a+1)]$ and $Q\gg_R e\log e$. This does not require a bound on the number of prime factors of $c_0$ or on its descendants' depth.

To see this, let $T_w$ be the full forest of simple descendants of the row $1+w^f$, including the simple prime factors of the row and any fixed simple primes reached by descent. Distinct simple primes have unique owners. A child of a simple vertex $p$ is an odd prime divisor of $p+1$ strictly smaller than $p$, which rules out cycles. Multiply the $w$ row and the rows $1+p$ for $p\in T_w$ and divide by $\prod_{p\in T_w}p$. Every simple prime cancels with its unique occurrence as a supplied prime. Consequently the remaining integer is
$$
 (1+w^f)\prod_{p\in T_w}(1+1/p)
 =2^{B}R^{E_w}w^{F}z^{G},
$$
where $E_w$ counts all $R$ supply from those rows. The $w$ row supplies no $R$ since $f$ is even. The product of $1+1/p$ over this subset of simple primes is at most 2 by unitary perfection. Therefore $E_w\log R\le f\log w+\log4$.

If alternative 1 fails, $E_w\le e/2+O_R(1)$. The seed forest supplies only $O_R(a)=o(e)$, the selected vertex supplies zero, and any fixed simple vertices contribute $O(1)$. By the [exact covering](H2ForestPartition.lean), the forest of simple prime factors of $A$ must then supply at least $e/3$ units for all sufficiently large $a$. The factor $3968=2^7\cdot31$ of $A$ contributes no nonfixed descendant since $31+1=32$. Every possible supplier in this forest is therefore below a divisor of $c_0$. Each root itself has zero supply by the norm obstruction. Discard suppliers contributing less than $e/[6(a+1)]$ each. At least $e/6$ units remain. Applying the same counting bound as above to the largest remaining supplier proves alternative 2. In particular, if $f=o(e)$ on a sequence, the high-multiplicity supplier must occur strictly below a side root for all sufficiently large terms.

Alternative 1 also forces unbounded multiplicity for the *other* repeated prime. On such terms $f\gg e$ and $f/a\to\infty$. The $w$ row cannot supply itself. The binary row is $z$, the seed row has no odd prime factor at most $44089$ in the large Fermat regime, and $R^e+1=3968r$ has no factor $w$. Thus all $f$ copies of $w$ come from simple rows. The full seed forest supplies $O(a)$ by its telescope. The sole selected row $r+1=(R^e+3969)/3968$ contributes only $O(\log(2e))$ copies, by the fixed-prime estimate used for $c_0$ above, uniformly over the finite set of $w$. Hence some simple prime outside the seed forest and the selected path supplies at least $f/[2(a+1)]$ copies of $w$ for all sufficiently large terms of this alternative. The role of this prime can overlap with that of an exterior $R$-supplier. 
