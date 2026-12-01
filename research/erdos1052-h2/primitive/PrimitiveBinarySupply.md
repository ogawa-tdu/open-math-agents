# A tree with maximal multiplicative order must carry deep binary supply

This note treats the fixed child of [PR #92981](https://github.com/lefttosolve2/open-math-agents/pull/92981) with repeated odd primes 3967, 21031 and 65537. It refines the two-row dichotomy of [BinaryDeepSupply.md](../BinaryDeepSupply.md). The proof below is on paper with an integer certificate. The full H2 bound of [PR #55857](https://github.com/lefttosolve2/open-math-agents/pull/55857) remains open in this work.

Let $a=v_2(n)=16m$ with $m$ odd, and put $z=65537$. A binary root is a simple prime $q$ dividing $2^a+1$. Its children, recursively, are the simple odd prime divisors of a vertex's successor $p+1$. A simple prime occurs to exponent one in $n$. The trees are disjoint by the unitary-perfect identity. Write $d(q)$ for the sum of $v_2(p+1)$ over **proper descendants** of $q$. Mark a tree if some vertex, possibly its root, supplies $z$ in its successor. As in the cited note, if the exterior supply is $H$, the separate factor $2^a+1$ uses one unit of $z$; there are at most $H-1$ marked trees.

**Proposition.** Assume $H$ is 94 or 104, and that the sum of $d(q)$ over the marked trees is at least $a/8$. There exists a marked root $q$ with $\operatorname{ord}_q(2)=2a$ and

- $d(q)>a/1108$ if $H=94$,
- $d(q)>a/1445$ if $H=104$.

In particular the common lower bound $d(q)>a/1500$ holds. For this root, $q$ divides $\Phi_{2a}(2)$, $12a\mid q-1$, and $q>2^{d(q)}$. The hypothesis on the marked trees is one side of the earlier dichotomy. It is a condition on their aggregate **deep** contribution.

## Proof

1. Write $\operatorname{ord}_q(2)=2b$. Since $2^a=-1\pmod q$, $j=a/b$ is an odd positive integer and divides $m$. For $j>1$, assign the root to a single prime $p\mid j$, for example the least such prime. Then $a/p=b(j/p)$ is an odd multiple of $b$ and $q\mid2^{a/p}+1$. Every root with $j=1$ has the desired order.

2. Fix one assigned prime $p$. Let $r\ge1$ be the number of roots in its group, $Q$ their product, and $V$ the union of their entire trees. We have $Q\mid2^{a/p}+1$. All roots have $v_2(q+1)=1$ since $32\mid\operatorname{ord}_q(2)$. Put $D=\sum_q d(q)$ in this group. Cancelling the internal simple primes in the product of the successors gives
   $$
   2^{D+r}T=Q\prod_{u\in V}(1+1/u)<2Q
   $$
   for a positive odd integer $T$. The product of the abundance factors is less than 2 because the full product is 2 and includes the additional factor for the prime 2. Thus $2^D<Q\le 2^{a/p}+1$, whence $D\le a/p$. The full contribution of the group is charged only once to $p$. The same cancellation for a single tree gives $q>2^{d(q)}$.

3. Use the known exclusions of odd prime divisors of $m$ in the fixed branch. The companion verifier checks the numerical witnesses needed in the range used below. They use the known small simple-prime support, the fixed list of repeated primes and the uniqueness of a simple factor's supplier. Write $s=H-1$, and assume that every marked root of order $2a$ has $d(q)\le a/L$. Count each such root as one slot, and each nonempty group from step 2 as one slot. There are at most $s$ slots. Each slot accounts for at most $a/L$, except that a group with allowed prime $p<L$ may account for an additional $a(1/p-1/L)$. So the total marked deep contribution divided by $a$ is at most
   $$
   U(s,L)=\frac{s}{L}+\sum_{p<L\;\mathrm{allowed}}\left(\frac1p-\frac1L\right).
   $$
   Here “allowed” means every odd prime left after the indicated finite exclusions. Including extra primes only increases the bound. With the full relevant entries of the catalogue one obtains the following values. Comparisons with $1/8$ use exact rational arithmetic.

   | $s$ | $L$ | Primes in the sum | $U(s,L)$ rounded |
   |---:|---:|---:|---:|
   | 93 | 1108 | 53 | 0.124982246 |
   | 103 | 1445 | 69 | 0.124985557 |

   Each upper bound is strictly less than $1/8$. This contradicts the assumed supply and proves both strict inequalities.

4. For a root of order $2a$, the defining order implies $q\mid\Phi_{2a}(2)$. Also $32\mid q-1$ since $16\mid a$. Hence 2 is a quadratic residue modulo $q$, so its order divides $(q-1)/2$ and $4a\mid q-1$. The fixed-pair support gives $q\equiv1\pmod3$: the only possible odd primes of residue two are 5 and $z$, neither of which is a simple binary root. Since $3\nmid a$ by the index exclusion, $12a\mid q-1$ follows.

## Next case

The first case to test is when the order-$2a$ root itself supplies $z$. Here $z^2\mid q+1$. Indeed, $v_2(q+1)=1$, $q\equiv1\pmod3$, and the simple prime 5 has already been supplied by $19+1$. The binary root is distinct from 19. Every remaining odd prime factor of $q+1$ except $z$ is 1 modulo 3. Thus $v_z(q+1)$ is even. The size and order estimates apply to the whole tree below this root. Congruences alone have not excluded such trees, nor do they handle trees in which only a proper descendant supplies $z$.

Reproduce the two rational inequalities and their fixed-pair exclusion inputs with [check_primitive_supply.py](check_primitive_supply.py).
