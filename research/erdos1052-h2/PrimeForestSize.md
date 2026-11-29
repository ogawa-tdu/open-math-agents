# Counting actual simple primes by their terminal descendants

A simple prime here is an odd prime of exponent one in a candidate. For each such prime $p$, take as children all simple prime divisors of $p+1$. In this note the graph is the complete graph on the actual simple primes. A simple prime can have at most one simple parent, by its exponent in the unitary product. Every edge from a child $q$ to its simple parent $p$ satisfies
$$
 p+1=cq,\qquad c\ge2,\qquad p-1\ge2(q-1).
$$
In particular every descending path terminates. All results of this note are paper proofs.

## Uniform counting in one candidate

Suppose the allowed prime factors at a leaf are drawn from a set of at most $s$ primes, including 2. A leaf is a simple prime with no simple children; its shifted value has only allowed factors. For $X\ge3$ the number of simple primes at most $X$ is at most
$$
 (1+\log_2(X+1))^{s+1}.
$$
Indeed any vertex at most $X$ is an ancestor of some leaf at most $X$, possibly itself. Each leaf has at most $1+\log_2(X+1)$ ancestors up to $X$, counting itself, because it has at most one parent and the shifted distance from 1 at least doubles. Each leaf is determined by the prime exponents of its successor $\ell+1$, each between 0 and $\log_2(X+1)$. Multiplying the bounds proves the assertion; overlapping sets of ancestors only improve it. It suffices that the leaf hypothesis hold for leaves at most $X$. The estimate also applies within a collection of complete descending subtrees.

In the classified mixed case the possible bases at a leaf are $2,3967,w,z$. If $X+1<z$, three bases suffice. The possible values of the primes have no influence on the counting constant. For example, summing over the dyadic intervals above $X$ gives, uniformly over candidates, a reciprocal tail $O((1+\log X)^5/X)$ for all their simple primes in the mixed case.

## Consequences for actual primes in the seed and exterior

For a squarefree product $U$ of actual simple primes with largest divisor $P\ge3$ and $P+1<z$, the preceding result gives
$$
 \log_2 U\le (1+\log_2(P+1))^4\log_2 P .
$$
In the Fermat case $z=2^a+1$, it follows that if $\log_2 U\ge c a$ with a fixed $c>0$, then $\log P\gg_c a^{1/5}$ as $a\to\infty$. If $P+1\ge z$, the conclusion already follows from $P\ge 2^a$. Removing finitely many prescribed primes from $U$ changes its logarithm by a fixed additive constant.

* In the regular exterior-weight-two branch, take $U=mD$, the product of the simple primes in the actual path cofactor $A$ and in the unused repeated-base row. It is squarefree, its primes are outside the path and the seed forest, and $\log_2 U>2^{-83}a-49/2$. Thus at *every* path length one of those exterior primes is at least $\exp(c_1 a^{1/5})$ for some absolute $c_1>0$ and all sufficiently large $a$. [Exact lower bound and disjointness](AllPathExteriorGrowth.md)
* In the large mixed Fermat branch, independently of $H$, the product $U$ of the directly seeded nonsuppliers in the first dyadic component satisfies $2U\ge z^2-1$. The same argument gives a directly seeded simple prime $P$ with $z\nmid P+1$ and $P\ge\exp(c_2 a^{1/5})$. [Dyadic component and product bound](SeedNondonors.md)

These estimates do not turn the size of a prime into a cost proportional to its logarithm. In particular $v_2(p+1)=1$ remains possible for arbitrarily large primes.
