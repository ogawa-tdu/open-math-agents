# Where the opposite tree first branches into donor-bearing subtrees

Use the positive split leaf hypotheses of [TwoRootAllocation.md](TwoRootAllocation.md): \(P+1=2b^i z^k\), \(k>0\), \(2PV=z^g+1\), and the other retained base \(c\) divides \(V+1\). The tree rooted at \(V\) has \(K=g-2-k\) units of supply. Keep the vertices having a donor either at themselves or among their descendants, absorbing all discarded constant subtrees into their parents' even multipliers. Starting at \(V\), follow the unique active child until the first vertex with at least two active children. Let \(S\) be the sum of all seed labels on this path, **including that of the branching vertex**. If no branching vertex exists, use the whole active chain, with \(S=K\).

**Paper theorem with an external finite computation.** Such a branching vertex must exist. Its ancestral supply satisfies the following sharper bounds, with \(t=\log_2 a\) as in the classification:

| Direct leaf cofactor | Bound on \(S\) |
|---|---:|
| \(b=3967,\ i=a/64\) | 10 |
| \(b=3967,\ i=a/32\) | 4 |
| All other positive split leaves | 2 |

The bound measures seed supply down to the first branch. Zero-label vertices between donors can increase the edge distance, so a bound on that distance does not follow here.

## Coefficients above the first branch

Let \(F(X)\) be the root polynomial at \(V\). All its exponents \(0,\ldots,k-1\) actually occur by [the unrestricted coefficient bound](SplitLeafOtherTree.md). Put \(v=\min(k,S)\). At degrees strictly below \(S\), only the subtractions on the common path contribute: every term from below the first branch is multiplied by \(X^S\). If there is no branch the final leading term also starts at \(S\). Thus all exponents strictly below \(v\) occur as prefix sums on this path. In particular the first \(v-1\) positive labels are one whenever \(v\ge1\).

For \(v\le2\) the bound on \(\min(k,S)\) already holds. Suppose \(v\ge3\). Write \(-B_j=[X^j]F\) for \(0\le j<v\). The \(B_j\) are positive. Let \(A_j\) be the product of the path multipliers up to and including the \(j\)-th unit donor, with \(A_0=1\). At level \(j\), before the next positive label, let \(E_j\) be the product of the intervening zero-label multipliers, or one if there are none. The sum \(d_j\) of their prefix products includes the empty and full prefixes, with the empty string giving 1. Its first summand is one, the others even, and \(d_j<2E_j\). The subtraction at the following positive vertex contributes the full prefix. Hence \(B_j=A_j d_j\) and \(A_{j+1}=A_j E_j M_{j+1}\) whenever \(j+1<v\), where \(M_{j+1}\) is the multiplier of the next unit donor.

The sum of these \(B_j\) is less than \(C_V\), the product of actual retained cofactors in the \(V\)-tree. Indeed the terms concerned are distinct products of strict prefixes of a multiplier string with entries at least two. Their sum is less than the whole product through the next positive node. That product is at most \(C_V\), because an absorbed constant tree has value at most its own cofactor product. In particular this estimate does not require subtrees below the first branch to be chains.

At level zero \(D=B_0=d_0\). Here \(2D-1\) is a positive multiple of \(z\), since \(2V+1\equiv0\bmod z\). The root \(V\) is a nondonor and its multiplier contains \(c\), so \(D\equiv1\bmod c\). The quotient \((2D-1)/z\) is \(1\bmod4\) and cannot be 1 since \(c\nmid z-1\). Consequently \(E_0>D/2>5z/4\).

## Consecutive base-\(z\) digits on the common path

The [two consecutive carry argument](SplitLeafChainLabel.md) applies at every \(j+1<v\). To display its dependence on the upper path, write
\[
C_j=\frac{2\sum_{l=0}^{j}B_l z^l-1}{z^{j+1}}\quad(0\le j<v).
\]
These are positive odd integers because \(2F(z)+1\equiv0\bmod z^k\), and \(C_j<2C_V/z\). They satisfy \(zC_j=2B_j+C_{j-1}\) for \(j>0\). At \(1\le j\) with \(j+1<v\) elimination gives
\[
z(d_j C_{j+1}-E_j M_{j+1}d_{j+1}C_j)
=d_j C_j-E_j M_{j+1}d_{j+1} C_{j-1}.
\]
The right side is odd, hence its absolute value is at least \(z\). It is the difference of two positive integers, each strictly below \(4 C_V E_jM_{j+1}E_{j+1}/z\). Thus the block \(E_jM_{j+1}E_{j+1}>z^2/(4C_V)>b^i/2\), using \(2b^i C_V<z^2\).

Use the odd indices \(1,3,\ldots\) with \(j+1<v\). Their \(r=\lfloor(v-1)/2\rfloor\) disjoint blocks avoid \(E_0\). All multiply to at most \(C_V/E_0\), since every absorbed side subtree is disjoint. Combining the estimates gives
\[
(b^i)^{r+1}<\frac{2^{a+r+1}}{5}<2^{a+r}.
\]
For \(b=3967\), put \(e=128i/a\). The three alternatives \(e=2,\ e=4,\ e\ge6\) give \(\log_2(b^i)>11ea/128\). The displayed inequality rules out \(r\ge5,\ r\ge2,\ r\ge1\), respectively (it suffices to test the smallest disallowed \(r\)). For \(b=15391,\ i=a/16\) it rules out \(r\ge1\) as well. This proves the tabulated bounds on \(\min(k,S)\).

## Excluding the short leaf labels

The [full small-label sieve](check_split_leaf_chain.py) excludes every positive even \(k\le10\). A shorter independent [arithmetic check](check_split_leaf_early_branch.py) tests just the shape-specific caps in the table, covering 85 exact tuples. In the latter check the opposite allocation first requires \(N+P\equiv0\bmod c\), \(N=(z^g+1)/2\); this is just \(P(V+1)=N+P\). The first-return cycles for \(2^{2^t},b^i\bmod c\) and \(g\bmod (c-1)\) leave only four hits:

| \(b\) | \(c\) | \(g/a\) | \(m=i2^{L_b}/g\) | \(k\) | \(t\) class | Obstruction |
|---:|---:|---:|---:|---:|---|---|
| 3967 | 15391 | 1 | 8 | 2 | \(53\bmod108\) | \(31\mid V+1\) |
| 3967 | 15619 | 1 | 10 | 2 | \(179\bmod612\) | \(7\mid V+1\) |
| 3967 | 18121 | 1 | 2 | 4 | \(0\bmod60\) | \(7\mid V+1\) |
| 15391 | 3967 | 1 | 2 | 2 | \(586\bmod660\) | \(7\mid P\) |

Here \(L_b=v_2(b^2-1)-1\). The witness residues repeat over each listed class. The first three violate the unique owners of 31 and 7 (the \(3967\) and \(223\) rows respectively); the last violates primality of \(P>7\). In every case the leaf label \(k\) exceeds its shape-specific cap, so the bound on \(\min(k,S)\) is a bound on \(S\). A tree without a donor-bearing branch would have \(S=g-2-k>k\), since \(k<2\sqrt g\) and \(g\ge65536\). This proves the existence of the asserted branch.

These deductions describe the two-root positive-leaf subfamily; further branching below this vertex remains possible. They give no common bound on \(a\) over all H2 candidates.
