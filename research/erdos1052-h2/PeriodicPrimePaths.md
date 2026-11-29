# An explicit uniform bound when boundedly many periodic prime paths cover the simple part

A run consists of distinct increasing simple odd primes $p_0,\ldots,p_{m-1}$ of the *same* H2 candidate with $p_{i+1}+1=c_i p_i$. Suppose its list of cofactors modulo $p_0$ is periodic with some period $1\le l\le L$ on the given finite segment: $c_{i+l}\equiv c_i\pmod{p_0}$ whenever both entries exist. A singleton also counts as a run. Neither the starting primes nor the cofactor values are fixed in advance.

**Paper theorem.** For fixed natural $M,L\ge1$, all H2 candidates whose simple odd primes can be covered by at most $M$ such runs have a common, explicit upper bound for $a=v_2(n)$. The theorem holds for all $H$ and does not require a Fermat seed. It uses the H2 hypothesis of at most four repeated odd primes. In particular, arbitrary lengths of constant-cofactor segments are allowed.

**A bound on one run.** If there is an edge, no $c_i$ is divisible by $p_0$. The first row already contributes one copy of $p_0$ to the product equal to $2n$; an extra copy anywhere contradicts simplicity. If at least $l$ edges exist, a full period acts by a permutation $F$ of the residues modulo $p_0$, since each map $x\mapsto c_i x-1$ is invertible. The orbit of 0 returns to 0 at some $j$ with $1\le j\le p_0$. If $m>lp_0$, the $jl$-th vertex exists and is divisible by $p_0$, yet is a strictly larger prime. Thus $m\le Lp_0$. The finite-period step is formalized in [H2RunPeriod.lean](H2RunPeriod.lean).

**Bounding the least remaining prime power.** Write all distinct row powers $x=p^{v_p(n)}$ in increasing order $x_1,\ldots,x_N$. For a proper prefix of length $i$, set $B_i=\prod_{t\le i}x_t$, $V_i=\prod_{t\le i}(1+1/x_t)$ and $y=x_{i+1}$, with both empty products equal to 1. Unitary perfection gives $V_i<2$. The denominator of $V_i$ divides $B_i$, so
$$
 \log(2/V_i)\ge (2-V_i)/2\ge1/(2B_i).
$$
The terms of a run that are at least $y$ have reciprocal sum at most $2/(y-1)\le4/y$, by doubling of $p_i-1$. Along with the at most five other rows (four repeated odd primes and 2), summing the logarithms of the remaining factors gives
$$
 \log(2/V_i)\le(4M+5)/y .
$$
Put $C=8M+10$. Then $x_{i+1}\le C B_i\le C^{2^i}$ by induction from $B_0=1$. This estimate depends only on the position in the sorted list.

**Removing the dependence on the number of rows.** Regard each run and each exceptional singleton as one batch. Sort their minima. Set $J=M+5$, $N_0=0$, $N_{j+1}=N_j+L C^{2^{N_j}}$. If the first $j$ batches together contain at most $N_j$ distinct entries, the minimum of the next batch has sorted position at most $N_j+1$. Every earlier entry must occur in an earlier batch. Hence this batch contributes at most $L C^{2^{N_j}}$ entries by the single-run bound. The argument permits intersections between batches. Consequently $N\le N_J$ and
$$
 2^a\le C^{2^{N_J}}.
$$
This eliminates a possible unbounded family with a bounded periodic covering. The unrestricted forest can keep introducing branches or nonperiodic cofactor strings, for which the theorem supplies no fixed $M,L$.
