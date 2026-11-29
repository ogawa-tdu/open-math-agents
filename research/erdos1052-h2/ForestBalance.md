# Partition of the simple primes and their exact binary cost

Use the two actual bases $b,c$ as in [the exterior prime bound](AllPathExteriorGrowth.md), where $b$ supplies the selected endpoint and $c$ is the unused repeated base. Write $V$ for the path vertex set including $q$ and $r$, $T_z$ for the seed tree, and $K=\{3,5,7,19,31,223,607\}$. For a natural number $X$, let $F(X)$ be the union of all simple descendants (including each root) of all simple prime divisors of $X$, with $K$ removed from the union. Let $I=T_z\setminus K$.

Every simple prime outside $K$ belongs to exactly one of the four sets
$$
V,\qquad I,\qquad F(A),\qquad F(1+c^{v_c(n)}).
$$
The path primes exceed $607$ since $q+1\ge4z$. The last forest is disjoint from the other three by the [unused-row ownership lemma](H2UnusedRow.lean). For the covering, take a simple prime $s$ outside both the seed tree and $K$. Ascend through its actual simple parents until the first divisor of $1+b^{v_b(n)}$ or $1+c^{v_c(n)}$ is reached. Such a prime is reached since the simple parents strictly increase in a finite set and $1+2^a=z$. In the second case $s$ belongs to the unused-row forest. In the first case the path row identity implies that a simple prime divisor of any selected row belongs to $V$ or divides $A$. Pull this classification back down the ascending chain: as soon as it leaves $V$, it does so through a prime divisor of $A$. This puts $s$ in $V$ or $F(A)$. [Cover in Lean](H2ForestPartition.lean)

Put $W(X)=\sum_{p\in X}v_2(p+1)$, $g=v_c(n)$ and $g_z=v_z(n)$. Counting all rows of the unitary perfect product gives the exact equality
$$
a+1=23+v_2(A)+v_2(1+c^g)+v_2(1+z^{g_z})+W(I)+W(F(A))+W(F(1+c^g)).
$$
[Lean verification of the exact identity](H2ForestBalance.lean)

The row at 2 is odd, $W(K)=23$, and the binary valuations of the selected rows at $b$ and $V$ add to $v_2(A)$ by their product identity. The row at $z$ has binary valuation one because $z\equiv1\pmod4$. As a paper corollary, if $H=2$ and each vertex of $T_z$ supplies at most two copies of $z$, the earlier bound $2W(I)\ge g_z-2\ge a-2$ yields
$$
2v_2(A)+2v_2(1+c^g)+2W(F(A))+2W(F(1+c^g))+44\le a.
$$
The unused row itself and every nonfixed simple descendant are charged. This identity still permits a large individual prime with a small binary cost. [Seed contribution](H2JointForestBudget.lean)

## Including two compulsory primes from the upstream tree

For $a\ge20$ the earlier upstream lemma `force_both` gives $v_{7933}(n)=v_{8191}(n)=1$ for actual H2 candidates in this mixed family. Its other assumptions are the H2 support, cap, small-prime assumptions, $3967\in S$, $2\le |S|$ and the witness $z\equiv2\pmod3$. They follow from the H2 statement and the mixed classification. This use of the upstream lemma is a paper combination with the checked partition. [Upstream lemma, exact revision](https://github.com/lefttosolve2/open-math-agents/blob/73b98935a8219c67d12c9c0ae56a047022af0d18/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.lean#L1574)

Put $K'=K\cup\{7933,8191\}$. These two primes have shifts $7934=2\cdot3967$ and $8192=2^{13}$. Both lie below $z$ in the indicated Fermat regime and below every selected vertex. Thus $W(K')=37$. Each new prime supplies zero copies of $z$. Replacing $K$ everywhere by $K'$ in the counting argument yields the same exact identity with $23$ replaced by $37$ and the corresponding two removed from the forest sums. For $H=2$ and a seed tree in which each vertex contributes at most two copies of $z$, the inequality becomes
$$
2v_2(A)+2v_2(1+c^g)+2W(F(A)\setminus K')+
2W(F(1+c^g)\setminus K')+72\le a.
$$
Indeed the remaining seed vertices supply at least $g_z-2\ge a-2$ units and each supplies at most twice its binary cost. This adjustment charges each compulsory prime exactly once.
