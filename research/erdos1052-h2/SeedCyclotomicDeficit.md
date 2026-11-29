# A deficit of two supply units per cyclotomic component

**Paper theorem.** Let $z\ge5$ be an odd prime with $z\equiv2\bmod3$, and write the positive even exponent $g=v_z(n)$ as $g=su$ with $s=2^{v_2(g)}\ge2$ and $u$ odd. In the complete simple-prime forest of $z^g+1$, let $G$ be the total supply $\sum_p v_z(p+1)$ from its simple vertices and $H=g-G$. Assume simple prime occurrences have unique owners and the actual forest satisfies the compatibility condition of [SeedForestContraction.lean](SeedForestContraction.lean). Then
$$
 H\ge 2\tau(u),
$$
where $\tau(u)$ counts the positive divisors of $u$. These hypotheses hold for the large regular mixed Fermat branch. The proof itself requires neither a Fermat representation of $z$ nor an upper bound on the degrees of the vertices or the height of the forest. In particular $H=2$ or $H=3$ forces $g$ to be a power of two. More generally the number of positive divisors of the odd part of $g$ cannot exceed $\lfloor H/2\rfloor$.

## The actual subforests

For $X=z^s$ use
$$
 X^u+1=\prod_{d\mid u}\Phi_{2d}(X).
$$
Indeed the roots of $T^u+1$ have order dividing $2u$ but not $u$, hence orders exactly $2d$ with $d\mid u$. Define $C_d=\Phi_{2d}(z^s)$ and $D_d=s\varphi(2d)=s\varphi(d)$. The degrees sum to $s u=g$. Each simple prime in the original root row occurs with multiplicity one, by the unitary product. It therefore divides a unique $C_d$, with exponent one there. Select its entire actual descendant tree for that component. Different components have disjoint subforests by uniqueness of the simple owner. All simple roots have now been assigned exactly once.

Write $V_d(Y)$ for the product of the actual tree expressions in this subforest, with value 1 if it is empty. Its degree $G_d$ counts all copies of $z$ supplied by these vertices. At every node the expression is $cY^k\prod_j V_j(Y)-1$ with actual cofactor $c\ge2$, so $V_d(z)$ is the product of the selected simple roots. There is a positive integral cofactor $d_0$ within each component such that $d_0 V_d(z)=C_d$. This formulation permits repeated prime factors outside the selected roots and the empty forest. The component $d=1$ is $z^s+1$, which is even. Its simple roots are odd, so its cofactor $d_0$ is at least two. Compatibility passes to each selected root and to products. Thus the existing theorem $\mathtt{outside\_two\_of\_value}$ applies to $d=1$ with exponent $s$ and gives $G_1\le s-2=D_1-2$. This step uses no count of the simple factors.

## A contraction retaining one extra unit

For every such forest expression $V$ and $z\ge1$ one has
$$
 V(z)\ge (V(1)+1)z^{\deg V}-1.
$$
The empty forest has equality. At a node apply the existing ordinary contraction $W(z)\ge W(1)z^{\deg W}$ to the child product $W$ before the subtraction of 1. At a join write $A=V_1(1)$, $B=V_2(1)$, $x=z^{\deg V_1}$, $y=z^{\deg V_2}$. All four are at least one. The two inductive bounds are nonnegative, and the difference between their product and $(AB+1)xy-1$ is
$$
 (A-1)x(y-1)+(B-1)y(x-1)+2(x-1)(y-1)\ge0 .
$$
For every positive integral $d_0$ this implies
$$
 d_0 V(z)\ge (d_0V(1)+1)z^{\deg V}-1
$$
because the spare term is $(d_0-1)(z^{\deg V}-1)\ge0$.

## Size and residue of the other components

Fix $d\mid u$ with $d>1$. Set $D=D_d$ and $C=C_d$. Here $D\ge4$ and is even. To see $\Phi_{2d}(1)=1$, evaluate the factorization of $T^d+1$ at 1 and remove $\Phi_2(1)=2$. All the remaining factors $\Phi_{2e}(1)$, $e\mid d$ and $e>1$, are positive integers: their nonreal primitive roots come in conjugate pairs. Their product is one. It follows that
$$
 C\equiv1\pmod{z-1},
$$
since $z^s\equiv1\bmod(z-1)$.

The Möbius product for $n_0=2d$ gives
$$
 \frac{\Phi_{n_0}(X)}{X^{\varphi(n_0)}}=
 \prod_{j\mid n_0}(1-X^{-j})^{\mu(n_0/j)}.
$$
The numerator factors are at most one. The product of the denominator factors is at least $1-\sum_{j\ge1}X^{-j}=1-1/(X-1)$, by the elementary finite-product inequality. Consequently
$$
 C\le z^D\left(1+\frac{1}{X-2}\right)
 < z^D+z^{D-1}-1.
$$
Indeed $X=z^s\ge z^2$, $X-2>2z$, and $z^{D-1}/2<z^{D-1}-1$.

If $G_d\ge D$, the strengthened contraction yields $C\ge2z^D-1$, a contradiction. If $G_d=D-1$, the same bound forces $d_0V_d(1)<z$. By the forest congruence $V_d(1)\equiv V_d(z)\bmod(z-1)$, its positive multiple $d_0V_d(1)$ is $1\bmod(z-1)$. The only possible value is one. Hence $d_0=1$, $V_d(1)=1$, and compatibility gives $\deg V_d$ even by $\mathtt{one\_degree\_even}$. But $D-1$ is odd. It follows that $G_d\le D_d-2$ for every noninitial component. Summing over the disjoint subforests proves the theorem.

## The direct root above a topmost unit donor

In the regular Fermat branch at $H=2$ this result changes the order condition on every odd prime $P\mid z^g+1$ to $\operatorname{ord}_P(z)=2g$: its order divides $2g$ and does not divide the power of two $g$. In particular the [topmost unit donor](SeedAntichainParity.md) has a strict direct ancestor $P$ dividing the first dyadic component $(z^g+1)/2$. This $P$ is a nondonor. Since $Q+1\ge4z$ for the unit donor $Q$ and $p-1\ge2(q-1)$ on every upward edge $q\to p$, its direct ancestor satisfies $P\ge8z-3$.

The cyclotomic argument and the assignment of the actual roots to components are paper proofs. The ordinary contraction, the forest congruence, the compatibility parity lemma and the first-component deficit used above are already implemented in Lean. The exponent $g$ can still be an arbitrarily large power of two under these conditions alone; the uniform upper bound for $a$ is open.

