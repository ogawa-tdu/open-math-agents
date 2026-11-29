# How large a direct factor must carry odd supply?

Assume the large regular mixed Fermat case of [the preceding checkpoint](H2ReturnCheckpoint_ja.md): the repeated odd primes are $R=3967,w,z$, the seven prescribed primes are simple, $z=2^a+1$ is prime, $a=v_2(n)\ge65536$, and the exterior supply is exactly $H=2$. Write $g=v_z(n)$. In this case $g$ is a power of two, $a\mid g$, $2g\mid z-1$, and the actual simple-prime forest of the seed row has total label $g-2$. All odd prime factors of $z^g+1$ are simple, their product is $(z^g+1)/2$, and every such prime has order $2g$ for the base $z$. The proofs below require no additional screen on $w$. They are paper proofs.

For a direct prime $P$ write $T_P$ for its whole tree. At every simple vertex $p$ keep the actual even integer $c_p$ left after removing from $p+1$ all its simple children and all $k_p=v_z(p+1)$ copies of $z$. Thus $c_p=2^{b_p}R^{e_p}w^{f_p}$. Write $K_P=\sum_{p\in T_P} k_p$, $C_P=\prod_{p\in T_P} c_p$. Call a tree *flat* if all its $c_p=2$. Its vertices can have arbitrarily many children.

**Theorems.** Flat direct trees together carry at most $g/2-2$ units of supply. At least $g/2$ units are in direct trees with some $c_p>2$. In addition there is a direct prime $P$, in whose tree some $k_p$ is odd, such that
$$
 P\mid z^g+1,\qquad
 P>\frac{g^{g/2}}{4^a}\ \ge\ (g/16)^{g/2}.
$$
The odd label occurs strictly below this root. Indeed every direct root is $1\bmod4$ and has binary cost one. At a positive donor, neither 3 nor 5 can be a child because their owners are 5 and 19. Its other simple children and both $R,w$ are $1\bmod3$. Reduction of its row modulo 3 therefore gives $b_p+k_p\equiv1\bmod2$, which excludes an odd label at a direct root. The proof does not identify this large root with the root above any particular unit donor.

## An order-dependent bound on an actual tree

For each direct prime form $V_p(X)=c_p X^{k_p}\prod_q V_q(X)-1$ recursively, with $q$ ranging over its children. Then $V_P(z)=P$, $\deg V_P=K_P$, $1\le V_P(1)\le C_P$, and $P\ge V_P(1)z^{K_P}$ by [forest contraction](SeedForestContraction.lean). The leading coefficient is positive and at most $C_P$. For positive degree it is obtained by multiplication at that node; at a degree-zero node subtraction of one only decreases the constant.

Let $d\mid g$ be positive and divide all labels in this tree. Write $V_P(X)=T(X^d)$, of degree $K_P/d$ in the new variable. For any complex $y$ with $|y|\ge1$, induction using the reverse triangle inequality gives $|T(y)|\ge T(1)\ge1$. Every complex root $\beta$ of $T$ therefore has $|\beta|<1$. Since $z^d\bmod P$ is a common root of $T(Y)$ and $Y^{g/d}+1$, $P$ divides their integer resultant (reduce the Sylvester determinant modulo $P$). This resultant is nonzero since its two polynomials have no common complex root. For degree zero it has absolute value $T^{g/d}$. For positive degree, the product formula gives
$$
 P\le |\operatorname{Res}(Y^{g/d}+1,T)|
 =\operatorname{lc}(T)^{g/d}\prod_\beta |1+\beta^{g/d}|
 \le C_P^{g/d}2^{K_P/d}.
$$
The last expression also bounds $P$ in degree zero. In particular
$$
 (ad-1)K_P+d\log_2 V_P(1)\le g\log_2 C_P.
$$
The inequality is strict if $K_P>0$, since $z>2^a$. Thus the price of labels divisible by $d$ can be charged to the actual binary and repeated-prime factors retained in that same tree.

## The flat trees account for less than half

The condition $V_P(1)=1$ is equivalent to flatness, by the recursion with all factors positive. In this case $V_p(1)=1$ throughout and all labels in the tree are even. Indeed every such $p\equiv1\bmod(z-1)$ is larger than 5, hence $1\bmod3$ by the classification. All its simple children have this same property, so $p+1=2z^{k_p}\prod q$ forces $k_p$ even.

Let $N$ count vertices in the flat trees and $K$ count their supply. The tree inequality with $d=2$ gives $(2a-1)K\le gN$, because a flat tree has $C_P=2^{|T_P|}$. Each vertex costs one binary unit. The total budget is $a+1$; already the distinct rows of $z,R,w$ outside these trees cost at least three units. Thus $N\le a-2$ and $K<g/2$. Since $K$ and $g/2$ are even, $K\le g/2-2$.

## Finding a large root that contains an odd label

Let $m$ count the direct trees containing any odd label, and let $J$ be their total supply. The [unit-donor theorem](SeedAntichainParity.md) gives $m\ge1$. Each such tree is nonflat. Since $2g\mid z-1$ and $P\equiv1\bmod 2g$, its contracted value $V_P(1)\equiv P\equiv1\bmod 2g$ is at least $2g+1$. The product of the $C_P$ over these $m$ trees is therefore at least $(2g+1)^m$.

Across the entire forest write $C=\prod_P C_P$. Cancelling every simple child exactly once yields
$$
 C=\frac{z^2}{2}(1+z^{-g})\prod_{p\text{ in the forest}}(1+1/p)<2^{2a}.
$$
Indeed $31$ has owner $R$ since $31\mid R+1$ and $v_R(n)$ is odd. Hence the product of abundancies over the seed forest is at most $2/(1+1/31)=31/16$. The remaining slack suffices because $(31/32)(1+2^{-a})^2(1+z^{-g})\le(31/32)(257/256)^3<1$.

Every remaining tree has only even labels, including those with no supply. Apply the tree inequality with $d=2$ to their total $g-2-J$ and use the product bound. It gives
$$
 (2a-1)(g-2-J)<g\bigl(2a-m\log_2(2g+1)\bigr),
$$
and consequently
$$
 \frac{J}{m}>
 \frac{g}{2a-1}\left(\log_2(2g+1)-\frac1m\right)-\frac2m
 >\frac{g\log_2 g}{2a-1}-2 .
$$
Choose one of the $m$ roots with $K_P\ge J/m$. Then $P\ge z^{K_P}>2^{aK_P}>g^{g/2}/4^a$. Finally $g\ge a$ gives the stated simpler bound.

In the case $g=a$ the bound reads $\log_2 P>(a/2)(\log_2 a-4)$. The seed row has logarithm of order $ag$, so the estimate leaves room for such a divisor. A uniform bound for $a$ is still open.

The contraction at $1$ is available in Lean. The resultant inequality, the sum over flat trees, and the lower bound on this odd-label root have not been checked in Lean. [Independent finite checks of the polynomial arithmetic](check_seed_resultants.py)
