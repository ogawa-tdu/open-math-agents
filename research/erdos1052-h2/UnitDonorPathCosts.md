# Binary cost on the path from a topmost unit donor

The results below are paper proofs. Assume the large regular Fermat branch at exterior supply $H=2$. Write $z=2^a+1$ for the prime seed, where $a\ge65536$, and $g=v_z(n)$. We use the established facts that $g\ge a$ is a power of two, the seed row is $z^g+1=2\prod_P P$ over its distinct direct simple roots, and each such root has $\operatorname{ord}_P(z)=2g$. Fix any topmost unit donor $Q$. Its row satisfies $v_z(Q+1)=1$ and $4\mid Q+1$. It lies strictly below its direct root $P$, and its strict ancestors have zero seed label. The sum of the binary costs $v_2(p+1)$ of all simple rows is at most $a+1$.

For a simple vertex $p$, use the actual row expression $V_p(X)=d_p X^{k_p}\prod_j V_j(X)-1$, with $k_p=v_z(p+1)$, all of its simple children $j$, and the even retained cofactor $d_p$. Thus $V_p(z)=p$. Call the subtree flat if all its $d_p$ equal 2. Equivalently its root has $V_p(1)=1$, by induction and positivity. The retained cofactor excludes the simple children. On a selected edge the full multiplier includes its simple siblings.

## What the other direct roots impose

At a flat node every local label is even. Indeed all its child subtrees have value 1 at 1, and compatibility gives residue 1 modulo 3 at $z$ for the node and each child. Reducing $p+1=2z^{k_p}\prod_j j$ modulo 3, using $z\equiv-1$, gives even $k_p$. This applies throughout a flat subtree by descent. Put $M=2(z^2-1)$. Every flat vertex satisfies $p\equiv1\pmod M$. Given this congruence for its children, it suffices that $z^{k_p}\equiv1\pmod{z^2-1}$, which follows from evenness, including $k_p=0$.

Since $8\mid g$, the sum $(z^g-1)/(z^2-1)$ has $g/2$ terms, each 1 modulo 4. Hence $(z^g+1)/2\equiv1\pmod M$. Cancelling the flat direct roots shows that the product $U$ of all nonflat direct roots satisfies

$$
U\equiv1\pmod{2(z^2-1)},\qquad U\ge 2z^2-1.
$$

The product is nonempty because $4\mid d_Q$. Also $v_2(M)=a+2$. If some nonflat direct root has $v_2(P-1)<a+2$, the least such valuation occurs an even number of times. Indeed, after reducing the product modulo $2^{t+1}$ at its least valuation $t\ge1$, each root attaining $t$ contributes $1+2^t$ and each other root contributes 1.

## A sole nonflat direct root and its actual path

Write $Q=x_0,x_1,\ldots,x_h=P$, with $h\ge1$ and $x_i+1=c_i x_{i-1}$ for the actual positive even multipliers. Put $C=\prod_{i=1}^h c_i$, $D_0=1$, $D_i=c_iD_{i-1}+1$, $D=D_h$, and $s=(Q+1)/z$. Then $P+D=Cs z$, and $4\mid s$. Moreover $3\le D<2C$, by dividing the recurrence by the prefix product and summing the resulting inverse products, each bounded by $2^{-i}$.

If $P$ is the only nonflat direct root then $P\equiv1\pmod M$. The integer $L=Cs-D-1$ is positive since $s\ge4$ and $D<2C$. From $P-1=Cs(z-1)+L$ and $4\mid Cs$, it follows that $4(z-1)\mid L$. Therefore $L\ge4(z-1)$, $Cs=L+D+1\ge4z$, and

$$
P=Cs(z-1)+L+1\ge4z^2-3.
$$

Write $t_i=v_2(x_i-1)$. We have $t_0=1$ and $t_h\ge a+2$. The rows of the $h$ distinct strict ancestors and the row of $Q$ give $h+2\le a+1$. Thus there is a first $i\ge1$ with $t_i>i+1$, and $t_{i-1}\le i$. If $4\mid c_i$, the parent has $t_i=1$. Otherwise $c_i=2u_i$ with $u_i$ odd. If $u_i=1$, then $t_i=1+t_{i-1}$. For $u_i>1$, use

$$
t_i=1+v_2\bigl(u_i(x_{i-1}-1)+(u_i-1)\bigr).
$$

When the two summands have unequal valuations, their sum has the smaller valuation. Consequently this first $i$ has a binary-cost-one row, an odd multiplier $u_i>1$, and the necessary equality $v_2(u_i-1)=t_{i-1}$. Its odd part cannot consist entirely of flat simple siblings, since their product is 1 modulo $2^{a+2}$ whereas $t_{i-1}\le h<a$. In the regular branch the strict ancestor is a nondonor, so $u_i$ consists of powers of the two other repeated primes $3967,w$ and the simple siblings. It follows that the local retained cofactor at this ancestor contains one of those repeated primes, or an off-path sibling has a nonflat subtree.

For **every** topmost unit donor $Q$, some vertex outside the whole subtree at $Q$ therefore has a retained cofactor exceeding 2. If a different direct root is nonflat, the conclusion holds in that root's tree. If there is only one nonflat direct root, the cost-one ancestor or its sibling subtree just found supplies such a vertex. Thus at least two distinct vertices of the seed forest have retained cofactors exceeding 2. The argument permits arbitrary branching and further large cofactors below $Q$.

## The order test on the correction term

For any such path, including when several direct roots are nonflat, $D$ is positive and odd, and $P\equiv-D\pmod z$ makes $(D,z)=1$. Quadratic reciprocity for the Jacobi symbol and $z\equiv1\pmod4$ give

$$
\left(\frac zD\right)=\left(\frac Dz\right)
=\left(\frac Pz\right)=\left(\frac zP\right).
$$

Here the replacement of $D$ by $-D$ uses $\left(\frac{-1}z\right)=1$. Euler's criterion and $\operatorname{ord}_P(z)=2g$ show that the common symbol equals $-1$ exactly when $v_2(P-1)=v_2(2g)$, and equals $+1$ when $v_2(P-1)>v_2(2g)$. In particular it equals $+1$ for a sole nonflat root under the established bound $g\le2^{a-30}$. This tests the correction term of a specified actual path. A bound on how often cancellations can occur, sufficient for a uniform upper bound on $a$, remains open.
