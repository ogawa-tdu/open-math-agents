# Growing odd cofactor mass on the unit-donor path

Assume the large regular Fermat branch with exterior weight $H=2$, $z=2^a+1$ prime, and $g=v_z(n)$. We use the established facts that $g\ge a$ is a power of two, $g\le2^{a-30}$, and all direct simple roots of the seed row are $1\bmod 2g$. Their distinct-prime product is $(z^g+1)/2$. A donor $p$ has label $k_p=v_z(p+1)>0$. A topmost unit donor has $k_p=1$ and only nondonors as strict ancestors. [Root and supply results](H2ReturnCheckpoint_ja.md)

**Paper theorem.** Suppose the actual direct roots are $u,v$ and $u$ is a donor. There is a topmost unit donor $Q$ strictly below $v$. In the path $Q=x_0,x_1,\ldots,x_h=v$ use the full even quotients $c_i=(x_i+1)/x_{i-1}$, including all factors in the parent row other than the selected child. If $C=\prod_{i=1}^h c_i$ and $B=v_2(C)$, then
$$
\frac{C}{2^B}>g.
$$
Thus an arbitrarily long run of binary multipliers alone cannot account for this path. Its strict ancestors have zero seed label, so every odd factor on these edges comes from $3967,w$ or an actual simple sibling. The estimate is on their product and permits repeated powers and multiple siblings.

**Proof.** The product $2uv=z^g+1$ and $u\equiv-1\bmod z^{k_u}$ give $2v\equiv-1\bmod z^{k_u}$, since $k_u\le g-2$. In particular $v$ is a nondonor. The [topmost unit donor theorem](SeedAntichainParity.md) locates a unit $Q$. It is strictly below a root and cannot have $u$ as a positive ancestor, hence it is below $v$.

More generally take a donor $Q$ below $v$ with label $l$ and put $m=\min(k_u,l)$. Define $D_0=1$ and $D_i=c_iD_{i-1}+1$, and put $D=D_h$. The genuine path recurrence gives $v+D=C(Q+1)$ and $3\le D<2C$. Combining the two congruences for $v$ shows that the positive odd integer
$$
j=(2D-1)/z^m
$$
is integral. Write $b=v_2(Q+1)$ and $S=\min(2^{B+b},2g)$. Both entries are powers of two. Since $v\equiv1\bmod S$ we have $D\equiv-1\bmod S$; also $z\equiv1\bmod 2S$ since $4g\mid 2^a$. Hence $j\equiv-3\bmod 2S$. We have $S\ge4$ since $h\ge1$ and $b\ge1$. Positivity implies $j\ge 2S-3$. The path bound gives
$$
\frac{C}{2^B}>\frac{(2S-3)z^m}{2^{B+2}}.
$$

For the topmost unit donor, $m=1$ and $b\ge2$ by the actual single-donor binary cost. If $S=2^{B+b}$ then $(2S-3)/2^{B+2}\ge13/8$ since $B\ge1$. In particular $C/2^B>z>g$. If $S=2g$, then $B\le a-2$: the $h$ ancestor rows cost exactly $B$, while the distinct rows of $Q$ and the seed cost at least two and one, respectively, out of the global budget $a+1$. Thus $z/2^B>4$ and $C/2^B>4g-3>g$. This proves the claim.

At the same topmost unit donor the argument extends to a **unique nondonating direct root** $v$ with any number $r$ of other direct roots. In the seed-row product the other roots are all $-1\bmod z$, so $2v\equiv(-1)^r\bmod z$. Use $j=(2D+(-1)^r)/z$ instead. If $r$ is even then $j\equiv-1\bmod 2S$ and the lower bound $j\ge2S-3$ still holds. For this sign also $jz=2D+1<4C$ because the integer $D<2C$. This includes a solitary direct root. Multiple nondonating roots leave their product in the residue; the estimate for a single path has not been established in that case.

The two-direct-root ownership theorem concerns $\gcd(u+1,v+1)$. This estimate concerns the odd part of all full multipliers between $Q$ and $v$. The compulsory odd mass can still be distributed among repeated primes and simple siblings without exceeding the known budgets; a uniform bound for $a$ remains open.
