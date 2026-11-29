# An actual direct leaf with one retained odd base

Assume the regular Fermat branch with exterior supply $H=2$, $z=2^a+1$ prime, $a=2^t$, $t\ge16$, and $g=v_z(n)$. Here $g$ is a power of two, $a\mid g$, and $2g\mid z-1$. Fix $R=3967$ and $w\in\{15391,15619,16651,17029,17839,18121\}$. Suppose the entire seed row has exactly two direct primes $P,V$, so $PV=N=(z^g+1)/2$. Both primes have order $2g$ for the base $z$. A leaf has no simple children.

**Theorem.** Suppose $P$ is a leaf with actual row $P+1=2b^i z^k$, $i\ge1$, $\{b,c\}=\{R,w\}$, and $c\mid V+1$. Then $k$ is positive and even. Write $s=g/a$ and $L_b=v_2(b^2-1)-1$. There is a positive even integer $m$ such that

$$
i=m g/2^{L_b}.
$$

For $b=R$ the remaining possibilities from the size and parity bounds are $(s,m)=(1,2),(1,4),(1,6),(1,8),(1,10),(2,2),(2,4),(4,2)$. For $b=w$ these bounds require $w=15391$, $s=1$, $m=2$, $i=a/16$. In particular, if $g\ge8a$, a split pair of direct roots with retained coefficients $2R^i,2w^j$ and positive exponents cannot have a leaf at either root.

For a pair of direct roots whose retained coefficients both exceed 2, this also describes the possible **zero-label** leaves without assuming in advance that their supports split. Any such leaf must retain both $R,w$, with $w$ also occurring in the opposite root. This requires one of the three exceptional index classes in [the direct-shift gcd result](TwoDirectOwners.md). Indeed an $R$-only leaf forces $w$ on the opposite root since $R$ cannot be shared. In the $w$-only case the size bound below leaves just $w=15391,17839$, neither of which can be shared. In each case the theorem rules out $k=0$.

## Using the cost of the other root

At a positive direct donor, $k$ is even by the [root parity relation](SeedRootSupply.md). For this particular leaf it also follows directly modulo 3 since $b\equiv1\pmod3$ and $z\equiv-1\pmod3$. As $P\equiv1\pmod{2g}$ and $z\equiv1\pmod{2g}$, the leaf equation gives $g\mid b^i-1$. For all seven choices $v_2(b-1)<16$, so $i$ is even. Lifting the exponent gives $v_2(b^i-1)=L_b+v_2(i)$, hence $m=i 2^{L_b}/g$ is integral. For $k>0$, $P\equiv-1\pmod z$, and quadratic reciprocity gives $(z/P)=(P/z)=(-1/z)=1$. The order $2g$ then divides $(P-1)/2$, so $4g\mid P-1$. Now $2g\mid b^i-1$ and $m$ is even.

For each tree let $K$ be the sum of its seed labels and $C$ the product of its actual retained coefficients. We use the [component resultant bound and total retained product](SeedRootSupply.md), namely $(a-1)K_V\le g\log_2 C_V$ and $C_P C_V<2^{2a}$. The two-root hypothesis gives $K_V=g-2-k$ and the leaf condition gives $C_P=2b^i$. Thus

$$
i\log_2 b < a+ (a-1)(k+2)/g .
$$

For $k>0$, the [direct donor packing bound](ExceptionalSeedLeaves.md) gives $a k(k+1)<2g\log_2(2b^i)<4ag$, so $k<2\sqrt g$. That last inequality holds also for $k=0$. Since $g\ge65536$, $2/\sqrt g+2/g<1/64$, and thus $i\log_2 b<65a/64$. In particular $M=ms$ satisfies $64 M\log_2 b<65\cdot 2^{L_b}$. The exact integer cutoffs are as follows.

| $b$ | $L_b$ | Largest $M$ allowed by the inequality |
|---:|---:|---:|
|3967|7|10|
|15391|5|2|
|15619|2|0|
|16651|2|0|
|17029|2|0|
|17839|4|1|
|18121|3|0|

For a proposed table entry $M_0$, the verification is $b^{64M_0}<2^{65\cdot 2^{L_b}}\le b^{64(M_0+1)}$. Intersecting these cutoffs with positive even $m$ gives the positive-label lists in the theorem.

## When the root can have children

Suppose a direct root has retained coefficient $2b^i$ and every child subtree is flat. All simple child primes are then $1\bmod 2(z^2-1)$ by the [flat-subtree congruence](UnitDonorPathCosts.md), including the empty product when there are no children. The calculation modulo $2g$ still gives $i\ge g/2^{L_b}$. Since the full retained product is less than $2^{2a}$, we have $i\log_2 b<2a$. Hence a strict descendant with retained coefficient exceeding 2 must occur as soon as $s\log_2 b\ge2^{L_b+1}$.

| Retained base $b$ | First dyadic $s=g/a$ forcing a nonflat child subtree |
|---:|---:|
|3967|32|
|15391|8|
|15619, 16651, 17029|1|
|17839|4|
|18121|2|

For $g\ge32a$ each of two split roots consequently has a nonflat strict descendant. These descendants occur in disjoint trees. The threshold for two nonempty child sets in the theorem, $g\ge8a$, uses the stronger exact leaf budget.

## The mixed zero-label leaf

Suppose both roots have retained coefficient greater than 2 and $P$ is a zero-label leaf. We proved above that its row must have the form $P+1=2R^i w^j$ with $i,j>0$, and the retained coefficient at $V$ must be $2w^f$ for some $f>0$. The [shared-shift table](TwoDirectOwners.md) requires $w=15619,16651,17029$ in one of its respective exceptional index classes. The preceding nonflat-subtree test applies at $V$ already for $s=1$ for every one of these bases. In particular $V$ has a strict nonflat descendant for every such mixed leaf.

Moreover $64\mid j$. Indeed $g\mid R^i w^j-1$. Modulo 8, $R\equiv7$ and the three bases $w$ are $3,3,5$ respectively. Their powers never give $7\bmod8$, so $i$ must be even, and then $j$ must also be even. Now $v_2(R^2-1)=8$ gives $R^i\equiv1\bmod256$. Since $256\mid g$, we have $w^j\equiv1\bmod256$. In all three cases $v_2(w^j-1)=2+v_2(j)$, proving the assertion.

For any such index put $d=v_w(N-1)$ and $D=\operatorname{ord}_w(2)$. If $d<64$, then necessarily $f=d$: indeed $P(V+1)=N-1+(P+1)$, with $v_w(P)=0$ and $v_w(P+1)=j\ge64$. By the shared-shift valuation formula this determines $f$ except possibly when both $D\mid t'$ and $w^{62}\mid t'$, where $t'=t$ for $15619,16651$ and $t'=t+1$ for $17029$. More explicitly $d=1$ if $D\nmid t'$, and $d=2+v_w(t')$ otherwise. The identity $f=v_w(V+1)$ uses the actual row factorization, since $w$ is a repeated base and is never one of the simple children.

The size of $d$ also locates the nonflat descendant. For $d<64$ write $S$ for the product of the immediate simple children at $V$. Its row gives $w^d S\equiv1\bmod g$, since $z\equiv1\bmod 2g$ and $V\equiv1\bmod 2g$. All three bases satisfy $v_2(w^d-1)\le2+v_2(d)\le7$. Inverting an odd residue modulo $g$ preserves the valuation of its difference from one up to this precision, so $v_2(S-1)=v_2(w^d-1)$. The [propagation argument](TwoRootBudget.md) now locates a nonflat vertex within seven edges of $V$. When $D\nmid t'$, we have $d=1$ and the corresponding depths are at most $1,1,2$ respectively. In the two depth-one cases $S\equiv3\bmod4$, so an odd number of the immediate children satisfy $q\equiv3\bmod4$. When $d\ge64$ only the unrestricted nonflat-child-subtree conclusion above has been established by this argument.

## Eliminating the zero label

Put $k=0$, so $P=2b^i-1$. From $c\mid V+1$ and $PV=N$ we obtain

$$
0\equiv 2P(V+1)=z^g+4b^i-1 \pmod c.
$$

This is an exhaustive finite calculation for all $t\ge16$. For each $w$, for both assignments of $b,c$, take each dyadic $s\ge1$ and positive $m$ such that $ms$ satisfies the table. There are 112 tuples $(w,b,s,m)$. At $t=16$ initialize

$$
x=2^{2^t}\bmod c,\qquad y=b^{ms2^{t-L_b}}\bmod c,\qquad e=s2^t\bmod(c-1).
$$

Step by squaring $x,y$ modulo $c$ and doubling $e$ modulo $c-1$. Test $x+1\ne0\pmod c$, necessary since $z>c$ is prime, and $(x+1)^e+4y-1=0\pmod c$. Every initial state returns with no preperiod. The only surviving index classes, and their independent obstructions, are:

| $w$ | $b$ | $s$ | $m$ | $t$ | Obstruction |
|---:|---:|---:|---:|---|---|
|15391|15391|1|2|172 mod 660|$31\mid P$|
|17839|3967|1|3|910 mod 990|$7\mid V+1$|
|17839|3967|1|10|240 mod 990|$7\mid P$|
|17839|3967|2|2|222 mod 990|$7\mid P$|
|17839|17839|1|1|122 mod 660|$7\mid P$|

Each divisor of $P$ in the last column contradicts primality since $P\ge2g+1>31$. For the other obstruction, $7\mid 224=223+1$ has already fixed the unique owner of the simple prime 7. Thus $7\mid V+1$ is impossible because $V\ge2g+1>223$. At each witness prime the state at the first eligible index returns after the indicated period. This certifies the obstruction for the whole congruence class.

The proof using exact tree budgets and the periodicity argument is on paper. The integer cutoffs, first returns, and all five obstructions were checked by the [standard-library verifier](check_two_root_allocation.py). These deductions have not been checked in Lean. The permitted positive labels and mixed-support leaves are necessary alternatives only. The common upper bound for $a$ remains open.
