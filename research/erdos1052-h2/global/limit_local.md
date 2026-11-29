# Small prime powers and unused simple suppliers in every unbounded H2 family

Let $a=v_2(n)$ and assume the classified H2 hypotheses. There are three repeated odd primes and one binary prime power. For each simple odd prime $q$, take the smallest simple odd divisor $r$ of $q+1$ as predecessor whenever one exists. The resulting paths partition the simple odd primes. This proof applies to every exterior supply, seed and forest shape. All new deductions here are paper proofs.

## A denominator at each height

For $5\le Y<2^a$, take every prime-power component $x=p^{v_p(n)}\le Y$, and write $P_Y=\prod_{x\le Y}(1+1/x)$ in lowest terms with denominator $D_Y$. Every included component is odd, and the shifts of both 3 and 5 are included. Thus the numerator of $P_Y$ is divisible by 4, $D_Y$ is odd and $P_Y<2$. Consequently
$$
1/D_Y\ \le\ (2-P_Y)/2\ \le\ \log(2/P_Y).
$$

The simple-prime factors of $D_Y$ are **exactly** the included simple primes whose unique supplying shift belongs to a component $x>Y$. Each has exponent one. At a repeated odd prime $b$, its exponent in $D_Y$ is exactly
$$
\max\!\left(0,\ v_b(n)\,{\bf1}_{b^{v_b(n)}\le Y}
                    -\sum_{x\le Y}v_b(x+1)\right).
$$
Both assertions follow by cancelling the included shifted factors against the included row powers and using the global identity $\prod(x+1)=2n$. In particular an upper bound $T$ on the logarithmic contribution of all omitted rows forces $D_Y T\ge1$.

The following bound is uniform in all three odd bases and their exponents. Along each path, $q_{\rm next}-1\ge2(q-1)$, so the reciprocal sum starting at $q$ is at most $2/(q-1)$. For each starting vertex $v$, the integer $v+1$ is smooth over the four admissible bases (2 and the repeated odd primes). There are at most $L^4$ possible starts up to $Y$, where $L=1+\log_2(Y+1)$. Each crossing path contributes at most $2/(Y-1)$. For paths whose starts exceed $Y$ use $2/(v-1)\le4/(v+1)$. In the dyadic interval $2^jY<v+1\le2^{j+1}Y$ the number of possible starts is at most $(j+2)^4L^4$, by bounding each of the four exponents. Summing over $j\ge0$ and using $\sum (j+2)^4/2^j=598$, then adding at most $4/Y$ for the omitted nonsimple components, gives
$$
\log(2/P_Y)\le 2400L^4/Y,\qquad D_Y\ge Y/(2400L^4).
$$
The tail estimate remains valid for arbitrary $Y\ge5$, including cutoffs after the binary component. The numerator-parity assertion above only uses cutoffs before the binary component.

**A consequence involving only simple suppliers.** Take five fixed exponents $0<\alpha_0<\cdots<\alpha_4<1$ and put $Y_j=\exp(a^{\alpha_j})$. For large $a$, all are less than $2^a$. Some interval $(Y_{j-1},Y_j]$ with $1\le j\le4$ contains none of the three repeated odd row powers. At height $Y_j$ their contribution to $D_{Y_j}$ is at most $Y_{j-1}^3$. Hence at this height
$$
\prod_{\substack{p\ {\rm simple},\ p\le Y_j\\{\rm owner}(p)>Y_j}}p
\ \ge\ \frac{Y_j}{2400(1+\log_2(Y_j+1))^4Y_{j-1}^3}
\ =\ Y_j^{1-o(1)} .
$$
Here $\operatorname{owner}(p)$ denotes the unshifted component $x$ for which $p\mid x+1$. A single large crossing prime can meet this lower bound.

## A quantitative obstruction below any growing cutoff

List the distinct component powers in increasing order. If the next power is $y=x_{i+1}$ and $B_i=\prod_{j\le i}x_j$, the rational gap below 2 gives $\log(2/P_{y-1})\ge1/(2B_i)$, since $P_{y-1}<2$ has denominator dividing $B_i$. This holds regardless of which components are included. The tail bound at $y-1$ implies, for every fixed $\epsilon>0$, $y\le C_\epsilon B_i^{1+\epsilon}$. Indeed $y/(1+\log_2 y)^4\gg_\epsilon y^{1/(1+\epsilon)}$; enlarge the constant for $y\le6$. The recurrence $B_{i+1}\le C_\epsilon B_i^{2+\epsilon}$ gives $\log x_{i+1}\le C'_\epsilon (2+\epsilon)^i$. For any height $Y<2^a$, a next component exists. Applying this inequality for every $\epsilon>0$ and removing at most three repeated odd components gives, for **any** sequence with $Y\to\infty$ and $Y<2^a$,
$$
\liminf\ \frac{\#\{p\le Y:p\ {\rm simple}\}}{\log_2\log Y}\ge1 .
$$

There is also a fixed finite obstruction for periodic covers. An increasing run of actual simple primes whose edge cofactors are periodic modulo its first prime $s$, with period at most $L_0$, has at most $L_0s$ vertices. This is the finite permutation-orbit bound in [PeriodicPrimePaths.md](../PeriodicPrimePaths.md).

An explicit upper bound on an arbitrary sorted component is $x_{i+1}\le100^{3\cdot4^i}$. For $y\ge9$, the handoff's uniform bound for simple reciprocal mass past $t^3$ is $19/t$, with $t=\lfloor(y-1)^{1/3}\rfloor\ge2$. Since $y\le(t+1)^3\le(3t/2)^3$, the omitted logarithmic mass is at most $19/t+4/y\le50/y^{1/3}$. The rational gap gives $y\le(100 B_i)^3$, valid also for smaller $y$. Thus $B_i\le100^{4^i-1}$ by induction.

Fix a number $M$ of runs and maximum period $L_0\ge1$. Put $N_0=0$, $N_{j+1}=N_j+L_0\,100^{3\cdot4^{N_j}}$, $J=M+3$ and $Y_*=100^{3\cdot4^{N_J}}$. If $2^a>Y_*$, **the simple primes up to $Y_*$ cannot be covered by $M$ runs of period at most $L_0$**. Sort the proposed runs and the at most three remaining odd singleton components by their smallest entry, cutting runs off at $Y_*$. Inductively, if the previously examined batches contain at most $N_j$ entries, the minimum of the next batch has sorted position at most $N_j+1$. Thus the batch size is at most $L_0\,100^{3\cdot4^{N_j}}$. This works also with overlapping runs. At most $N_J$ components are covered. A next component exists because $2^a>Y_*$; it must be at most $100^{3\cdot4^{N_J}}=Y_*$, contrary to exhaustiveness at or below $Y_*$.

Consequently, for **any** function $X(a)\to\infty$ and any fixed period limit, an unbounded H2 sequence has unbounded minimum periodic-cover size already below $X(a)$. Conversely if $a$ is bounded on H2, the Lean equivalence with finiteness of the entire candidate set bounds even the number of singleton runs. This reduces the H2 goal to a uniform bound on small periodic covers for any one chosen growing cutoff. No such bound has been proved here.

