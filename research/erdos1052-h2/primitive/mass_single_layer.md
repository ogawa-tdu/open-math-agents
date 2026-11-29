# Small simple primes in one of the top four cyclotomic layers

Fix $S=\{2,3967,22531,65537\}$. Write $a=16m$, and choose a largest exact prime-power divisor $q^k$ of $m>1$. For $q\ne5$ set $j=4\lfloor(k-1)/4\rfloor$; for $q=5$ take the largest odd $j\le k-1$, or zero if none exists. Put $u=16q^j$, $A=qu$ and $L=u$ if $j>0$, $L=A$ otherwise. Let $V$ contain the simple prime factors of $M=(2^A+1)/(2^u+1)$ and all their simple descendants. Each row is $p+1=c_p\prod r$ over its children, with $c_p$ an even positive integer supported in $S$.

**Theorem (paper proof).** An effective constant $C_S$ exists such that for $5\le Y\le 2^L$,
$$
 \log Y\le [C_S(1+\log A)]^{\,1+\#\{p\in V:p\le Y\}}.
$$
For every fixed $0<\delta<1$, an unbounded sequence $a\to\infty$ therefore satisfies
$$
 \liminf\frac{\#\{p\in V:p\le\exp(L^\delta)\}\log\log L}{\log L}\ \ge\ \delta .
$$

Set $D=\prod_{p\in V}c_p$, and $Q=\prod_{p\in V}(1+1/p)=D/M$ by cancellation. As $V$ is a proper subset of the components of an actual candidate, $1<Q<2$, so $\log D=O(A)$. In increasing order $p_1<\dots<p_n$ let $V_i=\prod_{t\le i}(1+1/p_t)$, $H_i=1+\sum_{t\le i}\log p_t$, with empty values $V_0=H_0=1$. The logarithmic height of $V_i$ is at most $H_i+\log 2$.

For $j>0$ take $G=D/2^{A-u}$. The [leaf and parent argument](forced_layer_supplies.md) forces an odd prime divisor of $D$ in this layer, so $G\ne1$. Indeed, if $D$ were a power of two, $M<D<2M$ would force $D=2^{A-u}$. The resulting abundance $(1+2^{-u})/(1+2^{-A})$ forces the leaf $2^{u+1}-1$ and its parent $2^{u+2}-3$. For $q\ne5$, the choice $4\mid j$ gives $u\equiv6\bmod10$ and the parent is a proper multiple of 11. For $q=5$ and positive odd $j$, $u+1$ is a proper multiple of 3, so the leaf is composite. For $i>0$, the maximal prefix prime $p_i$ survives in the reduced denominator of $V_i$: the odd prime divisors of every $p_t+1$ with $t\le i$ are all strictly less than $p_i$. Hence $V_i\ne G$, whose prime support is contained in $S$.

For $j=0$ take $G=65537D/2^A$. Then $G=Q(1+2^{-A})>V_i$ for every prefix. In either case $G$ is supported in $S$ with exponents of size $O_S(A)$, $1/2<G/V_i<4$ and
$$
 0<|\log(G/V_i)|\le \log(Q/V_i)+2^{-L}.
$$
The upper bound for $j>0$ follows from $G=Q(1+2^{-A})/(1+2^{-u})$. Apply the rational case of Matveev's theorem to the fixed bases in $S$ and the single variable base $V_i$, omitting unit bases and zero coefficients. Its logarithmic height and the coefficient bounds give
$$
 |\log(G/V_i)|\ge \exp[-C_S(1+\log A)H_i].
$$
The multiplicative version gives the same estimate since $G/V_i$ is in the displayed bounded interval. The [individual-tree estimate](other_row_sunit.md) proves the elementary tail bound $\sum_{p>t,\ p\ {\rm simple}}1/p=O_S(t^{-1/3})$ and records the Matveev reference. If $y=p_{i+1}\le Y$, that tail at $y-1$ gives $\log(Q/V_i)+2^{-L}=O_S(y^{-1/3})$. Comparing gives $H_{i+1}\le C_S(1+\log A)H_i$. If $i=\#\{p\in V:p\le Y\}$, use the tail at $Y$ to obtain $\log Y\le C_S(1+\log A)H_i$. Increasing the same constant proves the displayed theorem.

As $m\to\infty$, its largest exact prime-power divisor $q^k$ tends to infinity because $m$ divides $\operatorname{lcm}(1,\ldots,q^k)$. Since $k-j\le4$, $L$ tends to infinity as well. For $j>0$ we have $q\le L$ and $A\le L^2$; otherwise $A=L$. Taking $Y=\exp(L^\delta)$ and then logarithms gives the lower limit. The theorem gives a necessary lower bound on the count of small primes in the selected forest. A uniform upper bound on this count strong enough to contradict it remains open. The result has not been verified in Lean.
