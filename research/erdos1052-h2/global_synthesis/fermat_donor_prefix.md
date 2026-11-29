# A donor can use only the supply in smaller incomparable prime rows

This paper result is about the Fermat-seed part of H2. Let the seed be the repeated prime $z=2^a+1$, let $g=v_z(n)$, and take the forest $T$ of all simple prime factors of $z^g+1$ and all their successive simple children. A child of $p$ is a simple factor of $p+1$. Children are strictly smaller than their parent, and each simple prime occurs only once in the entire shifted product. Write $k_p=v_z(p+1)$ for $p\in T$, and $H=g-\sum_{p\in T}k_p$. Assume $H=2$. The seed row and all simple rows in its forest have combined binary valuation at most $a$. This follows from the total budget $a+1$ and the existence of an odd repeated row outside this forest, such as the $3967$ row, which costs at least one binary unit. The argument does not require a bound on $g/a$, on the number of direct roots, or on individual $k_p$. It does not require $g=a$.

Order the positive donors by their actual prime values $p_1<\cdots<p_N$, and put $k_i=k_{p_i}$. Call two donors incomparable if neither is an ancestor of the other in $T$. Then
$$
              k_i\ \le\ 1+\sum_{\substack{j<i\\p_j\ {\rm incomparable\ with}\ p_i}}k_j .
$$
In particular the smallest actual donating prime has weight one and has no positive donor strictly below it. Every donor of weight at least two needs a positive incomparable donor that is numerically smaller. The known one-donor cut used all incomparable donor mass, including that at larger primes. Its earlier consequence already excluded a single chain in the large regular branch. The new conclusion gives an order condition within branches of arbitrary width. Bottommost here means that every strict descendant has zero label; a bottommost donor can have simple children. An independent earlier result guarantees a topmost unit donor in the regular branch. They need not be the same prime.

## Exact cancellation after pruning

Fix $i$. Keep every donor $p_j$ with $j\ge i$ and every simple ancestor of such a donor; call this ancestor-closed set $\mathcal A_i$. No earlier donor can belong to this set, because every strict ancestor is larger than its descendants. Thus the least prime in $\mathcal A_i$ is $p_i$. Let
$$
        m=|\mathcal A_i|,\qquad t=2+\sum_{j<i}k_j .
$$
One has $m\ge1$ and $2\le t<g$. Write $D$ for the cofactor of the product of all simple roots in $z^g+1$. It is even, has no factor $z$, and can include other repeated primes. In each active row write
$$
       p+1=c_p z^{k_p}\prod_{r\ {\rm simple\ child\ of}\ p}r .
$$
Here $c_p$ is even and prime to $z$. Let $\partial\mathcal A_i$ consist of the nonactive simple roots and the nonactive simple children of active vertices. All its primes are distinct. The positive integer
$$
    L=D\prod_{p\in\mathcal A_i}c_p\prod_{r\in\partial\mathcal A_i}r
$$
keeps its original odd boundary factors. Multiplying actual rows and cancelling each active prime once gives
$$
       L=(z^t+z^{t-g})\prod_{p\in\mathcal A_i}(1+1/p).
$$
In particular $B=v_2(L)=v_2(D)+\sum_{p\in\mathcal A_i}v_2(p+1)$ obeys $m+1\le B\le a$. Since $z\equiv1\bmod 2^B$, the positive integer $\Delta=L-z^t$ satisfies $\Delta\ge2^B-1$. This is the step relating the exterior $z$-valuation to the global binary budget.

Set $x=z^t$. A donor has $p_i+1\ge2z$, so $p_i>m$ as $m\le a<z$. The binomial coefficients of $(1+1/p_i)^m$ are bounded term by term by the geometric series of ratio $m/p_i$. The cancellation identity and $z^{t-g}<1$ yield
$$
     2^B-1\le\Delta
     <1+\frac{m(x+1)}{p_i-m},\qquad
     p_i<m\left(1+\frac{x+1}{2^B-2}\right).
$$
Here $2^B-2\ge 2m$, and $x\ge z^2$, $m\le a<z$. In particular $p_i<2x-1$.

Let $K_i$ be the sum of the original donor labels throughout the full subtree of $p_i$, including its own label. For a leaf $p_i+1\ge2z^{K_i}$. For a nonleaf multiply all its original rows:
$$
 p_i\prod_{r\ {\rm in\ subtree}}(1+1/r)
      =z^{K_i}\prod_{r\ {\rm in\ subtree}}c_r\ \ge\ 4z^{K_i}.
$$
The abundance product on the left apart from $p_i$ is a proper subproduct of the full product 2. In either case $p_i\ge2z^{K_i}-1$. Hence $K_i<t$. Every strict descendant donor occurs among the $j<i$, and none of these earlier donors is an ancestor of $p_i$. Subtracting the strict descendant supply from the integer inequality $K_i\le t-1$ proves the claim.

The same proof gives $k_i\le H-1+\sum_{j<i,\ p_j\parallel p_i}k_j$ if the exterior total is an arbitrary $H\ge1$. In that case $x\ge z$, and $m\le a< (3z-3)/2$ still gives $m+(x+1)/2<2x-1$ for $a\ge2$.

## Implications and remaining obstruction

If all the donors were on one chain, every $k_i$ would equal one. In the regular case the known candidate bound $a\mid g$ and the 31 compulsory binary units leave at most $a-31$ donating rows. Since a chain of unit donors would require $g-2\ge a-2$ such rows, it cannot occur. This was already a consequence of the previous unrestricted incomparable-mass bound.

If the donors can be partitioned into two ancestry chains, start with states $(X,Y)=(1,1)$ and add each donor weight, in prime order, to the sum of its chain. If it belongs to the first chain its weight is at most $Y$, and if it belongs to the second it is at most $X$. With $F_1=F_2=1$ the sorted pair after $r$ additions is bounded coordinatewise by $(F_{r+1},F_{r+2})$, by induction. Thus $g=X+Y\le F_{N+3}$. This limits the exponent for bounded $N$ but is compatible with unbounded $a$, since $N$ may grow. Smaller donors may appear in the bounds for more than one incomparable donor: the inequality alone does not give a disjoint allocation of their weights. The full H2 uniform bound remains open.

The existing width-two exponent model still illustrates the obstruction even after the ordered requirement is imposed. For $x=2^m$, $m\ge4$, its first chain has $x-1$ unit donors. From top to bottom its second chain has label $x-1$ followed by $x-2$ labels of size $x$. Take the entire first chain in bottom-to-top order before the second chain in bottom-to-top order. This total order respects the necessary prime ordering of comparable vertices. Every donor of the second chain has earlier incomparable mass $x-1$, so even its largest label $x$ meets the new bound. The weights sum to $x^2-2$ and the two chains have $2(x-1)$ donors, compatible with $g=a=x^2$ and the binary reserve at the level of the listed inequalities. This constructs an ordered exponent model only. It assigns no actual primes and supplies no unitary-perfect candidate.

## Size of the boundary of the entire donor-bearing forest

Take $i=1$ and assume the three repeated odd primes are $R,w,z$. Fix any finite set of rational primes $T_0$ containing $2,R,w$. For varying $w$ through the classified finite list one may include the whole list in this set. Let $U$ be the product of the primes in $\partial\mathcal A_1$ outside $T_0$, taking the empty product to be one. These are the roots of the maximal actual subtrees without any positive $z$ donor. Along any sequence of these Fermat candidates with $H=2$ and $a\longrightarrow\infty$,
$$
                  \liminf\frac{\log_2 U}{a}\ \ge\ 1 .
$$
No bound on $g/a$ or on the number of donors is needed. In particular a proof that $\limsup(\log_2 U)/a\le1-\eta$ for some fixed $\eta>0$ throughout a subfamily would exclude unbounded $a$ on that subfamily.

Indeed $t=2$ for this cut, $m\le a$, and all active primes are at least $2z-1$. Exact cancellation and $(1+1/(2z-1))^m\le (1-m/(2z-1))^{-1}$ give $0<L-z^2=O(a z)$. Hence $D'=L-2^{2a}>0$ and $D'=O(a2^a)$. The odd factors of $L$ outside $T_0$ are exactly $U$, each once. Neither the root residual nor the residual of an active vertex contains $z$. All their odd factors are at $R,w$. Each boundary prime occurs just once across these distinct trees.

Put $B=v_2(L)$, $u=2^{2a-B}$, $v=L/2^B$ and $d=v-u=D'/2^B$. These are positive integers; $u$ is a power of two greater than one and $v$ is odd, since $B\le a$. Thus $\gcd(u,v)=1$, so $(v,-u,-d)$ is primitive and pairwise coprime. Its sum is zero and no proper nonempty subsum vanishes. Its height $M=\max(v,u,d)=v>u\ge2^a$ grows without bound. For any $\epsilon\in(0,1)$, Evertse's Corollary 1, condition (12) with $c=1$ and exponent $1-\epsilon$, implies that apart from finitely many primitive triples the product of the parts of their three coordinates outside $T_0$ is greater than $M^{1-\epsilon}$. Use $K=\mathbb Q$ and two projective dimensions. The part of $u$ outside $T_0$ is 1, that of $v$ is $U$, and that of $d$ is at most $d$. Hence $U d>u^{1-\epsilon}$ for sufficiently large $a$. Substitution gives
$$
   \log_2 U
    \ \ge\ (1-\epsilon)(2a-B)-(a-B)-O(\log a)
    \ \ge\ (1-2\epsilon)a-O(\log a).
$$
Taking a lower limit and then $\epsilon\downarrow0$ proves the bound. This part uses a published Diophantine approximation theorem in addition to the elementary pruning argument. It provides a lower bound on actual boundary-prime mass; the proposed upper bound remains to be proved. [J.-H. Evertse, On sums of S-units and linear recurrences, Compositio Mathematica 53 (1984), 225–244, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)
