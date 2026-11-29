# Expanding all retained coefficients, including the small rows below the first cut

Use the [regular Fermat seed forest at exterior supply two](H2RootSupply_ja.md). For each vertex $p$, retain the entire factorization $p+1=c_p z^{k_p}\prod_{q}q$ into the distinguished seed power, all simple children, and the even cofactor $c_p=2^{b_p}3967^{e_p}w^{f_p}$. The following are paper results for this actual forest.

## The contribution of an individual cofactor

At each vertex set $V_p=c_p\prod_q V_q-1$, where the seed label variable has been set to 1. Put $W=\prod_P V_P$ over the direct roots. Let $\mathcal D=\{p:c_p>2\}$ and $\delta_p=c_p-2$. For a set of vertices $S$, let $A(S)$ be the union of their strict ancestors in the actual simple forest. Then the following integer identity holds:
$$
 W-1=\sum_{\substack{\varnothing\ne S\subseteq\mathcal D\\S\ \mathrm{antichain}}}
 \left(\prod_{x\in A(S)} c_x\right)\prod_{p\in S}\delta_p .
$$
Indeed $V_p-1=\delta_p+c_p(\prod_q(1+(V_q-1))-1)$. At a node, choosing the first summand precludes choosing an input from any of its descendants in the same monomial. Choosing the second contributes one factor $c_p$ if any descendant is chosen. At the product of the roots there is no additional factor. All subtrees are disjoint, so exactly the specified antichains occur. Here the $c_p$ in the products of ancestors are kept fixed at their actual values.

For every vertex $p$, $p\equiv V_p\bmod 2^{a+2}$. To see this, $2^{a+2}$ divides $c_p(z^{k_p}-1)$: for positive even $k_p$ use $2^{a+1}\mid z^{k_p}-1$ and even $c_p$. For odd $k_p$ the prime $p>19$ is $1\bmod3$, neither 3 nor 5 can be a child (their owners are 5 and 19), and the row modulo 3 gives even $b_p$. Thus $4\mid c_p$. Zero labels give equality at this step. Induct through the child products. Finally the actual root product is $(z^g+1)/2\equiv1\bmod2^{a+2}$ since $8\mid g$. The sum in the display vanishes modulo this power of two.

Define $B_p=\sum_{x\in A(\{p\})} b_x$, $t_p=v_2(\delta_p)$ and $m_p=B_p+t_p$ for $p\in\mathcal D$. A term with $|S|\ge2$ has valuation at least $\max_{p\in S}m_p+|S|-1$. In particular the minimum singleton weight is attained an even number of times if it is below $a+2$. **In the full-cofactor expansion that minimum is always below $a+2$.** The compulsory unit donor $Q$ has $b_Q\ge2$, so $t_Q=1$ and $m_Q=B_Q+1$. Its row and its ancestors have total binary cost at most $a+1$, which implies $m_Q\le a$. This conclusion does not require the valuation of $u-1$ at any first stopping vertex.

The next digit also has a two-input test. Suppose only $u,v$ attain the minimum $M$ and $M+2\le a+2$. Put
$$
 \xi_p=2^{-m_p}\delta_p\prod_{x\in A(\{p\})}c_x,
 \qquad b_*=\sum_{x\in A(\{u\})\cap A(\{v\})}b_x .
$$
The $\xi_p$ are positive odd integers. Let $\epsilon=1$ if $u,v$ are incomparable and $b_*=M-1$, and zero otherwise. Reduction modulo $2^{M+2}$ gives
$$
 \#\{p\in\mathcal D:m_p=M+1\}\equiv(\xi_u+\xi_v)/2+\epsilon\pmod2 .
$$
Only the pair of minimum singletons could contribute a product at weight $M+1$. For incomparable inputs its valuation is $2M-b_*$; for comparable inputs it is absent from the expansion. Comparable minima can occur in this expansion even though the *first* stopping vertices form an antichain. If $u$ is a strict ancestor of $v$ and $m_u=m_v$, then $t_u\ge b_u+t_v\ge b_u+1$. This forces $b_u=1$ because $b_u\ge2$ gives $t_u=1$. Thus an upper member of such a pair has a genuine factor $3967$ or $w$ in its retained cofactor.

## Locating the small rows in this expansion

Fix $3<X\le z$ and restrict to sources $u\in\mathcal D$ with $u<X$. Their seed labels vanish. On the path ending at $u$, let $s$ be the highest vertex below $X$, and let $L_u$ consist of the strict ancestors of $s$. Write $\mu(L)=\sum_{x\in L} b_x$. All members of $L_u$ have value at least $X$. The contribution of $u$ satisfies
$$
 m_u \le \mu(L_u)+\log_2(s-1)<\mu(L_u)+\log_2 X .
$$
Indeed on an edge from child $q$ to parent $p$ one has $p-1\ge2^{b_p}(q-1)$ from $p+1\ge2^{b_p}q$. Also $2^{t_u}\le c_u-2\le u-1$. Multiplying these inequalities along the subpath from $u$ to $s$ proves the bound. This estimate counts all actual binary costs on that subpath, not only the number of edges.

Consequently, if a nonempty collection of these small sources has $m_u\ge T$ for every member, their large ancestors have a common initial path with binary cost at least
$$
 \max\{0,\ 2(T-\log_2 X)-(a+1)\}.
$$
The finite family of root-to-vertex ancestor paths has its total intersection equal to the intersection of two member paths, allowing the same path twice: take a shortest path if it is a prefix of all, or take paths through different children at the first split (including the formal join). Each selected path has cost at least $T-\log_2 X$, and the union has cost at most $a+1$. Subtraction gives the claimed estimate. In particular for $X=\exp(\sqrt a)$, hiding *all* the small sources at weights $\ge a-C\sqrt a$ forces a single common path of primes $\ge X$ consuming at least $a-2(C+\log_2 e)\sqrt a-1$ binary units. This is a necessary condition. It leaves open both concentration below one such path and cancellation among earlier small inputs.

The [first-cut test](FirstDefectDigits.md) locates a further *first* stopping vertex. The expansion here sees all deeper defects, including the vertices counted by the [small-row theorem](SeedSmallDefects.md). Neither test gives a uniform upper bound for their number. The [external finite regression](check_first_defect_digits.py) checks the antichain coefficients by independent input toggles and Möbius inversion.
