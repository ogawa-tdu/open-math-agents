# Boundary primes encountered before the first positive donor

Assume a classified large Fermat-seed H2 candidate, with prime $z=2^a+1$, $R=3967$, $w$ from the finite classified list, $g=v_z(n)$ a multiple of $a$, and exterior supply $H=2$. We use the simple forest of $z^g+1$. A vertex $p$ has label $k_p=v_z(p+1)$ and even cofactor $c_p$ after removing its simple children and its copies of $z$. All $c_p$ are supported on $\{2,R,w\}$. The seed row has even cofactor $c_0$ (in the large regular case $c_0=2$). Positive labels sum to $g-2$. The total binary valuation in the seed row and this forest is at most $a$. Write all logarithms to base two.

## Statement

Let $A$ consist of the $N$ positive donors and their simple ancestors. Write $p_*$ for the least donor, which has label one, and set $s_*=(p_*+1)/z$. The product of its simple children is $V_*$, so $s_*=c_* V_*$, where $c_*=c_{p_*}$. None of its strict descendants is a donor. Let $M$ be the product of $c_0$ and all row cofactors in $A$ and the strict descendants of $p_*$, each row counted once.

A maximal donor-free subtree outside $A$ has a boundary prime as root. Define $D_0$ to be the product of precisely those boundary primes for which the path from the seed row to the boundary prime contains no positive donor. This includes a direct root with no donors anywhere in its subtree. In particular $D_0$ omits all children of $p_*$. Let $u$ count the zero-label vertices of $A$ strictly before the first donor on their path.

**Pointwise inequality.** For $N>0$,
$$
 \log(M D_0/V_*)\ \ge\ a+N f(u/N),\qquad
 f(x)=-\log(1-2^{-(x+1)}).
$$
If every donor has label at most a fixed $K\ge1$, every sequence of these candidates with $a\to\infty$ satisfies
$$
 \liminf\frac{\log(D_0/s_*)}{a}\ \ge\
 \delta_K=-\frac1K\log(1-2^{-K})>0 .
$$
In particular $a$ is bounded in every such subfamily with $D_0\le C s_*$ for a fixed $C$. For $K=2$ the constant is $\frac12\log(4/3)$. The proof does not restrict the number of direct roots or assume direct exterior supply. The full branch allows unbounded labels and unbounded $D_0/s_*$.

## Proof

1. Put $C_A=c_0\prod_{p\in A}c_p$. Cancelling every row strictly below $p_*$ against its children gives
$$
 M=C_A V_* \prod_{q\text{ strictly below }p_*}(1+1/q),\qquad
 C_A V_*\le M<2 C_A V_* .
$$
Let $U$ be the product of the entire boundary of $A$. The [existing pruned-cut proof](fermat_boundary_without_donor.md) gives $\log U\ge\log p_*-o(a)$ along any escaping sequence, with $w$ fixed and $T=\{2,R,w\}$. All simple boundary roots lie outside this $T$. Moreover $C_A U=z^2(1+z^{-g})\prod_{p\in A}(1+1/p)<2z^2$. Thus
$$
 \log M+\log c_*\le a+o(a).
$$
Indeed $c_*V_*=(p_*+1)/z$. These asymptotic deductions use Evertse's theorem through the cited cut. The pointwise inequality below is elementary.

2. In the full formal forest replace each $z^{k_p}$ by $X^{k_p}$, so a vertex becomes $F_p(X)=c_p X^{k_p}\prod F_q(X)-1$. The root expression $F(X)=c_0\prod F_P(X)$ satisfies $F(z)=z^g+1$. Hence $F(0)-1$ is a multiple of $z$. It is odd, so nonzero, and $|F(0)|\ge z-1=2^a$. At $X=0$ a positive donor evaluates to $-1$ regardless of its descendants. An entire donor-free subtree evaluates to its actual root prime. Thus the only nonconstant recursions needed to compute this signed value are the $u$ zero rows specified above. Their boundary inputs are exactly the primes in $D_0$ and the signs at topmost donors.

3. Put $C_0=c_0$ times the product of the $u$ row cofactors. At each of these zero rows, follow any one child leading to a topmost donor. This partitions all $u$ rows into disjoint paths ending at distinct topmost donors. Include zero-length paths for unused donors, including all donors below other donors, obtaining lengths $\ell_1,\dots,\ell_N$ with sum $u$. Majorize the absolute value by using $+1$ for donor leaves and replacing each subtraction by addition. On one path, from its terminal donor upwards, the majorant starts at $Y_0=1$ and obeys $Y_j=m_jY_{j-1}+1$, where $m_j\ge2$ is the actual cofactor times the positive majorants of all side branches. Therefore
$$
 \frac{Y_\ell}{\prod_{j=1}^{\ell}m_j}
 =1+\sum_{j=1}^{\ell}\frac1{m_1\cdots m_j}
 \ \le\ 2-2^{-\ell}.
$$
Apply this from the outermost path into its side branches. Each cofactor and boundary input occurs once, giving $|F(0)|\le C_0 D_0\prod_j(2-2^{-\ell_j})$. The $N$ donor cofactors are outside $C_0$ and each is at least two. Hence $M\ge C_A V_*\ge C_0\,2^N V_*$. Combining with $|F(0)|\ge2^a$ yields $\log(MD_0/V_*)\ge a+\sum_j f(\ell_j)$. The decreasing function $f$ is convex: its derivative is $-1/(2^{x+1}-1)$ and is increasing. Jensen gives the pointwise claim.

4. The binary budget gives $u+N\le a$. If $k_p\le K$ then $N\ge(g-2)/K\ge(a-2)/K$. Thus $\liminf N/a\ge1/K$ and $\limsup u/N\le K-1$. The pointwise inequality, Step 1, and $s_*=c_*V_*$ give the claimed lower limit. One can take $w$ fixed on a subsequence since it ranges over a finite set.

## Odd supply in the specified subtrees when labels are at most two

Let $N_1$ count unit donors and let $b_d=\sum_{k_p>0}v_2(c_p)$. In the regular classification the odd-label donors have even binary valuation: reducing their actual row modulo 3 gives $v_2(c_p)+k_p\equiv1\pmod2$, since $z\equiv-1\pmod3$, $R,w$ and the simple children in these rows are $1\bmod3$, and 3 and 5 already have other owners. Hence $b_d\ge N+N_1$.

Write $I_0,J_0$ for the total $R,w$ valuations in the disjoint complete subtrees rooted at primes of $D_0$. The crude local majorant at each zero row costs at most $1+1/c_p\le3/2$ over the product of its inputs (all absolute majorants are at least one). Consequently
$$
 \log D_0\ge \log s_*+b_d-u\log(3/2)-o(a).
$$
Here Steps 1 and 2 are used with $C_A/C_0\ge2^{b_d}$. The visible subtrees can use at most $a-b_d-u$ binary units. Their exact cancellation has no $z$ label and gives $\log D_0\le a-b_d-u+I_0\log R+J_0\log w$. For labels in $\{1,2\}$ at positive donors, $2N=g-2+N_1$. As $g\ge a$, we obtain
$$
 I_0\log R+J_0\log w
 \ \ge\ \log s_*+3N_1+\log(4/3)\,u-o(a).
$$
These odd valuations must occur before any positive donor on their actual seed-to-vertex paths. Large transfers in the $R$ forest, the $w$ forest or descendants of a positive donor do not pay this cost.

A second consequence of Step 1 concerns a minimum donor that is a leaf. Then $M\ge c_*$ and $p_*+1=zc_*$, so $\limsup\log_z p_*\le3/2$ on any escaping leaf subfamily.

## Separating donor-free direct roots from the side branches

Write $D_0=D_{\rm dir}D_{\rm side}$, where $D_{\rm dir}$ contains the donor-free direct roots of the seed row and $D_{\rm side}$ contains the other visible boundary roots. Let $J$ be the sum of **all** labels in those direct-root trees containing at least one odd label. In the large regular branch,
$
 \log D_{\rm dir}<5+\frac{aJ}{g},\qquad
 \liminf\left(\frac{\log(D_{\rm side}/s_*)}{a}+\frac Jg\right)\ge\delta_K
$
for the second inequality under the fixed label bound $K$.

Indeed, let $C_P$ be the product of the actual cofactors in the tree of direct root $P$, and $K_P$ its total label. The [seed resultant estimate](../SeedRootSupply.md) gives $g\log C_P\ge(ad-1)K_P$ with $d=2$ for trees with only even labels, and $d=1$ for the others. The same large-branch estimate gives $\sum_P\log C_P<2a$. The bearing trees therefore cost at least $[(2a-1)(g-2)-aJ]/g$. In each donor-free direct tree, cancellation gives $P\le C_P$. Subtracting the bearing costs leaves $\log D_{\rm dir}<1+(4a-2)/g+aJ/g<5+aJ/g$. Subtract this upper bound from the lower bound on $D_0/s_*$. Thus direct roots with no donors cannot by themselves explain the required boundary mass if the trees carrying odd labels account for a vanishing fraction of the total seed supply.

There must also be an individually large visible boundary prime when labels are bounded. If all visible boundary primes are at most $X$, choose one leaf in the disjoint subtree of each such prime. The chosen leaves are distinct and at most $X$. They have distinct shifts of the form $2^b R^i w^j$, so their number is at most $(1+\log(X+1))^3$. Hence $\log D_0\le(1+\log(X+1))^4$. In particular polynomial height in $a$ for all these boundary primes is incompatible with escape. This observation does not supply a polynomial upper bound.

## Scope and reproduction

The forest argument and its asymptotic corollaries are paper proofs. The exact one-path natural-number bound is formalized as `prefixMajorant_bound` in [H2FermatBoundaryGap.lean](../H2FermatBoundaryGap.lean). The [finite check](check_prefix_paths.mjs) tests every continuation choice in ordered unary/binary examples with one through four zero rows and two choices each for the cofactor and side factor. It also checks the sharp all-two paths through length 64. These test inputs are abstract trees. The missing global estimate is an upper bound on $D_0/s_*$ strong enough to contradict the lower limit, or a separate argument for escaping sequences with increasingly large individual labels.
