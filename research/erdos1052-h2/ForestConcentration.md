# Two obstructions to concentration in the binary forest of H2

We work with the unitary-perfect candidates of [PR #55857](https://github.com/lefttosolve2/open-math-agents/pull/55857) and the classification of [PR #92981](https://github.com/lefttosolve2/open-math-agents/pull/92981). Write $a=v_2(n)$. The distinguished primes are $2,R,w,z$, with $R=3967$, $w$ in a fixed finite list and $z\mid 2^a+1$. A simple prime occurs exactly once in $n$. The children of a prime power $x$ are the simple odd prime divisors of $x+1$. Their occurrence in the unitary identity is unique. We use base-two logarithms for transfer amounts. Both results below are paper proofs.

## The entire binary forest

Include its source as vertex $0$ with $x_0=2^a$, and put $x_v=v$ at each simple vertex. Define
$$
 d_v=\frac{x_v+1}{\prod_{r\text{ child of }v}r},\qquad
 N_2=\prod_v d_v,\qquad
 [d]_S=\prod_{s\in S}s^{v_s(d)} .
$$
Each $d_v$ is an integer supported on the distinguished primes. Every simple vertex has $d_v\ge2$, and $z\mid d_0$. By cancellation,
$$
 N_2=2^a(1+2^{-a})\prod_{v\in V_2}(1+1/v),\qquad 2^a<N_2<2^{a+1}.
$$
The upper bound follows because the other three rows have abundance strictly greater than one and the four abundances have product two.

**Theorem 1.** Fix an integer $k\ge0$ and a finite set $S$ of primes containing $2$. There are $\delta>0$ and $a_0$, depending only on $S,k$, such that, in every H2 candidate with $a\ge a_0$, every choice of at most $k$ vertices $J$ satisfies
$$
 \log_2 N_2-\sum_{v\in J}\log_2[d_v]_S\ \ge\ \delta a.
$$
The selected vertices may include the source and may be chosen separately for each candidate. The theorem applies even when every binary root has logarithmic size $o(a)$.

**Proof.** Otherwise take a sequence with $a\to\infty$ and residual $o(a)$. At each selected vertex write $d_v=c_v t_i$, where $t_i=[d_v]_S$. At other vertices put $c_v=d_v$. Then $\log\prod c_v=o(a)$. The total vertex count is at most $1+k+\log_2\prod c_v$, since every unselected simple vertex has an even cofactor.

Introduce a distinct indeterminate $T_i$ at each selected vertex. Reconstruct simple vertex values recursively by
$$
 Q_v=c_v M_v\prod_{r\text{ child of }v}Q_r-1 ,
$$
where $M_v=T_i$ at the corresponding selected vertex and $M_v=1$ otherwise. Form $L=c_0 M_0\prod_{r\text{ child of }0}Q_r$, keeping this source product separate from the constant $-1$. At the actual inputs, $L(t)=2^a+1$. Each variable occurs at one site and child subtrees are disjoint. Hence $L$ is multiaffine with at most $2^k$ monomials. Its coefficient norm satisfies
$$
 \|L\|_1\le 2^{\#\mathrm{vertices}}\prod_v c_v=\exp(o(a)).
$$
Indeed at each vertex the norm, enlarged to at least one, grows by at most $2c_v$ times the product of the enlarged child norms. After collecting equal monomials of $L$, each nonzero evaluated term is still divisible by $d_0$: $c_0$ is a common factor, and if the source is selected every monomial contains its variable.

In the sum $L(t)-2^a-1=0$ choose an inclusion-minimal vanishing subsum containing $-1$. It contains $-2^a$, since every term coming from $L$ is divisible by $z$. It has no proper nonempty vanishing subsum: one avoiding $-1$ could be removed, and one containing $-1$ would contradict minimality. After moving $-1$ to the right we have a nondegenerate point on $X_1+\cdots+X_j=1$ with $j\le 2^k+1$, with $-2^a$ among its coordinates.

Use Evertse and Schlickewei's finiteness theorem for points close to a finitely generated multiplicative group, in the formulation of [Evertse, *Points on subvarieties of tori*, equation (1.5) and Theorem 1.7(i)](https://pub.math.leidenuniv.nl/~evertsejh/00-torus.pdf). For fixed $j,S$, there is $\eta>0$ such that this hyperplane has only finitely many nondegenerate points of the form $y\cdot e$ (coordinatewise), with $y$ in the product of $j$ copies of the signed rational $S$-unit group and $h(e)\le\eta(1+h(y))$. Here $h$ is the logarithmic height of the tuple with an initial coordinate $1$. For the hyperplane, its nondegenerate points are exactly the points outside its positive-dimensional torus cosets, as noted in that source before Corollary 1.3.

Take a subsequence of fixed arity $j$. For $y$ take the signed monomials in the $t_i$ and the coordinate $-2^a$. For $e$ take the absolute integer coefficients, with $1$ on the latter coordinate. We have $h(y)\ge a\log 2$ and $h(e)=o(a)$. The finiteness conclusion contradicts the unbounded coordinate $-2^a$. This proves the theorem.

### What an escaping sequence must do

For fixed $z$ take $S$ to contain all the distinguished primes, using the finite union over the allowed $w$. After deleting any fixed number of sites, the other sites must still carry at least $\delta a$ bits of cofactor mass.

For unrestricted $z$, take $S$ to consist of $2,R$ and all allowed $w$. The residual is exactly
$$
 \sum_{v\notin J}\log_2 d_v+\sum_{v\in J}v_z(d_v)\log_2 z.
$$
Consequently, if the first sum is $o(a)$ on an escaping sequence, the transfer $F_{2z}=\sum_v v_z(d_v)\log_2 z$ is at least $\delta a/2$ eventually. In this case $z$ must leave every fixed finite set, by the fixed-support conclusion.

This transfer forces a return path from $z$ to $2$ with every edge of weight greater than $F_{2z}/4$. For distinct distinguished primes $b,c$ let $F_{bc}$ be the total $c$-valuation of the cofactors in row $b$, multiplied by $\log_2 c$. For a set of rows containing $z$ and excluding $2$, let $I,O$ denote the total incoming and outgoing transfers. Cancelling internal transfers gives $2^{O-I}$ equal to the product of their row abundances, strictly greater than one. Thus $O>I\ge F_{2z}$. A cut of four vertices has at most four outward edges. Apply the inequality to the rows reachable from $z$ along edges of weight greater than $F_{2z}/4$: if they omit $2$, such an edge must leave them, a contradiction. This implication places no bound on the number of suppliers of a given edge.

### Removing all small vertices at once

The remaining mass on a fixed-support branch cannot be supplied just by small primes. Uniformly in $z$, for any $X\ge 3$ the simple vertices of all four forests satisfy
$$
 \sum_{v\le X}\log_2 d_v
 \le (1+\log_2(X+1))^4(1+\log_2 X).
$$
Here the sum omits the four source powers. Every simple vertex of size at most $X$ has a descendant leaf of size at most $X$, counting the vertex itself when it is a leaf. Such a leaf $u$ has $u+1$ supported on the four distinguished primes. There are at most $(1+\log_2(X+1))^4$ distinct choices. Starting at each such leaf, follow its unique parent until just before the first vertex larger than $X$ or a source. These paths cover the summands, possibly with overlap. If their vertices in increasing order are $p_0,\ldots,p_l$, the first cofactor is $p_0+1$, and each subsequent cofactor is at most $(p_i+1)/p_{i-1}$. Their product is at most $p_l\prod_i(1+1/p_i)<2X$. Summation gives the estimate.

Fix $k$ and a finite set of possible $z$. In Theorem 1 select the source as well as any $k$ simple vertices. Choosing $c_k>0$ sufficiently small and $X=2^{c_k a^{1/5}}$, the estimate above costs at most half of the guaranteed residual at sufficiently large $a$. Hence for some $\eta_k>0$, even after deleting any $k$ simple vertices, simple primes in the binary forest larger than $X$ must still carry at least $\eta_k a$ transfer bits. More generally the same conclusion holds on a moving-$z$ sequence if $F_{2z}=o(a)$, since the $z$-parts at all selected vertices then cost only $o(a)$. The transfer here is summed over all four destinations.

## A single large root at arbitrary depth

**Theorem 2.** Fix $S\ni2$ finite and $\varepsilon>0$. For sufficiently large $a$, let $q\mid2^a+1$ be a simple binary root with $\log_2q\ge\varepsilon a$. For every vertex $p$ in its tree, including $q$, the contribution of its shift supported on $S$ satisfies
$$
 \log_2 [p+1]_S\le \log_2 q-\gamma a
$$
for some $\gamma=\gamma(S,\varepsilon)>0$, uniformly over all depths.

**Proof.** Along the path $q=q_0,\ldots,q_l=p$ put $h_i=(q_{i-1}+1)/q_i$ and $A=\prod_i h_i$. Iteration gives $q=Ap-D$, where at positive depth $D=1+h_1+\cdots+h_1\cdots h_{l-1}$ is odd and $0<D<A$, since all $h_i\ge2$ are even. At depth zero use $A=1,D=0$. Put $C=A+D$. At positive depth $C$ is odd and $1<C<2A<q$, using $p\ge3$. At depth zero $C=1$. In either case
$$
 Y=\frac{A(p+1)}{C}=1+q/C
$$
has reduced denominator $C$.

We first claim that $\log_2 A+\log_2((p+1)/[p+1]_S)\ge \delta a$ for some uniform $\delta>0$ at large $a$. If it fails along a sequence, both summands are $o(a)$. The part of the height of $Y$ outside $S$ (include the infinite place for height purposes) is at most $\log A+\log((p+1)/[p+1]_S)+\log C=o(a)$, while $h(Y)=\log(q+C)=O(a)$. Set $X=2^a$. The pair is therefore an almost $S$-unit point with arbitrarily small relative outside height. The generalized log gcd of $X+1$ and $Y-1$ includes $\log q$ since $q$ divides both numerators and does not divide $C$.

Apply [Xiao, *Greatest common divisors for polynomials in almost units*, Theorem 1.3](https://arxiv.org/pdf/2110.01751) to the coprime polynomials $X+1,Y-1$. The resulting bound off the exceptional locus contradicts $\log q\ge\varepsilon a\log 2$ when its tolerance is chosen sufficiently small. In dimension two the proper closed exceptional locus can be chosen as a finite union of torus cosets: each positive-dimensional coset in the theorem is an irreducible curve component. On a recurring coset $X^uY^v=c$ with integers $(u,v)\ne(0,0)$ and with $c$ a fixed positive rational. Reduction modulo infinitely many distinct $q$ gives $c=(-1)^u$, hence $c=1$; omit the finitely many primes dividing the numerator or denominator of $c$. If $v=0$, $X^u=1$ is impossible. Otherwise $Y>1$ is a rational number supported only at $2$ and hence an integral power of $2$. At positive depth its reduced odd denominator is $C>1$. At depth zero $Y=q+1>2$ and $v_2(q+1)=1$, since all binary roots are $1\bmod32$ in H2. Both cases contradict $Y$ being such a power. This proves the claim.

Finally $A(p+1)=q+C<2q$. The left side of the claim is $\log_2(q+C)-\log_2[p+1]_S$. Absorb the additive $1$ by slightly decreasing $\delta$ to obtain $\gamma$.

At fixed $z$, let $S$ contain the four distinguished primes. The cofactor $d_p$ at any vertex is at most $[p+1]_S$. The product of the cofactors in this root tree is $q\prod_{v}(1+1/v)>q$. Thus removing any one site leaves at least $\gamma a$ bits of transfer in this very tree, even if the rest of the binary forest is arbitrarily large. At the root itself $q+1$ must pass a product of size at least $2^{\gamma a}$ to simple children. On the moving branch a large $z$-part can also contribute outside a fixed $S$.

Neither result supplies a uniform upper bound on $a$. The first still allows mass spread over a growing number of sites. In the moving case it also allows a large transfer to $z$ with a large return path. No numerical values of the asymptotic constants or Lean formalizations of these results are claimed.
