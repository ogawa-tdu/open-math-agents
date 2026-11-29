# The abundance of any one infinite prime path is irrational

**Paper theorem.** Let $q_0,q_1,\ldots$ be increasing primes and suppose
$$
q_{j+1}=c_jq_j-1,\qquad c_j\in\mathbb Z,\quad c_j\ge2 .
$$
Then the convergent product $\prod_{j\ge0}(1+1/q_j)$ is irrational. The cofactors may change arbitrarily, including their odd prime factors. The proof uses only the row equations and the primality of all the $q_j$.

Let $C_0=1$ and $C_j=\prod_{0\le i<j}c_i$. Exact telescoping gives
$$
\prod_{i=0}^j(1+1/q_i)=\frac{(q_0+1)C_j}{q_j},\qquad
\frac{q_j}{C_j}=q_0-\sum_{i=1}^j\frac1{C_i}.
$$
Write $\rho=\lim_jq_j/C_j$. Since $C_j\ge 2^j$, $\rho\ge q_0-1>0$. The product therefore has value $(q_0+1)/\rho$. Suppose it is rational, and write $\rho=U/V$ with $U,V$ positive coprime integers. Define
$$
d_j=Vq_j-UC_j,\qquad
\frac{d_j}{V}=\sum_{r\ge1}\frac1{c_jc_{j+1}\cdots c_{j+r-1}} .
$$
In particular $d_j$ is a positive integer, $d_j/V\le 2/c_j\le1$, and $c_j\le2V$. Also $d_{j+1}=c_jd_j-V$.

Let $S$ be the primes dividing infinitely many $c_j$. The bound $2V$ makes the total alphabet of prime divisors finite. Thus there is an index after which every $c_j$ has all its prime divisors in $S$. Retain the original products $C_j$ throughout. Put $V_S=\prod_{\ell\in S}\ell^{v_\ell(V)}$ and $V'=V/V_S$. Eventually $C_j$ is divisible by $V_S\prod_{\ell\in S}\ell$, because the multiplicity of each $\ell\in S$ tends to infinity in $C_j$. The increasing primes $q_j$ eventually exceed every member of $S$. Hence
$$
D_j=\frac{d_j}{V_S}=V'q_j-U(C_j/V_S)
$$
is an integer in $[1,V']$ which is coprime to every member of $S$. In fact its residue modulo each $\ell\in S$ is $V'q_j\ne0$. The recurrence becomes
$$
                     D_{j+1}+V'=c_jD_j .
$$
The entire part of $D_{j+1}+V'$ supported on $S$ equals $c_j$, as $D_j$ has no prime factor in $S$. Thus $D_{j+1}$ determines both $c_j$ and the unique predecessor $D_j$.

For clarity, take the finite directed graph of states and transitions that occur infinitely often along this tail. All other states and transitions stop occurring after a single finite index. Each recurrent state has an outgoing edge and an incoming edge, and incoming edges are unique by the preceding factorization. The number of recurrent edges therefore equals the number of recurrent states. It follows that each recurrent state has exactly one outgoing edge as well. The trajectory is eventually periodic. The associated cofactors, which are determined by the next state, are also eventually periodic.

One period acts on the prime values by $x\mapsto Ax-J$ with fixed $A\ge2$ and integer $J$. Choose a prime $q_j>A$ in a recurring phase. Modulo this prime the map is a permutation. A positive iterate of the residue $0$ returns to $0$, so a later prime in the same phase is divisible by $q_j$. It is strictly larger, a contradiction. This proves the theorem.

## Consequence for the original H2 boundedness question

This part uses the previously proved uniform abundance tail for the H2 candidates (see the handoff's *independent/joint/uniform_tail.md*). Assume an unbounded sequence of binary exponents. After taking a subsequence, the repeated base $w$ is fixed, the third odd repeated base $z$ is fixed or tends to infinity, each exponent at a fixed repeated base is eventually constant or tends to infinity, and membership of every fixed odd prime in the simple support stabilizes. Let $F$ be the resulting set of simple primes. The uniform tail gives
$$
\prod_{q\in F}(1+1/q)=
    \frac{2}{\prod_b(1+b^{-e_b})},
$$
where the finite product takes fixed repeated odd bases with eventually constant exponents $e_b$. This is rational. Furthermore $F$ is infinite: if it were finite, clearing the odd denominators in the equality would give a numerator divisible by 4 on the product of the odd-component abundances (already from $3$ and $5$), while the other side is twice an odd number.

For precision, direct the limiting graph *from smaller simple divisor to larger supplying prime*: draw $r\to q$ for $r,q\in F$ if $r\mid q+1$. These are increasing edges since $r$ is odd. Their outdegree is at most one. Two different larger row primes using the same $r$ would eventually coexist in a single actual candidate, contrary to the simple-prime valuation. A **start** below means a vertex with no smaller predecessor in this graph. These are the reverse of the roots used when drawing a distinguished component at the top and sending its supply towards its smaller children.

If there are finitely many starts, say $s$, there are finitely many merge vertices of indegree at least two. To see this, truncate at height $X$, keeping all vertices at most $X$. All smaller predecessors of each retained vertex remain, so this creates no new starts. The sum of $\deg^-(q)-1$ over non-starts is at most $s$, by counting all edges and using outdegree at most one. The bound holds at every height. After the finitely many starts and merges, there are finitely many increasing paths, of which at least one is infinite. More explicitly, take a height containing all the starts and merges. There are only finitely many edges leaving this truncation; above it there is neither a new start nor a merge, so these edges account for every chain in the remaining graph. Finite chains and the truncation together form a finite complement.

If just one infinite path remained, the rational product for $F$, divided by the finite complement's rational product, would make that path's abundance rational. Its edges satisfy $q_{j+1}=c_jq_j-1$ with even $c_j\ge2$, which contradicts the theorem. Consequently **every such limiting forest has either infinitely many starts or at least two disjoint infinite prime tails**. The second alternative needs no assumption on how often the cofactors receive odd repeated primes. Equivalently, a finite set together with one infinite actual prime path cannot give the limiting support. The same conclusion holds for any decomposition into disjoint actual paths with finite complement and just one infinite path.

When there are finitely many starts and at least two tails, the product of the tail abundances is rational even though each individual tail abundance is irrational. Two arbitrary irrational numbers can have rational product. Whether the arithmetically related prime paths realized here can do so is open. An infinite number of starts also remains possible; this theorem alone gives no upper bound on $a$. The result and its application above are paper proofs.

## A uniform consequence at a finite height

For every integer $K\ge0$ there are finite thresholds $A(K),B(K)$ such that every actual H2 candidate with $a>A(K)$ has, **outside each single actual chain of simple primes**, more than $K$ simple primes at most $B(K)$. The chain can depend on the candidate. One may take the same threshold for $A(K)$ and $B(K)$ by replacing them by their maximum. This is an existence statement and gives no computable numerical threshold by the present proof.

If it failed for some $K$, take candidates $n_j$ with $a_j>j$ and actual chains $L_j$ leaving at most $K$ simple primes $\le j$ outside. Stabilize membership in the simple support and in the selected chain for each fixed prime on a diagonal subsequence, along with the repeated data needed for the rational limiting product. Write $F$ for the limiting simple support, and $L\subseteq F$ for the primes eventually on the selected chains. If there were $K+1$ fixed primes in $F\setminus L$, all would eventually be present below $j$ and outside $L_j$ at the same time. Thus $|F\setminus L|\le K$. Since $F$ is infinite, $L$ is infinite.

Order $L$ increasingly. If $p<r$ are consecutive in $L$, membership in $L_j$ of every prime in the finite interval $[p,r]$ is eventually stable. Thus $p$ and $r$ are eventually consecutive on the same actual chain, and $p\mid r+1$. This rules out the loss of intermediate vertices needed to infer a limiting edge. The increasing list $L$ is therefore itself an infinite prime path; its rational complement is a finite product. This is impossible by the theorem. The threshold holds simultaneously for all choices of the chain.

In particular, in any sequence with $a\to\infty$, the minimum, over individual actual chains, of the number of simple primes outside the chain would tend to infinity. Thus the original H2 boundedness assertion is equivalent to the existence of a fixed $K$ such that each candidate's simple support is covered by one actual chain and at most $K$ additional simple primes. Indeed, if $a$ is bounded then the count of all odd components is bounded by $a+1$, since each shifted odd component contributes at least one factor of two. The empty chain may be admitted. The finite-height version also prevents all the primes outside the chain from escaping past every fixed height for a given $K$. It leaves open many mutually disjoint branches or paths.
