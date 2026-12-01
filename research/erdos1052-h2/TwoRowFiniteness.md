# Two-row finiteness for the H2 branch of Erdős 1052

We study the uniform bound on the exponent of 2 in H2 of [PR #55857](https://github.com/lefttosolve2/open-math-agents/pull/55857), using the fixed and moving branches of [PR #92981](https://github.com/lefttosolve2/open-math-agents/pull/92981). These are paper proofs. The repeated primes are $2,R,w,z$, with $R=3967$ and $w$ in the established finite list. Write $a=v_2(n)$. For a distinguished prime $b$, write $x_b=b^{v_b(n)}$. The simple primes $V_b$ consist of the roots dividing $x_b+1$ and their descendants, with children of $q$ the simple prime divisors of $q+1$. Every simple prime occurs exactly once among all shifted factors, so the four rows partition these primes. All logarithms in this note are natural.

**Theorem 1.** Across all H2 candidates, including varying $z$, H2 is equivalent to a uniform upper bound on $|V_2|+|V_z|$. More precisely, along any sequence with $a\to\infty$,
$$
\liminf\frac{|V_2|+|V_z|}{\log\log a}\ \ge\ \frac1{\log 2}.
$$
When $z$ is fixed, a uniform bound on $|V_2|$ alone is equivalent to H2 on that subfamily.

### Cancellation and the moving prime

For each row put
$$
A_b=(1+1/x_b)\prod_{q\in V_b}(1+1/q),\qquad N_b=x_b A_b .
$$
The four $A_b$ have product two, and each lies strictly between one and two. In the expression for $N_b$, every denominator $q\in V_b$ cancels with its unique occurrence in $x_b+1$ or in its parent's shift. Thus $N_b$ is an integer supported on $\{2,R,w,z\}$, $N_b<2x_b$, and $2^{|V_b|}\mid N_b$.

Fix $b\ne z$. Write $m=v_z(N_b)$ and $H=v_z(n)-v_z(N_z)$. The product identity gives $H=\sum_{d\ne z}v_z(N_d)$. If $m>0$, both $H,m$ are positive and
$$
A_b^H A_z^m\quad\text{is supported on }\{2,R,w\}.
$$
For $b=2$, the H2 seed satisfies $z\mid 2^a+1$, so $m>0$. The following argument works for every such pair $b,z$.

Write $T=\max(\log x_b,\log x_z)$. Merge the two lists of denominators $x_i$, consisting of the distinguished powers and simple primes, and order them increasingly. Their combined length is $t=2+|V_b|+|V_z|\ll 1+T$ by the divisibility just proved. For a prefix of length $j<t$, write $P_b,P_z$ for the respective prefix products of $1+1/x_i$ and put $S_j=1+\sum_{i\le j}\log(x_i+1)$. The residual
$$
U=(A_b/P_b)^H(A_z/P_z)^m>1
$$
satisfies $\log U\le\max(H,m)t/x_{j+1}$. We have $m\le H\le v_z(n)\ll1+T$. Each of the exponents at $2,R,w$ in $A_b^H A_z^m$ is $O((1+T)^2)$, since $x_d<N_d<2x_d$ for $d=b,z$.

For a positive rational $r=u/v$ in lowest terms write $h(r)=\log\max(u,v)$. In particular $h(P_b),h(P_z)\le S_j$. We use the rational case of Matveev's theorem. For at most five positive rational bases $r_i$, integer exponents $|k_i|\le B$, $B\ge2$, and $\prod_i r_i^{k_i}\ne1$, it gives
$$
\log\left|\prod_i r_i^{k_i}-1\right|
\ \ge -C(1+\log B)\prod_i\max(1,h(r_i)).
$$
Here and below the effective constants may depend on $R$ and the finite list for $w$. Omit trivial bases and zero exponents. Applying the bound to $U$, with possible bases $2,R,w,P_b,P_z$, gives $\log(U-1)\ge-C\log(2+T)S_j^2$. If $\log U\le1$, use $U-1\le e\log U$ and the upper bound above. If $\log U>1$, the upper bound already gives $x_{j+1}\le\max(H,m)t$. Increasing $C$ in the two cases gives
$$
S_{j+1}\le C\log(2+T)S_j^2 .
$$
Starting with $S_0=1$ and noting $S_t\ge T$ proves
$$
T\le [C\log(2+T)]^{\,2^t-1}.
$$
In particular $t\ge(1-o(1))\log\log T/\log2$ as $T\to\infty$. For $b=2$, $T\ge a\log2$. This proves the quantitative assertion. A uniform bound on $t$ bounds $a$. The reverse implication is elementary. Each simple vertex supplies at least one factor of two, and the total two-adic valuation of all shifted factors is $a+1$.

### When one of the two forests stays small

If one of the two rows has at most $k$ denominators including its distinguished power, the length $L$ of the other row obeys
$$
L\gg_k \left(\frac{\log a}{\log\log a}\right)^{1/(k+1)}
$$
along any sequence with $a\to\infty$, including varying $z$. Here the pair is the binary and the exceptional row. To see this, track the two prefix heights separately. Put $s_i=1+\sum\log(x_j+1)$ on row $i$. The proof above gives $s_i'\le B s_i s_{i'}$ on updating row $i$, with $B=C\log(2+T)\ge 2$. Thus $B s_i$ is bounded by $B^{d_i}$, starting from $d_1=d_2=1$, if an update replaces the corresponding exponent by $d_1+d_2$. A block of $h$ updates in one row multiplies the maximum exponent by at most $h+1$. The sparse row contributes at most $k$ single updates and separates the other row into at most $k+1$ blocks. Hence
$$
\log T\le 2^k(1+L)^{k+1}\log B.
$$
The asserted estimate follows using $T\ge a\log 2$ and eventual monotonicity of $\log T/\log(C\log(2+T))$.

### One row with fixed support

With $z$ fixed, apply the same proof to a single row $b$, now with $T=\log x_b$, $t=1+|V_b|$, $U=A_b/P_b$, and bases $2,R,w,z,P_b$. There is only one prefix height and all other heights are bounded. The resulting estimate is
$$
T\le[C_z\log(2+T)]^t .
$$
Thus $t\ge(1-o(1))\log T/\log\log T$ if $T\to\infty$. In particular the binary row suffices in Theorem 1 for fixed $z$. If $z$ varies and $z\le a^D$ for fixed $D$, retaining the height factor $1+\log z$ gives the binary-row lower bound $\liminf |V_2|\log\log a/\log a\ge 1/2$. For $b\ne z$ and $z\nmid N_b$, the single-row estimate uses only $2,R,w,P_b$ and holds uniformly in $z$.

### Suppressing chains in the fixed-support case

**Theorem 2.** Let $M_b$ count the simple vertices of $V_b$ other than those with exactly one simple child $r$ and $q+1=2r$. For fixed $z$ and bounded $M_b$, $x_b$ ranges over a finite set. Consequently boundedness of $M_2$ alone is equivalent to H2 on any fixed-$z$ subfamily.

In a full row write $q=C_q\prod r-1$ for each simple vertex, where the product is over its children. At the source, $x_b+1=C_0\prod r$ with the product over the roots. All $C$'s are positive integers supported on $S=\{2,R,w,z\}$. A maximal chain of $\ell\ge1$ vertices satisfying the excluded condition, immediately above a vertex $r$ counted by $M_b$, has top $2^\ell r-2^\ell+1$. Every such chain ends above a different counted vertex, since every simple prime has a unique supplier, and leaves are counted. Thus there are at most $M_b$ such chains.

Expand $C_0\prod r$ recursively, keeping repeated terms separate. At a counted vertex the number of terms is at most twice the product of its children's term counts. A chain adds at most a factor of three to the term count of its bottom vertex. There are at most $6^{M_b}$ root-product terms, all signed integral $S$-units divisible by $C_0$. For an odd source, $2\mid C_0$. For the binary source, $z\mid C_0$ by the H2 seed condition.

Move $x_b$ and $1$ to the root-product side with negative signs. Among the resulting zero subsums containing $-1$, choose one minimal by inclusion. Any proper zero subsum avoiding $-1$ could be deleted, so this subsum is nondegenerate. It must contain $-x_b$, since reduction modulo the indicated divisor $2$ or $z$ makes a sum of $-1$ and root-product terms alone nonzero. The remaining signed terms in the subsum sum to $1$, have no vanishing nonempty subsum, and include $-x_b$. For fixed $S$ and bounded length, the Evertse–Schlickewei–Schmidt theorem gives finitely many such tuples of signed $S$-units. Hence the possible $x_b$ form a finite set.

Theorem 1 leaves open a uniform upper bound for the combined row counts. Theorem 2 leaves open a uniform bound for the number of vertices surviving compression. For an outgoing transfer of at least $c a$ bits from row $b$ to another distinguished prime (the valuation contributed by the row times the base-two logarithm of that prime), $\log x_b\ge c a\log 2-\log 2$ because $N_b<2x_b$. Thus the fixed-support bounds apply at every source on a directed cycle where all transfers exceed that threshold. A sequence with growing row counts remains to be excluded.

### References

- [E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers II*, Izvestiya: Mathematics 64 (2000), 1217–1269](https://doi.org/10.1070/IM2000v064n06ABEH000314).
- [J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836, Theorem 1.1](https://arxiv.org/abs/math/0409604).
- [M. V. Subbarao and L. J. Warren, *Unitary perfect numbers*, Canadian Mathematical Bulletin 9 (1966), Theorems 3–4](https://doi.org/10.4153/CMB-1966-018-4).
