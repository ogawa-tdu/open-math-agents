# A separate supply bound for each distinguished root at a fixed seed

Fix the odd repeated primes $R=3967,W=22531,Z=65537$, and write $S=\{2,R,W,Z\}$. The argument works for every fixed choice of the repeated bases in the same H2 classification. The constants below can depend on $S$. Uniformity in an unbounded seed $Z$ is not asserted. These are paper proofs using the $p$-adic Subspace Theorem and, for the effective estimate, Matveev's theorem.

## Cutting one of the four trees

For each simple odd prime $p$ dividing $n$, exactly one component $x$ supplies $p$, meaning $p\mid x+1$. Following this map terminates at one of the four distinguished components. Indeed, a simple owner $q$ satisfies $q\ge2p-1>p$. Let $V_r$ be the entire set of simple primes terminating at the row for $r\in S$, and write $X=r^{v_r(n)}$. A simple prime in an odd root's tree is smaller than $X$. For the binary root $X=2^a$, a simple divisor of $X+1$ is also smaller than $X$, since $Z\mid X+1$ and $Z$ is repeated. The four sets $V_r$ are disjoint.

For $2\le Y<X$, retain the root and all $q\in V_r$ with $q>Y$. Define $D_r(Y)$ as the product of the simple $p\le Y$ that are consumed by these retained shifts. A factor of $D_r(Y)$ belongs to $V_r$. Consider the partial abundance of the retained components, in lowest terms:
$$
H=\left(1+\frac1X\right)\prod_{\substack{q\in V_r\\q>Y}}\left(1+\frac1q\right)
   =\frac{N}{Q},\qquad Q=r^h,\qquad N=\beta D_r(Y).
$$
Here $\beta$ is an integer supported on $S$, $Q\mid X$, and $\gcd(N,Q)=1$. Each retained simple prime cancels exactly once, since its owner is retained. The only possible uncancelled denominator is a factor of $X$. The global valuation bound and the unique use of simple primes give precisely the stated numerator. The other distinguished rows are omitted, hence $1<H<2$ and $Q<N<2X$. The reduced fraction is essential.

The number of retained rows is at most $2+\log_2 X$. For an odd root, every retained shift contributes at least one power of two to $N$, and all denominators are odd. For the binary root there are at most $a+1$ simple primes in the whole candidate, by the valuation at 2. Thus, with an absolute constant $C$,
$$
0<H-1\le2\log H\le C\frac{\log(2X)}Y.
$$

**Row theorem.** Given $0<\eta<1$, $0<\epsilon<1$, there is $X_0(S,\eta,\epsilon)$ such that, whenever $X\ge X_0$ and $X^\eta\le Y<X$,
$$
                         D_r(Y)>Y^{\,1-\epsilon}.
$$
The product can be restricted to primes outside any prescribed finite set by enlarging $S$ in the proof (or by absorbing a fixed product and slightly decreasing $\epsilon$ first). For different roots these crossing products use disjoint simple primes. In particular, the binary tree on its own must satisfy this restriction even if all the odd components are smaller than $2^a$.

To prove it, suppose to the contrary that a sequence with $X\to\infty$ has $D_r(Y)\le Y^{1-\epsilon}$. At the infinite place use the two independent forms $y,y-x$ on $(x,y)=(Q,N)$, and at every prime in $S$ use $x,y$. Since $Q$ is $S$-smooth and the $S$-part of $N$ is exactly $\beta$, the product of the absolute values at all these places equals
$$
\frac{N(N-Q)}{Q\beta}=D_r(Y)(H-1)
 \le C\log(2X)Y^{-\epsilon} < N^{-\eta\epsilon/2}
$$
for sufficiently large $X$, using $N<2X$. The primitive vectors $(Q,N)$ must lie on finitely many rational lines. This is Schlickewei's $p$-adic Subspace Theorem in dimension two. The ratios $N/Q$ on these lines take only finitely many values, whereas $H>1$ and $H\to1$. This contradiction proves the result. No effective value of $X_0$ follows from this proof. [Schlickewei's theorem, statement 1.1 in Evertse's lectures](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

## At the binary cutoff even for very large odd powers

Set $B=2^a$. If any odd row exceeds $B$, take *all* the odd rows above $B$, regardless of which odd root is their terminal. Each high simple prime is consumed by a higher simple row or by a high odd repeated row: it cannot divide $B+1$, because the only prime divisor of $B+1$ larger than $B$ could be $B+1$ itself, and this would be repeated $Z$. Thus the partial abundance again has reduced numerator $N=\beta D$ and $S$-smooth denominator $Q$. Here $D$ consists precisely of the small simple primes consumed by high **odd** shifts. The binary shift contributes no factor to $D$.

In the numerator $\beta$, each odd repeated base whose power exceeds $B$ has already been cancelled by its full row denominator. Each of the other odd bases contributes at most its own full power, at most $B$. The power of two in $\beta$ is at most $2^{a+1}$. Consequently $\beta\le 2B^4$. The partial abundance is in $(1,2)$ and differs from 1 by at most $2(a+1)/B$, using the count of odd rows. If $D\le B^{1-\epsilon}$, then $Q<N\le 2B^5$. The same forms now have absolute-value product at most $2(a+1)B^{-\epsilon} < N^{-\epsilon/6}$ for large $a$. The finite-lines contradiction again applies, **even when the largest odd power is superpolynomial in $B$**.

In particular, for every fixed $\epsilon>0$ and sufficiently large $a$, a nonempty high odd forest requires $D>2^{(1-\epsilon)a}$ (for $\epsilon\ge1$ this follows from a smaller $\epsilon$). This is additional to the transfer of repeated bases in the opposite factor cancellation. A proof of $D\le2^{(1-\epsilon)a}$ on an entire fixed-seed high subfamily would bound $a$ on that subfamily. Existence of such an upper estimate remains open.

## An effective estimate and a finiteness equivalence for the binary tree

Matveev's effective lower bound, in the rational case, gives
$$
  \log Y\le C_S (1+\log\log(2X))(1+\log D_r(Y)),\qquad 2\le Y<X .
$$
Indeed $H=D_r(Y)\prod_{c\in S}c^{m_c}$ with $|m_c|\le\log_2(2X)$. Apply the nonzero multiplicative linear-form bound to $H-1$, omitting $D_r(Y)$ if it equals one and omitting factors of exponent zero. The rational integer $D_r(Y)$ has height $\log D_r(Y)$, and its exponent is one. All other bases have fixed heights. Combine the resulting lower bound with $H-1\le C\log(2X)/Y$ and enlarge $C_S$ to cover small $X$. [Matveev's estimate in multiplicative form, Theorem 2.3](https://link.springer.com/article/10.1007/s10998-025-00649-x)

Let $p_1<\cdots<p_t$ be the simple members of the one tree $V_r$, $p_{t+1}=X$, and $B_j=\prod_{i\le j}p_i$, $B_0=1$. At $Y=p_{j+1}-1$ one has $D_r(Y)\mid B_j$. With $L=1+\log\log(2X)$ it follows that $\log p_{j+1}\le C'_S L(1+\log B_j)$. Iterating yields
$$
 \log X\le (1+C'_S L)^{t+1}.
$$
Thus as $X\to\infty$,
$$
 |V_r|\ \ge\ (1-o(1))\frac{\log\log X}{\log\log\log X}.
$$
In fact the same asymptotic lower bound already holds for the number of simple vertices of this tree up to $X^\eta$ for any fixed $0<\eta<1$, by stopping at the first $p_{j+1}>X^\eta$ (possibly $X$). These bounds are uniform over the exponents and populations of the other three trees.

For fixed $S$ a uniform bound on the number of simple members of the **binary tree alone**, even just those up to $2^{\eta a}$ for one fixed $\eta>0$ less than 1, now suffices to bound $a$ effectively. In the other direction bounded $a$ implies finiteness by the previously verified H2 equivalence. The counting upper bound needed for completion is not known. The estimates are local to each fixed set of bases. Allowing a moving $Z$ changes both the places and the logarithmic heights in the Diophantine theorems.

## Virtual binary roots for every divisor of the odd exponent

Write $a=16m$ with $m$ odd. For every divisor $d\mid m$, put $u=16d$, $X=2^u$. The odd quotient $m/d$ gives $X+1\mid 2^a+1$. Start with all actual simple prime factors of $X+1$, then include all their simple descendants in the true binary tree. Denote the resulting set by $V(d)$. The virtual row $X+1$ replaces the actual binary row solely in the following rational product. Every direct simple factor is $<X$, because $65537\mid X+1$ and $65537$ is repeated. Every indirect descendant is smaller than its owner. For $2\le Y<X$ put
$$
 H_d(Y)=(1+1/X)\prod_{q\in V(d),\,q>Y}(1+1/q)=N/Q
$$
in lowest terms. All simple denominators cancel by the owner argument. A retained direct factor of $X+1$ occurs once there because the actual full numerator uses it exactly once. Every other retained simple row cancels in its retained actual owner. The small simple factors in the retained shifts occur once as well. Consequently $Q\mid X$ and $N=\beta D_d(Y)$, where $\beta$ is supported on $S$ and $D_d(Y)$ is the squarefree product of simple factors $\le Y$ in the retained shifts (virtual root included).

The chosen simple-row product is less than 2 by the global abundance identity. Therefore $1<H_d(Y)<2(1+1/X)<4$, whence $N<4X$. If there are $k$ retained simple rows, $v_2(H_d(Y))\ge k-u$. If $k\ge u+2$, the dyadic denominator forces $H_d(Y)$ to be an integer divisible by 4. This contradicts $H_d(Y)<4$. Thus $k\le u+1$ independently of $m/d$. In particular,
$$
 0<H_d(Y)-1\le 4\log H_d(Y)\le4(u+2)/Y.
$$
All the one-tree proofs above now apply, uniformly over $d,m$ with the same fixed $S$ (replace $2X$ by $4X$ where necessary). For fixed $\eta,\epsilon\in(0,1)$ and sufficiently large $d$, $D_d(Y)>Y^{1-\epsilon}$ for every $X^\eta\le Y<X$. Also, as $d\to\infty$, the number of members of $V(d)$ at most $X^\eta$ is at least $(1-o(1))\log\log X/\log\log\log X$, with effective control via the logarithm bound above.

If $d,e\mid m$ are coprime, $V(d)$ and $V(e)$ are disjoint. Indeed $\gcd(2^{16d}+1,2^{16e}+1)=2^{16}+1=65537$ by the gcd identity for odd exponents. Their direct simple factors are disjoint and each simple prime has a unique path to the actual binary row. Thus distinct prime powers belonging to different primes dividing $m$ give simultaneous constraints on disjoint collections of actual simple rows. It suffices to bound the cardinality of the small part of $V(d)$ only for the largest exact prime power $d\Vert m$ (largest among the $p^{v_p(m)}$). This would effectively bound $d$, hence also $m$, since $d\le K$ implies $m\mid\operatorname{lcm}(1,\ldots,\lfloor K\rfloor)$. The case $m=1$ is already bounded.

## An odd repeated factor is compulsory inside the binary forest

Use the fixed-pair valuation fact $v_{65537}(2^a+1)=1$ and that neither $3967$ nor $22531$ divides $2^a+1$; a proof is given in the companion `owners_binary_blocks.md`. Write $B=65536$ and $Z=B+1$. Suppose no $q\in V(d)$ has any of $R,W,Z$ as a divisor of $q+1$. In the complete virtual product, all simple factors cancel and the sole remaining odd numerator factor is $Z$. The virtual abundance is therefore $Z/2^h$ for an integer $h$. For $d>1$, this lies strictly between $1$ and $2(1+B^{-d})$, which forces $h=16$. For $d=1$ the direct simple factor set is empty and the same formula follows immediately. Consequently the product over just the simple components is
$$
 P(d)=\prod_{q\in V(d)}(1+1/q)=\frac{1+B^{-1}}{1+B^{-d}}.
$$
Two consequences follow without a Diophantine theorem.

* If two distinct odd primes $p,s$ divide $d$, the disjoint forests $V(p),V(s)$ inherit the same hypothesis. But $P(d)\ge P(p)P(s)\ge P(3)^2>1+B^{-1}>P(d)$. The strict comparison follows from $(1+B^{-3})^2<1+B^{-1}$. Thus every such $d>1$ is a prime power. For $d=p^k$, the new layer $V(p^k)\setminus V(p^{k-1})$ has product $(1+B^{-p^{k-1}})/(1+B^{-p^k})$. This is strictly between 1 and $1+B^{-p^{k-1}}$, so the layer is nonempty and every new member exceeds $B^{p^{k-1}}$. It includes a leaf of the actual simple forest: the newly added direct components are distinct from the older ones, and uniqueness of the simple owner makes all their subtrees disjoint from the older forest. Each new leaf has $q+1$ a power of two and is thus a Mersenne prime above that threshold.
* For the **full** binary forest $d=m$, the same hypothesis always leads to a contradiction, even if $m=1$. Its actual abundance (including the binary row) would be $Z/B$. The remaining rows would have abundance $2B/Z$ and the sum of the 2-adic valuations of their shifts would be 17. For these remaining rows $R^e+1$ consumes seven units, since $e$ is odd and $R+1=3968=2^7\cdot31$. The rows for $W$ and $Z$ each consume at least one. The prime 31 is simple: the only repeated odd primes are $R,W,Z$. It divides $R^e+1$, so its unique owner is the $R$ row and it belongs to the remaining rows. Its shift consumes five more units. Hence after these four rows there are at most $17-7-1-1-5=3$ odd simple rows. The product of abundances of at most three distinct odd primes is at most $(4/3)(6/5)(8/7)$. Consequently the entire complement would have abundance at most
$$
 (1+1/3967)(1+1/22531)(1+1/65537)
 \frac{32}{31}\frac43\frac65\frac87
 <1.90<\frac{2B}{Z}.
$$
This proves that **some actual binary-forest simple prime $q$ has $R$, $W$, or $Z$ dividing $q+1$**. It also excludes $m=1$, for which the actual forest is empty. The proof does not bound the depth of $q$, distinguish its repeated divisor, or put an upper bound on $m$.

## An effective version with a smaller positive exponent

Matveev's original Corollary 2.3 with the weighted parameter in (1.3) improves the effective estimate at polynomial cutoffs. For $D>1$, put $D$ last among the bases in $\log H$. Its coefficient is 1, its logarithmic height is $\log D$, and the products $|m_c|\log c$ of the fixed-base weights and coefficients are at most $U=\log(4X)$ (use numerator and denominator in lowest terms). Thus the weighted parameter is at most $\max(1,U/\log D)$. The degree of the number field is one. Since $H>1$, its logarithm is nonzero, so Corollary 2.3 gives
$$
 \log Y \le C_S h(1+\log^+(U/h))+O(1+\log U),
 \qquad h=\max(1,\log D).
$$
Here $\log^+ t=\max(0,\log t)$ and one uses $0<\log H\ll U/Y$. When $D=1$ the original unweighted bound gives the same conclusion. If $Y\ge X^\eta$ then $D\ge X^{c(S,\eta)}$ for sufficiently large $X$, with both $c>0$ and the threshold effectively computable: divide by $U$ and use $t(1+\log(1/t))\to0$ as $t\downarrow0$. This effective exponent can be very small. The near-optimal exponent $1-\epsilon$ relative to $Y$ above still uses Schlickewei and has an ineffective threshold.

**Original references.** H. P. Schlickewei, “On linear forms with algebraic coefficients and diophantine equations”, *Journal of Number Theory* 9 (1977), 381–392. [DOI 10.1016/0022-314X(77)90073-7](https://doi.org/10.1016/0022-314X%2877%2990073-7). J.-H. Evertse's Theorem 1.1, linked above, gives the primitive-integer-vector formulation used here. E. M. Matveev, “An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II”, *Izvestiya: Mathematics* 64 (2000), 1217–1269, Corollary 2.3 and formula (1.3). [DOI 10.1070/IM2000v064n06ABEH000314](https://doi.org/10.1070/IM2000v064n06ABEH000314).
