# The odd factor of the modulus at the first-defect cut

These are paper proofs in the large regular Fermat branch at $H=2$. Write $z=2^a+1$ for the seed, $g=v_z(n)$, and $N=(z^g+1)/2$ for the product of the direct simple roots. Both $a$ and $g$ are powers of two, $g\ge a\ge65536$. The complete forest has $g-2$ seed labels counted with multiplicity. The actual row at $p$ is $p+1=c_p z^{k_p}\prod q$, over its simple children, with $c_p\ge2$ even.

Take the set $T$ of all first defects: $c_u>2$ and every strict simple ancestor of $u$ has retained cofactor two. This set is nonempty because there is a unit donor. Freeze those vertices at their actual primes $u$ and remove their proper descendants. The *upper vertices* in what follows exclude the frozen vertices but include every intact side branch, including direct trees with no first defect. Let $B$ be the number of distinct strict ancestors of $T$. Put $H_1$ equal to the product of the resulting direct-root expressions after replacing the label variable by one. It is a positive integer greater than one.

## A size bound using the entire modulus

Let $d\mid g$ be a positive power of two dividing every label of every upper vertex. One can always take $d=2$: when $c_p=2$ and $k_p>0$, the vertex exceeds $z$, hence $p\equiv1\bmod3$. Neither 3 nor 5 can be a child, since their unique owners are 5 and 19. The remaining children are all $1\bmod3$. Thus the row modulo 3 gives even $k_p$. The condition at upper vertices of label zero is automatic. Larger $d$ require checking the labels on the intact side branches as well.

The following two inequalities hold:
$$
1+\frac{\min(4,g/d)}2\,(z^d-1)\ \le\ H_1\ \le\ 2^B\prod_{u\in T}u .
$$

Indeed at every upper node replacing $z^{k_p}$ by one preserves the node value modulo $2(z^d-1)$, by induction through its children and the factor 2 in its row. Frozen primes remain unchanged. Consequently $H_1\equiv N\bmod 2(z^d-1)$. Now
$$
N-1=\frac{z^d-1}{2}\sum_{i=0}^{g/d-1}z^{di}.
$$
The sum is $g/d\bmod4$, since $z\equiv1\bmod4$. The positive integer $2(H_1-1)/(z^d-1)$ is thus $g/d\bmod4$. For a power of two $g/d$, its least possible positive value in this class is $\min(4,g/d)$.

For the upper bound, each upper tree containing no frozen primes has value one at the evaluation point, by induction. In the remaining trees the frozen values are $u$, an upper node replaces the product of its children by twice that product minus one, and there are exactly $B$ such nontrivial upper nodes. Dropping the subtractions gives the claimed upper bound, counting shared ancestors just once.

For $d=2$ we obtain $2^B\prod u\ge2z^2-1$. Already $B\le a-30$: the fixed simple rows of $3,7,19,31,223,607$ consume $2+3+2+5+5+5=22$ binary units and cannot be in $B$ since each has binary cost greater than one. The separate repeated rows $3967,w,z$ consume at least $7+1+1=9$. The full budget is $a+1$. Hence
$$
\prod_{u\in T}u>2^{31}z.
$$
With the two additional compulsory simple primes 7933 and 8191 the constant is $2^{45}$. Their rows consume 1 and 13 units respectively and neither is in $B$: $7933+1=2\cdot3967$ has retained cofactor exceeding two, and $8191+1=8192$. For a singleton frontier the product bound applies to that particular first defect. If there are exactly two, it bounds their product and does not by itself give a lower bound for the smaller one. For any fixed $L\ge1$, if both first defects are at most $z^L$, a dyadic $d\ge2L+1$ as above is impossible by the two displayed bounds and $2^B\le(z-1)/2^{30}$.

It is important not to apply the product bound to only the small members while dropping the other frozen primes. Some first defect is at or above the compulsory unit donor $Q\ge4z-1$. Thus the whole first frontier already contains a prime larger than $z$. No lower bound for the number of small first defects follows by assuming that all of them are below $\exp(\sqrt a)$.

## Supply that must lie below a cut

The following degree bound has a more general scope. Freeze **any nonempty antichain** of actual primes, at their actual values, removing their proper descendants; every remaining unfrozen vertex is upper. The retained even cofactors of upper vertices may be arbitrary. Suppose $d\mid g$, $2d\le g$, $d$ is a power of two, and every upper seed label is divisible by $d$. Write $K$ for the sum of upper labels. Then
$$
K\le g-2d,\qquad \sum_{\text{frozen subtrees}}k_p=g-2-K\ge2d-2 .
$$

Put $H_1$ equal to the contracted root product with the frozen prime constants as above. It exceeds one because upper coefficients are at least two and a frozen prime is greater than one. The congruence still holds, since each upper coefficient is even. As $g/d$ is even, it implies $H_1\equiv1\bmod(z^d-1)$ and thus $H_1\ge z^d$. Furthermore $N\ge H_1z^K$: apply the ordinary contraction at each upper node, writing its child product as $W$. If $W(z)\ge W(1) z^j$ and its own label is $k$, then
$$
c z^k W(z)-1 \ \ge\ (c W(1)-1)z^{j+k}.
$$
Frozen vertices have degree zero for this argument and keep their values. If $K\ge g-d$, these inequalities give $N\ge z^g$, contradicting $N=(z^g+1)/2<z^g$. Since $d\mid K,g$, the degree bound follows.

In particular one can freeze the first vertex on each path with $d\nmid k_p$, taking the union of these vertices wherever they occur. For dyadic $2\le d\le g/2$ the cut is nonempty by the actual unit donor. At least $2d-2$ units must be at or below these first failures of divisibility. For example, with $d=4$ at least six units lie at or below the first labels not divisible by four, with no bound on the other labels or on depth. This concerns entire descendant subtrees; those six units need not occur at six different vertices or even on six different rows.

## A residue bound at every binary scale

More strongly one may retain the remainders of the labels at *each individual node* without freezing any subtree. For every $d=2^j$ with $1\le j<\log_2 g$,
$$
\sum_p \left\lfloor k_p/d\right\rfloor\le g/d-2,\qquad
\sum_p(k_p\bmod d)\ge2d-2.
$$

Write $k_p=d\ell_p+s_p$ with $0\le s_p<d$, use the actual coefficient $c_p z^{s_p}$ at the node, and use $\ell_p$ as its new label in a variable $Y$. The root product evaluated at $Y=z^d$ is $N$. Its value $W$ at $Y=1$ exceeds one, because the unit donor has $s_p=1$ and all other coefficients are at least two. Congruence of the polynomial evaluations gives $W\equiv N\equiv1\bmod(z^d-1)$, the second congruence using the even integer $g/d$. Thus $W\ge z^d$. The same contraction now gives $N\ge W (z^d)^{\sum\ell_p}$. As $N<z^g$, $\sum\ell_p\le g/d-2$. Subtracting $d\sum\ell_p$ from $g-2$ proves the second assertion.

In particular, at $d=4$, the sum of the residues of the labels modulo four is at least six, even when vertices with nonzero residue occur at unrelated depths. For $0<j<h=\log_2g$, the low $j$ bits of $g-2$ have value $2^j-2$. The inequality shows that there is at least one carry out of these $j$ bits when adding all $k_p$. If $s_2$ denotes the binary digit sum, it follows that
$$
\sum_p s_2(k_p)\ge 2(h-1).
$$
Indeed the sum of the digit sums exceeds $s_2(g-2)=h-1$ by the sum of all the carry multiplicities. This follows by summing the bit-column equations $b_i+C_i=e_i+2C_{i+1}$, where $b_i$ counts operand bits, $e_i$ is the output bit and $C_i$ is incoming carry with $C_0=0$. The carry multiplicities can exceed one. The conclusion controls bits in the actual labels and does not charge each bit as a distinct binary unit in a vertex row.

As an abstract multiset, two copies of each $2^i$ for $0\le i\le h-2$ sum to $g-2$ and give equality $2d-2$ at every one of these scales and $2(h-1)$ in the digit-sum bound. This example specifies weights only.

## A barrier even with two distinct primes

Here is the limitation of deducing a *third* first defect from the two lowest terms and the row congruences alone. Fix the numerical seed parameters of this branch, write $m=v_2(2g)$ and use the established bound $g\le2^{a-30}$, so $m<a+2$. For every positive integer $D$ coprime to $N$, there exist arbitrarily large distinct primes $u,v$ such that

* $v_2(u-1)=v_2(v-1)=m$ and $u,v\equiv1\bmod3$;
* $3967\mid u+1$, $w\mid v+1$, and no odd prime outside $\{3967,w\}$ divides both shifts;
* $uv\equiv N\bmod\operatorname{lcm}(D,2(z^2-1),z)$, and both $u,v$ are quadratic nonresidues modulo $z$.

To see this put $L=\operatorname{lcm}(D,2(z^2-1),z,3967,w)$. The integer $N$ is a unit modulo $L$. Indeed $N\equiv1\bmod 2(z^2-1)$, $2N\equiv1\bmod z$, and its prime divisors are direct roots, each $1\bmod 2g$ and hence larger than $3967,w$. Choose a unit residue $U$ separately at the prime powers exactly dividing $L$:

* at the power of 2, use $U=1+2^m$;
* at the power of $z$, take any lift of a quadratic nonresidue modulo $z$;
* at the power of $3967$, take $U=-1$, and at the power of $w$ take $U=-N$;
* at every other odd prime power take $U=1$.

Combine these by CRT, and set $V=NU^{-1}\bmod L$. The 2-parts of $U-1$ and $V-1$ both have valuation $m$, since the modulus includes $2^{a+2}$ and $N\equiv1\bmod 2^{a+2}$. At $z$, $N\equiv1/2$ is a square by $z\equiv1\bmod8$, so $V$ also has the required nonsquare residue. In particular neither residue is $-1\bmod z$. Since $3\mid z+1$, both residues are 1 modulo 3. The chosen residues are $-1$ at the required repeated primes. The nonsquare residues implement the quadratic-character condition of an actual direct prime with this minimal valuation, by reciprocity and the required order $2g$.

By Dirichlet's theorem, choose a prime $u$ in the class $U\bmod L$ as large as desired. For every odd prime $t\mid u+1$ with $t\nmid L$, add the condition $v\equiv1\bmod t$ to $v\equiv V\bmod L$. The resulting class is a unit by CRT, so there are arbitrarily large primes $v$ in it. Of the odd primes dividing $L$, only $3967,w$ could divide $u+1$ by the prescribed residues. This proves the claim. [Dirichlet's theorem on primes in arithmetic progressions](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf)

These primes give two depth-zero cut values passing the congruence tests, including arbitrarily many binary digits, and their shifts already contain genuine factors from the two permitted repeated bases. They can be chosen larger than $N$ and therefore do not divide the seed row. The argument does not constrain all prime factors of their individual shifts to the allowed support. It is a barrier for congruence-only reasoning; the exact factorization $2\prod P=z^g+1$ and the ownership and budgets over the full forest retain additional information.
