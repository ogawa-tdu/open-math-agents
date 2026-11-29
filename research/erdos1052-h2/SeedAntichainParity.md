# A topmost unit donor is compulsory

The result of this note is a paper proof. Let the repeated odd primes of a regular H2 candidate be $R=3967,w,z$, with $w\le44089$, $w\equiv1\pmod3$, $z=2^a+1$ prime, $a=v_2(n)\ge65536$, and $g=v_z(n)$. We use the established candidate conditions $a\mid g$, $e=v_R(n)$ odd, and the seven compulsory simple primes including 31. Set $H=2$. Let the roots be the simple factors of $z^g+1$ and the children of each simple vertex $p$ be the simple factors of $p+1$. A donor means $k_p=v_z(p+1)>0$. It is topmost if it has no strict donor ancestor.

**Theorem.** There is a topmost donor with $k_p=1$. It occurs strictly below one of the roots of the seed forest. All the simple primes strictly above it on its path to the seed row supply zero copies of $z$. No upper bound on any depth, other label or number of donors is assumed.

## An antichain records supply above and below it

Take a nonempty antichain $T$ of donors in the complete forest below a repeated prime row $N=b^v+1$. We first use $b\ge7$. Let $K_u$ be the sum of all $b$-labels in the subtree including $u$, let $S_u$ be the sum in its strict simple ancestors, and put
$$
K=\sum_{u\in T}K_u,\qquad m=\min_{u\in T}(S_u+k_u).
$$
Descendant subtrees of $T$ are disjoint. Replace each $u\in T$ by the integer $-1$, leaving its strict ancestors' actual coefficients and all off-path values intact. Denote the altered integer by $N'$. For a single substitution the difference equals $u+1$ times the slope above it. The slope is a product of the coefficient at each strict ancestor and of sibling values. Even after earlier substitutions in incomparable subtrees, those coefficients retain all $S_u$ copies of $b$. Therefore $N'\equiv1\pmod{b^m}$, by telescoping the substitutions; $m\le v$ by the global supply budget on an actual path. The [cut estimate](SeedDonorCuts.md) gives
$$
 |N'|\le N\prod_{u\in T}\frac2{u-1}<2(1+b^v)b^{-K}.
$$
For clarity, the second inequality applies to the full masses $K_u$: for a nonleaf the truncated product of the local unitary ratios is at most 2 and its binary cost is at least two, giving $u\ge2b^{K_u}$. For a leaf one has $u+1\ge 2b^{K_u}$. The exceptional leaves $u=2b^{K_u}-1$ have distinct positive $K_u$; their correction product in the denominator exceeds $1-\sum_{j\ge1}b^{-j}>1/2$. The unchanged cofactor of the root product is even. Thus $N'\ne1$ and $b^m\le1+|N'|$. If $K+m\ge v+1$, this would give $b^m<3+2b^{m-1}<b^m$ for $b\ge7$. Consequently
$$
 K+m\le v.
$$

## Rigidity at equality in the actual seed forest

For the Fermat seed the entire row is $N=z^g+1=2\prod p$, where the product runs over the roots, each of multiplicity one. Indeed $a$ is a power of two and divides $g$, so for every odd prime $p\mid z^g+1$ the order of $z$ modulo $p$ is a multiple of $2a$; hence $p>R,w$. The seed itself does not divide the row. Also $z\equiv1\pmod4$ gives $v_2(N)=1$. After every cut, all replaced or reconstructed vertices are odd and $N'\equiv2\pmod4$.

If $K+m=g$, the cut bound gives $|N'|<2(z^m+z^{m-g})\le2(z^m+1)<3z^m-1$. Write $N'=1+t z^m$. As $z\equiv1\pmod4$, the integer $t$ is $1\bmod4$. Every such integer other than 1 would give $|N'|\ge3z^m-1$. Hence
$$
 N'=1+z^m.
$$
Its sign is positive. Each reconstruction $c\prod x_i-1$, with positive even $c$ and odd nonzero factors, preserves the sign of the input product. Thus the sign of $N'$ is $(-1)^{|T|}$. Equality requires an even number of cuts; if $|T|$ is odd, $K+m\le g-1$.

## Excluding the absence of topmost unit donors

Suppose every topmost donor has weight at least 2. Take all of them for $T$. Every positive internal label is in one of these subtrees and the strict ancestors of their roots have zero label. Thus $K=g-2$, $S_u=0$, and $m=2$ by the rank bound. In particular $K+m=g$ and $N'=z^2+1$. The first cut inequality now requires
$$
 \prod_{u\in T}\frac{u-1}{2z^{K_u}}
 \ \le\ \frac{1+z^g}{z^{g-2}(1+z^2)}<1.
$$

In fact if a single topmost donor subtree is not an exceptional leaf, this product exceeds one. To see this, 31 is a simple prime and $31\mid R^e+1$ because $31\mid3968$ and $e$ is odd. Its unique owner is the $R$ row, outside the entire seed forest. For any donor subtree $V_u$, its product $\prod_{p\in V_u}(1+1/p)$ is therefore at most $2/(1+1/31)=31/16$. Cancelling simple children gives
$$
 u\prod_{p\in V_u}(1+1/p)=2^{B_u}z^{K_u}M_u,\qquad M_u\ge1,
$$
where $B_u$ is the total binary cost. If $u$ is not a leaf, $B_u\ge2$, so $(u-1)/(2z^{K_u})\ge32/31-1/(2z^{K_u})>101/100$. If it is a leaf different from $2z^{K_u}-1$, its even cofactor gives $u+1\ge4z^{K_u}$ and the same strict lower bound. All exceptional leaves have different $K_u\ge2$. The product of their factors $1-z^{-K_u}$ is at least $1-1/(z(z-1))$. Since $(101/100)(1-1/(z(z-1)))>1$ for $z\ge16$, even one nonexceptional subtree contradicts the cut inequality.

All topmost donors must therefore be exceptional leaves. They include every donor, and their weights are distinct. These primes are larger than the fixed exceptions 3 and 5, so by the candidate residue restriction they are $1\bmod3$. As $z\equiv-1\pmod3$, the condition $2z^{k_u}-1\equiv1\pmod3$ makes every $k_u$ even. The smallest weight is 2. There is at least one more weight since $g\ge a>4$. Applying the antichain bound to all the leaves except the weight-2 leaf gives $g-4+k_{\rm next}\le g$. Thus the second smallest weight is 4. Both $2z^2-1$ and $2z^4-1$ would have to be prime.

Since $a$ is a power of two, either $a\equiv1\pmod3$ or $a\equiv2\pmod3$. In the first case $z\equiv3\pmod7$ and $7\mid2z^4-1$. In the second $z\equiv5\pmod7$ and $7\mid2z^2-1$. Both integers exceed 7. This contradiction proves the existence of the topmost unit donor. A direct root has $p\equiv1\pmod{2a}$ and hence $v_2(p+1)=1$. The [actual single-donor cost](FermatShallowLedger.lean) is at least two at the indicated large simple primes, so the topmost unit donor is strictly below a direct root.

## Another consequence of the equality row

Under the contrary hypothesis used above, every directly seeded prime must have some topmost mark weakly below it. Otherwise that root would divide both $z^g+1$ and the altered value $z^2+1$, whose gcd is 2 since $4\mid g$. In fact if the direct root is not itself marked, it has an even positive number of marks below. Its altered value $p'$ satisfies $p'\equiv p\equiv1\pmod4$ because its coefficient is even and both its original and altered child products are odd. All prime factors of $|p'|$ divide $(z^2+1)/2$ and have order 4 for $z$ modulo the prime, hence are $1\bmod4$. Thus $|p'|\equiv1\pmod4$ and $p'>0$. The sign rule now gives at least two incomparable marked descendants of this root. This local consequence is independent of the final contradiction modulo 7.

The existence of a unit donor supplies an actual row with positive binary cost on an otherwise non-donating ancestry path. The number of such rows and the potentially large side branches remain unrestricted.


## The contribution of topmost unit donors cannot cancel modulo the seed

Let $T$ now be all actual topmost donors, including the topmost unit donor just proved to exist, and let $N'$ again be the row after substituting $-1$ at every mark. We have $K=g-2$. At least one of these subtrees is not an exceptional leaf: a unit donor has binary cost at least two, whereas an exceptional leaf of weight one has $u+1=2z$. The preceding estimate for a nonexceptional factor still gives $(u-1)/(2z^{K_u})>101/100$ when $K_u\ge1$ and $z\ge256$. The exceptional factors now have product at least $1-1/(z-1)$. Since $(101/100)(1-1/(z-1))>1001/1000$ for $z\ge256$, the contraction gives
$$
 |N'|<\frac{1000}{1001}(z^2+z^{2-g})<z^2-1.
$$
The last inequality uses $g\ge2$ and $z^2>2001$. The altered row is even, so $N'\ne1$. Substitution preserves the row modulo $z$. Therefore $N'-1$ is divisible by $z$ **exactly once**.

More explicitly, keep all marked subtrees as separate variables in the integer multilinear row polynomial $F((X_u)_{u\in T})$, including the factor 2 in the seed row. Put $B_u=(\partial F/\partial X_u)(-1,\ldots,-1)$. Taylor expansion at that point is an integer identity because every variable occurs to degree at most one. At degree one modulo $z^2$ it gives
$$
 \sum_{\substack{u\in T\\k_u=1}} B_u\frac{u+1}{z}
 \equiv \frac{1-N'}{z}\not\equiv0\pmod z .
$$
This condition uses simultaneously the actual edge quotients and siblings of all the topmost unit suppliers. Every $B_u$ is itself a unit modulo $z$: all strict ancestor labels vanish, and a substituted sibling subtree remains congruent modulo $z$ to its original value, a prime different from $z$. The nonzero *sum* is the extra restriction when several such donors exist.

Finally choose a topmost unit donor $Q$, and let $P$ be the actual root above it. The strict ancestry and single-donor cost give $P-1\ge2(Q-1)$ and $Q+1\ge4z$. Consequently there is a directly seeded simple prime with
$$
 P\mid z^g+1,\qquad z\nmid P+1,\qquad P\ge8z-3=8\cdot2^a+5.
$$
This concerns the complete seed row. By the [odd-part bound](SeedExponentOddPart.md) the full odd row here equals its first dyadic component. Combining the resulting order $2g$ with the path identity sharpens the bound to $P\ge(2g+4)z-3$ as shown in the [checkpoint](H2ReturnCheckpoint_ja.md). These last deductions are paper results.
