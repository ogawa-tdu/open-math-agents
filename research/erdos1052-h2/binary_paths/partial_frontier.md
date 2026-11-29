# Exponential size of the boundary after a bounded part of the binary forest

Work in the fixed branch $S_0=\{2,3967,22531,65537\}$, $Z=65537$, with $M=(2^a+1)/Z$ the product of the distinct simple direct primes. At a simple row $p$, let the children be all simple prime divisors of $p+1$. Then $p+1=c_p\prod r$, with $c_p\ge2$ even and supported on $S_0$. Let $T\supseteq S_0$ be any fixed finite set of primes.

Select any ancestor-closed subset $F$ of the actual binary forest: whenever a selected vertex has a simple parent, that parent is also selected. An unselected direct root is allowed, including when $F$ is empty. The boundary $\partial F$ consists of those unselected direct roots and all unselected children of selected vertices. Its elements are distinct. Set
$$
                    B=\prod_{r\in\partial F,\ r\notin T}r.
$$
For fixed $K$ and $0<\epsilon<1$, all the conclusions below hold simultaneously for all such $F$ and all sufficiently large $a$ in this branch. The threshold may depend on $K,T,\epsilon$. These are paper proofs.

**At most $K$ retained vertices.** One has
$$
                       B>2^{(1-\epsilon)a/2^K}.
$$
Substitute the row equations of the retained vertices into $2^a+1=Z M$, leaving the boundary primes as literal variables. The right side expands into at most $2^{|F|}$ labeled signed monomials. At a singleton, the new polynomial is $c_p$ times its boundary child product times the product of its retained child expressions, minus 1. Thus its term count is at most two times the product of the child counts. Unselected direct roots are a common factor at the very top. A monomial uses any boundary prime at most once by disjointness of the subtrees. Its part outside $T$ is a divisor of $B$.

Partition the signed terms of the resulting zero sum into minimal nonempty zero subsums. The block containing 1 must also contain $2^a$, since every right-hand term is divisible by $Z$. Its integral coordinates have greatest common divisor 1 and maximum absolute value $H\ge2^a$. By Evertse's Corollary 1, for fixed term count and $0<d<1$, a primitive minimal zero sum has product of the outside-$T$ parts of its coordinates greater than $H^d$, apart from finitely many tuples. This follows immediately by rearranging the corollary's condition (12). Terms are labeled and signs are allowed. The finitely many possible block sizes give a common exceptional height bound. Taking $d=1-\epsilon$, the outside product is at most $B^{2^{|F|}}$, giving the assertion. [J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984), 225–244, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)

**At most $K$ retained pieces, allowing unbounded unary chains.** A piece may also be a consecutive chain of $\ell$ vertices each with exactly one child in the actual forest and the same coefficient $c$. Its bottom child can belong to the boundary. The estimates below permit any $c$ and $\ell$ subject to those definitions. Then
$$
                        B>2^{(1-\epsilon)(a-1)/(2\cdot4^{KZ})}.
$$
The following more precise exponent uses the actual expansion. Expand singleton-length runs as singletons. Also expand each run with $c\equiv1\bmod Z$ into singletons: modulo $Z$ its successive prime outputs are consecutive residues, and none is $Z$, so its length is at most $Z-1$. Call the numbers of resulting singletons and remaining compressed runs $s$ and $k$, with $s+k\le KZ$. Write $C=\sum_{\mathrm{compressed}} v_2(c)$ and let $L$ be the number of labeled signed right-hand terms after clearing and expanding the denominators. Then
$$
                  B^L>2^{(1-\epsilon)(a-C)},\qquad L\le 2^s4^k .
$$

Indeed, a compressed run sends $x$ to $c^\ell x-(c^\ell-1)/(c-1)$. Its denominator $c-1$ is prime to $Z$ by construction. Set $D=\prod_{\mathrm{compressed}}(c-1)$, so that after exact substitution
$$
               (2^a+1)D=Z\sum_{j=1}^L\pm U_j B_j,
$$
where $U_j$ has support in $T$, and $B_j$ is a squarefree divisor of $B$. In particular, prime factors of the integers $c-1$ do not cause extra support on the right: expand each binomial $c-1$ and $c^\ell-1$ into its two labeled terms. To check the counts, if a child is represented by $N/H$ then a run produces numerator $c^\ell(c-1)N-(c^\ell-1)H$ and denominator $(c-1)H$. It multiplies the larger of the counts for $N,H$ by at most four. A singleton with retained children $N_i/H_i$ and product $b$ of boundary children produces numerator $c_pb\prod N_i-\prod H_i$ and denominator $\prod H_i$. Its larger count is at most twice the product of the children's larger counts. Pure boundary inputs have count one. This proves $L\le2^s4^k$ and shows that no boundary prime appears twice in one term.

On the left expand $D$ into signed positive $T$-units, keeping the two groups $2^aD$ and $D$ distinct. Some minimal zero block meets both groups: otherwise summing all blocks touching $D$ would give $D$ plus a sum of right-hand terms divisible by $Z$ equal to zero, contrary to $Z\nmid D$. Let $2^a u,v$ be the positive absolute values of two terms in that block from the two groups respectively. Since $0\le v_2(u),v_2(v)\le C$, the ratio has binary valuation at least $a-C$. Moreover each compressed coefficient spends $\ell v_2(c)$ units at distinct actual rows of the global shift product $2n$, and $\ell\ge2$. Thus $2C\le a+1$. Divide the block by its integral coordinate gcd. Its maximum absolute coordinate is at least $2^{a-C}$ by this ratio, and primitive normalization can only decrease the product of the outside-$T$ parts. This product is at most $B^L$. Evertse's corollary again applies, proving the two estimates.

In both proofs, $L$ (or $2^{|F|}$ in the first proof) can in fact be replaced in the outside-product upper bound by the maximum number of terms of the selected block in which a given outside-$T$ boundary prime occurs. An empty outside boundary gives a bounded exponent in every bounded-piece case. Conversely, these estimates require an exponential product at the next omitted primes even after inspecting any bounded number of pieces; they do not bound the number of pieces in the complete forest.

## Arbitrarily many vertices in the first few generations

Let $V_0$ be the direct roots and $V_{j+1}$ the union of all the children of $V_j$. For fixed $h\ge1$, set $B_{h,T}=\prod_{r\in V_h,\ r\notin T}r$. Select any set $E$ of at most $K$ vertices in the levels $0,\ldots,h-1$. Then, as $a$ increases, uniformly in these selections and in the number of vertices on each level,
$$
 \log_2 B_{h,T}+
 \sum_{\substack{p\in V_0\cup\cdots\cup V_{h-1}\\p\notin E}}
       \log_2(c_p/2)
 \ \ge\ \frac{(1-\epsilon)a}{2^{Kh}}
        -O_h\!\left(\frac{a}{\log a}\right)-O_T(1).
$$
Indeed $\prod_{r\in V_{j+1}}r=\prod_{p\in V_j}(p+1)/c_p\le\prod_{p\in V_j}p\le M$. Since all primes on a level are distinct, $|V_j|!\le M$ and hence $|V_j|=O(a/\log a)$ uniformly in $j$ by the elementary factorial bound. Take as $F$ the ancestor closure of $E$ inside these first $h$ levels. It has at most $Kh$ vertices. From the boundary of $F$, iteratively replace each unselected prime $p$ at depth less than $h$ by its upper bound $c_p\prod r$, down to depth $h$. No subtree, cofactor or final prime is counted twice. This gives
$$
 B\ \le\ \left(\prod_{t\in T}t\right)
 B_{h,T}\prod_{\substack{p\in V_0\cup\cdots\cup V_{h-1}\\p\notin F}}c_p .
$$
Writing each $c_p=2(c_p/2)$ costs $O_h(a/\log a)$ in the base-two logarithm for the factors 2. Since $E\subseteq F$ and $c_p/2\ge1$, the singleton theorem proves the result.

One can take $E$ to be the $K$ rows with largest excess factors $c_p/2$. If all but $K$ rows of these levels have $c_p=2$, the whole $\log_2 B_{h,T}$ must therefore grow at least linearly in $a$, even when the number of other vertices in these levels is unbounded. At depth one this has a simple interpretation. Every direct prime $P$ is $1\bmod4$ and $v_2(P+1)=1$, so $c_P>2$ exactly when $P+1$ supplies an odd repeated prime. If the number of such **direct donor rows** is at most $K$, then
$$
 \liminf_{a\to\infty}\frac{\log_2 B_{1,T}}{a}\ \ge\ 2^{-K}.
$$
Either the immediate children outside each fixed test set carry this exponential product or this bound on direct donor rows fails. This conclusion permits arbitrarily many direct roots that have no repeated odd factor in their shift, and arbitrary trees below the first level.
