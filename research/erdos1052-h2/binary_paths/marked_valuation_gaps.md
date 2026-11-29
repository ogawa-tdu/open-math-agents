# How much of one exponent can a chosen set of simple rows consume?

This elementary paper proof applies to all candidates in the H2 classification. The repeated bases need not stay fixed. For one of the four distinguished components write $x=b^\nu$. Its rooted forest consists of all simple odd primes whose unique supplier path ends at $x$. At each such vertex,
$$
p=c_p\prod_{r\ {\rm child\ of}\ p}r-1 .
$$
Here $c_p\ge2$ is even and has no simple prime factor. All children are smaller than $p$. No simple prime can be a child twice, since each occurs once in $\prod_x(x+1)=2n$. Write $R$ for the factor remaining in $b^\nu+1$ after removing the product of its simple odd terminal primes. We need $R>1$. For an odd base the shift is even; for the binary base the H2 hypotheses supply the repeated odd divisor $Z\mid 2^a+1$.

Mark any $k\ge1$ distinct vertices of the chosen forest. Set $h_i=v_b(p_i+1)=v_b(c_{p_i})$ and $H=\sum_i h_i$. Let $I$ denote the number of subsets of the marks with the following property: whenever a marked vertex is included, all its marked ancestors in its tree are also included. It includes the empty set; always $I\le2^k$.

**Theorem.**
$$
\nu-H\ \ge\ \frac{\nu}{I}-(4k+2)\log_b 2 .
$$
The loss $\nu-H$ includes all other uses of this base in the candidate. For $b=2$ the total valuation of the right side $2n$ is $a+1$, so the actual number of dyadic units outside the marks is $a+1-H$. In particular, any two binary-forest vertices together leave at least $a/4-9$ dyadic units outside them. The estimates use no ordering of the other three prime powers, no bound on the number of roots and no asymptotic threshold. For marks on a single path there is a sharper exact estimate in [the path note](prime_path_odd_mass.md).

## A polynomial retaining only the marked powers

Replace $b^{h_i}$ by an independent indeterminate $X_i$ in the local multiplier at mark $i$, keeping its remaining factor $c_{p_i}/b^{h_i}$ as an integer. Leave the other multipliers as they were. Substitution of the row equations from the leaves to the terminals, and multiplication by $R$, gives an integral polynomial $F$. Its evaluation at $X_i=b^{h_i}$ is $b^\nu+1$. Its coefficients are all divisible by $R$.

Each indeterminate occurs at exactly one vertex. In a product, different child subtrees use disjoint sets of indeterminates. Consequently the polynomial is multilinear. A monomial using a marked descendant has survived the multiplicative term at each marked ancestor, where it acquired the ancestor's indeterminate. Thus at most $I$ distinct monomials can occur.

For the coefficient estimate write $c'_p=c_p$ except at the marks, where $c'_p=c_p/b^{h_i}$. Exact cancellation along forest edges gives
$$
R\prod_p c_p=(b^\nu+1)\prod_p(1+1/p)<2b^\nu .
$$
The strict inequality follows because the abundance product for the binary or odd root together with its own forest is a proper subproduct of the complete product 2. In particular $H\le\nu$.

Let $\|\cdot\|_1$ denote the sum of the absolute values of the coefficients. Remove all subtrees containing no mark, substituting their actual positive output primes. In each such subtree the product of its original multipliers is the output prime times the product of the local abundances, and hence exceeds the output prime. Absorb an output into its parent's multiplier or into the terminal prefactor. The new prefactor times the product of the surviving multipliers (with the marked powers removed) is at most $R\prod_p c'_p$.

In the remaining forest every leaf is marked. There are at most $k-1$ unmarked branching vertices, so at most $2k-1$ sites that are marks or unmarked branching vertices. The other sites are unmarked with just one child. Each nonempty maximal chain of these sites lies immediately above a distinct one of the special sites, including chains that reach a terminal. There are at most $2k-1$ such chains. A chain of unary maps $z\mapsto c z-1$ with $c\ge2$ acts as $z\mapsto A z-J$ with $0\le J<A$ and $A$ the product of its actual multipliers. Its coefficient norm therefore increases by a factor of at most $2A$. At any special site with residual multiplier $c'$ the norm is at most $2c'$ times the product of child norms. These estimates use that an input polynomial with a positive value at the true arguments has norm at least one. The product of norms bound now gives
$$
\|F\|_1 \le 2^{4k}R\prod_p c'_p < 2^{4k+1}b^{\nu-H}.
$$

## The missing powers between two terms

At the actual arguments the exponents in the polynomial are subset sums of the $h_i$, all between 0 and $H$. Include the exponent of the empty subset, whether or not its coefficient vanishes, and adjoin $\nu$. The sorted distinct exponents have at most $I$ gaps between 0 and $\nu$. Repeated subset sums can be grouped without increasing coefficient norm.

For consecutive exponents $u<v$ let $L_u$ be 1 minus the sum of terms of $F$ of exponent at most $u$. Then $L_u\equiv1\pmod R$, so it is nonzero. The equation $1+b^\nu=F$ also implies $b^v\mid L_u$. These two facts force
$$
 b^v\le |L_u|\le 1+b^u\|F\|_1.
$$
Hence $v-u\le(\nu-H)+(4k+2)\log_b2$. At least one gap has size at least $\nu/I$. This proves the assertion.

The theorem can also be used with a growing number of marks. For example, if $k\le(1-\varepsilon)\log_2 a$, then outside any such collection of binary-forest vertices at least $a^\varepsilon-O(\log a)$ dyadic units remain. It does not bound $a$ when increasingly many rows can share the valuation.
