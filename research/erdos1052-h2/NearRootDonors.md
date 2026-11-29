# Two incomparable donors with small cumulative supply

Keep the hypotheses of the [positive split leaf](TwoRootAllocation.md), the [coefficient bound](SplitLeafOtherTree.md), and the [finite exclusion of all even leaf labels through 10](SplitLeafChainLabel.md). Write $w(p)$ for the total of the seed labels on the path from the opposite direct root $V$ down to $p$, including both endpoints. An actual donor is a vertex whose own label is positive.

**Theorem.** There exist two incomparable actual donors $p,q$ in the $V$-tree for which **both** $w(p)$ and $w(q)$ are at most $D$, with the following values.

| Leaf row $P+1=2b^i z^k$ | $D$ |
|---|---:|
| $b=3967$, $i=a/64$ | 11 |
| $b=3967$, $i=a/32$ | 5 |
| All other positive split leaves | 3 |

The earlier [first-branch theorem](SplitLeafEarlyBranch.md) bounds the cumulative supply through the branching ancestor. This theorem bounds the cumulative supply all the way to two positive suppliers in the different branches. The path lengths and the labels after those two donors can still grow.

## Truncating the tree by cumulative seed supply

Let $F$ be the actual polynomial of the $V$-tree. The leaf label $k$ is at least 12 and each degree from 0 to $k-1$ occurs in $F$. Suppose that all donors of weight $w(p)\le D$ lie on one ancestral path. These donors cannot be absent, since a monomial of degree 1 requires a donor with cumulative supply 1: a nonconstant term must have been selected through the label on every ancestor. Take the path to the deepest of these donors.

Every side subtree $T$ of this path can be replaced by its integer value $F_T(0)$ without changing the coefficients of $F$ up to and including degree $D$. To see this, denote the sum of the labels strictly above the side subtree by $s$. Any nonconstant term in $F_T$ has degree at least the smallest cumulative positive-donor weight within that subtree, measured from its root. This follows by expanding $c X^e\prod F_j(X)-1$: selecting a term involving a donor selects the multiplier at every ancestor. If terms cancel, the minimum nonconstant degree can only increase. All donors of the side subtree have full cumulative weight greater than $D$. The substitution at the upper path multiplies the change by $X^s$ and by integer polynomials with nonnegative degrees. Apply the same substitution to every child of the last path donor. The coefficients through degree $D$ are therefore preserved.

Values substituted at zero may be negative. They are odd nonzero integers. If $C_T$ is the product of the actual retained even cofactors in $T$, then $|F_T(0)|\le C_T-1$. This follows by induction. A vertex of positive label gives $-1$, and a zero-label leaf gives $c-1$. At a zero-label parent with children, use $c\prod(C_j-1)+1\le c\prod C_j-1$ because $c\ge2$ and every $C_j\ge2$.

We now have a signed chain with nonzero even multipliers $L_i$, incorporating the substituted side values. Its full absolute product $B=\prod |L_i|$ is at most $C_V$, the actual cofactor product in the whole opposite tree. Its degree is the weight of the last path donor, at most $D$. Since the coefficient at $D$ survived, the degree must equal $D$. Since all degrees below $D$ survived as well, its successive positive labels reach each prefix degree $0,\dots,D-1$. The first $D-1$ positive labels are one.

## Signed carries still have a nonzero difference

Write $-B_j$ for the chain coefficient at $X^j$, $0\le j<D$, and allow $B_j$ to have either sign. Each $B_j$ sums signed proper prefix products of the path multipliers. Their absolute values increase by a factor of at least two at each edge, so $\sum_{j<D}|B_j|<B$. At prefix degree $j$, write $B_j=A_j d_j$ where $A_0=1$ and $A_j$ is the signed product through the previous positive donor. The integer $d_j$ is the sum of the signed prefix products along the intervening run of zero labels. Thus $d_j$ is odd, $|d_j|<2E_j$ where $E_j$ is the product of the absolute multipliers on that run. If $M_{j+1}$ is the next donor's signed multiplier, then $|A_{j+1}/A_j|=E_j|M_{j+1}|$.

The actual congruence $2F(z)+1\equiv0\pmod{z^k}$ remains valid for every partial sum through degree $j<D$, at precision $z^{j+1}$. Thus
$$
h_j=(2\textstyle\sum_{n=0}^j B_n z^n-1)/z^{j+1}
$$
is a nonzero odd integer of absolute value $<2B/z$. Already $|2d_0-1|\ge z$ gives $E_0>|d_0|/2\ge(z-1)/4=2^{a-2}$.

For $1\le j\le D-2$ put $W=(A_{j+1}/A_j)d_{j+1}$, which is even and satisfies $d_j B_{j+1}=W B_j$. The consecutive carries give
$$
 z(d_j h_{j+1}-W h_j)=d_j h_j-W h_{j-1}.
$$
The right side is odd, so its absolute value is at least $z$. By the triangle inequality it is less than $8B E_j |M_{j+1}| E_{j+1}/z$. In particular
$$
E_j |M_{j+1}| E_{j+1}>z^2/(8B)> b^i/4,
$$
where $2b^i C_V<2^{2a}<z^2$. Multiplying the $r=(D-1)/2$ disjoint blocks with $j=1,3,\ldots,D-2$ and including the disjoint $E_0$ gives
$$
 2^{a-2}(b^i/4)^r<B<2^{2a}/(2b^i),\qquad
 (b^i)^{r+1}<2^{a+2r+1}.
$$

For the first two shapes, $\log_2 b>11$, and $(r+1)i$ equals $6a/64$ and $3a/32$, respectively. In either case the base-two logarithm on the left exceeds $33a/32>a+2r+1$. For every other $3967$ shape $i\ge6a/128$, so with $r=1$ the same lower bound holds. For the sole other base, $b=15391$ and $i=a/16$, it is greater than $26a/16$. These strict contradictions prove the result.

This is a paper proof using the earlier finite small-label exclusions. Positive donors of weight at most $D$ are closed under taking donor ancestors. Therefore the two witnesses also force the common path through their branching ancestor to carry at most $D-1$ units. [Finite checks of signed truncation on small trees](check_near_root_truncation.py)
