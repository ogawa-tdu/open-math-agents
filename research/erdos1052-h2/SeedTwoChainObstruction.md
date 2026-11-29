# What the exponent inequalities leave open at width two

The following example tests only necessary conditions on the exponents. It supplies neither prime vertices nor the identity of a candidate. There is a family of two-chain partially ordered sets meeting the one-vertex inequality, all simultaneous sum inequalities, the order-ideal gap bound, and the binary budget from single donors, even with $g=a$ unbounded.

Take $x=2^m$ with $m\ge4$, put $g=a=x^2$, and use two disjoint chains. Along one assign $x-1$ copies of the weight 1. Along the other, from the top, assign the weight $x-1$ followed by $x-2$ copies of the weight $x$. The total is $x^2-2$, as required by $H=2$.

* The largest weight in the second chain is exactly one more than the entire weight of the first chain. Thus $k\le1+I$ at every vertex.
* For the rank bound $K+\min k\le g$ it suffices at each distinct threshold to retain all weights at least that large. At threshold 1 the expression is $g-1$, at $x-1$ it is $g-2$, and at $x$ it is $x(x-1)\le g$.
* For any prefix of the second chain, all $x$ possible prefix sizes from the first chain fill a consecutive interval of degrees. Successive intervals start at distances $x-1$ or $x$. Their union is all integers from 0 to $g-2$. Appending $g$ leaves largest gap two.
* There are $2(x-1)$ donors. Even assigning cost two to every donor and reserving another 46 units stays within $a+1$. Also $2g+27\le a+2\sum_{k\ge2}k$, the necessary mass bound for multiple suppliers.

This gives an explicit reason to retain the actual prime labels or the coefficients at the shared row in the next step: comparisons based solely on these exponent inequalities allow two chains already. It does not assert that the order ideals all survive coefficient cancellation in any genuine polynomial or that $2^a+1$ is prime for any of these parameters. The construction and the inequalities above hold on paper for all the stated $m$. [Independent integer checks for seven values](check_seed_width_two.py)

## A two-vertex identity with the actual common ancestor retained

Let $u,v$ be incomparable actual simple vertices in the seed forest. In its root product replace the values of their full subtrees by independent integers $x,y$, leaving every other subtree at its actual prime value. The resulting polynomial has the form
$$
 F(x,y)=L(\alpha x-\delta)(\beta y-\epsilon)-D
$$
with $L,\alpha,\beta>0$ and $\delta,\epsilon,D\ge0$. To see this, follow each marked path up to the last separate child of the first common ancestor. Multiplying the actual sibling values and applying the parent operation gives an affine map with positive slope and nonpositive constant at each step. At the first common ancestor the two expressions multiply and one subtracts 1. The common path above it again acts by a positive affine map with nonpositive constant. Thus $D>0$ if the marks have a common simple ancestor. If they occur in different root trees, the root product multiplies the two expressions with a positive sibling factor, and $D=0$.

Set $F_0=F(u,v)$, $F_1=F(-1,v)$, $F_2=F(u,-1)$ and $F_{12}=F(-1,-1)$. The actual integer identity
$$
 F_1 F_2-F_0F_{12}=LD\alpha\beta(u+1)(v+1)
$$
follows by expansion. In particular the two single substitutions determine the double substitution up to a multiple of both donor powers taken *with their full product*. Since $2F_0=z^g+1$ and $k_u+k_v\le g-2$, this yields
$$
 2F_1F_2\equiv F_{12}\pmod{z^{k_u+k_v}}.
$$
The determinant vanishes exactly when the two marks are in different root trees. The displayed identity retains the common path defect $D$ which the exponent-only example discards. Bounding its positive value in the shared-ancestor case, and controlling the separate-root case, remain open. The determinant calculation and divisibility implication are kernel-checked in [H2DoubleCut.lean](H2DoubleCut.lean). The two-mark factorization along the actual common-ancestor path is a paper proof.
