# A positive split leaf forces branching inside the opposite tree

Use the [49 positive split leaf shapes](TwoRootAllocation.md). Thus $PV=(z^g+1)/2$, $P+1=Cz^k$, $C=2b^i$, $k>0$ even, $a=2^t\ge65536$ and $z=2^a+1$ is prime. The other allocated odd prime $c$ divides $V+1$. The earlier bounds give $65536\le a\le g\le4a$, $k<2\sqrt g$, $b>2^{11}$ and $i\ge a/64$. The forest's product of retained cofactors is less than $2^{2a}$. These hypotheses include the source-specific finite screen on $w$.

**Theorem.** The positive labels on the tree rooted at $V$ cannot all occur on one ancestry chain. There are two positive suppliers in that tree such that neither is an ancestor of the other. Independently of the shape of that tree the leaf exponent satisfies $k\ge12$.

## What one donor chain would imply

Assume all positive donors below $V$ are comparable. Follow the path from $V$ to the last donor, including intervening nondonors. Every other child subtree has no seed labels and contributes its actual constant prime. Absorb these constants into the positive even multiplier $L_i$ at each path vertex. Absorb all child values at the last donor. Then $V=F(z)$, with $F(X)$ a nested expression obtained using $L_iX^{k_i}Y-1$ along the path, starting at the bottom with $Y=1$. Put $B=\prod_i L_i$. Each absorbed subtree value is at most the product of its retained cofactors by its row recursion. Thus $B\le C_V<2^{2a}/C$, where $C_V$ is the actual cofactor product for the entire opposite tree.

Expanding the nested expression gives $F(X)=BX^K-\sum_j B_j X^j$, with $K=g-2-k>k$. Each subtracted term is a product of a proper prefix of the $L_i$, at the degree given by the sum of the labels on that prefix. Combine identical degrees. Because $L_i\ge2$, the sum of all the proper prefix products is strictly less than $B$. In particular $\|2F+1\|_1<4B+1<z^2$, where the norm is the sum of the absolute values of the coefficients.

The exact two-root product gives $2F(z)+1\equiv0\pmod{z^k}$. Every degree $j=0,\ldots,k-1$ must occur in $F$. Indeed, if a degree $j\ge1$ were missing, the nonzero odd integer obtained by evaluating the terms of $2F+1$ of degree below $j$ would be divisible by $z^{j+1}$. Its absolute value is at most $z^{j-1}\|2F+1\|_1<z^{j+1}$. The constant coefficient is already odd in $2F+1$. Hence the first $k-1$ positive labels on the path all equal one, and $B_j>0$ for every $j<k$.

At prefix degree $j<k-1$, let $E_j$ be the product of the multipliers of the zero-label vertices encountered before the next positive donor. Their empty product is one. Write $M_{j+1}$ for that next donor's multiplier. If $A_j$ is the product of all multipliers through the preceding donor (initially $A_0=1$), then
$$
B_j=A_j d_j,\qquad A_{j+1}=A_jE_jM_{j+1},\qquad
1\le d_j<2E_j,\qquad d_j\text{ odd}.
$$
Here $d_j$ sums the empty product and all successive products along the zero-label block, including $E_j$. This also defines $E_{k-1},d_{k-1}$ at the last low degree by stopping at the next positive donor, whose existence follows from $K>k$.

For $0\le j<k$ set
$$
h_j=\frac{2\sum_{n=0}^j B_n z^n-1}{z^{j+1}}.
$$
These are positive odd integers by the same root congruence. They satisfy $h_j<2B/z$ and $zh_j=h_{j-1}+2B_j$ with $h_{-1}=-1$. In particular $E_0>d_0/2>z/4$ since $2B_0-1\ge z$.

For $1\le j\le k-2$ write $W=E_jM_{j+1}d_{j+1}$. Then $W$ is even and $d_j B_{j+1}=W B_j$. Subtract the two corresponding carry equations to obtain
$$
z(d_j h_{j+1}-W h_j)=d_j h_j-W h_{j-1}.
$$
On the right the first term is odd and the second is even, so this integer has absolute value at least $z$. Both terms are positive. Bounding the larger one using $h_n<2B/z$ and $d_n<2E_n$ gives
$$
 E_j M_{j+1} E_{j+1}>\frac{z^2}{4B}>\frac{b^i}{2}.
$$
The blocks for $j=1,3,\ldots,k-3$ are disjoint in the actual path, and omit $E_0$. If $k\ge12$, there are at least five of them. Consequently
$$
 \frac z4\left(\frac{b^i}{2}\right)^5<B<\frac{2^{2a}}{2b^i},
 \qquad b^{6i}<2^{a+6}.
$$
But $b^{6i}>2^{66a/64}>2^{a+6}$. Thus a chain would require $k\in\{2,4,6,8,10\}$.

## Finite exclusion, independent of the opposite tree

We check these five fixed exponents for each of the 49 shapes, with no assumption on the donors in the opposite tree. Put $s=g/a$ and $i=ms2^{t-L_b}$ as in the allocation theorem. The exact opposite-base condition is $N+P\equiv0\pmod c$, where $N=(z^g+1)/2$. For each modulus $p$ used, the state $2^{t-L_b}\bmod(p-1)$ determines $a,i,g\bmod(p-1)$, and therefore the residues of $P$ and $N$. The verifier proves by first return that these states are periodic starting at $t=16$. It uses the common period of the moduli (enlarged to a multiple of 12).

Across the 245 shape-label pairs, only 13 residue classes pass the opposite-base congruence. Each has a prime $p\in\{7,11,31,113\}$ dividing $P$ or $N+P=P(V+1)$. The inequality $P\ge2g+1>113$ excludes the first possibility. For the second, 11 and 113 are absent from the small support, while the simple primes 7 and 31 have the different known owners 223 and 3967. Thus $V+1$ cannot have any of these factors. The certificate rejects 9 classes at 7, 2 at 11, 1 at 31, and 1 at 113. In particular $k\ge12$ even if the other donor tree branches. This contradicts the necessary bound for a chain.

The chain calculation is a paper proof. The 245 cases and all their periods are an external exact computation. This theorem leaves open the existence of a split leaf with two or more incomparable positive donors in the opposite tree. [Independent proof of the opposite-base test](SplitPositiveLeaves.md) · [Reproduce all 13 rejections](check_split_leaf_chain.py) · [Locate the first branch](SplitLeafEarlyBranch.md)
