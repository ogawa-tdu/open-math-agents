# Incomparable donors below the other direct root

Assume the large regular branch at exterior supply two and a positive split leaf as in [TwoRootAllocation.md](TwoRootAllocation.md). Thus the two direct primes are \(P=2b^i z^k-1\) and \(V\), with \(k>0\), the other allocated odd base \(c\mid V+1\), and \(2PV=z^g+1\). Here \(z=2^a+1\), \(a\ge65536\), and \(a\mid g\). A donor is a simple vertex whose shifted row contains the seed \(z\). Ancestor comparisons always refer to the actual tree.

**Paper theorem.** In 37 of the 49 positive-leaf parameter choices, the tree of \(V\) must itself contain two incomparable positive donors. In the remaining 12 choices a single donor chain is still possible under the estimates below. They have \(b=3967,\ g=a,\ i=a/64\) or \(a/32\), for each of the six opposite bases. The separate leaf \(P\) is excluded from the count of incomparable donors in this assertion.

## Few missing polynomial degrees on a chain

Suppose all \(m\) donors of \(V\) are on a single chain, ordered from the root down. Every subtree off their common path has zero seed supply and thus contributes its fixed positive value when the seed is replaced by a variable \(X\). Absorb each of these constants into its parent's effective even multiplier. The active expression is now a string of operations \(Y\mapsto d X^jY-1\), with \(d\ge2\) and \(j\ge0\). End the string at the last donor, absorbing its constant children there. Let \(K=g-2-k\). The resulting root polynomial is
\[
F(X)=A X^K-\sum_{r<K} d_r X^r,\qquad d_r\ge0,\quad \sum_r d_r<A .
\]
The last inequality follows from \(F(1)\ge1\). Its possible exponents are the \(m+1\) prefix sums of the donor labels, including zero. Indeed every subtraction contributes the total label strictly above it, and a zero-label step introduces no new prefix value. Its leading coefficient satisfies \(A\le C_V\), the product of the original retained cofactors in the \(V\)-tree, since a constant side subtree evaluates to at most its own cofactor product.

Write \(\|H\|_1\) for the sum of absolute coefficient values. Put
\[
H(X)=1-2(2b^i X^k-1)F(X).
\]
Then \(H(z)=-z^g\); the constant term is odd and every other coefficient is even. Its degree is \(g-2\). The support of \(H\) has at most \(2(m+1)\) exponents, because zero already belongs to the set of prefix sums. The [total cofactor bound](SeedRootSupply.md) gives \(2b^i C_V<2^{2a}<z^2\). Consequently
\[
\|H\|_1 \le 1+2(2b^i+1)\|F\|_1
          < 1+(4+2/b^i)z^2 .
\]

Order the support of \(H\) and append the extra exponent \(g\). At a gap from \(j\) to \(j+d\), the evaluated prefix \(H_{\le j}(z)\) is divisible by \(z^{j+d}\), by the identity for \(H(z)\). This prefix is odd, hence nonzero. It has absolute value at most \(z^j\|H\|_1\), whence \(d\le2\). Each gap of length two also requires
\[
z^2 \le \sum_{r\le j}|[X^r]H|z^{r-j}.
\]
When these bounds are summed over the starting positions of the length-two gaps, any coefficient contributes with total weight at most \(z/(z-1)\). The number of such gaps is therefore at most \(\|H\|_1 z/((z-1)z^2)<5\), using \(b\ge3967\) and \(z>256\). It follows that
\[
g\le 2(m+1)+4=2m+6 .
\]
The added constraint counts the **total** number of missing degrees. The previous [two-chain test](SeedTwoChainObstruction.md) also considered the maximum gap between achievable prefix sums.

## The negative constant consumes actual cofactor budget

The root \(V\) cannot itself donate: \(P\equiv-1\bmod z\) and \(2PV\equiv1\bmod z\) give \(2V\equiv-1\bmod z\). Let \(Q\) be the topmost donor in its chain. Its ancestors have label zero. Their affine composition, at the actual side values, has positive slope \(A_0\). Replacing \(Q\) by \(-1\) evaluates the constant term \(F(0)=-D\). Starting with slope and debt one, each step with multiplier \(d\ge2\) multiplies the slope by \(d\) and changes the debt to \(dD+1\); hence \(0<D<2A_0\). The last multiplier contains \(c\) since it is at the root \(V\). Thus \(D\equiv1\bmod c\), and \(D\) is odd. From \(F(z)=V\) we deduce \(z\mid2D-1\). The positive quotient is \(1\bmod4\), because \(D\) is odd and \(z\equiv1\bmod4\). It cannot be 1: that would give \(z\equiv1\bmod c\), whereas \(z-1=2^a\). Thus
\[
D\ge (5z+1)/2,\qquad A_0>5z/4 .
\]

Let \(o\) count the donors of \(V\) with odd label. Each donor costs at least one binary unit, and an odd label costs at least two, by the [candidate parity relation](SeedRootSupply.md). All these costs are below the strictly ancestral factors already in \(A_0\). The leading coefficient therefore satisfies \(C_V\ge A\ge A_0 2^{m+o}\). Combined with the total cofactor bound this gives
\[
2^{m+o} < \frac{2^{a+1}}{5b^i}.
\]
In particular \(m<a-1-\log_2(b^i)\). This excludes \(g\ge2a\) in view of \(g\le2m+6\) and \(b\ge3967\). For \(g=a\), these same inequalities require \(\log_2(b^i)<a/2+2\). For \(b=3967\), the allowed values of \(128i/a\) were \(2,4,6,8,10\). Each value at least 6 violates the last inequality since \(\log_2 3967>11\) and \(a\ge65536\). For \(b=15391\), the sole choice \(i=a/16\) also violates it. This proves the theorem.

## Initial polynomial degrees even with arbitrary branching

Every one of the 49 positive-leaf cases forces the opposite root polynomial \(F\) to have a nonzero coefficient at **every** degree \(0,\ldots,k-1\), regardless of branching. Each such degree therefore occurs as the weight of an actual collection of donors closed under taking donor ancestors. This is stronger than finding possible degrees from labels while permitting their coefficients to cancel.

To control the coefficients, retain only vertices whose subtrees contain a donor, absorbing every inactive side tree into its parent's multiplier. A terminal donor has no donor descendants and an actual row \(p+1=d_p z^{j_p}\), with \(d_p\ge2\) even, \(j_p>0\). The pairs \((d_p,j_p)\) for these vertices are distinct since their primes are distinct. For any active subtree polynomial \(T\) with leading coefficient \(A_T\),
\[
\|T\|_1+1\ \le\ A_T\prod_{\text{terminal }p\text{ below or at its root}}(1+2/d_p).
\]
At a terminal this is equality. At an active vertex with multiplier \(d\) and nonempty set of active children, \(\|T\|_1+1\le d\prod\|T_q\|_1+2\le d\prod(\|T_q\|_1+1)\); the leading coefficients multiply with \(d\).

For any one value \(d_p=2j\) the distinct positive labels have sum at most \(g\). There are thus at most \(\sqrt{2g}\le\sqrt{8a}\) such donors, since \(g\le4a\) in all 49 cases. Overall there are at most \(a+1\) donors by the binary budget. Split at \(j=256\) and telescope \(\prod_{j=1}^{256}(1+1/j)=257\). The base-two logarithm of the product in the previous bound is at most
\[
\sqrt{8a}\log_2 257+(a+1)\log_2(257/256)<a/8.
\]
In fact \(\sqrt{8a}<3a/256\), \(\log_2 257<9\) and \(\log_2(257/256)<1/128\). The last inequality follows by expanding the 128th power of \(1+1/256\) and comparing its binomial series to the geometric series of ratio \(1/2\).

Every permitted leaf has \(\log_2 b^i>11a/64\), since \(b=3967\) implies \(i\ge a/64\), and the other base \(15391\) has \(i=a/16\). Using \(\operatorname{lc}(F)\le C_V<z^2/(2b^i)\), we obtain
\[
\|2F+1\|_1 <2^{a/8} z^2/b^i < 2^{-3a/64}z^2 .
\]
As \(2F(z)+1\equiv0\bmod z^k\), an absent exponent \(1\le r<k\) would make the odd prefix through \(r-1\) divisible by \(z^{r+1}\), although its absolute value is strictly less. The constant term of \(F\) is odd by the recursion, proving the assertion at degree zero.

One can go past the first block. Put \(B=b^i\); modulo \(z^{(d+1)k}\) the geometric series gives
\[
2F(z)+1+\sum_{j=1}^d(2B)^j z^{jk}\equiv0
\]
whenever \((d+1)k\le g\). If the coefficient norm of the displayed polynomial is less than \(z^2\), the same odd-prefix argument shows that \(F\) contains *every* degree below \((d+1)k\), with the possible exceptions \(k,2k,\ldots,dk\). Take \(d=2\) for all 49 cases: the leaf list gives \(B<2^{15a/16}\), so \((2B)+(2B)^2<z^2/2\). In the sample \(i=a/64,\ b=3967\) we may take \(d=10\), since \(B<2^{3a/16}\) and \(\sum_{j=1}^{10}(2B)^j\le10(2B)^{10}<z^2/2\). In each use \(11k<g\) follows from \(k<2\sqrt g\) and \(g\ge65536\).

## Initial unit labels on a surviving single chain

In a single chain the available degrees are among its strictly increasing prefix sums. Thus the first \(k-1\) donors of \(V\), counted from the top, all have label one. They may have zero-label vertices between them. In the longer block just proved, the final degree \((d+1)k-1\) is present. There are at most \(d\) missing prefix sums up to it, so at most \(d\) steps of size greater than one and at least \((d+1)k-1-2d\) unit steps. For the [positive-leaf sample](SplitPositiveLeaves.md) with \(w=18121,\ i=a/64,\ g=a\), the necessary \(k\ge3762\) would require at least \(3761\) consecutive initial unit labels and at least \(41361\) unit donors within the longer block.

The [consecutive carry argument](SplitLeafChainLabel.md) and [location of the first donor-bearing branch](SplitLeafEarlyBranch.md) subsequently exclude the twelve chain cases left by this coefficient count. A tree with two incomparable donors can realize additional degrees through products of the two subtrees. The unrestricted uniform bound for \(a\) is still open.
