# How many small simple primes must the binary tree contain?

**Status.** Paper deduction using the previously proved simple-prime tail estimate and Matveev's theorem. This note has not been checked in Lean. It gives a quantitative necessary condition for unbounded exponents. It does not settle the fixed-support case.

Fix the support of the nonsimple components, including the binary component. For the current branch this is
\[
S=\{2,3967,22531,65537\}.
\]
We use natural logarithms. Let \(b^v\) be one of these four components. For a simple odd prime component \(p\), follow its unique supplier (the component \(x\) for which \(p\mid x+1\)) until the first component having base in \(S\). Write \(T_b\) for the set of \(p\) reaching \(b^v\). At every intermediate step the simple supplier \(r\) satisfies \(r\ge 2p-1>p\), which guarantees termination. Every \(p\in T_b\) satisfies \(p\le b^v+1\).

**Theorem.** Put
\[
h=v-\sum_{x\in\{b^v\}\cup T_b}\nu_b(x+1).
\]
There is an effectively computable constant \(C_S\) depending only on \(S\) and the constant in the simple-prime tail estimate, such that \(1\le h\le v\) and, for \(5\le Y\le b^v\),
\[
\log Y\ \le\ \big[C_S(1+\log(2+h))\big]^{1+\#\{p\in T_b:p\le Y\}}. \tag{1}
\]
Also, with \(m=\#T_b\),
\[
v\log b\ \le\ \big[C_S(1+\log(2+h))\big]^{m+1}. \tag{2}
\]
These estimates are uniform over all candidates on this fixed support and impose no size ordering on the four nonsimple components.

**Proof.** The exact rational number
\[
Q_b=(1+b^{-v})\prod_{p\in T_b}(1+1/p)
\]
lies strictly between 1 and 2, since the abundancy product over all components is 2 and the other three nonsimple components give factors strictly greater than 1. In the unreduced expression for \(Q_b\), each simple denominator \(p\in T_b\) cancels against its unique supply in the block. Conversely, every simple prime that divides the numerator of the block belongs to \(T_b\), by the definition of the supplier chain. The unitary-perfect identity ensures that each such prime occurs exactly once in the full numerator. Thus
\[
Q_b=b^{-h}\prod_{r\in S\setminus\{b\}}r^{c_r},\qquad c_r\ge0 .
\]
Since no integer lies in \((1,2)\), the denominator must survive cancellation and \(h\ge1\). Also \(h\le v\). From \(Q_b<2\) we obtain \(c_r\log r<h\log b+\log2\).

Write \(p_1<\cdots<p_m\) for the simple primes of the block and put \(V_i=\prod_{j\le i}(1+1/p_j)\), \(H_i=1+\sum_{j\le i}\log p_j\), with \(V_0=H_0=1\). Then \(1<Q_b/V_i<2\). The height of the positive rational \(V_i\) is at most \(\log2+\sum_{j\le i}\log p_j\), since its reduced denominator divides \(\prod_{j\le i}p_j\) and \(V_i<2\).

Apply the rational case of Matveev's lower bound for a nonzero linear form in logarithms to
\[
\log(Q_b/V_i)=-h\log b+\sum_{r\ne b} c_r\log r-\log V_i .
\]
Zero coefficients and \(\log V_0\) may be omitted. There are at most five rational logarithms, at most one has variable base, its logarithmic height is \(O(H_i)\), and the maximum coefficient is \(O_S(2+h)\). The expression is positive, so no multiplicative-independence assumption is needed. With an effective \(K_S\) this gives
\[
\log(Q_b/V_i)\ge \exp[-K_S(1+\log(2+h))H_i]. \tag{3}
\]
Equivalently one may use the bound on \(|Q_b/V_i-1|\), since \(\log x\ge (x-1)/2\) for \(1\le x\le2\).

For completeness, a simple-prime tail of order \(O_S(t^{-1/3})\) suffices. For every simple \(q\) with a simple divisor of \(q+1\), select the least such divisor \(r\) and draw \(r\to q\). Uniqueness of supply gives outdegree at most one, and the choice gives indegree at most one. On the resulting disjoint increasing paths, \(q-1\ge2(r-1)\). A path with first vertex at most \(t^{2/3}\) contributes at most \(2/(t-1)\) in reciprocals beyond \(t\), and there are at most \(t^{2/3}\) such paths. For the other paths, the first vertex \(w\) has \(w+1\) smooth over \(S\), and its whole path contributes at most \(2/(w-1)\le4/(w+1)\). Sum over all \(S\)-smooth \(d>t^{2/3}\), using \(d^{-1}\le t^{-1/3}d^{-1/2}\) and \(\sum d^{-1/2}=\prod_{r\in S}(1-r^{-1/2})^{-1}\). This proves the asserted tail, which also bounds every subset of the simple primes.

If \(y=p_{i+1}\), then \(y\le b^v+1\) and hence
\[
\log(Q_b/V_i)\le b^{-v}+
 \sum_{p>y-1,\ p\ \mathrm{simple}}\log(1+1/p)
 \le K' y^{-1/3},
\]
enlarging \(K'\) for the finitely many small \(y\). Comparing with (3), and absorbing constants, gives
\[
H_{i+1}=H_i+\log p_{i+1}\le L H_i,\qquad L=C_S(1+\log(2+h)).
\]
Thus \(H_i\le L^i\). For \(k=\#\{p\in T_b:p\le Y\}\), the same tail estimate at \(t=Y\), with \(b^{-v}\le1/Y\), gives \(\log(Q_b/V_k)\le K''Y^{-1/3}\). Estimate (3) yields \(\log Y\le L H_k\le L^{k+1}\), after increasing the common constant. This proves (1). At the last index, \(\log(Q_b/V_m)=\log(1+b^{-v})\le b^{-v}\); (3) now gives (2).

**Application to the target.** On this fixed support, let \(b=2,v=a\). For every fixed \(0<\delta<1\), an unbounded sequence of candidates would satisfy
\[
\liminf_{a\to\infty}
\frac{\#\{p\in T_2:p\le\exp(a^\delta)\}\log\log a}{\log a}\ge\delta .
\]
Consequently a uniform bound on just the number of binary-tree primes below \(\exp(\sqrt a)\) implies a uniform bound on \(a\), regardless of the sizes of the other three trees. The converse also holds, since a bounded cutoff contains finitely many primes. More generally, one may use \(Y=\exp((\log a)^{\lambda(a)})\) with \(\lambda(a)\to\infty\) as slowly as desired and \((\log a)^{\lambda(a)}\le a\log2\). Formula (1) forces the number of binary-tree primes under this cutoff to be at least \((1-o(1))\lambda(a)-1\).

The missing arithmetic statement is an upper bound on the population of this particular tree that contradicts (1), or a different obstruction that closes the branch. The sparse-prime tail alone controls reciprocal weight, so by itself it gives no such upper bound on cardinality.

**Where the large height resides.** For the prefix \(U=T_b\cap[1,Y]\) let \(P\) be the product of those \(p\in U\) whose supplier is outside \(U\) (the supplier may be \(b^v\)). Every simple divisor of \(q+1\) with \(q\in U\) is a strictly smaller member of \(U\). On cancelling, \(V_k=\prod_{r\in S}r^{d_r}/P\), \(d_r\ge0\). These valuations do not exceed the full block totals, so \(d_b\le v-h\), \(d_r\le c_r\) for \(r\ne b\). Represent \(\log(Q_b/V_k)\) using the fixed bases and the one variable positive integer \(P\) (omit it for \(P=1\)). The coefficients at all fixed bases are \(O_S(v+1)\). Matveev now gives the lower bound \(\exp[-C_S(1+\log(2+v))(1+\log P)]\) on this strictly positive form. Its previous upper bound is \(K''Y^{-1/3}\), hence
\[
1+\log P\ \gg_S\ \frac{\log Y}{1+\log(2+v)}\qquad (5\le Y\le b^v).
\]
In particular the height required at \(Y=\exp(a^\delta)\) really occurs among binary-tree primes which still need supply from outside the prefix. This property cannot be obtained by counting internal factors that cancel. The shallow Fermat-seed argument in the handoff, for a moving base \(z=2^a+1\), uses the related one-variable-height method; here the assertion concerns each individual tree on fixed support, including the binary tree, with unrestricted relative exponents.

**Reference.** E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izvestiya Mathematics 64 (2000), 1217–1269. [DOI](https://doi.org/10.1070/IM2000v064n06ABEH000314).
