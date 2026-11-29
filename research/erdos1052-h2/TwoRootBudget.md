# A strict descendant with a large retained cofactor in the two-root case

Assume the regular Fermat branch with exterior seed supply two and the six-base list in [TwoDirectOwners.md](TwoDirectOwners.md). Write \(R=3967\), \(a=2^t\), \(t\ge16\), \(z=2^a+1\), \(g=2^h\), and \(t\le h<a\). Suppose exactly two direct primes \(U,V\) occur and their **actual retained cofactors** are respectively \(2R^i,2w^j\), \(i,j>0\). The preceding shared-factor result gives this allocation when both roots are first defects and their shifts share no odd factor. We impose no allocation condition on later vertices.

**Paper theorem with a finite arithmetic certificate.** Some strict descendant of one of the two roots has retained cofactor greater than two and lies at distance at most \(t+6\) edges from that root. More precisely, if \(S,T\) are the products of the immediate simple children of \(U,V\) respectively (empty product one), then
\[
\min\{v_2(S-1),v_2(T-1)\}\le t+d_w,\qquad v_2(0)=+\infty .
\]
The offsets \(d_w\) are in the table. If \(g\ge4a\), the smaller offsets \(s(w)-3\) always suffice. In particular one of the two roots has a simple child \(q\) for which \(128a\nmid q-1\). The assertion permits arbitrarily many other children and arbitrarily large seed labels.

| \(w\) | \(s(w)\) | Pairs \((e,f)\) | \(\max c\) | \(\max(c-A-B)\) | \(\max(\min(A,B)-7)\) | \(d_w\) |
|---:|---:|---:|---:|---:|---:|---:|
| 15391 | 5 | 37 | 12 | -3 | 1 | 5 |
| 15619 | 2 | 0 | | | | -1 |
| 16651 | 2 | 0 | | | | -1 |
| 17029 | 2 | 0 | | | | -1 |
| 17839 | 4 | 13 | 13 | -1 | 1 | 6 |
| 18121 | 3 | 2 | 8 | -6 | 0 | 1 |

## Bounding the precision of the two child products

For every positive odd \(b>1\) put \(s(b)=v_2(b^2-1)-1\). For \(n\) positive even, repeated squaring and the odd-part factorization give \(v_2(b^n-1)=s(b)+v_2(n)\). For positive odd \(n\) the right side is still an upper bound. The [total cofactor bound](SeedRootSupply.md) gives \(R^i w^j<2^{2a}\), hence \(j< a/4\). Each of \(U,V\) is 1 modulo \(2g\).

Let \(H=\min(a,v_2(S-1),v_2(T-1))\). Write \(X=R^i,\ Y=w^j\). The actual rows are
\[
U+1=2X z^{k_U}S,\qquad V+1=2Y z^{k_V}T.
\]
Since \(z\equiv1\bmod 2^a\), both \(X-1\) and \(Y-1\) are divisible by \(2^{\min(H,h)}\). If \(H<h\), then \(H\le s(w)+v_2(j)\le t+s(w)-3\), by the strict upper bound on \(j\).

If \(H\ge h\), set \(n=2^{t-7}\) and \(m=t-7\). As \(s(R)=7\) and \(s(w)\le7\), the divisibility by \(2^h\) shows \(n\mid i,j\). Write \(i=en,\ j=fn\). Then \(R^e w^f<2^{256}\). Put
\[
A=s(R^e),\qquad B=s(w^f),\qquad c=s(R^ew^f).
\]
Since \(n\) is even, \(m+A\) and \(m+B\) are exactly \(v_2(X-1)\) and \(v_2(Y-1)\). Hence \(\min(A,B)\ge h-t+7\). The [exact integer enumeration](check_two_root_budget.py) checks every positive pair with \(R^e w^f<2^{256}\) and \(\min(A,B)\ge7\). Its maxima are shown in the table. Thus this case is impossible for \(h\ge t+2\).

Moreover, \(UV=(z^g+1)/2\equiv1\bmod 2^{H+1}\), because \(v_2(UV-1)=a+h-1\). The two displayed shifts imply \(U\equiv2X-1,\ V\equiv2Y-1\bmod 2^{H+1}\). Multiplying and cancelling 2 gives
\[
2^H\mid 2XY-X-Y=(XY-1)+(X-1)(Y-1).
\]
The two terms on the right have valuations \(m+c\) and \(2m+A+B\), respectively. The first is strictly smaller by the checked bounds. Thus \(H\le m+c\le t-7+\max c\). Taking the larger of the two cases gives \(d_w\). Since \(t+d_w<a\), the truncation by \(a\) in the definition of \(H\) can be removed.

## Locating a strict descendant

At least one child \(q\) of a direct root has \(r=v_2(q-1)\le t+d_w\); otherwise both child products would be one modulo \(2^{t+d_w+1}\). Suppose all vertices at distances \(0,\ldots,r-1\) below this child have retained cofactor two. At every such vertex with child values \(q_i\), the excess is \(2(z^k\prod_i q_i-1)\). Since \(r<a\), the factor \(z^k\) may be replaced by one modulo \(2^{r+1}\) for this calculation. All boundary values at distance \(r\) are odd. One level with cofactor two increases the common 2-adic precision of the child excesses by at least one. An empty child product gives zero excess at this precision. Induction upwards would give \(2^{r+1}\mid q-1\), a contradiction. Thus a strict descendant with cofactor greater than two occurs within \(r\) edges of a direct root. It is a third such vertex after \(U,V\). This locates a defect even if the other tree has no nonflat descendants.

In a number of cases the particular root can be identified. For a root with cofactor \(2b^e\) and child product \(D\), we have \(b^eD\equiv1\bmod 2^h\) and \(e<a/4\) for every base under consideration. Whenever \(h>t+s(b)-3\) this gives
\[
v_2(D-1)=v_2(b^e-1)\le t+s(b)-3<h.
\]
Indeed \(D\equiv b^{-e}\bmod2^h\), and inversion of an odd residue preserves this valuation. Thus the descendant occurs on the \(w\) side for every \(g\ge a\) at \(w=15619,16651,17029\). If \(g\ge32a\), the same argument applies separately on **both** sides: beyond the two roots there are two distinct defects, one within \(t+4\) edges on the \(3967\) side and one within \(t+s(w)-3\) edges on the \(w\) side.

The restriction concerns two specified root cofactors; it does not place a uniform bound on \(a\). The number-theoretic deductions here are on paper and the finite table is external to Lean.
