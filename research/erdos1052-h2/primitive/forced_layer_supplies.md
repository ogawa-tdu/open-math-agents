# Odd repeated-prime supplies forced by individual cyclotomic layers

This is an elementary paper proof for the fixed H2 branch $R=3967$, $W=22531$, $Z=65537$, $a=16m$ with $m$ odd. Use the fixed-branch identity $2^a+1=Z\prod p$ over distinct simple binary terminals, with $v_Z(2^a+1)=1$, proved in [the binary forest note](owners_binary_blocks.md). Every simple prime occurs in exactly one shifted row, as its total valuation in $2n$ is one.

**Interval lemma.** Choose $e\mid d\mid m$ with $e<d$, put $u=16e$, $A=16d$ and $M=(2^A+1)/(2^u+1)$. Select the simple terminal prime factors of $M$ and all their simple descendants. If none of their rows $p+1$ is divisible by $R,W,Z$, the actual forest contains the specific leaf
$$
                           2^{u+1}-1.
$$
In particular both $u+1$ and $2^{u+1}-1$ are prime. This assertion has no hypothesis on the number or arrangement of the simple rows.

Indeed $M>1$ divides the full terminal product: $2^A+1\mid2^a+1$ and $Z\mid2^u+1$. Thus $M$ is squarefree and all its factors are actual simple terminals. In the product $P=\prod(1+1/p)$ over the selected forest, every nonterminal simple denominator cancels in its unique parent's numerator. By hypothesis the remaining numerator is purely dyadic. Hence $P=2^K/M$, and $1<P<2$ by the abundance identity and the omitted binary row. The open interval $(M,2M)$ contains at most one power of two. It contains $2^{A-u}$ since
$$
 1<\frac{2^{A-u}}M=\frac{1+2^{-u}}{1+2^{-A}}<2 .
$$
Therefore $K=A-u$. In particular, every selected prime $p>2^u$ because its individual abundance is at most $P<1+2^{-u}$. A leaf is $2^h-1$ for a prime exponent $h>u$. As $u$ is even and at least 16, the leaf exponents are odd, and are distinct by uniqueness of simple vertices.

Assign each vertex to any one of its descendant leaves. A parent $p$ of $r$ satisfies $p-1\ge2(r-1)$. The vertices assigned to one leaf lie along its unique ancestor path, at distinct distances, whence
$$
 \sum_{p}\frac1p < \sum_{\text{leaf exponents }h}\frac2{2^h-2}.
$$
If $u+1$ is missing, every such exponent is among $u+3,u+5,\ldots$. With $t=2^{-u}$ the geometric series bounds this last sum by $t/[3(1-t/4)]<t/2$. But $A\ge3u$, and
$$
 \sum_p\frac1p\ge \log P
  =\log(1+t)-\log(1+2^{-A})
  \ge \frac{t}{1+t}-t^3>t/2 .
$$
This proves the lemma. The argument for the reciprocal sum also appears in [the single-layer note](owners_single_layer.md). Here dyadic uniqueness gives its premise directly for each individual candidate.

**The parent of the forced leaf.** Under the interval lemma's no-supply hypothesis, the leaf $p_0=2^{u+1}-1$ also has an actual simple parent in the selected forest, equal to $2p_0-1=2^{u+2}-3$. Indeed the contribution of all other leaves and their assigned ancestors is less than $t/[3(1-t/4)]$ by the same geometric series. If $p_0$ has no parent, its own contribution is $1/p_0$. If its parent is $b p_0-1$ with $b\ge8$, the total contribution assigned to $p_0$ is at most $1/p_0+2/(8p_0-2)$ by applying the path estimate from its parent onward. In either case
$$
 \frac1t\sum_p\frac1p\le
 \frac1{2-t}+\frac2{16-10t}+\frac1{3(1-t/4)}
 <0.97
$$
because $0<t\le1/65536$. But $\log(P)/t\ge (1+t)^{-1}-t^2>0.99$. A parent therefore exists with $b<8$. The coefficient $b$ is even. No sibling occurs since each would exceed $2^u$, so $b$ is a power of two by the no-supply hypothesis. If $b=4$, then $4p_0-1$ is divisible by three, since $p_0\equiv1\pmod3$, and it exceeds three. Hence $b=2$.

**Disjoint actual suppliers.** For each exact prime-power factor $q^k\Vert m$, take the $k$ intervals $(e,d)=(q^i,q^{i+1})$, $0\le i<k$. Their terminal prime sets are pairwise disjoint within one tower by squarefreeness and telescoping. Across distinct $q,r$ this follows from $\gcd(65536^{q^k}+1,65536^{r^j}+1)=65537$, whose one occurrence is removed in both towers. Uniqueness of the parent implies disjointness of all descendant sets as well. Thus compositeness of any of $16q^i+1$, $2^{16q^i+1}-1$, or $2^{16q^i+2}-3$ requires a separate actual simple row $p+1$ with an odd repeated divisor in that interval.

For $q\ne5$, every index $i$ divisible by $\operatorname{ord}_5(q)$ forces a transfer, including $i=0$. In fact $q^i\equiv1\pmod5$ yields $u=16q^i\equiv6\pmod{10}$, and $2^{u+2}\equiv2^8\equiv3\pmod{11}$. The required parent would be composite. For $q=5$, $i=0$ still has $u=16$ and the same obstruction modulo 11. Every odd $i$ for $q=5$ forces a transfer because $16\cdot5^i+1$ is divisible by three and exceeds three. It follows that the number of distinct supplying rows is at least
$$
 \sum_{\substack{q^k\Vert m\\q\ne5}}
       \left(1+\left\lfloor\frac{k-1}{\operatorname{ord}_5(q)}\right\rfloor\right)
 +\mathbf{1}_{5\mid m}\left(1+\left\lfloor\frac{v_5(m)}2\right\rfloor\right).
$$
The union with earlier leaf tests can count more indices: positive multiples of $\operatorname{ord}_{17}(q)$ for $q\ne17$ (using $17\mid16q^i+1$), and odd indices for $q\equiv2\pmod3$. Any further certified composite among the three integers above adds its index once. In particular for $m>1$ at least $\omega(m)$ distinct binary simple rows supply an odd repeated prime. Their odd repeated divisors need not be distinct. There is no demonstrated upper bound on the available valuations of $R,W,Z$, and this does not by itself bound an arbitrarily large prime $m$.

**Refinement of the bounded-pieces reduction.** For a largest exact prime power $q^k\Vert m$, choose $i=4\lfloor(k-1)/4\rfloor$ for $q\ne5$; for $q=5$ choose the largest odd $i<k$ when there is one, and otherwise $i=0$. This selects one of the last four layers in this tower. The selected layer always has a supplying row by the parent and leaf tests. If its forest had a uniform bound on the number of singleton or constant-cofactor unary pieces as defined in [the single-layer note](owners_single_layer.md), the fixed-pair $a$ would be uniformly bounded. Indeed, from any sequence $a\to\infty$ one can extract $q^k\to\infty$. If the selected $u$ stays bounded, extract constant $u$ and $A\to\infty$; the leading coefficient in the single-layer proof is then nonintegral, contrary to the forest recursion. If $u\to\infty$, that same proof forces all row coefficients to be powers of two on a subsequence, contradicting the guaranteed supply. The uniform bound on the number of pieces remains open. For the complementary estimates on the number of small vertices and on products across height cutoffs, see [the fixed-tree estimates](high_fixed_tree_cut.md).
