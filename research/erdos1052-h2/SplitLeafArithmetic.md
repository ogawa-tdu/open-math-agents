# Dividing the seed exponent by a direct donor label

Let $z\ge3$, and suppose $P=Cz^k-1>1$ divides $z^g+1$, where $C\ge2$ and $1\le k\le g$. Write $g=qk+r$ with $0\le r<k$. Then

$$
J=\frac{C^q+z^r}{P}\ \text{ is a positive integer},
\qquad k^2\log z<g\log C.
$$

Indeed $Cz^k\equiv1\bmod P$ and $z^g\equiv-1\bmod P$. Multiplication by $C^q$ gives $z^r\equiv-C^q\bmod P$. If $C^q\le z^k$, then $0<C^q+z^r\le z^k+z^{k-1}<2z^k-1\le P$, a contradiction. Thus $k\log z<q\log C\le(g/k)\log C$. Primality of $P$ and dyadicity of $g$ are unnecessary in this step. Here $J$ is the quotient for this particular divisibility and is separate from the correction in the path recurrence.

## Total supply on direct leaves

In the regular Fermat branch with $H=2$, take all the positive direct leaves, with respective labels $k_P$. At each such vertex the actual retained coefficient $c_P$ equals $(P+1)/z^{k_P}$, since there are no children. The [total retained-product bound](SeedRootSupply.md) gives $\prod c_P<2^{2a}$, and $z=2^a+1>2^a$. Therefore

$$
\sum_P k_P^2<2g,\qquad \sum_P k_P<\sqrt{2ag}.
$$

For the second bound use Cauchy–Schwarz and at most $a$ leaves by the binary reserve. In particular $g\ge8a$ puts strictly less than $g/2$ supply on all positive direct leaves together. The previous [packing argument](ExceptionalSeedLeaves.md) proved this conclusion for $g\ge16a$. Direct roots with children also satisfy the individual inequality, using their full coefficient $C$ including child factors. The bound on the product of the retained coefficients cannot be applied to these full coefficients.

## The 49 positive split shapes

In the [two-root allocation](TwoRootAllocation.md), put $b\in\{3967,15391\}$, $C=2b^i$, $g=sa$, $i=Ma/2^{L_b}$, $M=ms$, and $\rho=M\log_2 b/2^{L_b}$. The permitted powers satisfy $b^M<2^{2^{L_b}}$ with substantial slack. Specifically $3967<2^{12}$ with $M\le10,L_b=7$, and $15391<2^{14}$ with $M=2,L_b=5$. Hence $C=2^{1+a\rho}<2^a<z$. It follows that $q>k$ and

$$
k(k+1)\le g,\qquad k^2<g(\rho+1/a).
$$

For example the $b=3967$, $g=a$, $i=a/64$ slice gives $k^2<1+a\log_2(3967)/64$. In combination with the [necessary residue $k\equiv3762\bmod18120$ for $w=18121$](SplitPositiveLeaves.md), it forces $k\ge3762$ even though the bound alone allows smaller positive labels.

There is also an exact binary restriction on the quotient $J$. Write $h=v_2(P-1)$. The allocation and lifting-the-exponent identity give

$$
h=1+v_2(b^i-1)=1+\log_2 g+v_2(m).
$$

Indeed $v_2(b^i-1)=L_b+v_2(i)=\log_2 g+v_2(m)$, whereas $v_2(z^k-1)\ge a$ is strictly larger. Hence $v_2(b^i z^k-1)=v_2(b^i-1)$. Since $m\le10$ and $g\le4a$, we have $h\le t+6$ for $a=2^t$, $t\ge16$. Also $q>\sqrt g-1\ge2^{t/2}-1>t+6$ by $k<\sqrt g$. We have $a>h$ as well. It follows that $C^q+z^r\equiv1\bmod 2^{h+1}$, and thus

$$
v_2(J-1)=h,\qquad J\ge1+2^h.
$$

The same quotient satisfies $J\equiv-z^r\bmod b$ because $P\equiv-1\bmod b$. As $r$ is even, $b\nmid z$, and both possible primes $b$ are $3\bmod4$, $J$ is a quadratic nonresidue modulo $b$. Combining the binary bound with $z^r<P$ yields the strict inequality

$$
C^q\ge(1+2^h)(Cz^k-1)-z^r>2^h(Cz^k-1).
$$

If $k\mid g$, the congruence modulo $C$ gives $J+1=C u$ with $u>0$. Now $C\equiv2+2^h\bmod 2^{h+1}$ since $v_2(C-2)=h$, and also $J+1\equiv2+2^h\bmod 2^{h+1}$. Dividing by two and cancelling the odd integer $C/2$ gives $u\equiv1\bmod 2^h$. If $u=1$, then $C-1=J$ divides $C^q+1\equiv2\bmod(C-1)$, impossible since $C>3$. Hence $J\ge (1+2^h)C-1$ in this subcase.

## Factoring the order-eight equation in the residue field

In the same split case, write $d=b^{i/2}$, so $d$ is odd, $C=2d^2<z$, and $k$ is even. In this section divide **one quarter** of $g$ by $k$:

$$
g/4=Qk+R,\qquad 0\le R<k.
$$

Here $Q\ge1$ since $k<\sqrt g$ and $g\ge65536$. We have

$$
C^{3Q+1}>z^k,\qquad
k(k-\log_z C)<\tfrac34g\log_z C.
$$

Moreover $C^{2Q+1}>z^k$ when $R\ge k/2$, and $2C^{2Q+1}>z^k$ when $R=0$. The latter includes every dyadic $k$ in this branch, since $k<g/4$ and $g/4$ is dyadic.

To prove these inequalities work in $\mathbb F_P$. Put $u=z^{g/4}$. Its order is eight since $z$ has order $2g$. Hence $(u+u^{-1})^2=2$. Also $2d^2 z^k=1$, so

$$
u^2+1=\varepsilon\, D u,\qquad
D=2d z^{k/2}=(d z^{k/2})^{-1},\qquad
\varepsilon\in\{1,-1\}.
$$

For $X=C^Q$ the congruence $u=z^R/X$ gives $X^2+z^{2R}=\varepsilon D Xz^R$ in the field.

If $0\le R<k/2$, the two expressions for $D$ give two rational integers divisible by $P$:

$$
S_1=X^2+z^{2R}-\varepsilon\,2d X z^{k/2+R},\qquad
S_2=d z^{k/2-R}(X^2+z^{2R})-\varepsilon X .
$$

They are both odd since $X$ is even and $z,d$ are odd. Suppose $C X^3\le z^k$. Each of $X^2,z^{2R},X$ is at most $z^k$. The other term $d z^{k/2+R}$ in the expansion of $S_2$ is below $z^k$ since $R\le k/2-1$ and $d<z$. The two remaining terms, one in each expression, have product

$$
(2dX z^{k/2+R})(d X^2 z^{k/2-R})=C X^3 z^k\le z^{2k}.
$$

At least one of them is at most $z^k$. The corresponding odd multiple of $P$ thus has absolute value at most $3z^k<P$ (here $C>3$), a contradiction. For $R=0$ the sharper assumption $2CX^2\le z^k$ directly gives $2dX z^{k/2}\le z^k$ by squaring; the other two terms of $S_1$ already satisfy this bound.

If $k/2\le R<k$, multiply the field equation by $C$ and use $Cz^k=1$ and the inverse expression for $D$. We find

$$
P\mid S_3=C X^2+z^{2R-k}-\varepsilon\,2dX z^{R-k/2}.
$$

This integer is again odd. If $CX^2\le z^k$, then $z^{2R-k}\le z^{k-2}$ and the last term in absolute value is at most $\sqrt{2z^{2k-2}}<z^k$: its square equals $2(CX^2)z^{2R-k}$. This again contradicts $0<|S_3|\le3z^k<P$. Consequently $CX^2>z^k$ in this case, which also implies $CX^3>z^k$. Taking logarithms of $C^{3Q+1}>z^k$ and using $Q\le g/(4k)$ proves the displayed real inequality.

This last estimate improves the leading coefficient in the quadratic bound for a split leaf from $1$ to $3/4$. It uses the exact square form of its coefficient and primality of $P$. The fixed-ratio slices still allow labels of order $\sqrt a$, and supply from strict descendants can grow. A uniform upper bound on $a$ remains open. All the bounds in this note are paper proofs.

The [finite arithmetic check](check_split_leaf_arithmetic.py) exercises the signed remainder on two exact divisors. It also verifies the order-eight identities on 16 field configurations modulo 257, including both signs and all three remainder ranges. Those 16 are congruence tests and do not satisfy the full H2 assumptions.
