# A quarter bound for divisors close to either sign

Let $z\ge19$ be an odd prime, $g$ a power of two, and $U>1$ an odd divisor of $(z^g+1)/2$. If $k=v_z(U-\sigma)>0$ for $\sigma\in\{-1,1\}$, then

$$
4k\le g.
$$

Equality requires $\sigma=-1$ and $C=5$, where $C=(U+2V-2\sigma)/z^{2k}$ and $V=(z^g+1)/(2U)$. In the large regular Fermat branch of H2 we have **$4k<g$** for both signs. The statements below are paper proofs.

## The quadratic equation

Use the [two successive carries](TwoRootOrders.md). Set $X=z^k$ and write $U=AX+\sigma$, $2V=BX+\sigma$. Their positive coefficients have opposite parity, $A+B=CX$, $F=\min(A,B)\ge2$, $F\le CX/2$, and $z\nmid CF$. In particular $C$ is odd. Put $j=g-3k>0$, $Y=z^j$. The preceding carry calculation gives

$$
XT=F^2-\sigma C,\qquad Y+T=CF,\qquad T\ne0,\qquad Y>CF/3 .
$$

Suppose $j<k$, and put $D=X/Y=z^{k-j}\ge19$ and $L=C^2D-2$. Then $T>0$. Indeed $T<0$ would require $\sigma=1$ and $C=F^2-XT>X$, whereas $C<3Y<X$. Squaring $Y+T=CF$ and eliminating $F^2$ gives

$$
Y^2+T^2-LYT=\sigma C^3,\qquad C\mid Y+T,\qquad \gcd(Y,T)=1.
$$

For coprimality use $T\equiv CF\bmod z$, $z\nmid CF$, and the fact that $Y$ is a power of $z$. Among positive coprime solutions with $C\mid u+v$ choose a pair minimizing $u+v$, sorted as $u\le v$. The substitution $v'=Lu-v$ preserves the equation, $\gcd(u,v')=1$, and $C\mid u+v'$ because $L\equiv-2\bmod C$. If $v'>0$, minimality gives $v'\ge v$.

**Negative sign.** Here $vv'=u^2+C^3$, so $v'>0$. Since $v'\ge v$ and $v+v'=Lu$, we have $v'\ge Lu/2$. Also $v\ge C/2$ because $u+v$ is a positive multiple of $C$. Thus

$$
C^3=vv'-u^2\ge\frac{L-2}{2}uv\ge\frac{(L-2)C}{4}.
$$

It follows that $D\le 4+4/C^2\le8$, contrary to $D\ge19$.

**Positive sign.** Here $C>1$: if $C=1$, then $F^2\equiv1\bmod X$, so $F\equiv\pm1\bmod X$ by odd prime-power factorization of $(F-1)(F+1)$. This is incompatible with $2\le F\le X/2$. We have $vv'=u^2-C^3<u^2$. A positive $v'$ contradicts $v'\ge v\ge u$. If $v'=0$, coprimality gives $u=1$ and hence $C=1$. Consequently $b=-v'>0$. We have $C\mid u-b$. For $u=b$, the equation gives $C^3=(L+2)u^2=C^2 D u^2$, impossible since $z\mid D$ and $z\nmid C$. Otherwise $|u-b|\ge C$, so $ub\ge C$. Therefore $C^3=u^2+b^2+Lub\ge LC$, implying $D\le 1+2/C^2\le3$. This is again impossible.

Both contradictions prove $j\ge k$, equivalently $g\ge4k$.

## Classifying equality

If $j=k$, the two carry equations give a second quadratic equation, this time with a much smaller constant:

$$
F^2+X^2-CFX=\sigma C,\qquad \gcd(F,X)=1 .
$$

Here $C\ge3$. Indeed $C$ is odd. For the positive sign $C=1$ was ruled out above directly from $F^2\equiv1\bmod X$. For the negative sign it would give $T=(F^2+1)/X>0$ and $X=F-T<F\le X/2$.

Take a positive coprime solution $(u,v)$ of this second equation minimizing the sum and sort it as $u\le v$. Set $v'=Cu-v$, so $vv'=u^2-\sigma C$ and coprimality is preserved.

For $\sigma=1$, a positive $v'$ would give $vv'\ge u^2$ by minimality, a contradiction. A zero $v'$ would give $u=1$ and $C=1$. For a negative $v'=-b$, the equation would give $C=u^2+b^2+Cub\ge C+2$. Thus equality cannot occur for this sign.

For $\sigma=-1$, $v'$ is positive and at least $v$. Since $v,v'\ge u$ and $v+v'=Cu$, multiplication of $(v-u)(v'-u)\ge0$ yields $vv'\ge(C-1)u^2$. Consequently $C=vv'-u^2\ge(C-2)u^2$, which forces $u=1$ for $C\ge3$. Substitution gives $C(v-1)=v^2+1$, so $v>1$ and $v-1$ divides $2$. Both $v=2$ and $v=3$ give $C=5$.

Equality actually occurs for $z=67$, $g=4$, $U=937$ and $V=10753$: $2UV=67^4+1$, $U+1=14\cdot67$, and $C=5$.

## Strictness for the H2 seed

In the large regular Fermat branch, $z=2^a+1$ with $4\mid a$. Thus $z\equiv1\bmod4$, $z\equiv2\bmod5$, and quadratic reciprocity gives $(5/z)=(z/5)=-1$. The first carry gives $C\equiv \sigma A^2\bmod z$. For $\sigma=-1$, $-1$ is a square modulo $z$, and $z\nmid A$. Thus $C$ is a nonzero square modulo $z$ and cannot equal $5$. Equality has now been excluded for both signs.

In particular every positive direct donor label is $<g/4$, allowing arbitrary child factors. With exactly two direct roots, at most one donates by their product modulo $z$. At least $3g/4$ units then come from strict descendants: the whole forest supplies $g-2$, a direct label is even, and $g/4$ is even in this branch. This does not yet bound $g$ or $a$ uniformly.
