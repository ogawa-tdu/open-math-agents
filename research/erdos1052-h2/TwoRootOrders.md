# Divisors of a dyadic seed row close to either sign

**Paper theorem.** Let $z\ge19$ be an odd prime and $g\ge1$ a power of two. Put $N=(z^g+1)/2$. For every odd divisor $U>1$ of $N$, for either $\sigma=1$ or $\sigma=-1$, and for $k=v_z(U-\sigma)>0$ one has
$$
7k<2g.
$$
For $z>4096$, which includes the large H2 branch, we strengthen this to $11k<3g$. These bounds need neither a factorization of the complementary divisor nor an H2 hypothesis. The application below has $U$ simple prime or a product of selected simple direct roots. The empty product must be excluded for $\sigma=1$.

## Two successive carries

Put $x=z^k$ and $V=N/U$. Because $U\le N$, $0<U-\sigma<z^g$, hence $k<g$. Write $U=Ax+\sigma$. Reducing $2UV=z^g+1$ modulo $x$ gives $2V=Bx+\sigma$ for a positive integer $B$. Here $A$ is even and positive and $B$ is odd. In fact $B\ne1$. If $\sigma=-1$ and $B=1$, $2V=x-1$ divides $z^g+1$, forcing $z-1\mid2$. If $\sigma=1$ and $B=1$, $z^k+1$ divides $z^g+1$. Write $g=jk+r$, $0\le r<k$. Reduction modulo $z^k+1$ gives $(-1)^jz^r\equiv-1$, which forces $r=0$ and $j$ odd by size. No proper divisor of the dyadic $g$ has an odd complementary factor. Thus $A\ge2$ and $B\ge3$. Also $\gcd(A,B)=1$: the identity $2UV-1=2V(U-\sigma)+\sigma(2V-\sigma)$ gives
$$
\gcd(U-\sigma,2V-\sigma)=\gcd(U-\sigma,z^g)=x .
$$

The product $(Ax+\sigma)(Bx+\sigma)=z^g+1$ is at least $(2x-1)(3x-1)>x^2+1$, so $g>2k$. Expansion and division by $x$ now show that $x\mid A+B$. Define the positive integer $C=(A+B)/x$. We obtain the exact equations
$$
A+B=Cx,\qquad AB+\sigma C=z^{g-2k}.
$$
In particular $A,B$ are both coprime to $z$, since $A$ is and $B\equiv-A\bmod z$. Also $C\equiv\sigma A^2\bmod z$. Let $F=\min(A,B)$. The larger coefficient is at least $Cx/2$ and $F\ge2$, so $z^{g-2k}\ge C(x-1)>x/z$. Therefore $g\ge3k$ and equality is impossible as $3\nmid g$.

Writing the larger coefficient as $Cx-F$ gives a second carry:
$$
T=(F^2-\sigma C)/x\in\mathbb Z,\qquad z^{g-3k}=CF-T .
$$
In fact $T=0$ would force $\sigma=1$, $C=F^2$ and $z^{g-3k}=F^3$, impossible since $g>3k$ and $z\nmid F$. Thus $F^2+C\ge|F^2-\sigma C|\ge x$. Since $F\le Cx/2$,
$$
CF-T\ \ge\ CF/2-C/x\ >\ CF/3 .
$$
The last inequality uses $F\ge2$, $x\ge19$. If $C\ge x/2$, then $CF/3\ge x/3>\sqrt{x}/(3\sqrt2)$. Otherwise $F>\sqrt{x/2}$ and the same strict bound follows from $CF-T>CF/3$. As $z\ge19>18$, we conclude
$$
z^{g-3k}>\frac{\sqrt{x}}{3\sqrt2}>z^{(k-1)/2}.
$$
Hence $2g\ge7k$, with equality excluded by $7\nmid g$.

## A further carry for $z>4096$

For every prime $z>4096$ under the hypotheses above, the stronger bound is
$$
11k<3g .
$$
Write $j=g-3k>0$. There is nothing to prove if $j\ge k$. Otherwise let $y=z^j$, so $y\mid x$ and $y=CF-T>CF/3$. Squaring $CF=y+T$ and substituting $F^2=xT+\sigma C$ gives
$$
T^2-\sigma C^3=C^2xT-y^2-2yT,\qquad y\mid T^2-\sigma C^3.
$$
This new multiple is nonzero. For $\sigma=-1$ it is positive. For $\sigma=1$, equality would give $C=h^2$ and $T=\pm h^3$ for some positive $h$, whence $h^2\mid CF-T=y$. Since $z\nmid C$, this forces $C=1$. But then $A+B=x$ and $A^2\equiv1\bmod x$ since $AB+1=z^{g-2k}$ and $g>3k$. As $x$ is an odd prime power this forces $A=1$ or $B=1$, both excluded. Thus $T^2+C^3\ge y$.

In fact $y>x^{2/3}/16$. If $C\ge x/2$, use $y>CF/3\ge x/3$. Otherwise $F^2\ge x-C>x/2$ and $|T|\le (F^2+C)/x\le 2F^2/x$. If $C^3\ge y/2$, we obtain $y>CF/3>\sqrt{x/2}(y/2)^{1/3}/3$, giving $y>x^{3/4}/(3^{3/2}2^{5/4})$. If $T^2\ge y/2$, then $F\ge x^{1/2}y^{1/4}/2^{3/4}$ and $y>F/3$, giving $y>x^{2/3}/(2\cdot3^{4/3})$. Both denominators are less than 16. As $z>16^3$, we have $j>(2k-1)/3$. The integral exponents give $3j\ge2k$, and equality would require $11\mid g$. This proves the strengthened bound.

## Consequences for the H2 forest

Assume the large regular Fermat branch at $H=2$. The seed $z=2^a+1$ is prime and $g=v_z(n)$ is dyadic. An arbitrary direct donor $u$ satisfies
$$
v_z(u+1)<3g/11 .
$$
The bound also applies when $U$ is a nontrivial product of direct roots, whether the factors themselves donate or not, if $U\equiv\pm1\bmod z$. If there are exactly **two** direct roots, they cannot both be donors: their product would be $1\bmod z$, but $2N\equiv1\bmod z$. Hence in that case the supply from vertices strictly below the direct level is greater than $8g/11-2$, because the full supply is $g-2$. If either root donates, the other is the root above every [topmost unit donor](SeedAntichainParity.md): the donating root has binary cost one and therefore cannot itself have the unit label, and a donor in its tree already has a strict donor ancestor.

The same carries have more precision in this branch. Every direct prime $p$ is $1\bmod3$ and satisfies $\operatorname{ord}_p(z)=2g$, so $p\equiv1\bmod2g$. An odd divisor $U$ of $N$ with $U\equiv\sigma\bmod z$ is a quadratic residue modulo $z$, since $z\equiv1\bmod4$. By quadratic reciprocity for the Jacobi symbol and Euler's criterion,
$$
1=\left(\frac Uz\right)=\left(\frac zU\right)
=\prod_{p\mid U}\left((-1)^{(p-1)/(2g)}\right)^{v_p(U)} .
$$
Modulo $4g$, multiplying the $p=1+2gj$ values leaves only $1+2g\sum j$ with factors counted with multiplicity. The displayed sign shows that this sum is even, so $U\equiv1\bmod4g$. We have $V\equiv1\bmod4g$ as well: $N\equiv1\bmod4g$ by $v_2(N-1)=a+v_2(g)-1$. Since $U,V\equiv1\bmod3$, both are $1\bmod12g$. The [known budget](SeedDonorCuts.md) gives $g\le2^{a-30}$; as $g$ is dyadic, $4g\mid z-1$. Also $x^2\equiv1\bmod3$, so $x^2\equiv1\bmod12g$. Consequently
$$
C=\frac{U+2V-2\sigma}{x^2}\equiv 3-2\sigma\pmod{12g}.
$$
For $\sigma=-1$ this excludes $C=5$: $C\equiv-A^2\bmod z$ is a nonzero square modulo $z$, whereas $5$ is a nonsquare, because $z\equiv2\bmod5$ and $(5/z)=(z/5)=-1$. For $\sigma=1$, $C=1$ would give $A+B=x$ and $A^2\equiv1\bmod x$ (use $g>3k$ and $AB+1=z^{g-2k}$). Since $x$ is an odd prime power and $1\le A<x$, this forces $A=1$ or $x-1$, contrary to $A,B\ge2$. In particular
$$
U+2V-2\sigma\ \ge\ (12g+3-2\sigma)\,z^{2k}.
$$
For a direct donor with complementary root product $V$, the identity $CU=A^2+z^{g-2k}$ also shows every prime of $C$ is $1\bmod4$. Indeed $C$ is odd, is coprime to $z$, and $g-2k$ is even; any prime divisor of $C$ thus sees $-1$ as a square.

These are paper proofs. The [exact carry tests](check_direct_sign_carries.py) include $z=37$, $g=32$, and $U=449\cdot577\cdot2424833=628208759809$. This divisor of $(37^{32}+1)/2$ has $v_{37}(U+1)=2$. It tests a higher valuation in the general divisor theorem. The bound controls the share returned by a direct vertex. Bounding $a$ uniformly still requires control of $g$ and of supply from strict descendants.
