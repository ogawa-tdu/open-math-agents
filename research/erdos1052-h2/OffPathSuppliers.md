# Fixed-prime supply outside the selected path

Work with an actual exterior path in the regular mixed Fermat branch. Write $R=3967$, $e=v_R(n)$, $f=v_w(n)$, $g=v_z(n)$ and $a=v_2(n)$. The selected simple vertices form the set $V$ and the terminal base is $b\in\{R,w\}$, with $v=v_b(n)$. A supplier of $R$ or $w$ means a prime whose row contains that fixed prime. A supplier outside $V$ can still belong to the tree rooted at $z$. In particular a supply to $R$ is a different condition from divisibility by the path cofactor $A$.

## The terminal at 3967

Suppose $f$ is even. The row at 2 equals $z$, the row at $R$ is prime to $R$, and both other odd repeated rows have even exponent. Neither even-exponent row can supply $R$ since $-1$ is a nonsquare modulo $3967$. The unitary product identity therefore gives the exact supply equation
$$
e=\sum_{x\in\operatorname{simple}(n)}v_R(x+1).
$$
By the [packing identity](H2PathPacking.lean),
$$
(R^e+1)\prod_{x\in V}(x+1)=A z\prod_{x\in V}x.
$$
No vertex of $V$ equals $R$, and $z\ne R$. Hence exactly $v_R(A)$ units come from $V$. Set $E=e-v_R(A)$.

The path bounds give $J+1<A$, whence $A2^a<R^e$ by the affine identity. As $R^{v_R(A)}\le A$ and $R<2^{12}$, this yields $a<12E$. This estimate uses the actual path coefficients at any length and any terminal quotient.

Let $X$ be the largest simple supplier outside $V$. It exists since $E>0$. Distinct simple suppliers give distinct positive integers $(x+1)/2\le (X+1)/2$. Their product divides $\lfloor (X+1)/2\rfloor!$. Since $R$ is odd, their $R$ valuations sum to $E$. The factorial valuation bound gives
$$
2(R-1)E\le X+1,\qquad 661a<X+1.
$$
Also $X\nmid R^e+1$. Indeed an odd prime $p\mid B^k+1$ with $k$ odd and $B$ prime congruent to 3 modulo 4 satisfies $(p/B)=1$: write $k=2j+1$, use $1+B(B^j)^2=0$ modulo $p$ to get $(-B/p)=1$, and apply quadratic reciprocity. Therefore $B\nmid p+1$. Apply this to $B=R$. At $d=3968$ we also have $X\nmid r+1$ since every divisor of $r+1$ is a quadratic residue modulo $R$. The latter conclusion excludes the entire first generation below $r$ as potential suppliers to $R$. [Terminal norm](H2TerminalNorm.lean)

The deficit, placement outside the path, and $661a<X+1$ are [kernel-checked for the actual $R$-terminal path](H2OffPathSupply.lean). The parity hypothesis in the theorem follows from the [mixed exponent theorem](H2MixedExponentEight.lean).

## Either terminal, by charging both fixed primes (paper proof)

For the joint estimate take $a=2^t$, $a\mid g$ and $2a>44089$. These hypotheses cover the large regular Fermat regime. If an odd prime $p$ divides $z^g+1$, then its order for base $z$ divides $2g$ but not $g$. Thus $2^{v_2(g)+1}$ divides $p-1$. Since $a\mid g$ and $a$ is a power of 2, $p\ge2a+1$. In particular neither $R$ nor $w$ occurs in the $z$ row. The row at 2 equals $z$ and is also prime to both.

For an integer $y>0$ write $[y]=R^{v_R(y)}w^{v_w(y)}$. Define
$$
E_p=\sum_{x\in\operatorname{simple}(n)\setminus V}v_p(x+1),\qquad p\in\{R,w\}.
$$
Put $b'$ for the repeated prime in $\{R,w\}$ other than $b$ and $v'=v_{b'}(n)$. Take the fixed two-prime part of the packed rows, the remaining row $b'^{v'}+1$, and all remaining simple rows. Using $[z]=[2]=[x]=1$ for $x\in V$, the unitary product gives
$$
R^e w^f=[A]\,[b'^{v'}+1]\,R^{E_R} w^{E_w}.
$$
The affine gap yields $[A]\le A<b^v/2^a$. The unused repeated row is even and both fixed primes are odd, so $[b'^{v'}+1]\le(b'^{v'}+1)/2<b'^{v'}$. Multiplication and cancellation now give
$$
2^a<R^{E_R} w^{E_w}.
$$
This argument allows the entire odd part of the unused row to go into the other fixed prime. In particular it is uniform in the ratio of the exponents $e$ and $f$.

Let $X$ denote the largest simple prime outside $V$ supplying either fixed prime. For $p=R,w$ the same factorial argument gives $E_p\le(X+1)/(2(p-1))$. Use $R<2^{12}$ and $15319\le w\le44089<2^{16}$ to obtain
$$
a<12E_R+16E_w\le(X+1)\left(\frac{12}{7932}+\frac{16}{30636}\right)
<\frac{X+1}{491}.
$$
Thus $491a<X+1$ throughout this regime. None of these inequalities by itself makes a large odd prime expensive in the binary budget. The location relative to the seed tree and the downstream factors of its shift remain important.

## Asymptotic size (paper)

For each fixed odd prime $p$, let $D_p(X)=\sum_{q\le X,\ q\text{ odd prime}}v_p(q+1)$. For any fixed $K\ge1$, the first $K$ valuation layers contribute at most $K\pi(X)$. The rest contribute at most
$$
\sum_{j>K}\left\lfloor\frac{X+1}{2p^j}\right\rfloor\le\frac{X+1}{2p^K(p-1)}.
$$
It follows from the elementary prime-density limit $\pi(X)/X\to0$, first sending $X\to\infty$ and then $K\to\infty$, that $D_p(X)=o(X)$. Uniformity over the 125 possible $w$ follows by finiteness. Therefore along any unbounded sequence of $a$ in the regular Fermat regime the maximal off-path supplier to either fixed prime satisfies $X/a\to\infty$. At the $R$ terminal with even $f$ the same conclusion holds for the maximal off-path supplier to $R$ alone.
