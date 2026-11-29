# A quartic obstruction on the zero-edge path at the 3968 terminal

**Result.** Assume the Fermat branch of H2 with $a=2^t$, $t\ge20$, and $z=2^a+1$ prime. Suppose the path has length zero, so the exterior donor $q$ is its terminal prime $r$, and suppose $b=R=3967,\ d=3968$. The actual coefficient identities require
$$
3968r=R^e+1,\qquad z\mid r+1,\qquad e \ \text{odd}.
$$
They imply that $R$ has multiplicative order exactly $2^{a-1}$ modulo $z$. A Gaussian quartic reciprocity test excludes 502 of the 660 index classes modulo 660 for this path shape. The other 158 pass this single necessary condition. Their status as Fermat primes or actual H2 candidates is undetermined by this test.

## The order condition

Reducing the two identities modulo $z$ gives $R^e\equiv-3969=-63^2\pmod z$. Since 2 has order 3 modulo 7, $z\equiv3\pmod7$ at even $t$ and $z\equiv5\pmod7$ at odd $t$. Both residues are nonsquares modulo 7. Since $63=3^2\cdot7$ and $z\equiv1\pmod4$, quadratic reciprocity yields
$$
\left(\frac{63}{z}\right)=\left(\frac{7}{z}\right)
=\left(\frac{z}{7}\right)=-1 .
$$
In the cyclic group of order $2^a$, a nonsquare has order $2^a$. With $c=63\bmod z$, we have $-c^2=c^{\,2^{a-1}+2}$. The exponent on the right has 2-adic valuation one because $a\ge3$. Thus $-63^2$ has order $2^{a-1}$, as does $R$, since $e$ is odd. Equivalently
$$
R^{(z-1)/4}\equiv-1\pmod z .
$$
When the order condition holds, $R$ generates the square subgroup, which contains $-63^2$. The congruence fixes $e$ in one odd class modulo $2^{a-1}$.

## Computing the character without constructing the seed

Put $U=2^{2^{t-1}}$, $\pi=1+iU$ and $\rho=-3967$. Their norms are $z$ and $3967^2$, respectively. The first is a Gaussian prime because its norm is rational prime. The second is a Gaussian prime because $3967$ is prime and $3967\equiv3\pmod4$. They are coprime as $z>3967$. Both elements are $1\bmod 4$ in $\mathbb Z[i]$, so both are primary (congruent to 1 modulo $(1+i)^3$).

Use the quartic symbol normalized by $(x/\lambda)_4\equiv x^{(N\lambda-1)/4}\pmod\lambda$. Gaussian biquadratic reciprocity exchanges $\pi,\rho$ with sign $(-1)^{((N\pi-1)/4)((N\rho-1)/4)}=1$ because the second factor in the exponent is even. Also $(-1/\pi)_4=1$ since $z\equiv1\pmod8$. It follows that
$$
(R/\pi)_4=(\rho/\pi)_4=(\pi/\rho)_4 .
$$
The left symbol equals $-1$ precisely when the order condition holds. The residue ring at $\pi$ is $\mathbb F_z$, and the images of rational integers give the usual residues. On the right the ring is $\mathbb F_{3967}[i]$, with $i^2=-1$. Thus we test
$$
(1+iu)^{(3967^2-1)/4}= -1,\qquad u=2^{\,2^{t-1}}\bmod3967.
$$
Conjugating the chosen Gaussian prime exchanges the labels $i$ and $-i$ and fixes the tested value $-1$. The reciprocity formula and definition of primary are in P. Stevenhagen, *Class Field Theory*, Oberwolfach Seminar (2002), §3.14. [Lecture notes](https://websites.math.leidenuniv.nl/algebra/cft.pdf)

## Finite certificate

We have $3966=2\cdot1983$ and $2^{660}\equiv1\pmod{1983}$. At $t\ge2$, both $2^{t-1}$ and $2^{t+659}$ are even and agree modulo 1983. Thus they agree modulo 3966 and Fermat's little theorem makes $u$ periodic with period 660. Enumerating $20\le t<680$ covers all classes exactly once. The included standard-Python program computes the character by repeated squaring and checks the result against the Frobenius identity $(1+iu)^{3966}=(1-iu)/(1+iu)$.

| Quartic character | $+1$ | $-1$ | $+i$ | $-i$ |
|---|---:|---:|---:|---:|
| Number of index classes | 166 | 158 | 164 | 172 |

The [quartic congruence](H2TerminalQuartic.lean) is kernel-checked. The reciprocity step is a paper proof and the [660-class enumeration](check_quartic.py) is checked externally. The argument uses the zero-edge assumption through the divisibility $z\mid r+1$.
