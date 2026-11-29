# Terminal constraints on an actual prime path

Work under the [regular Fermat path hypotheses](README.md#main-result) with $w\equiv1\pmod3$. Write $R=3967$, $a=v_2(n)$, $e=v_R(n)$, and $z=2^a+1$. The path has $h$ simple-to-simple edges. Thus $h=0$ means $q=r$, and still uses the two divisibilities $z\mid q+1$ and $r\mid b^{v_b(n)}+1$. The quotient is $d=(b^{v_b(n)}+1)/r=\gcd(A,J)$.

## The terminal at 3967

For $a\ge56423$, either $d=3968$ and $e$ is prime, or both inequalities hold:
$$
d\ge3968\max(30582,6e+1),\qquad
d>1984(a+13)+3968.
$$
Without the size cutoff the lower bound uses 28219 in place of 30582, and 30582 still applies except possibly when $(w,e)=(28219,4703)$. Every actual path obeys $a+13<12e$, so that pair disappears at the stated cutoff. For prime $e$, every prime $p$ of $d/3968$ satisfies $6e\mid p-1$. The full odd quotient $(3967^e+1)/3968$ is then squarefree, including the possible factor 28219. Composite $e$ is handled by factoring the exponent and bounding an exponential in its larger factor. [Support and gap proofs](H2LargeCofactor.lean) · [Bounds involving $a$](H2TerminalAlternatives.lean)

The whole odd quotient $N=(3967^e+1)/3968$ also has an exact squarefreeness test for every exponent of a candidate in this mixed Fermat branch. A prime square divides $N$ exactly when one of the nine pairs below has first entry equal to the actual $w$ and $wm\mid e$. The only such prime is $w$. In particular $e<7819621$ implies $N$ is squarefree. The nine pairs, their order tests and both implications are kernel-checked in [H2LargeCofactor.lean](H2LargeCofactor.lean).

| $w$ | 18439 | 21661 | 24631 | 27259 | 28219 | 29671 | 30109 | 30829 | 39679 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $m$ | 3073 | 361 | 4105 | 4543 | 4703 | 4945 | 2509 | 2569 | 6613 |

Each nontrivial divisor of $e$ also forces a distinct simple prime of known order. At most one of them can be $r$. This gives a product lower bound for the actual terminal quotient, including at composite exponents. [Paper proof and hypotheses](RPrimitiveDivisors.md)

At $d=3968$, write $r=(3967^e+1)/3968$. Its shift has a norm representation,
$$
3968(r+1)=3967\big(3967^{(e-1)/2}\big)^2+63^2 .
$$
Every positive divisor of $r+1$ is a nonzero square modulo $3967$. The endpoint retains binary information as well. For $1\le k\le13$, $2^k\mid r+1$ is equivalent to $e\equiv3967\pmod{2^k}$. [Norm proof](H2TerminalNorm.lean) · [Binary congruence and endpoint sieve](H2ExceptionalShift.lean)

Assume $H=2$, so $z\nmid A$, and write $a=2^t$ with $t\ge20$. If $v_2(e+1)\in\{2,4,6\}$, then $d=3968$ forces $h=0$. This uses the parity of the valuation of the last path quotient and its allowed odd factors modulo 3. At $h=0$, $z\mid r+1$. In particular the seed has to pass the quadratic test $(z/3967)=1$. Of the 660 index classes $t\bmod 660$, 336 fail that test. On those 336 classes the extra exponent condition therefore excludes $d=3968$ at every path length. [Path proof and kernel enumeration](H2ExceptionalPath.lean) · [Combined large-$d$ bound](H2TerminalAlternatives.lean)

A stronger condition at $h=0$ is $3967^{(z-1)/4}\equiv-1\pmod z$. Its equivalent order condition is $\operatorname{ord}_z(3967)=2^{a-1}$. Gaussian quartic reciprocity evaluates the condition using arithmetic modulo 3967. It excludes 502 of the 660 classes, including the 336 from the quadratic test. This larger exclusion also applies at every path length when $v_2(e+1)\in\{2,4,6\}$ is imposed. The other 158 classes pass this condition; their existence as prime seeds or as H2 candidates is open here. [Lean congruence](H2TerminalQuartic.lean) · [Paper reduction and external finite count](QuarticTerminal.md)

A limitation of searches for prohibited factors of $r$ and $r+1$ can be proved on paper. Given any finite set $S$ of odd primes, take $L$ to be a common multiple of $2$ and all $\varphi(3968p)$ for $p\in S$ with $p\ne3967$. If $e\equiv1\pmod L$, then $3967^e\equiv3967\pmod{3968p}$, even for $p=31$. Dividing the difference by $3968$ yields $r\equiv1\pmod p$. The same conclusion holds directly at $p=3967$. Hence no prime in $S$ divides $r(r+1)$. There are infinitely many prime exponents in this progression by Dirichlet's theorem. Primality of $r$ and the other candidate constraints still have to be enforced. The [growth proof](OddCofactorGrowth.md) addresses primes outside fixed sets.

## The even-exponent terminal at $w$

Let $v_w(n)=2^s u$ with $u$ odd. The row $1+w^{2^su}=dr$ is squarefree in this branch. Each divisor $m\mid u$ gives a distinct odd prime divisor $p_m$ of the row with exact order $\operatorname{ord}_{p_m}(w)=2^{s+1}m$. At most one can be the selected terminal prime $r$, hence
$$
d\ge\prod_{m\mid u,\,m<u}(2^{s+1}m+1).
$$
At $H=2$, if every vertex inside the seed tree satisfies $v_z(p+1)\le2$, the combined binary charge gives $2v_2(A)+2\tau(u)+40\le a$. Here $\tau(u)$ counts the positive divisors of $u$. The count does not force many side primes when $u=1$ or $u$ is prime. [Primitive prime and budget proofs](H2ExteriorLeaves.lean)

## Verification status

| Result | Verification |
|---|---|
| Terminal alternatives, nine-pair squarefreeness criterion for any $e$, last-quotient parity, norm divisors, 336-class quadratic filter and the quartic congruence | Lean 4.33.1, pinned Mathlib; [audit](TerminalAudit.lean) |
| Primitive prime for each odd divisor and bound on their binary cost | Lean 4.33.1, same audit |
| Primitive simple primes for the divisors of $e$, Gaussian reciprocity reduction, and obstruction to a finite prohibited-prime covering | Paper proofs |
| Distribution of the four characters across 660 index classes | [Exact integer computation](check_quartic.py) |
| Growth of the odd part and the large simple prime on the side of the path | [Paper proof using logarithmic forms](OddCofactorGrowth.md) |
| Uniform upper bound for $v_2(n)$ | Open in this work |
