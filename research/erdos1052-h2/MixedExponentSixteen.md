# Sixteen divides the exponent of the other classified repeated prime

In the mixed H2 family let the repeated odd primes be $3967,w,z$, where $w\equiv1\pmod3$, $z\equiv2\pmod3$, and write $f=v_w(n)$. Then
$$
16\mid f .
$$
The proof uses the [Lean-checked result $8\mid f$](H2MixedExponentEight.lean), a congruence valid for every dyadic component of level at least two, and an independently replayable finite certificate. The [theorem for all 125 cases](H2MixedExponentSixteen.lean), its [integer certificates](H2SixteenCertificates.lean), and the resulting [restriction on the actual terminal cofactor](H2WTerminalSixteen.lean) passed Lean 4.33.1 at commit `4c2b0bb7`. A separate standard-library Python checker replays the finite calculation. [Build and axiom audit](https://github.com/ogawa-tdu/open-math-agents/actions/runs/46271997932/job/141374762143) All assumptions are those of the classified mixed family; the Fermat equality $z=2^a+1$, the external supply $H$, and the existence of a selected path are unnecessary.

## A congruence for every component

Suppose $s=v_2(f)\ge2$. Set $C_s=(w^{2^s}+1)/2$. It is an odd integer, since $w$ is odd and $2^s$ is even. The quotient $f/2^s$ is odd, so $2C_s\mid w^f+1$. In particular every prime divisor of $C_s$ divides $n$, by the unitary-product identity. We have $C_s\equiv1\pmod3$ because $w\equiv1\pmod3$. Also $5\nmid C_s$: the fourth power of the nonzero residue of $w$ modulo 5 is one, so $w^{2^s}+1\equiv2\pmod5$.

Every simple prime $p>5$ dividing $n$ is $1\bmod3$. Otherwise its row $p+1$ would contribute a copy of the simple prime 3, whose unique supplying row is $5+1$. The fixed primes $3967$ and $w$ are $1\bmod3$. Consequently **the only prime $2\bmod3$ that can divide the odd integer $C_s$ is $z$**, and $v_z(C_s)$ must be even since $C_s\equiv1\pmod3$. A prime $p>5$ with $p\equiv2\pmod3$, $p\mid C_s$, and $p^2\nmid C_s$ rules out the entire candidate, even if it still satisfies every known individual congruence for $z$.

## Certification at level three

If $8\mid f$ and $16\nmid f$, then $s=3$ and the preceding component is $C_3=(w^8+1)/2$. The 125 candidates are read directly from [the Lean declaration of the classified list](Erdos1052_H2_Finite.lean). The following table lists disjoint reasons used in the certificate. Evaluating all candidate values requires 109 direct witnesses and 16 paths with one additional simple row. The assigned reason depends on the selected witness.

| Obstruction checked | Values of $w$ |
|---|---:|
| Prime $p\equiv2\pmod3$, $p>5$, occurs exactly once in $C_3$ | 92 |
| Prime exceeding 5 in the forbidden simple residue class, individually excluded as $z$ by its size or residue modulo 32 | 6 |
| Forbidden simple prime below 30582 | 18 |
| Two distinct rows supplying the same simple prime | 9 |
| **Total** | **125** |

In a two-edge path the first prime $q\mid w^8+1$ is simple: the checker verifies separately that $q$ is odd, different from $3967,w$, and incompatible with the necessary conditions $z\ge15292$, $z\equiv2\pmod3$, $z\equiv1\pmod{32}$. It is therefore legitimate to continue with the row $q+1$. At any non-inert terminal witness the same checks exclude the repeated primes. The [existing descent proof](H2MixedExponentDescent.lean) gives the small-support and unique-owner rules. For the fixed owner of 31 one uses that $v_{3967}(n)$ is odd and $31\mid3968$.

Every odd prime label in these paths is independently certified with a Lucas certificate. Each certificate includes an exact factorization of $p-1$ into previously certified primes and a modular witness for every distinct prime divisor. The only initial prime is 2. The verifier checks each divisibility edge, each terminal obstruction, all 233 certificate entries, and equality of the list of all 125 case keys with the actual Lean declaration. There are no unverified large cofactors because only the exhibited divisors are needed. SymPy supplied factor suggestions during the search. Replay uses only Python's standard library. [Certificate data](mixed_exponent_s3.json) · [Verifier](check_mixed_exponent_s3.py)

Run from this directory with Python 3.8 or later:

~~~sh
python check_mixed_exponent_s3.py
~~~

## Consequence for an actual terminal

Every odd prime $p\mid w^f+1$ is $1\bmod32$, because $w^{f/16}$ has order 32 modulo $p$. Also $w^f+1$ has two-adic valuation one. Consequently if the actual terminal is $w$ and $w^f+1=dr$ with odd prime endpoint $r$, then $r\equiv1\pmod{32}$ and $d\equiv2\pmod{64}$. Indeed every prime in the odd part of $d$ is $1\bmod32$. This strengthens the [previous terminal progression](H2WTerminalResidue.lean) and leaves the uniform bound on $a=v_2(n)$ unresolved.
