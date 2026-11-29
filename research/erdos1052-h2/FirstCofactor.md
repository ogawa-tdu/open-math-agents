# A periodic restriction on the first cofactor

Suppose the repeated odd primes of the H2 candidate are $R=3967,w,z$, where $w\equiv1\pmod3$, $w\ge15292$, and $z=2^a+1$ is prime with $a=2^t$. Take an exterior simple prime $q$ on the non-direct path, with $q+1=c_0z$ and $c_0\ge4$. If $t=225+780k$ with $k\ge0$, then

$$
c_0>100000\quad\text{or}\quad c_0=4w .
$$

In the second case the only odd factors in $q+1$ are one copy each of $w$ and $z$. The 125-base classification from the pinned Lean file further gives $c_0\ge68116$ on the entire progression. Hence $J/A<1/34058$. This result uses a paper argument with the exact finite arithmetic below. The presence of an H2 candidate in the progression is open.

## Exhausting the possible small odd factors

Assume $c_0\le100000$, so $z>c_0$. Every odd factor of $q+1$ divides $n$ by the unitary product identity. The fixed simple primes $3,5,7,19,31$ already have a supplier, respectively $5,19,223,607,R$. For the last, $v_R(n)$ is odd and $31\mid R+1$. Thus none divides $q+1$. In particular each simple prime greater than 5 is 1 modulo 3, since a prime that is 2 modulo 3 would also supply 3. Every odd prime factor of $c_0$ is 1 modulo 3. Since $q+1\equiv2\pmod3$ and $z\equiv2\pmod3$, the power of two in the even number $c_0$ has even exponent. Write $c_0=4^j u$ with $j\ge1$ and $u$ odd, $u\le25000$.

For a possible simple prime $p\le25000$ outside the seven fixed primes, every odd prime dividing $p+1$ is smaller than $p$ and divides $n$. A simple prime can occur only once in that row. Neither $w$ nor $z$ can divide it because $2w>25001$ and $2z>25001$. Starting with $223,607$ and permitting all powers of $R$, ascending trial division gives the superset $223,607,7933,8191,16381,19423$. This check uses the restrictions on primes below 152 and the four explicit exclusions $433,991,1213,1783$ in H2. The independent Lean declaration `simple_below` proves the same simple-prime restriction in a larger window. As $4\cdot223^2>100000$, the odd part $u$ is either 1 or a single prime in this superset or in $\{R,w\}$. When $u=w$, $16w>100000$ forces $c_0=4w$.

For every remaining value $C=4^j u$, the certificate gives a prime $p$ and residue $x$ such that

$$
x\equiv 2^{2^{225}}\pmod p,\qquad x^{2^{780}}\equiv x\pmod p,\qquad C(x+1)\equiv1\pmod p .
$$

Induction over $k$ gives $p\mid Cz-1$ at every index on the progression. Each witness $p$ is smaller than $q$, so $Cz-1$ cannot equal the prime $q$. The same test handles $C=4w$ for each of the ten bases below 17029 in the 125-base list, yielding $c_0\ge68116$.

The script also checks a conditional refinement for the six specified values $15391,15619,16651,17029,17839,18121$. With this additional hypothesis only $68116$ and $72484$ survive the tests below 100001. For $t=31425+248820k$, the primes 727 and 827 exclude those two values as well. The six-base condition is explicit in this refinement.

## Reproduce the finite checks

Run `python3 check_first_cofactor.py` from this directory. The script reads the 125 bases directly from `Erdos1052_H2_Finite.lean`, enumerates the possible small odd factors, and verifies each modular certificate with integer exponentiation. The kernel audits concern the Lean declarations. The periodic certificate is checked by Python. [Checker](check_first_cofactor.py) · [Pinned classification](Erdos1052_H2_Finite.lean)
