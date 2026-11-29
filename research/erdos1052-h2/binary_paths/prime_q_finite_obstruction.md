# A finite obstruction for prime odd binary exponents at the 22531 seed

Use $R=3967,W=22531,Z=65537$, $a=16q$ for an odd prime $q$, and the H2 classification. At $a>64$, write $e=v_R(n)\ge7$, $f=v_W(n)\ge16$, $g=v_Z(n)\ge128$. Denote by a prefix the complete set of included simple primes through a given cutoff.

## A short exact calculation

On the original 359-vertex dependency graph through $10^{12}$, the previous screen through $7\cdot10^7$ yielded 21 necessary simple-support prefixes. Using $2^{-64}+R^{-7}+W^{-16}+Z^{-128}$ for the four powers and splitting up to $4\cdot10^9$ yields 534 larger prefixes in 19 of the original 21 classes. These are necessary tests. Doubling along each simple-prime successor path gives $\sum 1/p\le 2/(p_0-1)$ where $p_0$ is its first member. The tail and the outward-rounded log sums use the same bounds as the previous fixed projection. The discovery script is current_finite_projection.py; it needs the original handoff's verify_fixed_pair.py. Use --w 22531 --split 4000000000.

For **all 19** surviving low classes, one can choose one larger prefix $V$ and a set $E$ of actual primes between $4\cdot10^9$ and $10^{12}$ such that, putting $P=\prod_{p\in V}(1+1/p)$, one has
$$
P(1+1/r)<2\quad(r\in E),\qquad P\prod_{r\in E}(1+1/r)>2.
$$
No element of $E$ needs any other element of $E$ as a simple child. Their shifts have complete factorizations over $2,R,W,Z,V$, jointly obey simple-prime single use and reserve 31 for the $R$ row. Sixteen classes have witnesses of size 2, two have witnesses of size 3 and one has a witness of size 5. The self-contained integer verifier [check_prime_q_prefix.py](check_prime_q_prefix.py) takes [prime_q_prefix_witnesses.json](prime_q_prefix_witnesses.json) beside it; it checks exact primality, closure, disjointness and both strict inequalities and also works under Python -O.

Thus any single interval from $P$ to an upper bound covering *every* locally admissible extension at this cutoff contains 2 in each of the 19 classes. Global tests can rule out the explicitly constructed choices; the argument neither establishes exact equality nor exhibits a unitary-perfect integer. Further splitting beyond the cutoff remains possible.

## Prime parameters and any fixed valuation test on the four distinguished shifts

For any fixed odd modulus $N$, all sufficiently large prime $q$ satisfy
$$\gcd(2^{16q}+1,N)=\gcd(65537,N).$$
Indeed each odd prime in the binary shift has order 32 or $32q$. For $q$ greater than every prime factor of $N$, the latter order is impossible at these factors; order 32 gives the single prime 65537. Its valuation is one for $q\ne65537$ by lifting from $2^{16}+1$.

For such $q$, there are arbitrarily large odd $e$, even $f,g$ meeting all the fixed divisibility requirements used above and in the handoff, and all fixed exclusions of divisors greater than one of $e$, such that
$$\gcd(R^e+1,N)=\gcd(3968,N),\qquad\gcd(W^f+1,N)=\gcd(Z^g+1,N)=1.$$
Choose $e=1+tL$, $f=g=tL$, where the even $L$ is a multiple of $\varphi(N)$, of the required divisors of $f,g$, and of the finitely many excluded divisors of $e$. At a prime dividing a power's own base its shifted value is always 1 modulo that prime; at all other primes Euler's theorem applies at full prime-power precision. The conclusion permits only the compulsory $31$ and $65537$ at the odd primes dividing $N$. In particular for bounded, locally compatible simple prefixes one cannot rely on an unavoidable extra small prime in these four distinguished shifts even after restricting $m$ to primes. This does not address column sums for large suppliers, exact abundance or the closure of an actual candidate.

