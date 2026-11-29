# The two direct rows in the seed product

In the regular Fermat branch at exterior supply two, put $a=2^t\ge65536$, $z=2^a+1$, and let $g=v_z(n)$ be dyadic with $g\ge a$. Suppose two distinct direct roots give the entire odd part $uv=N=(z^g+1)/2$. Suppose also that both direct roots have retained cofactor greater than two after removing all their simple children and all copies of $z$. Thus both are first stopping vertices at depth zero. Write $R=3967$ and take $w$ from the six-base nonexceptional screen.

## When both rows must carry the same prime

If $b$ is odd and divides $v+1$, reduction of $uv=N$ gives $u+1\equiv1-N\pmod b$. The [two-root common-factor theorem](TwoDirectOwners.md) excludes $R$ from the common part. Each root has binary cost one, and therefore each must carry $R$ or $w$ after removing its simple children and $z$. At least one must carry $w$, since otherwise both would carry $R$. Consequently
$$
w\mid\gcd(u+1,v+1)\quad\Longleftrightarrow\quad w\mid N-1.
$$
If this holds, both roots supply $w$ and at most one also supplies $R$. If it fails, the roots carry precisely one of $R,w$ each, in opposite rows. The three exceptional index classes in the [period table](TwoDirectOwners.md) now decide the allocation exactly, conditionally on both of these actual roots being stopping vertices. The test does not assert that roots exist in an exceptional class.

## Quadratic characters of the immediate simple children

In the split case label the roots so that
$$
 u+1=2R^i z^k S,\qquad v+1=2w^j z^l T,
$$
where $i,j>0$ and $S,T$ are the products of all the respective immediate simple child primes; an empty product is one. Both labels $k,l$ are even, including zero. For a positive direct label this follows from binary cost one, the ownership of 3 and 5, and reduction of its row modulo three. [Direct-root parity](SeedRootSupply.md)

Multiplication by four and substitution of $2N=z^g+1$ give
$$
4R^i z^k S\equiv1-z^g\pmod w,\qquad
4w^j z^l T\equiv1-z^g\pmod R.
$$
In the split case both right-hand sides are nonzero. With $\chi_b$ the quadratic character modulo prime $b$, the equations give
$$
\chi_w(S)=\chi_w(1-z^g)\chi_w(R)^i,\qquad
\chi_R(T)=\chi_R(1-z^g)\chi_R(w)^j .
$$
A negative right-hand side forces an odd number of immediate children that are quadratic nonresidues modulo the opposite repeated prime. Their own rows and their retained cofactors remain unrestricted by this test. If the own base is a square modulo the opposite prime the sign is independent of the unknown exponent.

The following unconditional integer enumeration gives the consequences of this exponent-independent sign test in the slice $g=a$. We count residue classes of $t$ over a full simultaneous period. The second numeric column counts classes requiring both rows to carry $w$. The last three count split classes by the number of sides where this test forces a nonresidue child for all choices of exponent parity.

| $w$ | Joint period | Shared $w$ | Zero sides forced | One side forced | Both sides forced |
|---:|---:|---:|---:|---:|---:|
| 15391 | 5940 | 0 | 2898 | 3042 | 0 |
| 15619 | 33660 | 495 | 16161 | 17004 | 0 |
| 16651 | 1980 | 11 | 935 | 1034 | 0 |
| 17029 | 4620 | 330 | 843 | 2088 | 1359 |
| 17839 | 1980 | 0 | 1010 | 970 | 0 |
| 18121 | 660 | 0 | 180 | 303 | 177 |

For each modulus $p\in\{R,w\}$, the state $2^t\bmod(p-1)$ determines $z\bmod p$ and, in this slice, $z^g\bmod p$. The check starts at $t=16$, iterates doubling modulo $p-1$ until return, and verifies that the first repeated state is exactly its initial state and all seed residues are nonzero. Pairing the two cycles over their least common multiple covers all later indices. The periods need not be minimal for the output signs. This is an external finite calculation accompanying the paper argument. Some parameter classes may fail other conditions, including primality of $z$. [Reproduce the entire table](check_split_characters.py)
