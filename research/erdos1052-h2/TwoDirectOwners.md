# Shared factors of two direct seed-prime shifts

Assume the large regular Fermat branch at $H=2$, with $z=2^a+1$ prime, $a=2^t\ge65536$, $g=v_z(n)$ a power of two, and $g\ge a$. Here the odd prime factors of the seed row are simple and distinct. Take $w$ from the six-base list of the original nonexceptional finite screen. This paper deduction uses a small, external integer certificate. It does not assume any upper bound on $g/a$.

**Theorem.** Suppose the seed row has precisely two direct primes $u,v$, so $uv=N=(z^g+1)/2$. Outside the three classes in the table, $\gcd(u+1,v+1)=2$. In a listed class any shared odd factor is a power of $w$ bounded by $w^{v_w(N-1)}$. In all cases
$$
\gcd(u+1,v+1)\le 2w^2(t+1)=O(\log a)
$$
uniformly in $g$ and on the finite list of $w$. If both roots are first defects at depth zero, then outside the three classes their retained cofactors are exactly $2\cdot3967^i$ and $2w^j$, in either order, for positive integers $i,j$.

| $w$ | Period starting at $t=16$ | $t$ permitting a shared $w$ | $z\bmod w$ there | $\operatorname{ord}_w(z)$ there | $t$ permitting shared $w^2$ |
|---:|---:|---|---:|---:|---|
| 15391 | 108 | none | | | none |
| 15619 | 68 | $0\bmod68$ | 15618 | 2 | $0\bmod9316$ |
| 16651 | 180 | $0\bmod180$ | 16650 | 2 | $0\bmod33300$ |
| 17029 | 14 | $13\bmod14$ | 7375 | 4 | $3611\bmod3612$ |
| 17839 | 990 | none | | | none |
| 18121 | 15 | none | | | none |

A permitted class only makes $w\mid N-1$ or $w^2\mid N-1$ arithmetically possible for the two shifts. Thus the table can reject shared factors, while a hit does not construct a candidate or imply a shared factor. The hypothesis of exactly two **direct roots** differs from that of exactly two lowest terms at a first-defect cut anywhere in a larger forest.

## From the actual root product to the residue test

Every direct prime has order $2g$ for the base $z$, so $u,v\equiv1\bmod4$. Each shift has binary valuation one. An odd prime occurring in both shifts cannot be simple, by uniqueness of its owner in the unitary-perfect identity. The only possible repeated odd primes are $R=3967,w,z$. For each common odd prime power $b^j$ the exact identity $uv=N$ gives $N\equiv1\bmod b^j$. Since $2N\equiv1\bmod z$, it excludes $b=z$.

Also $R$ cannot divide $N-1$. Otherwise $z^g\equiv1\bmod R$ implies $z\equiv\pm1\bmod R$, because $g$ is dyadic and $v_2(R-1)=1$. The positive power $2^a$ is nonzero modulo $R$, excluding $+1$. For $-1$ one would have $2^{a-1}\equiv-1\bmod R$, impossible since $2^{1983}\equiv1\bmod R$ gives odd order for 2. Thus the common odd part is a pure power of $w$ dividing $N-1$.

The positive power of 2 dividing $w-1$ divides $g$ for every base here. More precisely, putting $d=2^{v_2(w-1)}$, for $j=1,2$ we have
$$
w^j\mid N-1 \quad\Longleftrightarrow\quad z^d\equiv1\bmod w^j .
$$
Indeed the order must divide both $g$ and $\varphi(w^j)=w^{j-1}(w-1)$ and their gcd is $d$. A nonunit $z$ satisfies neither condition. To test all $t\ge16$, start with $x=2^{2^{16}}\bmod w^j$, square it once per index, and test $(x+1)^d\bmod w^j$. The first repeated residue in each reported orbit is the starting value, so the full first-return enumeration covers every index. The [standard-library verifier](check_two_direct_owners.py) also tests primality of the bases and the multiplicative orders in the argument. No large Fermat prime is determined or assumed to exist by this finite computation.

If neither root can share $R$ or $w$ with the other, but both are first defects, each must have some $R$ or $w$ in its shift: after its simple children and all copies of $z$ are removed its remaining cofactor has binary valuation one and exceeds two. There are just two repeated bases available for these two nonempty disjoint sets, proving the stated allocation. The common-divisor bound itself extends to the gcd of **all** direct shifts when their total number is positive and even: their full product is still $N$, congruent to 1 modulo every common odd prime power. The individual allocation uses precisely two roots.

## Exact bound on shared multiplicity in the remaining classes

Write $D=\operatorname{ord}_w(2)$. The certificate checks $D=274,16650,516$ at $w=15619,16651,17029$ respectively, as well as $v_w(2^{D/2}+1)=1$. It follows that $v_w(2^D-1)=1$.

In the two classes with $z\equiv-1\bmod w$, lifting the exponent gives $v_w(N-1)=v_w(z+1)$ since $w\nmid g$. Further, $z+1=2(2^{a-1}+1)$ and $a-1$ is an odd multiple of $D/2$, which is odd and coprime to $w$. A second application gives $v_w(N-1)=1+v_w(2^t-1)$.

In the class at $w=17029$, $z$ has order four. Therefore $v_w(N-1)=v_w(z^2+1)$ since $w\nmid g$ and $w\nmid z^2-1$. With $x=z-1=2^a$, factor
$$
(x^2+2x+2)(x^2-2x+2)=x^4+4=4(2^{4a-2}+1).
$$
The first factor is $z^2+1$ and the second is nonzero modulo $w$ since the difference is $4x$. The exponent $4a-2$ is now an odd multiple of $D/2=258$, coprime to $w$ in its fixed factor 258. Lifting the exponent gives $v_w(N-1)=1+v_w(4a-2)=1+v_w(2^{t+1}-1)$.

Thus inside the respective three classes, with $s=t$ for the first two and $s=t+1$ for the third, we have exactly
$$
v_w(N-1)=
\begin{cases}
1,& D\nmid s,\\
2+v_w(s),&D\mid s.
\end{cases}
$$
Indeed $v_w(2^s-1)=0$ if $D\nmid s$; otherwise lifting the exponent gives $1+v_w(s)$ since $D\mid w-1$. This proves the $O(\log a)$ bound and explains the second precision layer in the table. It controls the common part of the two **direct** shifts; either shift may separately contribute additional powers of a repeated prime. The exterior path cofactor $\gcd(A,J)$ is a different integer.
