# Locating a large simple prime above the first cofactor

**Paper theorem.** Use the actual regular Fermat path. Let $h$ be its number of simple-to-simple edges, $v=v_b(n)$ the exponent of its terminal base, $a=v_2(n)$ and $z=2^a+1$ the prime seed. Put
$$
B=d\prod_{i=1}^h c_i=A/c_0 .
$$
Thus $B$ includes the terminal cofactor and the upper edge quotients, while the initial quotient $c_0=(q+1)/z$ may have arbitrary prime support. Fix $h_0$, a real $C>0$, and a finite prime set $S$. There are constants $a_0,\delta>0$ depending only on $h_0,C,S$ and the finite set of possible bases, such that
$$
a\ge a_0,\quad h\le h_0,\quad v\le Ca
\quad\Longrightarrow\quad \log(B/B_S)\ge\delta a.
$$
Here $B_S$ is the full part of $B$ supported on $S$. At $H=2$, after including $2,3967$, all possible $w$ and any prescribed finite set in $S$, this forces a simple prime $P\mid B$ outside the selected path and seed tree with $P\gg_{h_0,C,S}a$. The bound survives even when all the prime factors in $c_0$ are discarded. No numerical cutoff has been obtained.

For $d=3968$, $b=3967$ and $h=1$, $B=3968c_1$ with $c_1=(r+1)/q$. The prime $P$ therefore divides $r+1$. It satisfies $3967\nmid P+1$ by the [terminal norm theorem](H2TerminalNorm.lean). If instead $B$ is supported in one fixed prime set along any bounded-length sequence with $a\to\infty$, the theorem forces $v/a\to\infty$.

## The contribution from each term of the correction

The [path recurrence](H2PathArithmetic.lean) gives
$$
K=J+1=\sum_{i=1}^{h+2} M_i,\qquad M_i\mid B .
$$
Indeed these terms are 1, $d$, and $d$ multiplied by successive products of the upper quotients, starting at the terminal end. Both $b^v+K=Az$ and $K<A$ hold by the [actual path bounds](H2ActualPath.lean). In particular
$$
b^v>A2^a,\qquad b^v/M_i>2^a .
$$
This strict size gap and oddness of $b$ keep the terminal monomial from cancelling under the algebraic relations among the moving quantities.

## Proof using small-height relations

Enlarge $S$ to contain 2 and every possible $b$; this decreases $B/B_S$. If the claim fails, choose a sequence with $a\to\infty$, $v\le Ca$, $h\le h_0$ and $\log(B/B_S)=o(a)$. Pass to a single value of $h$. Write $M_i=C_i D_i$, $C_i=(M_i)_S$. Because $M_i\mid B$, all $\log D_i=o(a)$. Consider the positive rational $S$-units
$$
U=(X,Y,C_1,\ldots,C_{h+2}),\qquad X=2^a,\quad Y=b^v .
$$
Their logarithmic heights are $O_C(a)$ as $b\le44089$, and $h(X)=a\log2$. For a rational $t$, $h(t)=\log\max(|s|,|d|)$ in lowest terms $t=s/d$.

For each integer exponent vector $m$, write $U^m$ for its monomial. By a diagonal subsequence, the bounded numbers $h(U^m)/a$ converge simultaneously for every fixed $m$. The vectors where the limit is zero form a saturated sublattice $L$ by the height identities $h(t^{-1})=h(t)$, $h(t^j)=|j|h(t)$ and $h(st)\le h(s)+h(t)$. Extend an integral basis of $L$ to an integral basis of the whole character lattice. Let $T_1,\ldots,T_j$ be the monomials belonging to the complementary basis vectors. Each coordinate of $U$ is now a Laurent monomial in $T$ multiplied by a positive $S$-unit of height $o(a)$. Every nontrivial fixed character of $T$ has height at least a positive multiple of $a$ along the subsequence; the multiple may depend on that character. Also $\max h(T_i)$ is comparable to $a$ since $X$ has positive normalized height.

Write $u,y,s_i\in\mathbb Z^j$ for the exponent vectors of $X,Y,C_i$ after discarding their small-height factors. In particular $u\ne0$. For every $i$,
$$
 y-s_i\notin\mathbb Q u .
$$
Otherwise some fixed integers $k,l$ with $l\ne0$ would give $h(X^k(Y/C_i)^l)=o(a)$. But $Y/C_i>2^a$ and $v_2(Y/C_i)\le0$, as $Y$ is odd. For $k,l$ of the same sign, the real absolute value of the monomial or its inverse gives height at least $a\log2$. For opposite signs its 2-adic valuation has absolute value at least $|k|a$. For $k=0$, use $h(Y/C_i)\ge a\log2$. This proves the asserted separation.

Substituting $U$ in the two expressions $X+1$ and $Y+\sum_i D_i C_i$ gives Laurent polynomials in formal variables $T$ of the forms
$$
F=1+\alpha T^u,\qquad G=\beta T^y+\sum_i\gamma_i T^{s_i}.
$$
All coefficients are positive rationals of height $o(a)$. The constant number of terms bounds the height of coefficients obtained by combining equal monomials. The polynomials have no common nonunit Laurent factor, even over the algebraic closure. To see this, let $u_0$ be a primitive vector along $u$ and extend $u_0$ to an integral basis. In these coordinates the factors of $F$ are associates of $T^{u_0}-\xi$ with $\xi\ne0$. Modulo any such factor, monomials are identified precisely up to scalar and addition of integral multiples of $u_0$ to their exponent vectors. The term $\beta T^y$ is alone in its class by the separation above, so $G$ remains nonzero in the quotient.

Clear negative exponents in each polynomial individually by multiplying by a Laurent monomial, choosing each shift so that no coordinate variable divides the resulting ordinary polynomial. Coprimality is preserved. The first polynomial has positive degree since $u\ne0$. If the second has only one monomial after collecting terms, its normalized form is a constant of height $o(a)$. This cannot have positive $z$-valuation eventually: at $z\notin S$ all normalized monomial factors are units and the original value $Y+K=Az$ is divisible by $z$, whereas $\log z>a\log2$. Otherwise both polynomials have fixed positive degrees after taking a subsequence. Their coefficient heights are $o(a)$, and both evaluated values are divisible by $z$ outside $S$, since the evaluated Laurent monomials are $S$-units.

Apply the [moving common-divisor theorem of N. Grieve and J. T.-Y. Wang, Theorem 3.1](https://arxiv.org/pdf/1902.09109#page=11). Its common divisor outside $S$ is at least $\log z>a\log2$. The alternative giving a common divisor less than $\epsilon\max h(T_i)$ on an infinite subsequence is therefore impossible for sufficiently small fixed $\epsilon>0$. The other alternative puts the moving point in translates of finitely many proper algebraic subgroups by elements of height $o(a)$. On an infinite subsequence a fixed nontrivial character would then have height $o(a)$. This contradicts the choice of $T$ and proves the main inequality.

At $H=2$, $z\nmid A$. Since $B\mid A$, every prime of $B/B_S$ is a simple prime divisor of $n$, occurs only once, and lies outside the selected path and seed tree by the [cofactor support theorem](H2CofactorSupport.lean). The log of the product of distinct primes up to $P$ is at most $4P\log2$ by the dyadic binomial estimate in [OddCofactorGrowth.md](OddCofactorGrowth.md). This proves the claimed location and size of a side prime.
