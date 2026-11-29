# Only the upper layers of a selected prime power need be controlled

This is a paper reduction for the fixed pair $R=3967,W=22531,Z=65537$, independent of the heights of the odd components. Write $a=16m$ with $m$ odd. As shown in [the binary-forest note](owners_binary_blocks.md), $Z\mid 2^{16m}+1$ exactly once, neither $R$ nor $W$ divides this number, and all its other prime factors are simple in $n$. For $m>1$ choose the largest prime power $d=q^k$ which exactly divides $m$. Put
$$
j=\lfloor k/2\rfloor,\qquad u=16q^j,\qquad A=16q^k,\qquad
M=\frac{2^A+1}{2^u+1}.
$$
Both $2^u+1$ and $2^A+1$ divide $2^a+1$, the former divides the latter, and each contains $Z$ once (by $65537=2^{16}+1$ and the valuation of the full shift). Hence $M$ is a squarefree product of actual simple primes, with no repeated odd base. Its simple prime factors are the only terminals used here. Take their full simple-prime dependency forest as in the earlier note. All terminals from $2^u+1$ and from the rest of $2^a+1$ and their subtrees can be omitted. Equivalently $M$ is the product of $\Phi_{2q^i}(65536)$ for $j<i\le k$. For $k=1$ this is just the single primitive cyclotomic layer.

**Theorem.** For fixed $K$, all actual candidates in this fixed pair whose forest belonging to $M$ is covered by a partition into at most $K$ singleton vertices or constant-cofactor unary chains have bounded $a$. There is no bound assumed on any of the other binary trees, any other distinguished row, the coefficient values on the runs or their lengths. The size of this bound is not computed.

Suppose to the contrary that there is an unbounded sequence of $m$. Then $q^k$ is unbounded, since a bound $d\le D$ would give $m\mid\operatorname{lcm}(1,\ldots,D)$. Pass to a sequence along which $q^k$ tends to infinity. Thus $A/u=q^{\lceil k/2\rceil}$ also tends to infinity.

If $u$ is bounded on a subsequence on which $d\to\infty$, then eventually $j=0$ after extraction: for $j\ge1$ a bound on $q^j$ also bounds $q^k$ since $k\le2j+1$. Hence $k=1$, $u=16$ and $2^A+1=Z M$. The fixed-divisor argument of the prior note applies verbatim, with a virtual binary component of size $2^A$. Indeed let $K_M=\sum_{r\in V(M)}v_2(r+1)$. Cancelling all the simple factors gives
$$
  \prod_{r\in V(M)}(1+1/r)=\frac{2^{K_M} C}{M}<2
$$
for an odd positive integer $C$ supported in the fixed odd bases. Therefore $2^{K_M}<2(2^A+1)/Z\le2^{A-15}$, so $K_M\le A-16$. This provides the binary budget needed to compress runs in that proof. No bound involving the larger actual $a$ is needed.

It remains to treat a sequence on which $u\to\infty$. This case uses a Laurent-polynomial specialization of the same unit-equation theorem. Expand individual unary runs of length one. Also expand any run with coefficient $c=2^h$ for **even** $h$. Modulo 3 its recurrence is translation by $-1$, so in any three successive output primes one is divisible by 3. As these primes are strictly increasing and the only such prime is 3, there are at most five outputs in such a run. This coarse constant suffices. Compress every other run using the affine formula in the earlier note. Let $D=\prod(c-1)$ over the compressed runs. Multilinearity along the tree gives
$$
  (1+2^A)D=(1+2^u)F,\qquad F=\sum_i\epsilon_i U_i,
$$
where $F$ is $D$ times the product of the terminal primes and every $U_i$ is an integral positive $S$-unit for $S=\{2,R,W,Z\}$. The expanded signed term count depends only on $K$. In particular $D$ has boundedly many binomial factors; it need not be coprime to $Z$ in this argument.

Expand both sides and partition the labeled terms into minimal zero subsums. By extraction, the tree skeleton after expansion, term pattern and partition are all fixed. The formula for each labeled monomial is then multiplicative in the coefficient data (including each $c^\ell$ as its own input). In any block, normalize by one term. All ratios in all the blocks are fixed after selecting an infinite subsequence, by the [nondegenerate unit-equation theorem](https://annals.math.princeton.edu/2002/155-3/p04) over the fixed $S$.

Take two solutions of this same type, denoting the later one by primes. We may require $\Delta u=u'-u>0$ and $A'/u'\ne A/u$. For any pair of corresponding positive monomials $y,y'$ specialize to
$$
 y\,T^{v_2(y')-v_2(y)} .
$$
This specialization respects multiplication. Within each minimal block the ratios $y'/\tilde y'=y/\tilde y$ are constant, so every term in that block is multiplied by the same power of $T$. Each block still sums to zero. We get the following identity of Laurent polynomials:
$$
  (1+2^A T^{A'-A})\prod_{\mathrm{runs}}(c T^{h'-h}-1)
       =(1+2^u T^{u'-u})F(T),\qquad h=v_2(c).
$$

Evaluate at $t=2^{-u/\Delta u}\exp(\pi i/\Delta u)$, a nonzero root of the right binomial. No compressed denominator factor can vanish at $t$. If $c t^{h'-h}=1$, equality of arguments forces $(h'-h)/\Delta u$ to be an even integer, and equality of absolute values gives $c=2^{u(h'-h)/\Delta u}$. Since $c\ge2$, that integer is positive. This would make $c$ a pure even power of two, whose runs were individually expanded. Thus the remaining binomial must vanish. Its absolute value condition is
$$
 A = u\,\frac{A'-A}{u'-u},
$$
which forces $A'/u'=A/u$, a contradiction. This completes the proof.

In particular, it suffices to control the number of pieces on only these top cyclotomic layers of one selected divisor of $m$. Proving such control uniformly remains open.

**Divisor-interval corollary.** For fixed $K$ there is some $B(K)$ such that for every actual candidate of this fixed pair and every $e\mid d\mid m$, a partition into at most $K$ pieces of the simple forest rooted at the prime factors of
$$
 M_{d,e}=\frac{2^{16d}+1}{2^{16e}+1}
$$
implies $d/e\le B(K)$. Here $d$ and $e$ may have any number of odd prime factors. All other forests may have arbitrarily many pieces.

Indeed put $A=16d$ and $u=16e$. As before $M_{d,e}$ is squarefree and contains only actual simple roots because both shifts divide $2^a+1$ and contain exactly one copy of $Z$. If $d/e$ tends to infinity along a counterexample sequence, pass to a subsequence with $u\to\infty$ or with $u$ fixed. In the first case the Laurent-polynomial proof above applies unchanged. In the second put $L=2^u+1$, which is now a fixed multiple of $Z$. Expand individually every unary run with $c\equiv1\pmod Z$, whose lengths are bounded by the translation argument in the binary-forest note. Compress the remaining runs of length at least two, so $Z\nmid D$. In $(2^A+1)D=L F$ each signed term of $LF$ is divisible by $Z$. The minimal-block argument in that note applies with the finite set $S$ enlarged by the prime factors of $L$. In particular there is a block fixing a ratio $2^A v/w$ between monomials $v,w$ of $D$ after extraction. The full contribution of this selected forest satisfies $2^{K_M}<2M_{d,e}\le2(2^A+1)/Z$, since cancellation in its product of $(1+1/r)$ leaves $2^{K_M}C/M_{d,e}$ with $C\ge1$, and that product is less than $2$. Each compressed coefficient occurs at least twice, so $v_2(w)\le K_M/2\le A/2$. The valuation of the fixed ratio is at least $A/2$, a contradiction to $A\to\infty$. This finishes the fixed-$u$ case.

For example, on a largest prime-power divisor $q^k$ one may select just its last $t$ layers for any $1\le t\le k$ for which $q^t$ tends to infinity along the sequence in question. Their ratio is $q^t$ by taking $e=q^{k-t}$ and $d=q^k$.

