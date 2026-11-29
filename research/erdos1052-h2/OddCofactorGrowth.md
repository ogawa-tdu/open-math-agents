# Growth of the odd part of the actual cofactor

Let $a=v_2(n)$, $z=2^a+1$ prime, and use the actual path in the [regular Fermat branch](README.md#main-result). The repeated odd primes are $3967,w,z$, with $w\equiv1\pmod3$, $z\equiv2\pmod3$, and $z\nmid 1+w^{v_w(n)}$. Write $b\in\{3967,w\}$ for the terminal base and $v=v_b(n)$. The pinned classification gives $3\le b\le44089$. All logarithms in the proofs are natural except $\log_2$. These are paper results using published real and $p$-adic estimates. The [Lean path proof](H2ActualPath.lean), [support theorem](H2CofactorSupport.lean) and [row budget](H2CofactorBudget.lean) supply the arithmetic inputs.

## An exponential lower bound at any path length

Put $\alpha=v_2(A)$ and $M=A/2^\alpha$. Then
$$
\log_2(2M)>2^{-82}a.
$$

The row budget gives $\alpha\le a$. The exact identity and bounds $A\ge8$, $J<A/2$ give $b^v=A2^a+A-J-1$, with $0<A-J-1<A$. Consequently
$$
0<\Lambda=\log\frac{b^v}{A2^a}<2^{-a}.
$$
If $v>2a$, then $9^a<b^v<A(2^a+1)\le 2M\,4^a$, which proves the claim in this case.

Suppose $v\le2a$. Apply Bugeaud's Theorem 2.1 to the three positive rational bases $b,2,2M$ with respective coefficients $v,-(a+\alpha-1),-1$. Their logarithmic form is $\Lambda$. An admissible choice of logarithmic heights is $33,3,L$ with $L=3\log(2M)$; each dominates the maximum of 1, the rational logarithmic height, and Euler's number times the absolute logarithm. Put $y=a/L$. The normalized coefficient parameter $B'=4+2y$ dominates both $3$ and $1/L_j+|b_j|/L$ for the first two coefficients $b_j$. The degree is one. The cited theorem yields
$$
\log\Lambda\ge-KL\log(4+2y),\qquad
K=2^{29}3^{18}\log(3)\cdot 99<2^{66}.
$$
Since $\log2>1/2$, comparison with the strict upper bound yields $y<2^{67}\log(4+2y)$. The function $y/\log(4+2y)$ increases for positive $y$ (its derivative has the sign of $\log(4+2y)-2y/(4+2y)>0$). The inequality fails at $2^{80}$, where $\log(4+2y)<82$. Hence $a<2^{80}L$ and the claimed bound follows. The explicit constant makes this primarily an asymptotic restriction. [Y. Bugeaud, *Effective simultaneous rational approximation to pairs of real quadratic numbers*, Theorem 2.1, pp. 355–356](https://msp.org/cnt/2020/9-4/moscow-v9-n4-s.pdf)

## Extracting a simple prime outside the path

Fix a finite set $S$ of primes containing $2,3967$, all possible $w$, and the seven fixed simple primes. Additional fixed primes can be included. For a positive integer $x$ put $x_S=\prod_{p\in S}p^{v_p(x)}$. Assume $H=2$. Then $z\nmid A$. Every prime of $A/A_S$ is a simple prime of $n$, occurs in $A$ just once, and lies outside both the selected path and the seed tree. These facts follow from the [row and ownership theorems](Cofactors.md). If $m$ is any squarefree product of such primes and $P$ its largest prime, then $\log_2 m<4P$. Indeed the product of all primes in $(2^{k-1},2^k]$ divides the central binomial coefficient $\binom{2^k}{2^{k-1}}\le 2^{2^k}$. Sum over $1\le k\le\lceil\log_2 P\rceil$.

**Any path with $v\le Ca$.** Fix $C>0$. For all sufficiently large $a$, some simple prime divisor of $A$ outside $S$ has $P\gg_{S,C}a$. To see this, set $m=A/A_S$. In the logarithmic form above use the fixed bases $b$ and all primes in $S$, followed by $2m$ with coefficient $-1$. Combine the occurrence of $2^a$ with the coefficient at $2$, adding one to compensate for the 2 in $2m$. Repeated bases are permitted by Theorem 2.1. Since $A<b^v$, each fixed coefficient is $O_C(a)$ uniformly in $b$. Take fixed admissible heights for the fixed bases and $L=3\log(2m)$ for the last one. The theorem gives $a\ll_S L\log(4+C' a/L)$ for a constant $C'$ depending on $S,C$. As in the preceding paragraph, $a/L$ is bounded. Thus $m>1$ eventually and the product estimate gives the claimed prime. More generally, without the condition on $v$, the same proof gives $a\ll_S L\log(4+C_S(v+a)/L)$. For bounded $m$ this would force $v$ to be at least exponential in $a$ along an unbounded sequence.

**The zero-edge path at $d=3968$.** Here the conclusion $P\ge2^{-85}a$ for sufficiently large $a$ holds without an upper bound on $e=v_{3967}(n)$. The threshold may depend on $S$. All the primes obtained also have Legendre symbol $+1$ modulo $3967$. Indeed $r=q$, $r+1=c_0z$, $A=3968c_0$ and
$$
3967^e+3969=3968c_0z.
$$
For each fixed $p\in S$ coprime to $3967\cdot3969$, both bases are rational $p$-adic units. The valuation of $3967^e+3969$ is bounded above by that of $3967^{2e}3969^{-2}-1$. The latter number is nonzero, since the bases have disjoint prime support. Yu's estimate for a fixed set of rational bases with coefficients $2e,-2$ bounds its valuation by $O_p(\log(2e))$. The primes $3,7,3967$ do not divide $3967^e+3969$. Consequently $\log_2((c_0)_S)$ is $O_S(\log(2e))$. [Y. Bugeaud, *Estimates for linear forms in logarithms*, §2, Theorem G (K. Yu's estimate)](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf)

Put $m=c_0/(c_0)_S$. For $e\le2a$, the odd part $M$ of $A$ is $31$ times the odd part of $c_0$, so $\log_2(2M)\le\log_2(62)+\log_2 m+O_S(\log(2a))$. The exponential lower bound implies $\log_2 m\ge2^{-83}a$ for sufficiently large $a$. For $e>2a$ the displayed identity gives $\log_2 c_0>e\log_2 3967-a-1-\log_2 3968$. Subtracting $O_S(\log(2e))$ leaves more than $2^{-83}a$ for sufficiently large $a$, uniformly in $e>2a$. Because $3968$ is supported in $S$, $m=A/A_S$. Apply the squarefree product estimate to get $P\ge 2^{-85}a$. Finally $P\mid c_0\mid r+1$ and the [terminal norm theorem](H2TerminalNorm.lean) shows $(P/3967)=1$.

## The remaining obstruction

A large simple prime can have $v_2(P+1)=1$. The size bound alone gives no comparable lower bound for its contribution to the binary budget. A further argument must use the odd factors of $P+1$, their own suppliers, or the restricted repeated prime support. In a general path with $v/a$ unbounded, powers of the other repeated base can still contribute to the odd part of $A$.
