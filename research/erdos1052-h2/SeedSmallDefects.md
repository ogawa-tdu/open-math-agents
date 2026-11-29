# Many small seed-tree rows have a retained cofactor exceeding two

Assume the regular Fermat branch at $H=2$, with $z=2^a+1$ prime, $a\ge65536$, $R=3967$, and $w\le44089$ in its finite admissible set. Let $T$ be the complete forest of actual simple descendants of the row $z^g+1$, where $g=v_z(n)$. At each vertex $p$ write $p+1=d_p z^{k_p}\prod_{q\text{ child of }p}q$ for the actual retained even cofactor $d_p$. Fix $0<\delta\le1$ and define

$$
M=\#\{p\in T:p<z^\delta,\ d_p>2\}.
$$

**Paper theorem.** Along any sequence of such candidates with $a\to\infty$,

$$
\liminf\frac{M\log\log a}{\log a}\ \ge\ \frac14.
$$

In particular a fixed upper bound for $M$ implies an upper bound for $a$. This counts actual rows of the seed forest, allows unrestricted branching outside it, and requires no upper bound on $g$ in terms of $a$. The proof uses a published lower bound for nonzero linear forms in logarithms. It has not been kernel-verified.

## The small vertices split into runs

Let $X=z^\delta$, and take $a$ large enough that $X>19$. The vertices $p<X$ form a downward-closed subforest since every child is smaller than its parent. Each has $k_p=0$. Indeed $p<z$ and the even integer $p+1$ cannot equal the odd prime $z$. Every leaf thus has $d_p=p+1>2$. Write $L$ for the number of leaves, $r$ for the number of roots of the small subforest, $J$ for its number of vertices with at least two children, and $U$ for its number of unary vertices with $d_p>2$. We have $J\le L-r$ from the sum of the child counts, and $L+U\le M$.

Delete all child edges at branching vertices and at the $U$ unary vertices. The remaining components are increasing runs of distinct primes $s=p_0,\ldots,p_m=t$ with $p_{i+1}+1=2p_i$. A singleton is permitted. The number of runs equals $L+J+U\le2M$, since the sum of the child counts of branching vertices is $L-r+J$. The same count gives zero for an empty subforest. The abundance of one run telescopes exactly to

$$
\prod_{i=0}^m\left(1+\frac1{p_i}\right)
=\frac{s+1}{s-1}\frac{t-1}{t}.
$$

The two exceptional residue-class primes $3,5$ occur together or both are absent in $T$. The unique owner of 3 is the simple row $5+1=6$ and that of 5 is $19+1=20$. Thus when present, 3 and 5 form their own run after deleting the edge at 19, whose sole simple child is 5 and whose retained cofactor is 4. Include this entire run's abundance $8/5$ at the start. Every remaining run consists of primes $1\bmod 3$.

## Why no intermediate linear form vanishes

Write $B,E,F$ for the numbers of copies of $2,R,w$ in the seed row and in the simple rows of $T$ combined. Cancelling simple factors and using $H=2$ gives the exact identity

$$
S=2^{B-2a}R^Ew^F=(1+2^{-a})^2(1+z^{-g})\prod_{p\in T}(1+1/p).
$$

We have $B\le a+1$ by the binary budget and $E,F=O(a)$ since $2^B R^E w^F=z^2(1+z^{-g})\prod_{p\in T}(1+1/p)<4z^2$. The last product over $T$ is at most the full unitary abundance 2. There are at most $a+1$ vertices in $T$.

For each remaining run record the factor $(s+1)/(s-1)$ at its start and $(t-1)/t$ at its end. Sort the factors by endpoint prime and put the start first for a singleton. There are $N\le4M$ events. Let $D_j$ be the positive rational product after $j$ events, initially $8/5$ or 1 as above. The nonzero quantity needed throughout the proof is $\Lambda_j=\log(S/D_j)$.

If a run has started and its end has not yet been processed, its contribution to $v_3(D_j)$ is $-v_3(s-1)<0$. A completed run contributes zero since all its vertices are 1 modulo 3, as does $8/5$. Thus $v_3(D_j)<0=v_3(S)$ whenever any run is unfinished. If all started runs are complete, $D_j$ is the abundance of a subset of $T$, hence $D_j<S$ from the exact identity. This covers every prefix, including the empty and final ones.

## Comparing endpoint sizes with rational heights

Write $x_j$ for the prime at event $j$, and set $Y_j=1+\log 8+\sum_{i\le j}\log(x_i+1)$. The logarithmic height of $D_j$ is bounded by $Y_j$, since both numerator and denominator of each endpoint factor are at most $x_i+1$. Apply the rational positive-real form of Matveev's theorem with the at most four rational bases $2,R,w,D_j$, omitting a base equal to 1 or with zero coefficient. The coefficients are $O(a)$, and $R,w$ range over fixed finite sets. There is an absolute $C$ for these sets such that

$$
|\Lambda_j|>\exp(-C Y_j\log a).
$$

The usual multiplicative formulation bounds $|S/D_j-1|$ and implies this estimate after enlarging $C$, by $|e^t-1|\le e|t|$ for $|t|\le1$. It applies without assuming multiplicative independence because the product differs from 1. [Matveev, 2000](https://doi.org/10.1070/im2000v064n06ABEH000314) · [Positive-real form, Theorem 2](https://pure.mpg.de/pubman/item/item_3181483_3/component/file_3181485/Ddamulira-Luca_On%2Bthe%2Bx-coordinates%2Bof%2BPell%2Bequations_2020.pdf)

Before the next event, the absolute logarithms of all remaining endpoint factors are bounded individually by $4/x_{j+1}$. There are at most $2(a+1)$ such factors. The simple vertices outside the small subforest have total log abundance at most $(a+1)/X$. The two explicit factors in $S$ have log at most $2\cdot2^{-a}+z^{-g}=O(1/X)$ since $X\le z$. Hence $|\Lambda_j|\le C_1a/x_{j+1}$. At the final prefix the stronger estimate $0<\Lambda_N\le C_1a/X$ holds. Comparing with the lower bound gives

$$
Y_{j+1}\le C_2Y_j\log a,\qquad
Y_N\ge\frac{\log X-\log(C_1a)}{C\log a}\gg_\delta \frac{a}{\log a}.
$$

Iterating the first inequality yields $Y_N\le Y_0(C_2\log a)^N$. Taking logs and using $N\le4M$ proves the stated asymptotic lower bound. All constants here are effective by the quoted form of Matveev's theorem. For fixed $M\le M_0$ and fixed specified $\delta$, the two inequalities bound $a$ effectively by comparing $a$ with a constant multiple of $(\log a)^{4M_0+1}$.

The argument also applies to $X=\exp(a^\theta)$ for fixed $0<\theta<1$, since eventually $19<X<z$. The final comparison gives $Y_N\gg a^\theta/\log a$ and therefore

$$
\liminf_{a\to\infty}
\frac{\log\log a}{\log a}
\#\{p\in T:p<\exp(a^\theta),\ d_p>2\}
\ \ge\ \frac{\theta}{4}
$$

along any unbounded sequence of candidates in this branch. For example the scale $\exp(\sqrt a)$ already gives the lower bound $1/8$. The obstruction remaining for a common upper bound on $a$ is that the number of these small retained cofactors may itself grow.
