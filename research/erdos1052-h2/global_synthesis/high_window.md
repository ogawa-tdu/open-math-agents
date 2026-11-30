# Incomparable simple primes above 19423

Let $n$ satisfy the H2 hypotheses of PR #55857, with $a=v_2(n)>64$. Use the [merged classification](https://github.com/lefttosolve2/open-math-agents/pull/92981). A simple odd prime has exponent one in $n$. Draw an edge from a simple prime $p$ to a simple prime $q$ when $p\mid q+1$. These edges increase. The identity $\prod_{p^e\parallel n}(1+p^e)=2n$ allows at most one edge to leave each vertex.

**Theorem.** Among the simple primes in $19423<p\le 2^{28}$, there are at least **eight** pairwise incomparable vertices when $z=65537$ and at least **four** when $z\ge2097153$. The latter bound therefore holds on both branches. This uses all widths from the merged classification, for every exterior supply. Incomparability is in the full simple-prime graph. Every intermediate vertex between two vertices in this window is also in the window.

## The contribution missing above the cutoff

Write $Y=19423$, $X=2^{28}$ and $L=2^{19}$. The simple primes up to $Y$ are exactly

$$
3,5,7,19,31,223,607,7933,8191,16381,19423.
$$

The original hypotheses and the classification force their presence. To check completeness, first use the H2 list below 152. The simple factors $3,5,7,19,31$ are already used by the shifts of $5,19,223,607,3967^{v_{3967}(n)}$, respectively. The last exponent is odd. For the first omitted simple prime $p\le Y$, the odd part of $p+1$ is at most 9712. Every repeated odd base other than 3967 is at least 15391. Any unspent odd factor is at least 223 and $223^2>9712$. Thus $p+1=2^b t$ with $t=1,223,607,3967,7933,8191$ and $1\le b\le14$. The finite sieve gives the four large entries of the displayed list and the two prohibited values 1213 and 1783.

Let $P$ be the product of $1+1/p$ over the displayed list. The missing logarithmic contribution is $\log(2/P)\ge 1-P/2$, with $10^6(1-P/2)>89.1366$. All nonsimple components, including $2^a$, contribute at most

$$
B=2^{-64}+3967^{-3}+2\cdot15391^{-2}.
$$

For the simple primes above $X$, use the [global path-tail estimate](two_path_window.md). Select the smallest simple predecessor wherever possible. These chosen edges partition all simple primes into paths whose starts have distinct shifts supported on 2 and at most four repeated odd bases, each greater than $2^{11}$. A path starting at $s-1$ contributes at most $(9/4)/\max(X,s)$ beyond $X$, by doubling of $p-1$. Writing $s=2^b\prod r_j^{e_j}$, the terms for $h=\sum e_j=0,1,2$ are bounded after summing over $b\ge1$ by $\binom{h+3}{3}(29-11h)/2^{28}$ before multiplication by $9/4$. From $h=3$ the first bound is $20/2^{33}$ with successive ratios at most $2/2^{11}$. The logarithmic contribution beyond $X$ is thus bounded by

$$
T=\frac94\left(\frac{171}{2^{28}}+\frac{20/2^{33}}{1-2/2^{11}}\right).
$$

## Covering the window by paths

Use the full graph again. In the window each minimal vertex has one maximal forward path, possibly a singleton. These paths cover the window and their starts are pairwise incomparable. Summing over paths can count vertices after a merge twice, which increases the upper bound.

If a minimal vertex $p\le L$ had a simple odd divisor of $p+1$ above $Y$, that predecessor would lie in the window. In addition to the five exhausted factors above, 8191 and 607 are exhausted by the shifts of 16381 and 19423. The remaining possible odd factors are $223,7933,16381,19423,3967,w,z$. The simple factor 223 can occur at most once. The product of any other pair, counting multiplicities, is at least $223\cdot3967>L+1$. Consequently $p+1=2^b t$ with $1\le b\le19$, where $t=1$ or one of those seven factors. The moving $z$ exceeds $L+1$. The lists of possible $w$ in the certificate are the five and nine entries of the merged classification.

For a successor $q=cp-1$, the integer $c$ is even. Each simple prime in the window is 1 modulo 3 since the shift of 5 has already used 3. Hence $c\equiv2\bmod3$. If $c<224$, an odd prime divisor of $c$ would be smaller than 112. Every such divisor of $n$ is among the five exhausted primes, so $c$ belongs to $\{2,8,32,128\}$. For any $c$, the inequality $q-1\ge2(p-1)$ gives the reciprocal-sum bound $2/(p-1)$ for the entire path from $p$. Use it at depth zero. At positive depth add $1/p$ to the largest of the following bounds for the remaining path.

- $2/(224p-2)$ covers all $c\ge224$.
- For each of the four small multipliers, apply the previous depth bound to $cp-1$ if it passes the divisibility tests.

The tests discard only numbers with a proper divisor in the list in the Lean source. Retained numbers may be composite. Round every fraction upwards in units of $10^{-10}$ and use four recursive steps.

For a cover with at most $k$ starts, collect the caps for the eligible starts up to $L$. Add $k$ copies of the upper bound $2/L$ for larger starts, rounded upwards. Sum the $k$ largest entries. This bounds all paths even in covers with fewer starts. The maximum over each list of $w$ is as follows.

| Branch | Maximum starts assumed | Window upper bound (ppm) |
| --- | ---: | ---: |
| Fixed seed | 7 | 86.8004 |
| Moving seed | 3 | 85.2543 |

Even the larger cap plus $T+B$ falls short of $1-P/2$ by more than 0.8 parts per million. This proves the claimed lower bounds. The [Lean file](HighWindow.lean) verifies the low shift sieve, both exact finite maxima by kernel reduction, and the strict rational gap. The graph covering, the reduction of actual starts to the finite list and the application of the analytic tail bound are paper arguments.

The lower endpoint is fixed. These vertices could all lie in a finite initial part of a limiting graph. To exclude an eventual two-path tail by this method, one would need obstructions above arbitrarily large lower cutoffs, with the actual abundance and remaining factors at each cutoff.
