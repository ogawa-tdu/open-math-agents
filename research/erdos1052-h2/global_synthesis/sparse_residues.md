# Two incomparable primes satisfying a residue condition above every fixed height

Use the H2 hypotheses of PR #55857 and write $a=v_2(n)$. For $a>64$, the [upstream classification](https://github.com/lefttosolve2/open-math-agents/pull/92981) gives the three repeated odd primes $3967,w,z$. Call a simple odd prime $p$ of the candidate **marked** if

$$
32\mid p+1 \qquad\text{or}\qquad \gcd(p+1,3967wz)>1.
$$

Here simple means $v_p(n)=1$. An edge $q\to p$ means that both primes are simple and $q\mid p+1$. Edges strictly increase. The equation $\prod_{r^e\parallel n}(r^e+1)=2n$ gives each simple prime at most one outgoing edge.

**Theorem (paper, using the earlier compactness and one-path results).** For every height $Y$ there exist finite $A(Y)$ and $B(Y)>Y$ such that every H2 candidate with $a>A(Y)$ has **two incomparable marked simple primes** in $(Y,B(Y)]$. Comparability is tested in the full simple-prime graph. Consequently, for every $K$ there exist finite $A_K,B_K$ such that, for $a>A_K$, **every single path leaves more than $K$ marked primes below or at $B_K$ outside it**. No numerical values for these thresholds are needed. The conclusion strengthens the earlier arbitrary-height pair by specifying arithmetic conditions on both vertices. It does not assert a third incomparable vertex above every height.

## The prime-path lemma

Suppose $p_i>8$ form an infinite strictly increasing sequence of primes with $p_{i+1}=c_i p_i-1$ and every $c_i$ equal to 2 or 8. Modulo five the allowed transitions are these; a dash indicates a composite multiple of five.

| Residue of $p_i$ | Next residue for $c_i=2$ | Next residue for $c_i=8$ |
| ---: | ---: | ---: |
| 4 | 2 | 1 |
| 1 | 1 | 2 |
| 2 | 3 | – |
| 3 | – | 3 |

In the order $4,1,2,3$ a residue can only stay put or move to the right. It is therefore eventually constant, and its self-loop fixes the multiplier. A constant multiplier $c$ is impossible. Modulo the first prime $p$ of such a tail the map $x\mapsto cx-1$ is a permutation since $0<c<p$. A positive iterate returns $0$ to $0$, giving a strictly larger prime divisible by $p$.

For a purely dyadic unary step $p_{i+1}+1=2^{h_i}p_i$ between odd primes congruent to 1 modulo 3, $h_i$ is positive and odd. If $32\nmid p_{i+1}+1$, it is 1 or 3. Thus in an infinite purely dyadic unary prime tail of this kind the shifts divisible by 32 occur above every index. [Lean proof of both infinite-path statements](SparseResidues.lean)

More generally, along such a dyadic tail the residues of the multipliers modulo five are 2 or 3, for **all** odd $h_i$. The same table forces an eventual choice: either the vertices are 1 modulo five and $h_i\equiv1\bmod4$, or the vertices are 3 modulo five and $h_i\equiv3\bmod4$. An eventual fixed exponent is impossible by the permutation argument after passing beyond $2^h$. Hence the first alternative needs infinitely many exponents at least five, the second infinitely many at least seven.

## From the lemma to actual H2 candidates

Suppose the first theorem failed at some $Y$. Take candidates $n_j$ with $a_j>\max(j,64)$ having no incomparable marked pair in $(Y,Y+j]$. Use the [uniform tail and diagonal limit](limit_path_irrationality.md). After passing to a subsequence, $w$ is fixed and $z$ is fixed or tends to infinity. Membership of each fixed prime in the simple support stabilizes. Its mark also stabilizes: a moving $z$ tending to infinity cannot divide a fixed $p+1$. The resulting infinite simple support has either infinitely many starts or at least two disjoint infinite tails after a finite part. The latter alternative in the finite-start case uses the earlier irrationality of a single prime path and the rationality of the full limiting product.

For a fixed limiting prime $p$, each odd prime divisor of $p+1$ is either a simple predecessor or one of the fixed repeated bases. Indeed, it divides $2n_j$ eventually. Each simple predecessor can occur only to the first power. Every limiting simple prime above 5 is 1 modulo 3, since the shift of 5 already uses the sole factor 3.

- With infinitely many starts, all starts above 15 are marked. An unmarked start would have $p+1=2^h$ with $h<5$, hence $p\le15$. Distinct starts are incomparable.
- With finitely many starts, pass above all merges and finite pieces. On each infinite tail every vertex there has a single simple predecessor. If only finitely many vertices on that tail were marked, all subsequent shifts would be $2^{h_i}p_i$ with $h_i=1$ or $3$. This contradicts the prime-path lemma. Two distinct infinite tails give the desired incomparable marked pair above $Y$.

Any path between two fixed primes stays in their finite height interval. Membership of all simple primes in it stabilizes, hence so does comparability. The pair just found would occur in $(Y,Y+j]$ for all sufficiently large $j$, a contradiction. For the second assertion, iterate the first over $K+1$ consecutive disjoint windows and take the largest of the finitely many exponent thresholds. Any path misses at least one marked vertex in each window.

**Finiteness criterion.** H2 is equivalent to a uniform bound on the minimum, over the candidate's paths, of the number of marked simple primes outside the chosen path. The theorem proves sufficiency; necessity follows from the bound $a+1$ for the number of odd prime-power components when $a$ is bounded, since each shifted odd component is even. The path may be empty. The same criterion holds if only marks up to any one prescribed cutoff $Y(a)\to\infty$ are counted.

For primes above 5 the dyadic alternative can also be written $p\equiv31\bmod96$. The available elementary count of such vertices is at most $(a+1)/5$. For $b=3967,w,z$, the number with $b\mid p+1$ is at most $v_b(n)$. These bounds still grow with the candidate. Proving a uniform bound on the marked primes outside one path, or ruling out their simultaneous occurrence by a different argument, remains open. The passage from infinite paths to H2 and the equivalence in this note are paper proofs.
