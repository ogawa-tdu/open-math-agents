# Two paths in the full H2 finiteness argument

Use the original [H2 hypotheses](../Erdos1052_H2_FiniteStatement.lean) of PR 55857. An actual simple prime is an odd prime of exponent one. Direct an edge from a simple prime to the larger simple prime whose shift it divides. Each vertex has at most one outgoing edge, by the unitary product identity. A path follows these edges in increasing order. Logs without a base are natural.

## A fixed window forces three incomparable simple primes

Every H2 candidate contains three pairwise incomparable simple primes in

$$
                        607<p\le 2^{23}=8,388,608 .
$$

This uses the original upper bound four on the number of repeated odd bases. It is independent of their subsequent classification, the type of seed, the exterior supply and all individual supply labels.

**Small support.** The seven primes $3,5,7,19,31,223,607$ are compulsory and simple. The first five are already consumed by the shifts of $5,19,223,607,3967^{v_{3967}(n)}$, respectively. In particular $v_{3967}(n)$ is odd and $31\mid3968$. Their valuations in $2n$ are exhausted. Below 15000 the only additional possible simple primes are 7933 and 8191. To check this, take the first prime violating the list. Up to 151 the H2 list suffices. Above 151, apart from the compulsory rows, the odd factors of its shift can only be $223,607,3967,7933,8191$: every other repeated odd base is at least 7756 and the shift is even, and every smaller simple factor is covered by induction. There can be at most one odd factor counted with multiplicity, since $223^2>15000$. Checking $2^b t-1$ for $1\le b\le13$ and $t\in\{1,223,607,3967,7933,8191\}$ gives, in this interval, only $1213,1783,7933,8191$. The first two are forbidden by H2.

**Uniform tail for arbitrary forests.** Whenever the shift of a simple prime has a simple odd divisor, keep just its smallest such divisor as its predecessor. The result partitions the simple primes into paths. The first vertex $s-1$ of each path has $s$ supported on 2 and the repeated odd bases. These $s$ are distinct. Each step $p\mapsto cp-1$ satisfies $p_{\rm next}-1\ge2(p-1)$. Therefore the sum of reciprocals beyond $X=2^{23}$ on that path is at most $2/\max(X-1,s-2)\le(9/4)/\max(X,s)$. This bound also holds for an empty tail.

Write $s=2^b\prod r_j^{e_j}$ with $b\ge1$ and put $h=\sum e_j$. Each $r_j\ge3967>2^{11}$, and there are at most four such bases. We may thus sum over at most $\binom{h+3}{3}$ exponent patterns for each $h,b$. For $h=0,1,2$ summing $2^{-\max(23,b+11h)}$ over $b\ge1$ gives $(24-11h)/2^{23}$. The combined numerator is $24+4\cdot13+10\cdot2=96$. From $h=3$ onwards the first term after summing over $b$ is $20/2^{33}$ and the ratio is at most $2/2^{11}$. Hence the entire omitted simple reciprocal sum is at most
$$
 T=\frac94\left(\frac{96}{2^{23}}+
              \frac{20/2^{33}}{1-2/2^{11}}\right).
$$
All nonsimple rows together, including the binary row, contribute at most $B=2^{-16}+3967^{-3}+3\cdot7756^{-2}$ to the logarithmic abundance. Indeed $n$ must be even by the two shifts of 3 and 5 in $\prod(x+1)=2n$, and $16\mid v_2(n)$.

**Two-path upper estimate.** Disjoint path pieces covering the window can be used even if the original two paths merge: keep the common suffix on one path and truncate the other. Restriction to the height interval retains consecutive vertices there. If one piece starts at 7933, its next vertex is at least $8\cdot7933-1=63463$. Indeed the multipliers 2 and 4 give composites (divisible by 5 and 3), and multiplier 6 uses the exhausted 3. The sum of the window reciprocals is then at most
$$
 L_1=1/7933+2/63462+2/8190.
$$
Otherwise the smallest start is at least 8191 and any second start is at least 15000. The upper bound is $L_2=2/8190+2/14999$. Both bounds also allow missing paths. Only the seven compulsory primes occur at or below 607. Their abundance is $P=8388608/4196191$. Actual abundance two would give
$$
 1-P/2\ \le\ \log(2/P)\ \le\ \max(L_1,L_2)+T+B .
$$
Exact rational subtraction leaves a gap exceeding $6/10^6$ in the opposite direction. Finally the finite forest in the window has outdegree at most one. Its minimal vertices are incomparable, and one maximal increasing path from each covers it. Thus failure of a two-path cover yields three incomparable primes. Any intermediate vertex between primes in the window also lies in the window, so the incomparability holds in the full graph.

## A restriction on two infinite tails after an arbitrary finite core

Assume a hypothetical unbounded H2 sequence has a limiting simple support consisting, apart from a finite set, of two disjoint actual infinite prime paths. By the [uniform limit and one-path argument](limit_path_irrationality.md), their joint abundance is rational. Past finitely many vertices the edge multipliers of both paths have prime factors in one fixed finite set: any other simple factor of a shift belongs to the limiting support and gives a second incoming edge. There are only finitely many such merges when there are finitely many starts (and a fixed finite prefix of a path can only be spent once). The only other possible factors are 2 and the fixed repeated odd bases. A repeated base tending to infinity cannot divide a fixed shift.

Write $p_{j+1}=c_jp_j-1$ and $r_{i+1}=b_ir_i-1$ with prefix products $C_j,D_i$ starting at 1. For $\alpha=\lim p_j/C_j$ and $\beta=\lim r_i/D_i$ the telescoping identity gives
$$
 0<p_j-C_j\alpha\le2/c_j\le1,\quad
 0<r_i-D_i\beta\le2/b_i\le1,\qquad
 \alpha\beta=U/V\in\mathbb Q_{>0}.
$$
The last assertion follows by writing the path abundances as $(p_0+1)/\alpha$ and $(r_0+1)/\beta$. Discard all multipliers at primes occurring only finitely often and call the set of remaining multiplier primes $S$. Moving both starting points forward multiplies $\alpha\beta$ by the discarded prefix products. We can therefore assume simultaneously that all primes in $S$ divide $U$, none divides $V$, and all prime vertices exceed every member of $S$.

For each fixed $r=r_i$, put $K=Vr$ and define positive integers
$$
 d_j=Vrp_j-U D_i C_j.
$$
They are coprime to every prime of $S$. Moreover $d_{j+1}+K=c_jd_j$. The full part of $d_{j+1}+K$ supported on $S$ is exactly $c_j$, so the next state uniquely determines its predecessor and its incoming multiplier.

**Each integer state occurs at most $p_0$ times**, independently of $i$. Suppose $x$ occurs at least $p_0+1$ times. On the backward map it belongs to a cycle of least period $l$. Between any two successive occurrences, the backward orbit from the later occurrence runs once around that cycle (a larger gap would include an intermediate occurrence). All states back to index zero from the last occurrence lie on the same cycle. The forward multiplier word is therefore periodic for at least $lp_0$ steps starting at index zero. One $l$-step block acts by an affine permutation modulo $p_0$, since all its multipliers are supported on $S$. Some positive iterate of order at most $p_0$ returns zero to zero. This makes a later, larger prime divisible by $p_0$, a contradiction.

As a consequence a gap on **either specified tail** satisfies a bound depending on that tail's present prime and fixed initial data of the pair. Specifically,
$$
 r_{i+1}<16p_0 K^3 4^{Kp_0},\qquad
 \limsup_i\frac{\log_2 r_{i+1}}{r_i}\le 2Vp_0 .
$$
The symmetric statement holds on the $p$ path. To see this, expand $d_j/V=r(p_j-C_j\alpha)+(C_j\alpha)(r-D_i\beta)$. While $p_j\le b_i/(4V)$, this gives both $d_j\le K+1/2$ and $d_j\le 2K/c_j+1/2$. Integrality and positivity imply $1\le d_j\le K$ and $c_j\le4K$. If $p_0$ already exceeds that threshold the claimed bound is immediate. Otherwise let $t$ be the last index below or at the threshold. Using the recurrence and the repetition bound,
$$
 \prod_{j<t}c_j
 =\frac{d_t}{d_0}\prod_{j=1}^t(1+K/d_j)
 \le K\binom{2K}{K}^{p_0}\le K4^{Kp_0}.
$$
Then $p_t\le p_0K4^{Kp_0}$, $p_{t+1}\le4Kp_t$, and $r_{i+1}<4Kp_{t+1}$, as claimed. A joint bound on the *next smallest prime in the union* alone would allow one path to wait arbitrarily long while the other advances. This estimate applies to each tail separately. Exponential or slower jumps are still compatible; the prime paths have not been shown to violate this restriction.

## An exact model showing where primality enters

Retain the seven compulsory primes and their product $P$ above, and even retain both possible next starting primes $7933,8191$. If subsequent vertices are allowed to be odd integers, there are two disjoint infinite paths with multipliers supported on $\{2\}$ whose joint abundance is **exactly** $2/P$, even though each path alone has irrational abundance.

Put $T=7934\cdot8192\cdot P/2$, $\alpha=\sqrt{7932^2+1}$, and $\beta=T/\alpha$. Then $7932<\alpha<7933$ and $8190<\beta<8191$; the latter pair follows by comparing $T^2$ with $8190^2(7932^2+1)$ and $8191^2(7932^2+1)$. Both numbers are irrational. For $x=\alpha,\beta$ retain just the odd values of $\lceil2^t x\rceil$ in increasing time $t\ge0$. Between successive retained times $t,t+h$ every intermediate step doubles, since a ceiling at the next time is either twice the previous ceiling or one less, and the latter is odd. The retained values consequently obey $q_{j+1}=2^h q_j-1$. There are infinitely many odd values: otherwise successive doublings eventually force $x$ to be a dyadic rational by taking the limit after division by $2^t$. The two paths are disjoint since $\beta-\alpha>1$ and $2\alpha-\beta>1$, so all scales interlace with gaps greater than one.

The normalized limits of the two paths are $\alpha,\beta$. Telescoping gives their abundances $7934/\alpha$ and $8192/\beta$, hence $P(7934/\alpha)(8192/\beta)=2$. The path from 7933 already has second vertex $\lceil2\alpha\rceil=15865=5\cdot3173$. Thus this is an obstruction to proving impossibility from the path recurrences, finite multiplier support and rationality alone. It is an integer model and supplies no H2 candidate.

## Effective height windows for all H2 candidates

For every integer $Y\ge5$ one can compute an $M(Y)>Y$ such that, if $2^{v_2(n)}>M(Y)$, the simple primes in $(Y,M(Y)]$ contain an incomparable pair. Here is a terminating search, with no assertion of practical running time. Start with the sorted component powers $3,5$. Keep the rational abundance $P$ of the current prefix and discard $P\ge2$. With $u=1-P/2>0$ impose the next-value cap $\lfloor(50/u)^3\rfloor$. This cap applies to the next actual component, including the binary one: the [uniform tail bound before the next component](../global/limit_local.md) gives $u\le50/y^{1/3}$ for a next component $y$. The previous proof uses the three-base classification for this uniform tail estimate.

Extend only by larger odd integers up to the cap. For an entry above $Y$, either mark it as one of at most three exceptional odd powers, or require it to be prime and divisible after shifting by the previous nonexceptional prime above $Y$, if one exists. Entries at most $Y$ need only be odd and distinct. Paths followed by the search can be more permissive than actual H2 prefixes. On an infinite branch the integer entries would tend to infinity, forcing $u\to0$ by the next-value cap. The product would equal 2. Deleting the finite initial segment and marked exceptions would leave one infinite prime path with rational abundance, contradicting the [one-path theorem](limit_path_irrationality.md). A finitely branching tree without an infinite branch is finite. Exhaustive search thus terminates. Take $M(Y)$ to be the maximum of $Y+1$ and the next-value caps over its retained nodes.

If a candidate with binary component above $M(Y)$ had its simple vertices in the window on one path, successive genuine odd components would follow this finite tree. At every retained prefix the next component must be at most $M(Y)$ and precede the binary component. The path therefore cannot end, a contradiction. The fixed window proved above forces *three* incomparable primes; the computable moving-window argument forces *two*. A fixed number of infinite paths can furnish incomparable pairs in many disjoint windows.

**Verification and remaining question.** The global window theorem, the quantitative two-tail theorem and the termination proof are paper results. The [Lean file](TwoPathWindow.lean) checks the small-shift sieve and the strict rational gap. The [Python check](check_two_paths.py) independently generates the small support in increasing order, checks the tail arithmetic, and tests the backward-state rule on finite prime paths. It searches neither for unitary perfect numbers nor for infinite paths. The next test is whether a two-path cover can be ruled out *after every finite prefix*. A single low window can be absorbed in that prefix, and limits with three or more tails or infinitely many starts are separate issues.
