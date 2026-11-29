# Arbitrarily close to unitary perfection at the three fixed seed pairs

Write $I(n)=\sigma^*(n)/n$, where $\sigma^*(n)=\prod_{p\mid n}(p^{v_p(n)}+1)$. Fix $Z=65537$, $R=3967$ and any $W\in\{21031,22531,23011\}$. Given any finite set of primes $M$, any lower bound on $a$, and any tolerance $\epsilon>0$, there is a positive integer $n$ with the following properties.

* All antecedents of [H2 in #55857](https://github.com/lefttosolve2/open-math-agents/blob/2f0aefe00ca1ef8881ed8d0fdef0a5c41758d269/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.lean) other than unitary perfection hold, with $a=v_2(n)$ above the given bound.
* $2-\epsilon<I(n)<2$. Every prime in $M$, and every prime dividing $n$ except its largest prime $Q$, has $v_p(\sigma^*(n))=v_p(2n)$. At $Q$ the respective valuations are zero and one.
* Apart from the seven compulsory simple odd primes, all simple odd divisors may be required to exceed any prescribed threshold. The four distinguished prime powers may also be required to exceed that threshold.

This is a paper obstruction to a proof from finite valuation tests and arbitrarily precise approximation of the abundance. The uniform tail and the equality at *all* primes are additional constraints on actual H2 candidates.

## Choosing mutually compatible large primes to adjust the abundance

Put $F=\{3,5,7,19,31,223,607\}$ and $C=\prod_{p\in F}(1+1/p)=8388608/4196191<2$. Let $\delta=\log(2/C)>0$ and choose $0<\eta<\delta/10$ as small as necessary for the tolerance. Enlarge an auxiliary modulus $m$ to include 4 and every odd prime in $M\cup F\cup\{R,W,Z\}$. The additional simple primes, collected in $E$, will all be $1\bmod m$, above the prescribed threshold, and will satisfy $r\nmid s+1$ for distinct $r,s\in E$. Their total logarithmic abundance is chosen in $(\delta-2\eta,\delta-\eta)$.

To see that this choice exists, after any finite selection avoid the residue $-1\bmod r$ for every previously chosen $r$. Among all primes the resulting congruence classes have density
$$
  \rho=\frac1{\varphi(m)}\prod_{r\in E}\left(1-\frac1{r-1}\right).
$$
Before reaching the target, this has a positive lower bound independent of the number chosen. Indeed $\sum_{r\in E}\log(1+1/r)\le\delta$ implies $\sum_{r\in E}1/r\le2\delta$ and $r\ge5$, so $\log(1-1/(r-1))\ge-4/r$. With $m,E$ held fixed at this step, the prime number theorem for arithmetic progressions and partial summation give
$$
\sum_{\substack{Y\le q\le Y^2-2\\ q\ \mathrm{permitted\ prime}}}\log(1+1/q)
   \longrightarrow \rho\log2
$$
as $Y\to\infty$. Within such a block connect $r<s$ if $r\mid s+1$. There is at most one smaller neighbor for each $s$, since $s+1<Y^2$. Greedy coloring in increasing order needs only two colors. The heavier color supplies at least half the logarithmic sum and has no internal conflicts. Start each block above all previously selected primes plus one. Complete blocks give a fixed positive increment until the target is reached. In the last block stop as soon as the sum exceeds $\delta-2\eta$, taking $Y$ sufficiently large that each increment is $<\eta/4$. If needed, append one arbitrarily large compatible prime of contribution $<\eta/4$ to make $|E|$ odd. This proves the assertion about the logarithmic window. The moduli are fixed during each limit; no estimate uniform in growing arithmetic progressions is used. [Prime number theorem in fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf)

## Enforcing every required valuation

Let $M'$ consist of the odd primes in $M\cup F\cup E\cup\{R,W,Z\}$. Choose $L$ divisible by $32$, $128$, $256$, all forbidden divisors of $e$ in H2, and $\varphi(p^2)$ for each $p\in M'$. For an arbitrarily large positive $t$ put
$$
a=16+tL,\qquad e=1+tL,\qquad f=g=tL.
$$
At the tested odd primes the four shifts of $2^a,R^e,W^f,Z^g$ have the same valuations as $65537,3968,2,2$, respectively. These target valuations are zero or one, so the squared moduli suffice. At the prime dividing the base its own shift always has valuation zero. The simple shifts from $F$ have only the odd factors $3,5,7,19$, each once. They and the shifts at $2,R$ use only the available units. Each $r+1$ for $r\in E$ avoids all odd primes of $M'$ by construction (including $r$).

For $n_0=2^aR^eW^fZ^g\prod_{r\in F\cup E}r$, set $d_p=v_p(2n_0)-v_p(\sigma^*(n_0))$. All $d_p$ with $p\in M'$ are nonnegative and $d_r=1$ on $E$. The existing binary valuation is $32+|E|$, giving $d_2=a-31-|E|>0$ for large $t$. Choose a new prime $Q$ with $v_p(Q+1)=d_p$ at all these primes. For positive $d_p$ use $Q\equiv p^{d_p}-1\bmod p^{d_p+1}$, and for zero $d_p$ at odd primes use $Q\equiv1\bmod p$. The Chinese remainder theorem gives a reduced residue class and Dirichlet's theorem gives arbitrarily large $Q$ there. In particular $Q\equiv1\bmod3$, and $Q$ can exceed every old shift and every inspected prime. Now $n=Qn_0$ has the claimed exact local balances. At $Q$, no old shift or $Q+1$ itself is divisible by $Q$. For large $t,Q$, the four distinguished abundance terms and the term at $Q$ have combined logarithmic contribution $<\eta/2$. This gives $2e^{-2\eta}<I(n)<2$.

The only repeated odd primes are $R,W,Z$. For the product inequality on this set, the smallest value of $2101/2097-\prod_{p\in\{R,W,Z\}}(p+1)/(p-5)$ among the three choices is $3716712901/238496355526401>0$. The prime $Z$ divides $2^a+1$ and has even exponent. The only other odd prime divisor of $n$ that is $2\bmod3$ is $5$, below the allowed floor for the universally quantified supersets in H2. The small-prime conditions and the unique use of 31 by the $R$ shift follow from the construction. All index divisibility and cardinality restrictions in H2 now hold.

Taking $M$ to contain all primes through an increasing threshold, the simple primes in $E$ move beyond every fixed cutoff while contributing logarithmic mass tending to $\delta=\log(4196191/4194304)>0$. This positive mass cannot escape in a genuine H2 family, by the [uniform estimate](limit_local.md). More concretely, for every $r\in E$ the odd integer $(r+1)/2>1$ has all its prime divisors **outside** $n$: cross-use is forbidden, the fixed support was avoided, and $Q>r+1$. Thus support closure of the shifted terms is precisely where the construction fails.
