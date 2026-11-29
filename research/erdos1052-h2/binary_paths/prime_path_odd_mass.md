# The odd side factors on every complete path bound the binary exponent

This elementary paper statement holds for every genuine finite simple path out of the binary component. It needs no bound on its length, its binary valuations, or their changes. 

Let $a\ge1$. Suppose distinct odd primes $p_0,\ldots,p_k$ satisfy
$$
  2^a+1=D_0p_0,\qquad p_i+1=2^{h_i}d_i p_{i+1}\quad(0\le i<k),
  \qquad p_k+1=2^{h_k}d_k .
$$
Here every $d_i$ and $D_0$ is an odd positive integer, and all $h_i\ge1$. This is the actual factorization obtained by following one simple child at each step and stopping at a leaf. The initial $D_0$ includes all other factors of the binary shift. Each subsequent $d_i$ includes all odd side factors at that particular row, including unused children and repeated primes. Set $B=D_0\prod_{i=0}^k d_i$. In H2, $D_0$ includes the repeated seed, so $D_0>1$.

**Theorem.** If $D_0>1$, then
$$
                  a\le 6B\,\lceil\log_2 B\rceil .
$$
For an actual H2 path let $H=\sum_{i=0}^k h_i$ and $E=a+1-H$, precisely the sum of binary valuations of all other shifted components. Then $E=\lceil\log_2 B\rceil$ and $a<6E\,2^E$. In particular the outside valuation of *every* path is at least $\log_2a-\log_2\log_2a-\log_2 6$ for $a\ge2$. A uniform bound on $E$ on even one path chosen separately for each candidate would settle the global H2 exponent bound. With an empty binary simple forest assign the empty path $E=a+1$, for which the same inequality is immediate. No upper bound on this outside valuation has been proved here.

For the assertion about $E$, the actual path telescopes:
$$
 1<\prod_{i=0}^k(1+1/p_i)=\frac{2^H B}{2^a+1}<2 .
$$
The strict upper bound uses the other positive abundance factors. Because $H\ge1$ and $E\le a$, $2^{E-1}<B<2^E(1+2^{-a})\le2^E+1$. Here $B>1$ is odd, so $B<2^E$. Taking logarithms of $a<6E2^E$ gives the lower bound when $E\le\log_2a$, and it is immediate otherwise.

## Exact bound for marked rows on one path

In the binary case above, every individual path valuation satisfies $h_i\le E$. Thus if $k'$ arbitrarily chosen vertices lie on one downward path, and $T$ denotes the sum of their valuations, the binary valuation outside these *marked vertices* satisfies the proportional estimate
$$
                       a+1-T\ \ge\ \frac{a+1}{k'+1}.
$$
The same assertion holds for the valuation at any distinguished odd prime $b\ge3$, with $a+1$ replaced by $\nu=v_b(n)$, when the path starts at its own component. All path lengths and all side factors are unrestricted.

For a common proof, let the initial component be $b^\nu$ and use $p_{k+1}=1$ at the leaf. Write
$$
 b^\nu+1=D_0p_0,\qquad p_i+1=b^{h_i}d_i p_{i+1},\quad b\nmid D_0d_i.
$$
Here $h_i=v_b(p_i+1)$, so it can vanish when $b$ is odd. Put $D_i=D_0\prod_{j<i}d_j$, $H_i=\sum_{j<i}h_j$, $H=\sum_i h_i$, $B=D_{k+1}$. For odd $b$ the global valuation gives $H\le\nu$. For $b=2$ the outside-cost identity above gives $H\le a-1$ because $B>1$. Hence $h_i\le\nu-H_i$ at **every** row, even at small remaining exponent. The integer representation and update are
$$
 p_i=\frac{b^{\nu-H_i}+u_i}{D_i},\qquad
 u_0=1,\qquad u_{i+1}=\frac{u_i+D_i}{b^{h_i}} .
$$
Divisibility in the update follows since $b^{h_i}\mid D_i(p_i+1)$ and $b^{h_i}\mid b^{\nu-H_i}$. Induction gives $1\le u_i\le D_i$: for $b=2$ each $h_i\ge1$, and for odd $b$ each $d_i\ge2$ is even, so $u_{i+1}\le2D_i\le D_{i+1}$ even when $h_i=0$.

If $b=2$, then $2^{h_i}\le u_i+D_i\le2D_i\le2B<2^{E+1}$, proving $h_i\le E$. For odd $b$ put $E=\nu-H$. If $H=0$ the result is immediate. Otherwise the strict path abundance bound gives
$$
 B<2b^E+2/b^H<2b^E+1 .
$$
Thus $b^{h_i}\le u_i+D_i\le2D_i\le B\le2b^E$, where $2D_i\le B$ uses the even cofactor $d_i$ on the very same row, including at the leaf. Since $b\ge3$, $h_i\le E$. Finally, for $k'$ marked vertices on the path we have $T\le k'E$, and $E\le \nu+\mathbf 1_{b=2}-T$. Rearrangement gives the stated proportional bound. Any initial or internal marked segment may be extended to a complete path without altering its marked valuations.

## Rounded binary powers on an actual path

Put $L_D=\lceil\log_2 D\rceil$ for odd $D>1$. Write the current prime as $x=(2^t+b)/D$, starting at $(t,b,D)=(a,1,D_0)$. Call an exponent high if $t>2L_B$. We maintain $1\le b<D\le B$ with $b$ odd. In particular $x=\lceil2^t/D\rceil$. At a high row $h=v_2(x+1)=v_2(b+D)\le L_D$, since $b+D<2D$. If this row has a child and side cofactor $d$, the child has representation
$$
           (t',b',D')=\bigl(t-h,(b+D)/2^h,Dd\bigr)
$$
with $b'$ odd and strictly below $D'$. A high leaf is impossible: $x+1=2^h d$ would give $2^t<2^h Dd\le2^{L_B}B\le2^{2L_B}$. Thus an initially high path reaches $t\le 2L_B$.

For a block with constant denominator $D$ set $Q_t=\lceil2^t/D\rceil$. Its high $d=1$ transitions follow **all** the odd entries of this sequence in decreasing index order. Indeed $Q_{t-1}=\lceil Q_t/2\rceil$ for $t\ge1$. After the odd $Q_t=x$, the intermediate entries $(x+1)/2,\ldots,(x+1)/2^{h-1}$ are all even, followed by $(x+1)/2^h$, the actual next prime.

There exists $t_*\le2L_D-1$ with $Q_{t_*}$ odd and greater than one, containing an odd factor $r$ which is prime and satisfies $\operatorname{ord}_r(2)\le L_D$. Start at $L=L_D$, where $Q_L=2$. The positive even remainder $b_L=2D-2^L$ is below $D$. Let $k$ be the first positive integer with $2^k b_L\ge D$; since $b_L\ge2$, $k\le L-1$. From $2^{L+j}/D=2^{j+1}-2^j b_L/D$ one reads off $Q_{L+j}=2^{j+1}$ for $0\le j<k$ and $Q_{L+k}=2^{k+1}-1$. Take $t_*=L+k$ and any prime divisor $r$ of this odd integer. Its binary order divides $k+1$.

Set $s=\operatorname{ord}_{rD}(2)$. All powers of $2^{\operatorname{ord}_r(2)}$ modulo $rD$ lie among the $D$ residues congruent to 1 modulo $r$, whence $s\le D\operatorname{ord}_r(2)\le D L_D$, whether or not $r$ divides $D$. For $t\equiv t_*\bmod s$ the remainder $DQ_t-2^t$ is the same as at $t_*$. Therefore $Q_t$ is divisible by $r$ and odd (its remainder is odd). At $t>2L_B$ it exceeds $Q_{t_*}$, so it is composite. Every interval of $s$ consecutive high indices therefore contains a forbidden odd value. One high $d=1$ block with denominator $D$ costs at most $s+L_D$ binary decrements: its high positions cannot cover $s$ consecutive indices, and the last step may pass the threshold by at most $L_D$.

Every high transition with $d>1$ costs at most $L_B$ and increases $D$ by a factor of at least three. There are at most $\log_3 B$ such steps. The denominators in successive nonempty $d=1$ blocks likewise rise by factors at least three, hence $\sum D\le3B/2$. As $D\ge3$, their total decrement is at most $\sum (D+1)L_D\le 2B L_B$. Adding the denominator-changing steps and the final $2L_B$ gives the claimed bound, with room to spare.

**Every initial segment.** If a prefix ends at $p_j$, let $D_j=D_0\prod_{i<j}d_i$ and $H_j=\sum_{i<j}h_i$. Then $H_j\le6D_j\lceil\log_2D_j\rceil$ on every actual H2 path. In fact repeat the high-block proof on the prefix with threshold $2L_{D_j}$. If every step starts high, the sum of the high decrements bounds $H_j$ directly. If the exponent falls to that threshold, then $a$ itself is at most that sum plus $2L_{D_j}$, and the actual global valuation gives $H_j\le a+1$. The bounds above absorb this additional unit. In the fixed pair with one primitive terminal and uniformly bounded total odd repeated-prime supply, $D_j$ is at most a constant times the product of the off-path simple factors already used before $p_j$. Hence those factors cannot remain bounded on a prefix spending an unbounded dyadic budget, no matter how the dyadic multipliers change.

**The single terminal at a prime parameter.** In the fixed branch $Z=65537$, $a=16q$ with $q\ge5$ prime, put $M_q=(2^{16q}+1)/Z$. Suppose $M_q$ itself is prime, so it is the one simple terminal. Then one of the first **32 rows**, counting from this terminal, either branches or uses an odd repeated prime. A terminal row with no children and exclusively dyadic cofactor cannot appear first and evade the assertion.

In fact take $D=65537$, $b=1$. The $d=1$ block has ordinary period 32. Its successive $h$ in a full cycle are fifteen ones followed by 17. Indeed after the first $\ell$ ones the parameter is $65537-2^{16-\ell}$ for $0\le\ell\le15$; at $\ell=15$ its sum with $D$ is $2^{17}$. Thus sixteen pure unary steps, if present, send $M_q$ to $M_{q-2}$. Choose $j=1$ or 2 so $q-2j$ is an odd positive multiple of three, necessarily at least three. All the encountered rows before this $j$th cycle end have exponents high enough for the displayed update ($t\ge48$), and cannot terminate at a purely dyadic leaf: that would require $2^t+b+D=2^h D$ with $h\le17$, impossible since $t\ge48$. Now
$$
    2^{48}\equiv-1\pmod{193},\qquad 193\nmid65537 .
$$
It follows that $193\mid M_{q-2j}$ and $M_{q-2j}>193$. The actual prime path cannot traverse all $16j$ pure unary steps. This gives a bound of 16 rows when $q\equiv2\bmod3$ and 32 rows when $q\equiv1\bmod3$. If $M_q$ has several simple terminal factors instead, each has order $32q$ and is at least $64q+1$ by quadratic residuosity of two, so the other factors already give $D_0\ge65537(64q+1)$ on any chosen path. These alternatives do not exclude unbounded prime parameters.

The same row calculation also explains the mechanism for a single simple terminal $M_q=(2^{u q}+1)/(2^u+1)$ at another cyclotomic layer, for any integer $u\ge2$. Replace 16 by $u$: one cycle has $u-1$ occurrences of 1 followed by $u+1$ and sends $M_q$ to $M_{q-2}$. Any composite odd $t$ gives a composite $M_t$, as $M_d$ is a proper divisor greater than one for every proper divisor $d>1$ of $t$. Thus among a run of $q,q-2,q-4$ with $q\ge11$, one is composite (a multiple of three greater than three), so a pure unary path cannot run for $2u$ successive rows. At small $q=5,7$ the corresponding parameter equal to three need not yield a composite $M_3$ for general $u$; the divisor 193 handles $u=16$ as above.
