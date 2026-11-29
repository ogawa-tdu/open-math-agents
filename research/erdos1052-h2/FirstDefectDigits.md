# Binary digits at the first retained cofactors greater than two

Assume the [large regular Fermat branch at exterior supply two](H2RootSupply_ja.md). Thus $z=2^a+1$ is prime, $a\ge65536$, $g=v_z(n)$ is a power of two with $a\mid g$ and $2g\mid 2^a$. The odd part of $z^g+1$ is the product of its distinct direct simple prime factors $P$, each satisfying $\operatorname{ord}_P(z)=2g$. A simple vertex $p$ has an actual row
$$
p+1=c_p z^{k_p}\prod_{q\text{ child of }p}q,\qquad
c_p=2^{b_p}3967^{e_p}w^{f_p}.
$$
All simple children are retained and have a unique owner. The expansion on the actual forest and its normalization are proved on paper below. Given that normalization, Lean checks the arithmetic of the next digit and the forced extra source in [H2FirstDefectDigits.lean](H2FirstDefectDigits.lean). [Build and axiom audit](https://github.com/ogawa-tdu/open-math-agents/actions/runs/46271997932/job/141374762143)

## An exact expansion on a cut

Starting at every direct root, stop descending when a vertex $u$ with $c_u>2$ is first reached on that path. Let $U$ consist of these stopping vertices. An uncut vertex means one visited before such a stop, including all visited vertices in branches that have no stop. Every uncut $v$ has $c_v=2$ and $k_v$ even. For $k_v>0$ it is larger than 19, is $1\bmod3$, and none of its simple children is 3 or 5, whose unique supplying rows are already 5 and 19. All its children are therefore $1\bmod3$. Its row modulo 3, with $z\equiv-1\bmod 3$, gives the parity. This does not assume that its whole subtree is flat.

For each $u\in U$ introduce an input $x_u=u-1$ and write $A(u)$ for its set of strict actual ancestors up to and including its direct root, excluding $u$. A direct root has an empty ancestor set. Its depth is $h_u=|A(u)|$. The formal join of all roots has no multiplier and does not count in any ancestor set. For every uncut vertex $v$ with $k_v>0$, also place an auxiliary input $x_{v^*}=z^{k_v}-1$ immediately below $v$, with $A(v^*)=A(v)\cup\{v\}$. Include all these auxiliary inputs in $I$ along with $U$.

There is an exact integer identity
$$
\frac{z^g-1}{2}=
 \sum_{\emptyset\ne S\subseteq I}
       2^{|\bigcup_{i\in S} A(i)|}\prod_{i\in S}x_i .
\tag{1}
$$
Indeed at each uncut vertex the excess $p-1$ is $2(z^{k_p}\prod_q (1+(q-1))-1)$. Treat $z^{k_p}$ as $1+x_{p^*}$ when it is not 1. Multiplication chooses each input at most once since the branches are disjoint. A factor 2 enters exactly once for each uncut ancestor of a chosen input, even if several chosen inputs lie below that ancestor. At the join of the direct roots the excess is $\prod P-1=(z^g-1)/2$. The construction also covers actual trees with no stopping vertex.

For an actual input let $t_i=v_2(x_i)$, $m_i=|A(i)|+t_i$, and $\xi_i=x_i/2^{t_i}$, which is odd. The same definitions apply to auxiliary inputs. For $j>0$ one has $v_2(z^j-1)=a+v_2(j)$, by first using the odd part of $j$ and then repeatedly squaring a number $1\bmod4$. In particular $m_{v^*}=h_v+1+a+v_2(k_v)\ge a+2$. Define
$$
L=\min\left(\{a+v_2(g)-1\}\cup\{m_{v^*}:v^*\in I\}\right)\ \ge a+2.
$$
The set on the right always contains its first element. All actual-input contributions sum to zero modulo $2^L$, since every term involving an auxiliary input has valuation at least that input's $m_{v^*}$. When working only in a single direct tree the same formula for the local excess has target $P-1$ instead of $(z^g-1)/2$. In particular the actual-input sum for that tree vanishes modulo $2g$, since $2g\mid P-1$ and $2g\mid2^a$.

## Exactly two contributions at the lowest digit

For a nonempty set of actual inputs $S$, the valuation of its term is
$$
w(S)=|\bigcup_{i\in S}A(i)|+\sum_{i\in S}t_i
 \ \ge\ \max_{i\in S}m_i+|S|-1 .
\tag{2}
$$
Consequently if $\min_{i\in U}m_i=M<L$, its multiplicity is even. The same parity test applies within one tree whenever its minimum is below $v_2(2g)$. Thus two global minima with $M<v_2(2g)$ must lie in the same direct tree if there are exactly two.

Suppose precisely $u,v$ attain $M$. Put $S_j=\{i\in U:m_i=M+j\}$, $\xi=\xi_u$, $\eta=\xi_v$, and $\ell=|A(u)\cap A(v)|$. For different direct trees $\ell=0$; for the same direct tree it counts the common ancestors through the last common ancestor, inclusive. Set $d=M-\ell\ge1$ and $\epsilon=[d=1]$.

If $M+2\le L$, then
$$
|S_1|\equiv \frac{\xi+\eta}{2}+\epsilon\pmod 2 .
\tag{3}
$$
The valuation of the $u,v$ product term in (1) is $2M-\ell=M+d$. By (2) it is the only nonlinear term capable of contributing at digit $M+1$. The equality $d=1$ is equivalent to $h_u=h_v=\ell$, $t_u=t_v=1$. Since these inputs form an antichain, it means siblings with both local valuations one; two direct roots are siblings at the formal join, though their order excludes local valuation one here. Dividing (1) by $2^M$ and reducing modulo 4 now proves (3).

When $S_1$ is empty, a pair with $d>1$ requires opposite odd parts modulo 4, whereas a sibling pair with $d=1$ requires equal odd parts modulo 4. When $t_u=t_v=1$, this test has a direct row interpretation. $\xi_i\equiv1\bmod4$ if $b_i=2$ and $\xi_i\equiv3\bmod4$ if $b_i\ge3$. Thus in the sibling case with no next-shell vertex either both rows have binary cost exactly two, or both have binary cost at least three. For two nonsiblings with $t_u=t_v=1$ and no next-shell vertex only a mixed pair of those cost classes is possible.

There is also an explicit rule with the next shell occupied. Let $N_{01}$ count pairs $(i,j)\in S_0\times S_1$ with $|A(i)\cap A(j)|=M-1$. Let $N_{11}$ count unordered distinct pairs in $S_1$ with overlap $M$. If $M+3\le L$, then
$$
\xi+\eta+2^d\xi\eta+2\sum_{i\in S_1}\xi_i+
 4\bigl(|S_2|+N_{01}+N_{11}\bigr)\equiv0\pmod8.
\tag{4}
$$
Every triple contains a nonminimum and hence has valuation at least $M+3$ by (2). All pairs other than $u,v$ contributing before that threshold have valuation exactly $M+2$ and are exactly those counted by $N_{01},N_{11}$. Each counts as 4 after normalization modulo 8. This determines the parity of the population at $M+2$ from known lower shells.

## When a third first occurrence is forced

Keep just $u,v$ and set
$$
B=M+v_2\!\left(\xi+\eta+2^d\xi\eta\right).
$$
The expression inside the valuation is a positive even integer. If $B<L$, some further $i\in U$ must satisfy $m_i\le B$. If the next occupied shell is exactly $B$, it has odd population. If it is below $B$, it has even population. In fact the subtotal of all terms using only $u,v$ has valuation exactly $B$. All mixed terms involving any new input have valuation at least one more than the smallest new single-input valuation. Comparing the first nonzero digit gives all the assertions. In particular, the test constrains the depth of an additional actual vertex, since $h_i=m_i-t_i\le B-1$.

Equivalently, if there is no other input below $M+j$ and $M+j\le L$, the exact restriction on the odd parts is
$$
\eta\equiv-\xi(1+2^d\xi)^{-1}\pmod{2^j}.
\tag{5}
$$
The inverse exists because $d\ge1$. For every $\xi$ and every $j\ge1$ the right-hand side is odd. Thus the residue tests alone admit two-input cancellation to arbitrary specified finite precision if the second odd part may vary. They give a bound on further inputs for *specified actual* primes. Excluding all such pairs also requires the prime-row factorizations, ownership, and binary and repeated-prime budgets. The first occurrences in $U$ do not count deeper occurrences of $c_p>2$; the unrestricted uniform upper bound for $a$ remains open.

## An additional odd modulus if these are the only two stopping vertices

Suppose now that $U=\{u,v\}$ in the entire forest. Define
$$
Y_u=1+2^{h_u-\ell}(u-1),\qquad Y_v=1+2^{h_v-\ell}(v-1).
$$
The subtotal in (1) over actual inputs is exactly $2^\ell(Y_uY_v-1)$, without needing equal weights. Let
$$
D=\gcd\!\left(\{(z^g-1)/2\}\ \cup\
\{\,2^{h_p+1}(z^{k_p}-1):p\text{ uncut},\ k_p>0\,\}\right).
$$
An auxiliary input at $p$ occurs only in terms divisible by $2^{h_p+1}(z^{k_p}-1)$, even when combined with other inputs. Thus $D\mid2^\ell(Y_uY_v-1)$, so $Y_uY_v\equiv1\bmod (D/\gcd(D,2^\ell))$. In particular $v_2(D)=L$, and $2(z^2-1)\mid D$. For the latter, every uncut positive label is even. Moreover $(z^g-1)/(z^2-1)$ has $g/2$ terms all $1\bmod4$, and $8\mid g$. In particular
$$
Y_uY_v\equiv1\pmod{(z+1)/2},
$$
and neither factor has a common prime divisor with $(z+1)/2$. More generally the entire odd part of $D$ is the odd part of $z^s-1$, where $s$ is the gcd of $g$ and all positive uncut labels (take $s=g$ if there are none). This follows by the Euclidean algorithm from $\gcd(z^j-1,z^k-1)=z^{\gcd(j,k)}-1$. These odd-modulus conclusions use the absence of any additional stopping vertex, including those at higher binary levels.
