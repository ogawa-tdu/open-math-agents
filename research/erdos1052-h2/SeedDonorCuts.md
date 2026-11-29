# Supply cuts in actual prime forests

## The seed and its supply budget

Let $n$ be a unitary-perfect candidate, so that
$$
\prod_{p\mid n}(1+p^{v_p(n)})=2n,\qquad
\prod_{p\mid n}(1+p^{-v_p(n)})=2 .
$$
Here and below the products indexed by $p$ run over primes. A simple prime is an odd prime $p$ with $v_p(n)=1$. Each simple prime dividing a shifted row occurs just once in the whole product, so it has a unique supplying row. The simple factors of $p+1$ are strictly less than $p$ when $p$ is simple. They form the children of $p$. Thus tracing all such factors produces finite trees with no shared vertices.

For the single-vertex result assume the large regular mixed Fermat branch. The repeated odd primes are $R=3967,w,z$, with $R<w\le44089<z$, $w\equiv1\pmod3$, $z\equiv2\pmod3$, $v_R(n)$ odd, and the seven primes $3,5,7,19,31,223,607$ simple. Put $a=v_2(n)\ge65536$, $z=2^a+1$ prime, and $g=v_z(n)$. The [Fermat seed exponent lemma](FermatPrimeSeedGrowth.lean) gives $a\mid g$. Write $T$ for the complete simple forest rooted at the odd prime factors of $z^g+1$. Write $k_p=v_z(p+1)$ at each vertex. Assume that the exterior supply is $H=2$, namely that the total $z$-valuation of all rows outside these simple vertex rows is two. Then $\sum_{p\in T}k_p=g-2$.

The root row has two-adic valuation one since $z\equiv1\pmod4$. All its odd factors are simple. Indeed, writing $g=2^h u$ with $u$ odd, for each odd prime $r\mid z^g+1$ the order of $z^u$ modulo $r$ is exactly $2^{h+1}$. Since $a$ is a power of two and $a\mid g$, this gives $r\ge2a+1>w,R$, and $r\ne z$. The unitary product then makes $r$ a simple prime with multiplicity one in that row. The same ownership principle applies throughout $T$.

## One marked donor

For each vertex write the actual row as $p+1=C_p z^{k_p}\prod_s s$, over all its simple children $s$. The coefficients $C_p$ are positive even integers. For a marked vertex $p$, let $I_p$ be the total supply at vertices neither comparable with $p$ nor equal to it, using ancestry as the partial order. Let $L$ be the product of the $C_s$ over $T$ and $L_p$ the corresponding product in the subtree rooted at $p$, including $p$.

**Theorem.** Every positive donor satisfies
$$
3L_p z^{k_p}<4Lz^{I_p},\qquad k_p\le I_p+1,\qquad 2k_p\le g-1.
$$

Multiplying all the genuine row identities and canceling each simple child against its occurrence in the parent gives
$$
2Lz^{g-2}=(z^g+1)\prod_{s\in T}(1+1/s).
$$
The simple product is strictly less than two since, for example, the factor contributed by the binary row is omitted. It follows that $Lz^{g-2}<z^g+1$, hence $L\le z^2$ by integrality. Also $L_p\ge2$.

Fix $p$ and replace the value of the entire subtree at $p$ by $-1$, leaving every sibling subtree at its actual positive odd value. Let $V=(z^g+1)/2$ be the true root product. After substitution the root product is a negative odd integer $-D$. If $S$ is the total label on the strict ancestors of $p$, the slope from the substituted vertex to the root product is $Mz^S$. Here $M$ is the product of the ancestors' even coefficients and the unmodified sibling values along the path, including all other root trees. Subtracting the two evaluations gives
$$
V+D=Mz^S(p+1).
$$
Moreover $D<2Mz^S$. At the marked vertex both the debt and slope are one. Multiplication by an odd sibling multiplies both by its positive value. An ancestor step with multiplier $m=C_s z^{k_s}\ge2$ multiplies the slope by $m$ and changes the debt $D_0$ to $mD_0+1$. The old debt is integral and at most twice the old slope minus one, proving the strict bound at the next step. Debts stay odd.

Since $S+k_p\le g$, the two evaluations imply $z^{S+k_p}\mid 2D+1$. The quotient is positive and is $3\bmod4$, since $D$ is odd and $z\equiv1\pmod4$. Therefore $3z^{S+k_p}\le2D+1<4Mz^S$. Every actual sibling value is at most the product of the local coefficients in its subtree times $z$ to the total supply there; this follows by induction using the subtraction of one in every row. The sibling subtrees are disjoint and contain exactly the incomparable vertices. Hence $M\le (L/L_p)z^{I_p}$. This proves the first inequality. If $k_p\ge I_p+2$, it would give $6z^2<4L\le4z^2$. Finally $I_p+k_p\le g-2$ and $k_p\le I_p+1$ yield $2k_p\le g-1$.

## Two multiple donors and the cost of singlets

Let $s$ be the number of donors in $T$ with $k_p=1$ and let $M_2=\sum_{p\in T,\ k_p\ge2}k_p$. Then $s+M_2=g-2$. As $z>608$, none of the seven compulsory simple primes is a donor. The [binary ledger](FermatShallowLedger.lean) gives cost $v_2(p+1)\ge2$ at each singlet, and
$$
31+\sum_{p\text{ simple},\ p\notin\{3,5,7,19,31,223,607\}}v_2(p+1)\le a .
$$
Indeed the seven rows have respective valuations $2,1,3,2,5,5,5$, totaling 23. The repeated rows at $R,w,z$ cost at least $7,1,1$; the first uses that the exponent of $3967$ is odd and $128\mid3968$. The total two-adic budget is $a+1$. This proves the reserve $23+7+1+1-1=31$. In particular $2s+31\le a$, even when there are arbitrarily large individual $k_p$. Thus
$$
2g+27\le a+2M_2 .
$$
Since $a\le g$, at least one multiple donor exists. For every such donor $p$, the preceding upper bound $2k_p\le g-1$ gives
$$
2(M_2-k_p)\ge g-a+28\ge28.
$$
After removing any one multiple donor, at least 14 units of supply remain at other multiple donors. Thus at least two distinct multiple donors occur. Also **every multiple donor has a positive incomparable donor**, by $k_p\le1+I_p$. Consequently no actual forest in this branch can concentrate all its positive donors on one ancestry chain. The incomparable donor guaranteed for a specified multiple donor could be a singlet.

## Simultaneous substitution for every odd repeated base

Now let $b$ be any odd repeated prime of a unitary-perfect candidate, $v=v_b(n)$ and $N=1+b^v$. Form the forest rooted at the **simple** odd factors of $N$, taking all simple children at every subsequent row. Other repeated primes may divide $N$. For each simple vertex write $j_p=v_b(p+1)$. Let $F$ be any nonempty subset of its positive donors, and put $K=\sum_{p\in F}j_p$ and $m=\min_{p\in F}j_p$.

**Theorem.** $K+m\le v$. If the forest has $t$ positive donors in total and $H_b=v-\sum j_p$ copies of $b$ arise from elsewhere, then
$$
v\le 2^t H_b,\qquad 2^t\le b^{H_b},\qquad v\le H_b b^{H_b}.
$$

First take the entire forest and the repeated root row. In the product of the normalized unitary factors for these rows, all simple prime factors cancel. The result is $2^B b^{-H_b}U$, with $U$ a positive odd integer supported on the other repeated bases. Here $B$ is the total binary valuation in those shifted rows. This subproduct is at most two and $B\ge t+1$. Thus $2^t\le b^{H_b}$. If $F$ is nonempty, $H_b\ge1$ and $K<v$.

Let $T_0$ be the topmost vertices of $F$, those having no strict ancestor in $F$. Replace each of these vertices by $-1$ in the actual expression for $N$; denote the resulting integer by $N'$. The unchanged cofactor of the simple root product in $N$ is even. Thus $N'$ is even and $N'\equiv N\equiv1\pmod{b^m}$.

At an expanded vertex keep just the children whose subtrees meet $T_0$ and absorb the other prime factors into its even coefficient $c\ge2$. For the old and new values $p,p'$ and their active children $x_i,x_i'$, the contraction
$$
\frac{|p'|+1}{p-1}\le\prod_i\frac{|x_i'|+1}{x_i-1}
$$
holds. Indeed write $X=\prod_i x_i$, $U'=\prod_i |x_i'|$. The difference between $(cX-2)(U'+1)$ and $(cU'+2)(X-1)$ equals $(c-2)(X+U')\ge0$. The nonempty product inequalities $\prod_i(x_i-1)\le X-1$ and $\prod_i(|x_i'|+1)\ge U'+1$, and $|p'|+1\le cU'+2$, finish the estimate. At the roots this gives
$$
|N'|\le N\prod_{Q\in T_0}\frac{2}{Q-1},
$$
since $|p'|/p\le (|p'|+1)/(p-1)$.

For each $Q\in T_0$ let $s_Q$ be the total $b$-supply in its complete simple subtree and $B_Q$ the total binary valuation there. Cancellation within this subtree gives
$$
Q\prod_{p\ \mathrm{in\ subtree}}(1+1/p)=2^{B_Q} b^{s_Q} U_Q,\qquad U_Q\ge1.
$$
Since the simple product is at most two, $B_Q\ge2$ implies $(Q-1)/2\ge b^{s_Q}$, using oddness of $Q$. Every nonleaf has $B_Q\ge2$. For a leaf, the same conclusion holds unless $Q=2b^{s_Q}-1$. In that exceptional case $(Q-1)/2=b^{s_Q}(1-b^{-s_Q})$. The exceptional positive $s_Q$ are distinct because the primes $Q$ are distinct. For a finite set $E$ of such exponents,
$$
\prod_{j\in E}(1-b^{-j})\ge1-\sum_{j\in E} b^{-j}>\tfrac12
$$
for every odd $b\ge3$, using finiteness even when $b=3$. Since the chosen subtrees are disjoint and cover $F$, $\sum s_Q\ge K$. Therefore $|N'|<2(1+b^v)b^{-K}$.

Now $1-N'$ is a nonzero multiple of $b^m$ by parity. Consequently $b^{K+m}\le b^K(1+|N'|)<b^K+2+2b^v\le3b^v$, where $K<v$. If $K+m\ge v+1$, then $b^{K+m}\ge b^{v+1}\ge3b^v$, a contradiction.

Finally sort the positive supplies in decreasing order $k_1,\ldots,k_t$, and write $W_i=v-\sum_{h=1}^ik_h$. Applying the theorem to the first $i$ vertices gives $k_i\le W_i$, and $W_{i-1}=W_i+k_i\le2W_i$. Thus $v=W_0\le2^tW_t=2^t H_b$. This also holds directly if $t=0$. Combined with the earlier upper bound on $2^t$, this yields the last assertion.

For the Fermat seed in exterior weight two we obtain
$$
a\le g\le2^{t+1}.
$$
The 31-unit reserve also gives $t\le a-31$, because each positive donor costs at least one. In particular $g\le2^{a-30}<z$. These estimates give a uniform bound in every subfamily with a fixed upper bound on $t$. An increasing number of donors, including incomparable ones, can still meet them.

## Verification scope

These are paper proofs. Earlier pinned Lean 4.33.1 checks in this work established the candidate marked-vertex inequality in terms of the total degree of its sibling subtrees, the multiple-donor residual bound and the existence of two distinct multiple donors. The archived [binary ledger](FermatShallowLedger.lean), [seed exponent theorem](FermatPrimeSeedGrowth.lean) and [forest traversal](SeedForestActual.lean) give public inputs. The simultaneous cut for arbitrary selected vertices, including the packing of the complete marked subtrees, is a paper argument here. The unconditional uniform bound across all H2 candidates remains open.
