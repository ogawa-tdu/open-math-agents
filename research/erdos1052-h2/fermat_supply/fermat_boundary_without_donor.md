# A boundary still large after removing the smallest donor's children

Use the Fermat part of H2, with $z=2^a+1$ prime, three repeated odd primes $R,w,z$, and exterior $z$-supply $H=2$. We assume the candidate identities and the classified finite list for $w$. No bound on $g/a$, the number of donors, or the number of direct roots is assumed. All the conclusions below are paper proofs.

Let $p_*$ be the smallest positive donor in the simple forest rooted at the simple odd prime divisors of $z^g+1$. The donor-prefix theorem gives $v_z(p_*+1)=1$. Retain every positive donor and its simple ancestors. Its boundary consists of the roots of the maximal discarded subtrees, including any discarded direct roots. They are distinct and each discarded subtree contains no donor. Fix any finite set $T$ containing $2,R,w$, choosing it to include all possible $w$ if the branch varies. Write $U$ for the product of the boundary primes outside $T$, and $V_*$ for the product of those outside $T$ which are simple children of $p_*$. Along any such H2 sequence with $a\longrightarrow\infty$,
$$
 \liminf\frac{\log_2 U-\log_2 p_*}{a}\ge0,\qquad
 \liminf\frac{\log_2(U/V_*)}{a}\ge1.
$$
In particular if all the boundary primes outside a fixed $T$ are supplied by the smallest donor, then this subfamily has bounded $a$. Also bounded is any subfamily for which $\log_2(U/V_*)\le(1-\eta)a$ for all sufficiently large $a$ and some fixed $\eta>0$. The second inequality still permits the entire remaining product to come from one other location.

## Retain the middle term of the binary expansion

For the first cut let $m\ge1$ be its number of retained vertices, $L$ its retained even cofactor times its boundary product, and $B=v_2(L)$. The exact cancellation from [the donor-prefix proof](../global_synthesis/fermat_donor_prefix.md) gives
$$
 L=(z^2+z^{2-g})\prod_{p\ {\rm retained}}(1+1/p),\qquad m+1\le B\le a .
$$
All odd prime factors of $L$ outside $T$ give exactly $U$. The least retained vertex is $p_*$. Since $p_*\ge 2z-1$, $m\le a$ and $g>2$ for the unbounded branch,
$$
0<L-z^2 < 1+\frac{m(z^2+1)}{p_*-m}.
$$
Furthermore $p_*<2z^2-1$ by the donor-prefix theorem. Thus $D=L-z^2+1$ is positive and $D\ll a z^2/p_*$. It is divisible by $2^B$ since $z^2-1=2^{2a}+2^{a+1}$. We use the exact positive sum
$$
 \frac L{2^B}=2^{2a-B}+2^{a+1-B}+\frac D{2^B}.
$$
All four signed coordinates are integers, their gcd is one because the left side is odd and the leading right term is a power of two, and no proper nonempty subsum vanishes. The latter uses that the left side equals the sum of strictly positive terms. Their maximum is at least $2^{2a-B}\ge2^a$.

For a finite set of primes $T$ let the outside-$T$ part of a positive integer be the product of its full prime powers at primes outside $T$. By Evertse's Corollary 1, for every fixed $0<\epsilon<1$, every sufficiently large primitive nondegenerate zero sum of four rational integers has product of the outside-$T$ parts of the absolute coordinates greater than the height to the power $1-\epsilon$. Here the height is the maximum absolute coordinate. This follows by rearranging condition (12) with $c=1$ and $d=1-\epsilon$. In our tuple that product is at most $U D/2^B$. Consequently
$$
 \log_2 U \ge (1-\epsilon)(2a-B)-\log_2(D/2^B)
 \ge \log_2 p_*-2\epsilon a-O(\log a).
$$
Letting $\epsilon\downarrow0$ proves the first estimate. The disjoint prime factors in $V_*$ all divide $(p_*+1)/z$, since the smallest donor has label one and all its children are discarded. It follows that $\log_2(U/V_*)\ge\log_2 z-2\epsilon a-O(\log a)$, proving the second. [J.-H. Evertse, *On sums of S-units and linear recurrences*, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)

## What must be supplied to the remaining subtrees

At the original cut, take all maximal donor-free subtrees whose roots are not children of $p_*$. Select these subtrees by their location, regardless of whether their root lies in the fixed finite prime set $T$. Write $B_{\rm rem},I_{\rm rem},J_{\rm rem}$ for the sums of the $2,R,w$ valuations of $q+1$ over these subtrees. Cancelling all their simple children gives
$$
 U/V_*\ \le\ \prod_{\rm remaining\ roots}r
 =\frac{2^{B_{\rm rem}}R^{I_{\rm rem}}w^{J_{\rm rem}}}
         {\prod_{\rm remaining\ vertices}(1+1/q)}
 \ \le\ 2^{B_{\rm rem}}R^{I_{\rm rem}}w^{J_{\rm rem}} .
$$
In particular every escaping sequence must satisfy
$$
 I_{\rm rem}\log_2 R+J_{\rm rem}\log_2 w
 \ \ge\ a-B_{\rm rem}-o(a).
$$
If the $N$ actual donors have bounded maximum label $K$, then $N\ge(g-2)/K$. They lie outside these subtrees and each consumes at least one binary unit. Thus $B_{\rm rem}\le a+1-N$. In the regular Fermat case $a\mid g$, so these specific remaining subtrees must consume at least $a/K-o(a)$ bits of repeated-odd input. This holds independently of the expenditures in the subtree of the smallest donor, the active skeleton, and other forests. In particular there is no unbounded regular subfamily with bounded maximum donor label and sublinear repeated-odd logarithmic input to these specific subtrees. The total binary budget gives no upper bound on that input in the unrestricted branch.

## Every fixed donor index

Order positive donors by their primes $p_1<p_2<\cdots$, and fix an index $i$. Use the existing ancestor-closed suffix cut that retains all $p_j$ with $j\ge i$ and their ancestors. Write $k_j=v_z(p_j+1)$ and $t=2+\sum_{j<i}k_j$. Its boundary, product $U_i$ outside $T$, and even prefactor $L_i$ are specific to this suffix. Its smallest retained vertex is $p_i$. All simple children of $p_i$ are in this boundary. Let $V_i$ be the product of its children outside $T$. Then for sequences on which $p_i$ exists,
$$
 \liminf\frac{\log_2 U_i-\log_2 p_i}{a}\ge0,\qquad
 \liminf\left(\frac{\log_2(U_i/V_i)}a-k_i\right)\ge0.
$$

Indeed $k_j\le1+\sum_{\ell<j}k_\ell$ by the elementary ordered cut, so $t\le1+2^{i-1}$. Thus $t$ ranges over a fixed finite set (and $t<g$). With $B=v_2(L_i)\le a$, the same bound $0<D_i=L_i-z^t+1\ll_i a z^t/p_i$ follows from $p_i<2z^t-1$. Now
$$
 \frac{L_i}{2^B}=\sum_{s=1}^{t}\binom{t}{s}2^{as-B}
                         +\frac{D_i}{2^B}.
$$
Again the signed tuple is primitive by the odd $L_i/2^B$ and the leading pure power of two. It is nondegenerate by positivity. The outside-$T$ parts of the binomial coefficients contribute at most a fixed constant depending on $i$. The finitely many possible lengths admit a common exceptional height bound in Evertse's corollary. This yields
$$
 \log_2 U_i \ge \log_2 p_i-\epsilon t a-O_i(\log a).
$$
Finally $V_i\mid(p_i+1)/z^{k_i}$, so the stated lower bound follows. For $i>1$ the boundary primes may be roots of deleted subtrees containing earlier donors. The inequalities at different indices therefore do not assert disjoint large products on the original boundary. The full H2 upper bound remains open.

## What the exterior tree contributes

In the subbranch $z\nmid w^f+1$, let $q$ be the exterior unit donor and let the path through its actual simple ancestors end at the row $b^v+1$ for $b\in\{R,w\}$. Here $v=v_b(n)$. Denote the other member of $\{R,w\}$ by $c$. Use the exact quotient product $A$ and affine error $J$ of the exterior path, including the whole cofactor of the direct ancestor in the root row. Thus
$$
 b^v+1+J=Az,\qquad 0\le J/A<2/s_0,\qquad s_0=(q+1)/z\ge4 .
$$
This gives $0<b^v-2^a A=A-J-1<A$, since the path has an even root cofactor and $s_0\ge4$. Let $\alpha=v_b(A)$ so $\alpha<v$ and put $Y=2^a A/b^\alpha$. Every odd simple prime in $A$ outside $T$ is a true boundary prime of this path in the $b$ forest, and occurs with multiplicity one. Let $V$ be their product. It is coprime to all the seed boundary primes above, by disjoint ownership in the two forests.

For any $0<\epsilon<1$, the same theorem on primitive triples gives eventually
$$
 V>2^a Y^{-\epsilon}.
$$
In fact $b^{v-\alpha}=Y+d$ for a positive integer $d<A/b^\alpha$. Since $b$ is odd and prime to $A/b^\alpha$, the terms are coprime and the signed triple is primitive and nondegenerate. Its outside parts are respectively $1,V,$ and at most $d$. The height exceeds $Y$, so $Vd>Y^{1-\epsilon}$. This argument includes no assumption that the terminal exponent $v$ is at most linear in $a$.

Consequently if $\log_2 Y=O(a)$ one necessarily has $\log_2 V\ge a-o(a)$. These are *another*, disjoint collection of genuine simple boundary primes, additional to those in the $z$ forest. On the other hand, for an unbounded sequence with $\log_2 V\le(1-\eta)a$ for a fixed $\eta>0$, one must have $\log_2 Y/a\to\infty$. Taking $T=\{2,b,c\}$ here, $z\nmid A$ because its entire exterior valuation is spent at the binary row and $q$. Also $v_2(A)\le a+1$ by distinctness of the path rows. Since $A/b^\alpha=2^{v_2(A)}c^{v_c(A)}V$, we obtain $v_c(A)/a\to\infty$.

Such growth requires large transfers in *both directions* between different fixed-base trees. Let $s_{ij}$ count the total $j$-valuation of the shifted root and all simple rows in the $i$-forest, for $i,j\in\{b,c,z\}$. The coefficient decomposition gives $s_{bc}\ge v_c(A)$. Total column counts give $v-s_{bb}=s_{cb}+s_{zb}$, since the binary row supplies only $z$. In the $b$ tree the exact row quotient gives
$$
 1<(1+b^{-v})\prod_{p\in T_b}(1+1/p)
   =\frac{2^{s_{b2}}c^{s_{bc}}z^{s_{bz}}}{b^{s_{cb}+s_{zb}}}<2.
$$
Here $s_{b2}\le a+1$, $s_{bz}=1$ and $s_{zb}\log_2 b=O(a)$ by the total seed-tree cancellation at exterior weight two. Hence $s_{cb}\log_2 b=s_{bc}\log_2 c+O(a)$. A fixed exponential saving from $2^a$ in $V$ would therefore force both $s_{bc}/a\to\infty$ and $s_{cb}/a\to\infty$. This is an alternative for an unbounded sequence, not an upper bound for either flow. The direct subbranch $z\mid w^f+1$ is not used in this exterior-path argument.
