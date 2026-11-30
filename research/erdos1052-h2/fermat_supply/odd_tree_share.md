# First-order obstruction for trees containing a unit donor

Use the large classified Fermat-seed branch of H2. Take the prime $z=2^a+1$, $a=2^t\ge 65536$, exterior supply $H=2$, and $g=v_z(n)$. Assume $k_p=v_z(p+1)\le2$ at every simple vertex of the seed forest. This condition concerns the seed forest only. A **unit donor** has $k_p=1$. Write $N_1$ for their number, and $J$ for the sum of **all** labels in direct-root trees that contain a unit donor. Double donors in those trees count twice in $J$. Logs have base two.

**Paper theorem.** For every such candidate $g=a$. For $a\to\infty$,
$$
  3J \ \ge\ a+6N_1+2\log D_{\rm dir}-O(a^{3/4}\log a),                 \tag{1}
$$
where $D_{\rm dir}$ is the product of direct roots with no donors in their trees (empty product one). In particular $\liminf J/a\ge 1/3$ with no hypothesis on the side branches. Effectively $J>a/4$ if $a\ge 2^{52}$, and $J>8a/25$ if $a\ge2^{64}$.

For the side boundary $D_{\rm side}$ and minimum-donor quotient $s_*=(p_*+1)/z$ of the [preceding cut](boundary_before_first_donor.md), every escaping sequence satisfies
$$
  2\log(D_{\rm side}/s_*)+3J\ \ge\ 2a+9N_1-o(a).                     \tag{2}
$$
Thus if $\limsup\log(D_{\rm side}/s_*)/a\le0$, at least two thirds of the supply asymptotically belongs to trees containing a unit donor. The proof of (1) is elementary given the candidate classification and the [seed resultant estimate](../SeedRootSupply.md). Only (2) uses the previous Evertse estimate.

## Counting the coefficients of the actual forest

The root row is $2\prod_P P=z^g+1$, with all odd direct roots simple. The actual row at $p$ is $p+1=c_p z^{k_p}\prod q$ over its simple children, with $c_p=2^{b_p}3967^{i_p}w^{j_p}$ and $b_p\ge1$. The seed row and its simple rows cost at most $a$ binary units, and a unit donor costs at least two. There is at least one unit donor by the [topmost donor lemma](../SeedAntichainParity.md). Since $a\mid g$, the bound $g-2=\sum k_p\le 2(a-1)-1$ implies $g=a$. Define the mandatory costs of the donors in the whole forest and in the unit-bearing trees by
$$
 B=(a-2+3N_1)/2,\qquad B_o=(J+3N_1)/2 .
$$
These count precisely one binary unit for each double donor and two for each unit donor. In particular $B\le a$.

Let $C=\prod_p c_p$ over simple vertices only. The [full seed bound](../SeedRootSupply.md) gives $C<2^{2a}$. In a forest with $L$ leaves there are at most $Q=(a+1)^L$ ancestor-closed subsets: record the length of the selected initial segment of each root-to-leaf path. Every vertex lies on such a path, and each length has at most $a+1$ choices. This is also an upper bound in any union of entire direct trees. For a leaf the shift equals $2^b3967^i w^j z^k$ with $k\in\{0,1,2\}$. Different leaves give different quadruples. The sum of $b+i+j$ over all leaves is less than $2a$, since it is at most $\log C$. With $m=\lceil a^{1/4}\rceil$ at most $3(m+1)^3$ leaves have $b+i+j\le m$ and fewer than $2a/m$ have larger cost. Hence $L\le 7a^{3/4}$ for $a\ge 2^{16}$, using $m+1\le (9/8)a^{1/4}$.

Form $V_p(X)=c_p X^{k_p}\prod V_q(X)-1$. In the product for any collection of direct roots each expansion term chooses an ancestor-closed set of rows where the multiplicative term is selected. Rows stopped at the boundary contribute a sign. The weight is the product of the selected cofactors and its degree is the sum of the selected labels. This counts terms before any cancellations. Write
$$
 F(X)=2 E(X)O(X),\qquad F(z)=1+z^a,
$$
assigning all trees with a unit donor to $O$, and all remaining trees to $E$. Write $C_o$ for the cofactor product in $O$. The polynomial $E$ has only even degrees. Write $e=E(0),\ o=O(0),\ d=[X]O$. Every root polynomial is odd at zero and has even nonconstant coefficients, so $o$ is odd and $d$ even. Each degree-zero term omits every donor. A degree-one term selects exactly one unit donor and omits all other donors. Consequently
$$
 |F(0)|\le 2QC\,2^{-B},\qquad |o|\le Q C_o\,2^{-B_o},\qquad
 |d|\le 4Q C_o\,2^{-B_o}.
$$
The factor four restores only the two mandatory units on the selected donor, even if its actual cofactor is much larger.

## A nonzero carry eliminates the even-label factor

Set $h=(F(0)-1)/z$. It is an odd integer since $z$ is odd, $F(0)$ even and $F(z)\equiv1\bmod z$. As $C<2^{2a}$ and $B\le a$,
$$
 |h|\le3Q\,2^{a-B}.
$$
Now $2eo=1+zh$ and $2e(o+zd)\equiv 1\bmod z^2$, by evaluating the genuine root row to first order. Thus $h+2ed\equiv0\bmod z$. Multiplying by $o$ and using $2eo\equiv1\bmod z$ yields $ho+d\equiv0\bmod z$. This multiple is odd, so
$$
 z\le |ho+d|\le (|h|+4)Q C_o\,2^{-B_o}
             \le7Q^2\,2^{a-B} C_o\,2^{-B_o}.
$$
In particular $2^{B+B_o}<7Q^2 C_o$. This step uses no height assumption on any individual visible side prime. The signed divisibility and magnitude implication is kernel-checked in [H2FermatBoundaryGap.lean](../H2FermatBoundaryGap.lean), including its version starting with the two actual truncated evaluations.

In the donor-bearing trees in $E$, all labels are even. For a tree of total label $K_P$, the resultant inequality gives $a\log C_P\ge(2a-1)K_P$. Their labels sum to $a-2-J$. In every donor-free direct tree $P\le C_P$ by cancellation. Summing and using $\log C<2a$ gives $\log(C_oD_{\rm dir})<5+2J$. Together with $2^{B+B_o}<7Q^2 C_o$ this gives the explicit version
$$
 3J>a+6N_1+2\log D_{\rm dir}-18-4\log Q .
$$
For $a=2^t$, the error divided by $a$ is at most $18\,2^{-t}+28(t+1)2^{-t/4}$. This decreases for integer $t\ge52$, since $(t+2)/(t+1)\le54/53<2^{1/4}$. Its value is below $1/4$ at $t=52$ and below $1/25$ at $t=64$.

## Which unit-bearing trees are detected at first order?

One can retain only direct roots $P$ with $z\nmid [X]V_P(X)$ in the odd factor. Call their cofactor product $C_1$, their total label $J_1$, and the number of their unit donors $n_1$. These trees have a unit donor with no positive strict ancestor; if every such path met an earlier donor, no degree-one term could occur. The complementary forest may now have odd labels, but its linear coefficient is zero modulo $z$ by the product rule. Thus its value at $z$ still equals its constant term modulo $z^2$. The carry proof applies unchanged with mandatory cost $(J_1+3n_1)/2$ in the selected factor. In particular
$$
 \log C_1\ge (a-2+3N_1+J_1+3n_1)/2-O(a^{3/4}\log a).
$$
At least $a/2-o(a)$ bits of actual cofactor weight must therefore be in these specifically identifiable trees, even when $J$ is close to $a$. If none were selected, both the constant and linear congruences would force the nonzero odd carry $h$ to be divisible by $z$; the displayed cost rules out that possibility for sufficiently large $a$.

For the complementary donor-bearing trees use the resultant at $d=2$ on total label $a-2-J$ and at $d=1$ on total label $J-J_1$. Subtraction from $2a$ gives $\log(C_1D_{\rm dir})<5+J+J_1$. Hence
$$
 2J+J_1\ge a+3(N_1+n_1)+2\log D_{\rm dir}-O(a^{3/4}\log a).
$$
In particular, if the fraction $J/a$ tends to its lower limit $1/3$, then $J_1/a\to1/3$ as well, since $0\le J_1\le J$. At that endpoint almost all the label within the unit-bearing trees is already in trees whose linear coefficient survives modulo $z$.

## Charging side branches on the same candidate

Use the notation of the [before-first-donor cut](boundary_before_first_donor.md). Put $D_0=D_{\rm dir}D_{\rm side}$. In this paragraph $C_{\rm top}$ includes the seed factor 2 and the cofactors of the zero-label ancestors strictly before the first donor. At $X=0$ stop at the first donor and freeze every visible donor-free subtree at its actual root. Each remaining term in $F(0)$ has size at most $C_{\rm top}D_0$, with at most $Q$ choices. Hence $2^a\le |F(0)|\le Q C_{\rm top}D_0$. The lower bound follows because $F(0)-1$ is a nonzero multiple of $z$. The enlarged cut of the previous result has $M\ge C_{\rm top}2^B V_*$, where $V_*$ is the product of the children of $p_*$. The existing estimate $\log M+\log c_*\le a+o(a)$ and $c_*V_*=s_*$ now give
$$
 \log(D_0/s_*)\ge B-o(a).
$$
Here $\log Q=o(a)$ and $w$ can be fixed on a subsequence since its admissible list is finite. Subtract the upper bound on $\log D_{\rm dir}$ in (1) to obtain (2).

The remaining possibility includes a linear fraction of total label in the unit-bearing trees even with very few unit donors. Another immediate consequence is that some such direct root has $K_P\ge J/L$ and hence $P\ge z^{J/L}$ by the [actual tree contraction](../SeedRootSupply.md). Counting the unit donors alone does not bound $K_P$ in their trees.

## A version with unrestricted labels

Keep the regular Fermat seed and $H=2$ but drop the cap $k_p\le2$. Now $g$ need not equal $a$. Let $N$ be the total number of positive donors, and $J$ the sum of all labels in trees containing an odd label. For $N>0$ put $T=N[-\log(1-2^{-a/N})]$. Then
$$
 T+\log D_{\rm dir}<5+2aJ/g+\log(a+3).
$$
Thus along a family with $\liminf N/a\ge\kappa>0$,
$\liminf J/g\ge-(\kappa/2)\log(1-2^{-1/\kappa})>0$, regardless of the largest individual label.

To see the constant-term bound without counting leaves, use the disjoint paths in [the preceding cut](boundary_before_first_donor.md). Its proof gives $|F(0)|\le C_{\rm top}D_0\prod_j(2-2^{-\ell_j})$. Here $C_{\rm top}D_0\,2^N\le2C$ by disjointness of the donor rows and the visible donor-free subtrees. Jensen and $u+N\le a$ then give $|F(0)|\le 2C\,2^{-T}$, so $|h|\le3\,2^{a-T}$. In any direct subtree with cofactor product $C_P$, $|V_P(0)|\le C_P-1$. For a donor this follows from its constant term $-1$, and for a zero-label leaf from $c_p-1$. At a zero-label internal row use $c_p\prod(C_q-1)+1\le c_p\prod C_q-1$. Thus $|o|\le C_o$. By the product rule a linear term originates at a unit donor with all strict ancestors of label zero. For a specified such donor the derivative contribution follows its unique path, multiplying the cofactors on that path and the constant values of disjoint side trees and of the donor's children. Its size is at most $C_o$, so $|d|\le a C_o$. The same odd multiple gives $z\le(|h|+a)C_o\le(a+3)2^{a-T}C_o$ since $T\le N\le a$. Finally the $d=2$ resultant estimate on the even-label donor-bearing trees and $g\ge a$ give $\log(C_oD_{\rm dir})<5+2aJ/g$ exactly as before. This extension leaves open sparse donor sequences with unbounded individual labels.

**Verification.** The share and side-branch estimates above are paper results. The new Lean lemmas are `first_order_forest_carry` and `forest_evaluations_force_carry`. The [independent finite check](check_odd_tree_share.py) multiplies exact polynomials for ordered unary/binary trees through five vertices, checks two-root products through total size four, tests signed two-digit data, and verifies the numerical thresholds with rational arithmetic. These examples check the intermediate arithmetic only.
