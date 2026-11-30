# In the quadratic-nonresidue case a single simple row must return a large power of w

**結果の要約。** 正則な直接供給の枝で、$w$ が法 $z$ の平方非剰余なら、$a$ が無界になるには原始層の部分木から $3967$ に渡る指数の総量 $I$ が $a$ より速く増えなければならない。逆方向では、$3967$ の木に $v_w(q+1)/a$ が無限大に向かう単純素数 $q$ が一つ必要になる。$e=v_{3967}(n)\le C a$ である部分族は排除できる。主定理 (1) とその漸近的帰結は紙上証明である。素因数の木から得る整数不等式は以下の Lean 定理で検証した。

Work under the classified large regular Fermat hypotheses for H2. Write $R=3967$, $e=v_R(n)$ odd, $w$ in the finite moving-base list, $f=v_w(n)$, $z=2^a+1$ prime, and $g=v_z(n)\ge a$. All remaining odd primes dividing $n$ are simple. We assume exterior seed supply $H=2$ and direct supply $z\mid w^f+1$. Let $D=2^{v_2(f)}$. The [direct-layer argument](fermat_direct_donor_layer.md) gives $w^D+1=2zQ$ with $Q$ a product of distinct simple roots of the $w$ forest. Denote by $\mathcal P$ the entire forest below these roots, including the roots themselves. Put
$$
 I=\sum_{p\in\mathcal P}v_R(p+1),\qquad m_R=\#\{\text{simple vertices in the }R\text{ forest}\}.
$$

**Paper theorem.** If $w$ is a quadratic nonresidue modulo $z$, then every such candidate satisfies
$$
 3a+5+I\log_2 R \ \ge\ 32(g-1)\,2^{m_R}\log_2 w. \tag{1}
$$
On every sequence in this case with $a\to\infty$ we have $I/a\to\infty$. Moreover some actual simple prime $q$ in the $R$ forest satisfies $v_w(q+1)/a\to\infty$ when a maximizer is chosen on each candidate. In particular the subfamily $e\le C a$ has bounded $a$ for every fixed $C$, since $I\le e$. The exponent $f$ may have any odd part. The nonresidue hypothesis is essential to the stated proof of (1).

The [candidate-level Lean proof](../H2SeedSpan.lean) verifies a quantitative variant directly from the classified hypotheses, including construction of the primitive layer and the shared valuation budgets. With $u$ the number of unmarked primitive-forest rows it gives
$$
  13\,2^{21+u+m_R}g+30\le 3a+12I.
$$
In particular $I>2{,}000{,}000a$ throughout the regular direct nonresidue branch. The formal seed-size bound $g\le 4\cdot2^{m_z}$ uses contraction of the same forest at $1$ and the polynomial gap lemma. The asymptotic divergence and the localization to a single reverse row later in this note retain their paper-proof status.

### The polynomial for a real forest

Let $k$ count the vertices of $\mathcal P$ at which $w\mid p+1$, let $m=\#\mathcal P$, and put $B=\sum_{p\in\mathcal P}v_2(p+1)$. Both $m$ and $B$ are at most $a+1$. No simple row in this forest supplies $z$, as both exterior copies have already been spent. Each row has the form
$$
 p=2^{b_p} R^{i_p} w^{j_p}\prod_{\rm children}q-1.
$$
Replace $w^{j_p}$ by $X^{j_p}$ everywhere. Starting from the leaves, substitute each actual row into the product of the roots, and multiply by $2z$. The resulting integral polynomial $F$ has $F(w)=w^D+1$ and every coefficient is divisible by $2z$. Every labeled monomial uses a subset of the $k$ positive exponents $j_p$ exactly once each, by unique ownership. Thus its possible degrees belong to at most $2^k$ subset sums, including zero. Its coefficient norm satisfies
$$
 \|F\|_1\le 2z\,2^{m+B}R^I .
$$
Indeed the positive coefficient multiplying the child polynomials is $2^{b_p}R^{i_p}$ after removal of the indicated power of $X$. Taking coefficient norms, multiplication is submultiplicative and subtracting one costs at most a factor of two for the inductive bound at that vertex.

Sort the distinct possible degrees strictly below $D$, including zero, and append $D$. For each successive pair $u<v$, the integer $1-F_{\le u}(w)$ is nonzero by parity and divisible by $w^v$ by the evaluation identity. Its magnitude is at most $w^u(1+\|F\|_1)$. Summing these at most $2^k$ gap bounds yields the elementary upper estimate
$$
 D\log_2 w\le 2^k(3a+5+I\log_2 R). \tag{2}
$$
This step is also valid when $w$ is a quadratic residue.

The [Lean theorem `roots_valuation_bound`](../H2ForestExponentGap.lean) proves the integer estimate
$w^D\le (1+2z\,2^{m+B}R^I)^{2^k}$ from the displayed row factorizations, decreasing child labels, and $2z\prod_{p\in\mathcal Q}p=w^D+1$.
All four counts $m,B,I,k$ use the same list of visited rows. A repeated visit counts again. The theorem does not assume squarefreeness, primality or a residue class.
Identifying these occurrence counts with distinct primes and bounding their totals for the H2 candidate are separate arithmetic steps in the paper proof.
The [signed polynomial lemma](../H2ExponentGap.lean) also allows the right side of the evaluation identity to have an odd multiplier $M$.


### The same binary units cannot pay for all three forests

Let $d$ denote the number of positive seed donors in the $z$ forest. The [ordered donor bound](../global_synthesis/fermat_donor_prefix.md) gives $k_i\le 1+\sum_{j<i}k_j$ for their positive seed labels. Their sum is $g-2$, so induction gives $2^d\ge g-1$. The $k$ marked vertices above, the $d$ donors, and all $m_R$ simple vertices of the $R$ forest are disjoint. Each costs at least one binary unit. Also $v_2(R^e+1)=v_2(3968)=7$ because $e$ is odd; this cost is at the repeated row itself. The global budget from the product of all shifts is $a+1$. Consequently $k+d+m_R+7\le a+1$.

The group modulo $z$ is cyclic of order $2^a$. A quadratic nonresidue has full order $2^a$, while $w^f=-1\bmod z$ gives order $2D$. Thus $D=2^{a-1}$. Substitution into (2) proves (1).

### From a linear bound to a contradiction

Suppose along an escaping subsequence that $I\le C a$. Then (1) and $g\ge a$ bound $m_R$. Pass to a fixed $w$ from the finite list. The initial repeated cofactor in $R^e+1$ and all simple row multipliers of the $R$ forest are supported on $T=\{2,R,w\}$; the direct exterior assumption excludes $z$ throughout this forest. Expanding all its rows expresses $R^e+1$ as a sum of at most $2^{m_R}$ signed $T$-units, each even since the initial cofactor is even. In the resulting integer zero sum, a minimal zero subsum containing $1$ must contain $R^e$ by parity. It has bounded length, fixed support, and no proper zero subsum. The finiteness theorem for nondegenerate $S$-unit relations bounds its coordinates after normalization by the coordinate $1$. Hence $e$ is bounded. So $I\le e$ is bounded as well.

Now divide (1) by $a$. Its left side tends to $3$, whereas the right side has lower limit at least $32\log_2 w>3$. This contradiction proves $I/a\to\infty$. The sole ineffective step is the fixed-support unit-equation theorem. [J.-H. Evertse, Theorem 1, pp. 226–227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)

### Locating the return in one actual simple row

Let $s_{xy}$ be the total $y$-valuation in the repeated $x$ row and its simple forest. Put $J_R=s_{Rw}$. In the $z$ forest telescoping gives $2^{s_{z2}}R^{s_{zR}}w^{s_{zw}}/z^2\le2$, so $s_{zw}\log_2w=O(a)$. In the $w$ forest the corresponding quotient is $2^{s_{w2}}R^{s_{wR}}z/w^{J_R+s_{zw}}$ and lies between one and two. Here $s_{w2}\le a+1$ and $s_{wR}\ge I$. Consequently
$$
 J_R\log_2w=s_{wR}\log_2 R+O(a),\qquad J_R\gg I .
$$

One must account for the $R^e+1$ row before assigning that valuation to simple primes. Apply the same polynomial gap argument to $R^e+1$ in the $R$ forest, marking its $R$ powers, keeping the even initial cofactor, and retaining all its $w$ powers as constants. It gives
$$
 e\log_2 R\le 2^{m_R}\bigl(m_R+1+(a+1)+J_R\log_2 w\bigr).
$$
In particular $\log e=O(a+\log(2+J_R))=o(J_R)$. For $t=\operatorname{ord}_w(R)$, if $w\mid R^e+1$ then $t\mid2e$ and the odd-prime lifting formula applied to $R^{2e}-1$ gives $v_w(R^e+1)\le v_w(R^t-1)+\log_w(2e)=o(J_R)$. For a fixed base this first term is constant, and the available bases form a finite list.

Thus the simple rows of this forest carry $(1-o(1))J_R$ units of $w$. On the other hand (1) gives $m_R=O(1+\log(1+I/a))$. Some simple $q$ therefore satisfies
$$
 \frac{v_w(q+1)}{a}\gg
 \frac{I/a}{1+\log(1+I/a)}\longrightarrow\infty .
$$
In particular $q>z^K$ eventually for each fixed $K$. This witness lives in a different forest from the large primitive roots of the $w$ row. An upper bound on that reverse row, the residue case, and a uniform bound for all of H2 remain open.

### Finite arithmetic for the nonresidue condition

For a prime $z=2^{2^t}+1$ and an odd prime $w<z$, quadratic reciprocity gives $(w/z)=(z/w)$ since $z$ is $1$ modulo four. The following exact computation counts the classes of $t$ from $16$ onward that have symbol $-1$. It detects the hypothesis on prospective prime seeds and does not assert their primality or the existence of any H2 candidates.

| $w$ | Period used | Nonresidue classes |
| ---: | ---: | ---: |
| 15391 | 108 | 46 |
| 15619 | 612 | 270 |
| 16651 | 180 | 86 |
| 17029 | 210 | 120 |
| 17839 | 990 | 502 |
| 18121 | 60 | 8 |

```python
for w in (15391, 15619, 16651, 17029, 17839, 18121):
    start = pow(2, 16, w - 1)
    residue = start
    period = hits = 0
    while True:
        z_mod_w = (pow(2, residue, w) + 1) % w
        hits += pow(z_mod_w, (w - 1) // 2, w) == w - 1
        residue = 2 * residue % (w - 1)
        period += 1
        if residue == start:
            break
    print(w, period, hits)
```

The initial multiple $2^{16}$ vanishes modulo the power-of-two part of each $w-1$, and doubling permutes the residues modulo its odd part. Thus the loop returns to its starting residue and checks a whole period. This table is an external finite computation; the theorem does not rely on the table.


### An effective upper bound for a single forward row

In the same nonresidue branch take $a\ge128$, $2^{13}<w<2^{15}$, and any primitive-forest vertex $p$. Put $L=e-v_R(p+1)$. Then
$$
 L>8a,\qquad L>17a\ \text{if }w\nmid R^e+1 .
$$
This is elementary. It gives an upper bound on what one forward row can consume even when $e$ is arbitrarily large.

In the primitive-forest polynomial mark the entire $R^{v_R(p+1)}$ at this one vertex by a second variable $Y$. Keep every $w$ power as a power of $X$. Unique ownership yields $F(X,Y)=A(X)Y+C(X)$, with $\|A\|_1+\|C\|_1\le 2z\,2^{m+B}R^{I'}$, where $I'=I-v_R(p+1)$. All coefficients of $A,C$ are even. In the disjoint $R$ forest represent $R^e+1=G(w)$ by retaining the $w$ powers, including any $w$ power in the initial row. Let $B_R=s_{R2}$ and $I_R=s_{RR}$. Then $\|G\|_1\le 2^{m_R+B_R}R^{I_R}$. The two sets of shifted rows are disjoint, and $I'+I_R\le L$, $m+m_R\le a+1$, $B+B_R\le a+1$.

Clear the single denominator $R^L$ and substitute the actual reverse forest. The polynomial
$$
 H(X)=A(X)(G(X)-1)+R^L C(X)
$$
has only even coefficients and satisfies $H(w)=R^L(w^D+1)$. The preceding norms give
$$
 \log_2(R^L+\|H\|_1)\le 3a+8+2L\log_2 R.
$$
Indeed $\|H\|_1\le(\|A\|_1+\|C\|_1)\max(1+\|G\|_1,R^L)$, and one may bound the maximum by twice the product of $R^L$ and the bound for $\|G\|_1$.

Let $k'$ count simple $w$-supplying vertices of the $R$ forest, and let $\delta$ be one if $w\mid R^e+1$ and zero otherwise. The possible degrees of $H$ are included in the subset sums of at most $k+k'+\delta$ exponents. The initial $R$ row is the reason for the extra $\delta$. For each degree gap $u<v\le D$, the odd integer $R^L-H_{\le u}(w)$ is nonzero and divisible by $w^v$. As before,
$$
 D\log_2w\le 2^{k+k'+\delta}(3a+8+2L\log_2R).
$$
Now $k+k'+d+7\le a+1$. With $D=2^{a-1}$ and $2^d\ge g-1$ this gives
$$
 3a+8+2L\log_2R\ge 2^{5-\delta}(g-1)\log_2w .
$$
Use $g\ge a$, $\log_2w>13$, $\log_2R<12$. For $a\ge128$, $16\cdot13(a-1)-3a-8>192a$ and $32\cdot13(a-1)-3a-8>408a$. Division gives the two stated bounds. No finite search or unit-equation theorem is needed for this single-row exclusion.
