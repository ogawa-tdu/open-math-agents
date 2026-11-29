# In the quadratic-nonresidue case a single simple row must return a large power of w

**結果の要約。** 正則な直接供給の枝で、$w$ が法 $z$ の平方非剰余なら、$a$ が無界になるには原始層の部分木から $3967$ に渡る指数の総量 $I$ が $a$ より速く増えなければならない。逆方向では、$3967$ の木に $v_w(q+1)/a$ が無限大に向かう単純素数 $q$ が一つ必要になる。$e=v_{3967}(n)\le C a$ である部分族は排除できる。以下は紙上証明である。

Work under the classified large regular Fermat hypotheses for H2. Write $R=3967$, $e=v_R(n)$ odd, $w$ in the finite moving-base list, $f=v_w(n)$, $z=2^a+1$ prime, and $g=v_z(n)\ge a$. All remaining odd primes dividing $n$ are simple. We assume exterior seed supply $H=2$ and direct supply $z\mid w^f+1$. Let $D=2^{v_2(f)}$. The [direct-layer argument](fermat_direct_donor_layer.md) gives $w^D+1=2zQ$ with $Q$ a product of distinct simple roots of the $w$ forest. Denote by $\mathcal P$ the entire forest below these roots, including the roots themselves. Put
$$
 I=\sum_{p\in\mathcal P}v_R(p+1),\qquad m_R=\#\{\text{simple vertices in the }R\text{ forest}\}.
$$

**Paper theorem.** If $w$ is a quadratic nonresidue modulo $z$, then every such candidate satisfies
$$
 3a+5+I\log_2 R \ \ge\ 32(g-1)\,2^{m_R}\log_2 w. \tag{1}
$$
On every sequence in this case with $a\to\infty$ we have $I/a\to\infty$. Moreover some actual simple prime $q$ in the $R$ forest satisfies $v_w(q+1)/a\to\infty$ when a maximizer is chosen on each candidate. In particular the subfamily $e\le C a$ has bounded $a$ for every fixed $C$, since $I\le e$. The exponent $f$ may have any odd part. The nonresidue hypothesis is essential to the stated proof of (1).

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
