# The distinct suppliers forced on the large regular Fermat branch

Consider an actual candidate of PR #55857 H2 in the regular mixed Fermat family. Write $R=3967$, $S=\{R,w,z\}$, $w\equiv1\pmod3$, $z=2^a+1\equiv2\pmod3$ prime, and $e=v_R(n), f=v_w(n), g=v_z(n)$. Suppose $a\ge65536$. The following is a paper comparison with a neighboring upstream branch. It uses the finite certificate for $8\mid f$. The verification status of that certificate is recorded in the accompanying checkpoint.

The origin H2 supplies the unitary-perfect, support, small-prime, gap, admissible-extension and weight hypotheses on the neighboring branch. It also supplies $R\in S$ and odd $e$. The extension condition with $N=S$ gives even $g$. Since $2^a+1$ is prime, $a$ is a power of two. In the stated range $8192\mid a$, so $64\mid a$, $a\bmod4096\ne2048$ and $a\bmod8192\ne4096$. These are the three additional exponent filters in the neighboring statement. Its lemma `force_both` gives $v_{7933}(n)=v_{8191}(n)=1$, using $a\ge20$ and the mixed witness $z$. [Origin H2](https://github.com/ogawa-tdu/open-math-agents/blob/414c4e3059fca924155d9146f7f0910b4590ba02/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.lean#L33) · [Neighboring hypotheses and forcing lemma](https://github.com/lefttosolve2/open-math-agents/blob/00d05c7837fa1091dec38ef064f86d7bf7224d05/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.lean#L1527)

The first upstream split forces all $R^e$ to be supplied by simple rows, including some simple $r\ge126943$ with $R\mid r+1$. The alternative needs a non-$R$ repeated prime congruent to $1\bmod3$ with odd exponent. The only possible base is $w$, whose exponent is even. The next split has four children. [First split](https://github.com/lefttosolve2/open-math-agents/blob/00d05c7837fa1091dec38ef064f86d7bf7224d05/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.lean#L1640) · [Four supplier cases](https://github.com/lefttosolve2/open-math-agents/blob/00d05c7837fa1091dec38ef064f86d7bf7224d05/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.lean#L235)

| Child | Supplier configuration and consequence |
|---|---|
| H1 | Distinct simple primes $p,q$ supply $7933,8191$, respectively. This case survives. |
| H2 | A common simple prime supplies both. The upstream proof gives $a\le64$, excluding this case in the stated range. [Proof with bound 64](https://github.com/lefttosolve2/open-math-agents/blob/00d05c7837fa1091dec38ef064f86d7bf7224d05/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H2.lean#L2223) |
| H3 | A non-$R$ repeated prime congruent to $1\bmod3$ supplies $8191$ with odd exponent. Even $f$ rules this out. |
| H4 | A non-$R$ repeated prime supplies $7933$ with exponent indivisible by four. For $w$, $8\mid f$. For $z$, the checked local Fermat seed theorem gives $a\mid g$, hence $4\mid g$. These exhaust the possible bases. [Seed theorem](FermatPrimeSeedGrowth.lean) |

Every candidate in this range thus has distinct simple suppliers $p,q$ with
$$
\begin{gathered}
7933\mid p+1,\qquad 8191\nmid p+1,\qquad p=63463\ \text{or}\ p\ge1015423,\\
8191\mid q+1,\qquad 7933\nmid q+1,\qquad q\in\{16381,262111\}\ \text{or}\ q\ge1048447 .
\end{gathered}
$$
Each designated factor occurs once in its supplier row and has that row as its unique source, by the unitary product identity and its multiplicity one in $n$. The origin H2 excludes $31\mid p+1$ and $31\mid q+1$, since neither supplier is $R$. The large simple $R$-supplier $r$ above need not be distinct from both $p$ and $q$ on the basis of these conditions.

The next upstream split concerns $e$. Its H2 and H3 both require even $e$, so only its H1 can apply. Its sieve excludes every $d\in\{3,5,11,13,17,23,29,41,47,53,59,61\}$ as a divisor of $e$: for odd $d,e$, $d\mid e\iff e\bmod(2d)=d$. A uniform bound on this remaining odd-exponent, distinct-supplier family would bound the large regular Fermat subcase. The supplier constraints alone give no such bound. [Odd-exponent subcase and sieve](https://github.com/lefttosolve2/open-math-agents/blob/00d05c7837fa1091dec38ef064f86d7bf7224d05/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H1.R1.lean#L336)

At the minimal terminal $d=3968$, the [checked norm obstruction](H2TerminalNorm.lean) says every divisor of $r+1$ is a quadratic residue modulo $3967$ (here $r$ denotes the actual terminal vertex). This also locates the two compulsory primes relative to the path. For $p=7933,8191,63463,16381$ the residue of $p^{1983}$ modulo $3967$ is $3966$ in every case. Euler's criterion rules out all four as divisors of $r+1$. The third and fourth numbers are the small exceptional values in the supplier alternatives above. For $p=262111$ the residue is $1$, so the same test permits this value. The five modular residues are an external finite check, reproduced by `[pow(p,1983,3967) for p in (7933,8191,63463,16381,262111)]`.
