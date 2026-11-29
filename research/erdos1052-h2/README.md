# Erdős 1052 · Actual prime paths in the H2 branch of PR #55857

The child H2 asks for a uniform upper bound on the exponent of 2 in every candidate. This directory proves necessary conditions on a path of prime divisors in one branch. The uniform bound and the exclusion of exterior weight two remain open in this work. [Parent reduction and H2 statement](https://github.com/lefttosolve2/open-math-agents/pull/55857)

## Two actual donors in different branches

When the two direct roots split the bases and one is a leaf, the opposite tree must have two positive donors that are incomparable under ancestry. Cumulative seed supply from its root to each of them is at most 11, 5, or 3, according to the classified leaf shape. The paper proof uses an external full-period exclusion of the even leaf labels through 10. For odd divisors of the actual seed row, Lean 4.33.1 verifies $11k<3g$ when $z>4096$. A separate paper descent gives $4k<g$ for the large regular Fermat seed, whence at least $3g/4$ supply must lie strictly below two direct roots. [日本語の研究記録](H2SplitLeafBranch_ja.md) · [Two incomparable donors](NearRootDonors.md) · [Sharp divisor descent](SignedDonorDescent.md) · [Lean proof](H2SignedCarryBound.lean) · [Kernel and axiom audit](https://github.com/ogawa-tdu/open-math-agents/actions/runs/46277224546/job/141391083607)

## Supply below two direct roots

In the large regular Fermat branch at exterior supply two, if the seed row has exactly two direct roots, more than $8g/11-2$ units of the $z$ supply lie strictly below the roots. This follows from the paper proof $11v_z(U\pm1)<3g$ for every odd divisor $U>1$ of $(z^g+1)/2$, $z>4096$ prime and $g$ dyadic. In the six screened cases, when $3967$ and $w$ belong to different direct root rows and both retained cofactors exceed two, a leaf forces $g/a\in\{1,2,4\}$. The zero-label leaf is excluded by exact tree bounds and a finite period certificate. Lean 4.33.1 checks the common odd prime restriction for the actual candidate rows. [Kernel and axiom audit](https://github.com/ogawa-tdu/open-math-agents/actions/runs/46274618632/job/141382951045) · [日本語の研究記録](H2TwoRoots_ja.md) · [Direct divisor bound](TwoRootOrders.md) · [Leaf classification](TwoRootAllocation.md) · [Depth of the next defect](TwoRootBudget.md) · [Path to a unit donor](TwoRootUnitPath.md) · [Characters of the child primes](TwoRootCharacters.md) · [Positive leaf residues](SplitPositiveLeaves.md)

## The first retained cofactors and the actual seed product

For a cut with exactly two minimum contributions in the large regular Fermat branch at exterior supply two, the two actual stopping primes determine a precision threshold. If it is below $a+2$, a third stopping prime must occur by the computed depth. The cut expansion on the actual trees is a paper proof. The normalized digit and forcing lemmas passed Lean. For the six surviving bases, when the seed has exactly two direct primes $u,v$, their shared shift factor satisfies $\gcd(u+1,v+1)\le 2w^2(1+\log_2 a)$ by the actual root product, a finite period certificate and lifting the exponent. The corresponding uniform bound on $a$ remains open. [日本語の到達点](H2FirstDefects_ja.md) · [Digits at the cut](FirstDefectDigits.md) · [Full forest](FullDefectExpansion.md) · [Supply and congruence limits](FirstDefectMass.md) · [Two direct roots](TwoDirectOwners.md)

## Dyadic restrictions on the actual exterior path

For every classified mixed candidate, $16\mid v_w(n)$. On the six bases retained by the handoff’s external nonexceptional screen, $256\mid v_w(n)$. At an actual $w$ terminal in those six cases, $r\equiv1\pmod{512}$ and $d=\gcd(A,J)\equiv2\pmod{1024}$. For exterior supply two, $A/d\ge516$, and every path of at most seven edges requires an increase of more than one in the binary valuation of $x_i-1$ at some edge. The $16\mid v_w(n)$ theorem for all 125 bases and $\gcd(A,J)\equiv2\pmod{64}$ at an actual $w$ terminal passed Lean 4.33.1. The stronger six-base results use external finite certificates in standard-library Python. [Lean build and transitive axiom audit](https://github.com/ogawa-tdu/open-math-agents/actions/runs/46271997932/job/141374762143) · [日本語の概要](H2RootSupply_ja.md) · [All 125 bases](MixedExponentSixteen.md) · [Finite shortlists and actual paths](WRowDyadic.md)

## Direct factors and supply in the seed forest

In the large regular Fermat case at $H=2$, at least $g/2$ units come from root trees with a retained cofactor exceeding two. One direct prime $P>(g/16)^{g/2}$ has an odd supply label strictly below it. A uniform bound on the number of retained cofactors greater than two at seed-tree vertices below $\exp(\sqrt a)$ suffices for a uniform bound on $a$ in this subfamily. These are paper proofs. [日本語の証明概要](H2RootSupply_ja.md) · [Root size and supply](SeedRootSupply.md) · [Small prime rows](SeedSmallDefects.md) · [Exceptional direct leaves](ExceptionalSeedLeaves.md) · [Fixed trees](FixedSeedRoot.md) · [Unit-donor paths](UnitDonorPathCosts.md)

## Unit donors and the dyadic seed exponent

In the large regular Fermat branch at exterior supply two, some uppermost donor returns exactly one copy of the seed prime. The seed exponent $g$ must be a power of two. The direct root above the unit donor supplies none and is at least $(2g+4)z-3$. More generally $H\ge2\tau(u)$ for the odd part $u$ of $g$ under the seed-forest compatibility hypotheses. [Cyclotomic deficit proof](SeedCyclotomicDeficit.md) Simultaneous substitution of all uppermost donors retains a nonzero first-order term modulo the seed. The full branch exclusion is a paper result. [日本語の証明と検証範囲](H2ReturnCheckpoint_ja.md) · [Topmost unit donor proof](SeedAntichainParity.md) · [Two-vertex Lean calculation](H2DoubleCut.lean)

## Previous checkpoint

Across the entire classified mixed family, Lean proves $8\mid v_w(n)$ and that every odd prime in the $w$ row is $1\bmod16$. [Exponent theorem and certificates](MixedExponent.md)

At the minimal terminal cofactor $d=3968$ with no simple-to-simple edge, every fixed bound $e/a\le C$ gives a bounded $a$, where $e=v_{3967}(n)$. In a hypothetical unbounded family the exact supply equation then forces unbounded multiplicity at a single exterior prime. At every regular path length there is a large prime outside both the selected path and the seed tree. The checkpoint lists the hypotheses and the evidence for each result. [研究メモ（日本語）](H2Checkpoint_ja.md) · [Terminal exponent bound](MovingCorrection.md) · [Exterior suppliers](SupplierSeparation.md) · [Exact forest budget](ForestBalance.md)

## Terminal constraints and growth of the odd cofactor

The actual terminal at 3967 satisfies a gap for $d$. At the smallest value $d=3968$, a zero-edge path requires $3967^{(z-1)/4}=-1$ modulo $z$. The table and proofs distinguish the Lean statements, the reciprocity argument, and the finite count. The even-exponent terminal at $w$ has a separate bound from primitive prime factors. [Terminal results and verification status](TerminalBranches.md) · [Quartic condition and finite certificate](QuarticTerminal.md)

On paper the actual cofactor satisfies $\log_2(2A/2^{v_2(A)})>2^{-82}a$ throughout the regular Fermat branch. For a zero-edge path at $d=3968$ with $H=2$, this yields a simple prime outside the selected path and seed tree, of size at least $2^{-85}a$ for all sufficiently large $a$, after excluding any prescribed finite set. [Growth and side-prime proof](OddCofactorGrowth.md)

## Current results on the cofactor

The prime factors of $A$ supply further rows in the unitary product. Their simple-prime subtrees are pairwise disjoint, and their total binary cost can be counted together with $v_2(A)$. The terminal base also imposes restrictions on $d=\gcd(A,J)$. [Cofactor and forest bounds](Cofactors.md) · [Terminal exponent alternatives](TerminalExponents.md) · [Finite first-cofactor certificate](FirstCofactor.md)

## Main result

Write $v_p(n)$ for the exponent of $p$ in $n$. Assume that $n$ is an H2 candidate, that its repeated odd prime factors form the set $\{3967,w,z\}$, that $z\equiv2\pmod 3$, that $z=2^{v_2(n)}+1$, and that $z\nmid 1+w^{v_w(n)}$. A simple prime has exponent one in $n$. The proof extracts a path of simple primes $q=x_0,\ldots,x_h=r$ and a terminal base $b\in\{3967,w\}$. Each edge satisfies $x_{i-1}\mid x_i+1$.

The initial coefficient $c_0=(q+1)/z$, the edge quotients $c_i=(x_i+1)/x_{i-1}$, and the terminal quotient $d=(b^{v_b(n)}+1)/r$ come from that same path. Put $P_0=c_0$, $D_0=1$, $P_i=c_iP_{i-1}$, $D_i=c_iD_{i-1}+1$, $A=dP_h$ and $J=dD_h$. The checked conclusions include

$$
b^{v_b(n)}+1+J=Az,\qquad
\gcd(A,J)=\gcd(A,b^{v_b(n)}+1)=d,\qquad
\frac{1}{c_0}\leq\frac{J}{A}<\frac{2}{c_0}.
$$

The exterior weight $H$ is the sum of $v_z(1+p^{v_p(n)})$ over prime divisors $p$ outside the simple-prime tree rooted at the shift of $z$. If $H=2$, the same path satisfies $v_z(q+1)=1$, $z\nmid A$, and $z\nmid J$. If the terminal base is $w$, $w\equiv1\pmod3$, and $v_w(n)$ is even, then $q\equiv3\pmod4$ and $r\equiv1\pmod4$, so the path contains at least one edge.

| Entry point | What it checks |
|---|---|
| [H2PathArithmetic.lean](H2PathArithmetic.lean) | The path recurrence, additive and subtractive forms, and bounds on the normalized correction. |
| [H2ActualPath.lean](H2ActualPath.lean) | Extraction from an H2 candidate, the gcd identities, terminal nondivisibility, and the separate direct-divisibility case with $J=0$. |
| [H2ExteriorBudget.lean](H2ExteriorBudget.lean) | At exterior weight two, neither coefficient is divisible by $z$. |
| [H2EndpointShape.lean](H2EndpointShape.lean) | The distinct endpoint residues for an even exponent at terminal base $w$. |

## A conditional route to a uniform bound (paper proof)

In the non-direct branch above, consider a family in which the terminal base $b$ ranges over a fixed finite set. Either of the following additional hypotheses suffices for $a=v_2(n)$ to be bounded over the family.

1. The prime divisors of $AJ$ all belong to one fixed finite set.
2. The prime divisors of $A$ all belong to one fixed finite set and the path length $h$ is bounded.

For (1), enlarge the finite prime set $S$ to include 2 and the prime divisors of the allowed bases. Then $A2^a$, $A$, $b^{v_b(n)}$, and $J$ are positive rational $S$-units (their numerator and denominator have prime factors only in $S$). They satisfy

$$
A2^a + A - b^{v_b(n)} - J = 1.
$$

By the checked path bounds, $c_0\ge4$, $d\ge2$, $A\ge8$, and $J<A/2$. Thus $J+1<A$. In the zero sum obtained by moving 1 to the left, a nonempty vanishing part that omits $-b^{v_b(n)}$ would have to contain a positive term of size at least $A$. Its negative terms have total absolute value at most $J+1$. A proper vanishing part containing $-b^{v_b(n)}$ would have a nonempty vanishing complement omitting it. This proves nondegeneracy. The finite-rank unit-equation theorem gives finitely many solution tuples, hence finitely many ratios $(A2^a)/A=2^a$. [Evertse, Schlickewei and Schmidt, Annals of Mathematics 155 (2002), 807–836](https://annals.math.princeton.edu/2002/155-3/p04)

For (2), expand $J=\sum_{i=0}^{h} A/P_i$. Each summand is a positive divisor of $A$, hence an $S$-unit. The same estimate $J+1<A$ proves nondegeneracy for the expanded equation. Apply the theorem at each of the finitely many allowed lengths. Both arguments give existence of a bound. Establishing either hypothesis for the H2 candidates is open here. The Lean audit covers the path identities and inequalities used as input. The unit-equation argument is a paper proof.

## Reproduce

From this directory, with Lean available through elan, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean CofactorAudit.lean
lake env lean TerminalAudit.lean
lake env lean PathGrowthAudit.lean
python3 check_first_cofactor.py
python3 check_quartic.py
python3 check_mixed_exponent.py
```

The toolchain is Lean 4.33.1. The manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The package includes the fifteen earlier local dependencies. The original path audit prints the types and axiom dependencies of its five main declarations. The cofactor audit lists the subsequent results. The direct-divisibility result uses only `propext`. The other four use `propext`, `Classical.choice`, and `Quot.sound`. No external numerical certificate is needed for these statements. [Audit.lean](Audit.lean)

## Sources

The definitions of proper unitary divisors and unitary perfect numbers are from The Formal Conjectures Authors, copyright 2025. Their Apache 2.0 license accompanies the definitions. [Original statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/1052.lean) · [License](LICENSE-FormalConjectures)

Adam Carter's first reduction supplies the unitary product formula and bounded-support lemmas used by the standalone candidate formalization. The finiteness argument draws on Subbarao and Warren (1966), Theorem 4. [First reduction](https://github.com/ogawa-tdu/open-math-agents/blob/414c4e3059fca924155d9146f7f0910b4590ba02/reductions/Erdos1052.erdos_1052.R1.lean) · [Classical paper](https://doi.org/10.4153/CMB-1966-018-4)

The H2 statement is from the reduction by @ogawa-tdu in PR #55857, Git blob `35cceafd0ef87c0661d046d7bfcba111d52ee0d6`. [Reduction at the submitted revision](https://github.com/ogawa-tdu/open-math-agents/blob/414c4e3059fca924155d9146f7f0910b4590ba02/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.lean)
