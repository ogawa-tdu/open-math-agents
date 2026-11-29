# Where the prime factors of the path cofactor can occur

The setting is the non-direct Fermat branch described in the [main result](README.md#main-result). Write $H$ for the external supply to $z$ and $R=3967$. A row at $x$ is the factor $1+x^{v_x(n)}$ in the product equal to $2n$. A simple prime has exponent one in $n$. Let $V$ be the simple vertices of the actual path from $q$ to $r$, including both endpoints. Let $b\in\{R,w\}$ be its terminal base and $h=|V|-1$. All the Lean results below refer to the same recorded coefficients as the affine path identity.

## The supply consumed by the path

The rows selected by the path satisfy the exact identity

$$
\prod_{x\in V\cup\{b\}}(1+x^{v_x(n)})=Az\prod_{x\in V}x.
$$

Every prime dividing $A$ therefore divides $n$. Each $x\in V$ has already occurred once on the right. Because $x$ is simple, it cannot divide $A$. Now take a simple prime $p\mid A$. Its unique supplier among all rows is a vertex in $V$ or the terminal base $b$. Thus it belongs to a side branch. A simple prime inside the $z$ tree already has a supplier there or at $z$ itself, ruling out simultaneous ownership. At $H=2$ the row at 2 and the row at $q$ exhaust the external supply. Consequently $v_p(A)=1$ and $v_z(p+1)=0$. [Path packing](H2PathPacking.lean) · [Cofactor support](H2CofactorSupport.lean)

Uniqueness continues down each side branch. Follow the simple odd prime divisors of $p+1$, and then repeat the operation at each new simple prime. Two distinct simple prime divisors of $A$ have disjoint sets of such descendants, including the roots. One cannot be a descendant of the other. At $H=2$ every vertex $x$ reached this way satisfies $v_z(x+1)=0$ and lies outside both $V$ and the $z$ tree. [Descendant theorems](H2CofactorDescendants.lean)

## Binary valuation

Write $K=\{3,5,7,19,31,223,607\}$. These seven simple rows are disjoint from the selected path. They contribute $2^{23}\cdot3\cdot5\cdot7\cdot19$ in total. The row at 2 supplies a second copy of $z$. If $C$ is the set of simple prime divisors of $A$ outside $K$, the following product divides $n$:

$$
2^{22}\cdot3\cdot5\cdot7\cdot19\; A z^2
\prod_{x\in V} x\prod_{p\in C}(p+1).
$$

The exponent 22 comes from cancelling the factor 2 on the right of the unitary product identity. In particular,

$$
22+v_2(A)+\sum_{p\in C}v_2(p+1)\le a .
$$

Every simple prime consumes at least one unit in the sum. Also $2^{h+1}L\mid A$, with $L=3968$ at the $R$ terminal and $L=2$ at the $w$ terminal. Thus the same sum plus $h+30$ (respectively $h+24$) is at most $a$. [Binary budget](H2CofactorBudget.lean)

## Charging both forests

Let $U$ consist of all simple descendants of simple prime divisors of $A$, including the roots, with $K$ removed from the resulting set. The same divisibility and valuation inequality hold with $U$ in place of $C$. Each vertex is counted once. [Complete side forest](H2DescendantBudget.lean)

On the branch $H=2$ and $w\equiv1\pmod3$, let $I=T_z\setminus K$, where $T_z$ is the full simple-prime tree from the seed. The two sets $I,U$ are disjoint and both are outside the selected path. Thus all their rows can be selected at once. Write $W(E)=\sum_{p\in E}v_2(p+1)$. The joint budget is
$$
22+v_2(A)+W(U)+W(I)\le a .
$$

Suppose each $p\in T_z$ has $v_z(p+1)\le2$. Writing $g=v_z(n)$, the existing Fermat exponent lemma gives $a\mid g$ and $g>0$, hence $g\ge a$. The candidate-level theorem derives this directly from its inputs. The total internal $z$ supply is $g-2$ by the definition of $H$. The seven fixed shifts are all at most 608 and $z\ge7756$, so the entire $g-2$ comes from $I$. Each such simple prime is odd, hence $v_z(p+1)\le2v_2(p+1)$. Consequently $g-2\le 2W(I)$ and
$$
2v_2(A)+2W(U)+42\le a.
$$
This is the Lean declaration `candidate_shallow_joint_forest_budget`. [Joint forest proof](H2JointForestBudget.lean)

This gives an explicit obstruction in the shallow branch. It leaves open the size of $A$ contributed by odd prime factors.

## Other consequences

- At the even-exponent $w$ terminal the entire row $W=1+w^f$ is squarefree. Its odd part is coprime to every other row, and $\gcd(f,W)=2$. If the terminal quotient $d$ equals 2, then $f$ is a power of 2. Otherwise $d\ge15866$; when $4\mid f$ this improves to $d\ge61202$. [Terminal multiplier gap](H2WTerminalGap.lean) · [Small-prime support](H2CofactorSieve.lean) · [Row squarefreeness and gcd theorems](H2WTerminal.lean) · [Prime terminal](H2PrimeTerminal.lean)
- A prime terminal constrains $d$ through the odd factors of its exponent. In particular, at $R$ the only alternative to $d\ge3968(2e+1)$ is $d=3968$ with $e$ and $(3967^e+1)/3968$ prime. The $R$ alternative is kernel-checked at the actual terminal. The two alternatives at $w$ are derived on paper. [Actual $R$ terminal](H2RTerminalGap.lean) · [Proofs](TerminalExponents.md)
- For $a=2^t$ and $t=225+780k$, a separate finite integer certificate gives $c_0\ge68116$ and $J/A<1/34058$. The period covers arbitrarily large indices and the result is conditional on a candidate in this branch. [Proof and certificate](FirstCofactor.md)

A uniform bound on the size of an individual simple prime or on the total powers supplied to $R$ and $w$ remains open here. The binary budget controls the total cost at any fixed $a$. To obtain a bound on $a$ itself, it would suffice to force this cost above the available budget for all sufficiently large $a$; the displayed inequalities alone permit both sides to grow.
