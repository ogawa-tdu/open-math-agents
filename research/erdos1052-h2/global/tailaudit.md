# A support-specific upper bound in the regular 17029 branch

Assume the H2 candidate hypotheses with 3967=R, 17029=W and a regular seed Z. Use the previously certified classification Z in {167772161,4485296422913,76861124116481} or Z>10^15, and the eight finite simple-prime projections through 10^8. The first classification is recorded in independent/joint17029/progress_ja.md in the handoff, the second in independent/seed_mass/regular17029.md. No hypothesis on exterior supply or on the number of roots is used. This is a paper argument and an external finite calculation.

Let X=4*10^9, Y=10^18. Fix the entire simple support through X and let P be its product of (p+1)/p. Enumerate these supports by the dependency and single-use conditions in the previous eight-projection certificate. Only P<2 is relevant. Let D be the unspent members of the support, removing also 31 which must occur in the 3967 shift. The exact candidate product requires a further logarithmic contribution log(2/P) >= 1-P/2. A strict upper bound below this latter rational number rules out the finite support.

## Decomposition above X

For each simple prime r>X whose r+1 has a simple prime factor q>X, select the largest such q as its predecessor. Each q can be selected at most once by the product formula, and r-1>=2(q-1). The resulting paths are disjoint and increasing. An initial vertex q therefore has

    s=q+1=2^h R^i W^j Z^k * product(E),   h>=1, E a subset of D.

Different initial vertices have disjoint nonempty E. Each path contributes at most 2/(q-1) in log abundance by geometric growth. For a possible start q<=Y the program improves this as follows. A successor is r=hq-1 with h=2 mod 6. For h<223 every odd divisor of h would have a prime factor below 223, but all the allowed simple primes below 223 are already consumed. Thus h=2,8,32,128 for h<223, and all other multipliers are at least 224. Bound the contribution of each of those four possible successors recursively, replacing it by zero whenever r is provably composite. For h>=224 the entire successor path sums to at most 2/(224q-2). The path bound at q is 1/q plus the largest of the five bounds. At recursion depth three, use 2/(r-1) on the remaining path. Positive composite tests need not yield primality certificates; only a failure of a necessary test discards the value.

Only q>P/(2-P) can occur since P(1+1/q)<2. Enumerate every possible s<=Y+1 using the smooth factors and the available distinct members of D, with no z factor when z is moving. Sum the path bounds for the eligible E=empty starts. For E nonempty, charge the path to its smallest member, taking the largest applicable bound for each member. For q>Y and E nonempty allow 2/Y as another option at each member. Charging a start to a single member only enlarges the bound in the case of conflicts between different members.

For q>Y and E empty, let B be {R,W,Z} for a fixed Z and {R,W} otherwise. The sum of reciprocals 1/s of even B-and-2-smooth s is the product of b/(b-1) over b in B. Subtract the exact finite sum for smooth even s<=Y+1. Multiplication by 2(Y+2)/Y accounts for the full paths since 2/(s-2)<=2(Y+2)/(Ys). For a moving Z, upper bound *all* the omitted initial vertices whose s is divisible by Z, even when E is nonempty. Their sum of 1/s is at most

    [R/(R-1)] [W/(W-1)] [1/(Z-1)] product_{p in D}(1+1/p).

On a true candidate the final product is below 2, and Z-1>=10^15. The multiplier 2(X+2)/X now covers all these paths. Finally add the upper bound 2^-64 + R^-7 + W^-64 + Z^-2 for the four prime-power contributions. Here e=v_R(n) is odd and >=3; e=3 is impossible as 619 divides R^3+1 and is excluded, while 5 does not divide e by H2. In the moving case replace Z by 10^15 in this final upper bound. Round all positive upper bounds upwards in units of 10^-25.

## Finite result and obstruction

Of 5692 supports having P<2, the following numbers remain possible under this upper bound, in lexicographic order of the eight handoff rows.

| Seed | Numbers per row | Total remaining |
|---|---|---:|
| 167772161 | 15, 28, 7, 23, 20, 139, 135, 167 | 534 |
| 4485296422913, 76861124116481, or >10^15 | 15, 28, 7, 23, 20, 139, 134, 167 | 533 |

The computation rules out no entire row. There is a concrete obstruction to bounding the remaining product using only consumption of the small simple factors. In the row (1769281,33548287,33554167), choose the closest finite support product P below 2. The floor of 10^22(1-P/2) is 365864293506. The two primes Q1=32229558271 and Q2=35712401407 have Q1+1=2^11 R^2 and Q2+1=2^21 W. Each of the individual factors (1+1/Qi) leaves P below 2, whereas both together take P above 2. These are trial-division-certified primes satisfying the local shift condition in every seed regime. Neither uses any small simple prime. This does not assert that any of the augmented supports belongs to an H2 candidate. It isolates a dependence on the repeated-prime rows that small simple ownership alone cannot control.

Run tailaudit.py with Python 3, assertions enabled, passing the handoff directory containing regular17029.py as its single argument.

## Splitting the possible starts and testing all eight obstructions

tailaudit_split.py selects a possible path start q or rules it out. On inclusion it multiplies the partial abundance by (q+1)/q exactly and removes all its consumed small dependencies. The suffix of the included path contributes at most the old bound for the successors of q, with all prospective successors at or below the new floor P/(2-P) excluded. The fallback bound for successors r=hq-1 with h>=224 is 2/max(224q-2,floor(P/(2-P))). A future start at q>Y and consuming an unspent head contributes at most 2/max(Y,floor(P/(2-P))). Inclusion and exclusion cover every genuine support. The search stops on a surviving numerical branch if the allowances for the selected paths, the far starts and the repeated powers already reach the remaining deficit. No decision-depth cutoff was reached in any regime.

This gives 508 potential finite supports when Z=167772161 and 504 in each other regime. The per-row numbers are 15,28,7,23,15,137,126,157 in the former and 15,28,7,23,15,137,124,155 in the latter. They are upper bounds on finite supports extending to actual candidates.

There are explicit obstructions in *all* eight rows. tailaudit_witness.py picks a finite support made from primes <=Y. In each case all simple prime divisors of shifts within the support are also in it, none is used twice, and 31 is reserved for the 3967 shift. In these witnesses every shift factors over 2,R,W and the indicated simple primes, so the choices work locally in all four regular seed regimes. The script independently verifies all these factorizations and all primalities by recursively factoring n-1 and finding witnesses for each prime factor of n-1. Probable-prime testing and Pollard factorization are used only to *find* the complete factorizations. The proof checks all prime leaves by the following criterion: for each prime l dividing n-1, if a^(n-1)=1 mod n and gcd(a^((n-1)/l)-1,n)=1, then every prime divisor of n has multiplicative-group order divisible by the full l-part of n-1. This forces n to be prime.

For each row let P be the exact finite abundance of this particular support, and d=1-P/2. The respective floors of 10^24 d are 690711,35313,206177,67299,77466,98685,89352,68087. Thus 0<d<7*10^(-19) and the necessary next simple prime exceeds P/(2-P)>Y. Respectively 11,14,17,14,16,14,16,14 simple primes remain unspent. At the enlarged cutoff Y, even the budget assigned to one unspent head, 2/floor(P/(2-P)), exceeds log(2/P): with N=floor(1/d-1) one has 2/N >= 2d/(1-d) > -log(1-d). Consequently all eight rows contain an exact local finite support which this crossing-budget test cannot separate from 2 even after all prime choices through 10^18 have been specified. This is a failure of the particular bound. No full H2 candidate has been constructed and no limitation on methods using extra global constraints follows.

The base verifier regular17029.py from the handoff is provided in the same directory. With standard Python 3 (assertions enabled), run `python tailaudit.py`, `python tailaudit_split.py` and `python tailaudit_witness.py` here.
