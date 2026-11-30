# Algebraic representatives on products of two complex projective spaces

Let m and n be arbitrary natural numbers. Let X be the Segre image of complex projective m-space and n-space in projective space of dimension (m+1)(n+1)−1. For every k, one fixed algebraic subset of X of complex dimension at most k carries a representative of every rational singular 2k-cycle on X. The bounding (2k+1)-chain witnessing this homology is supported in X. This includes the cases where either projective space is a point and the case k = 0. [General statement](src/HodgeSegreGeneralCase.lean) · [Segre embedding, Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)

Write the homogeneous coordinates as a rank-one matrix z with rows indexed from 0 to m and columns from 0 to n. The support is cut out by the two-by-two minors and the linear equations zᵢⱼ = 0 for i+j > k. The first k+1 sums along antidiagonals are linear forms with no common projective zero on this locus. When k exceeds m+n, the forms above weight m+n vanish identically and the earlier forms still detect every projective point. For zᵢⱼ = uᵢvⱼ, take the last nonzero components of u and v. Their product is the only nonzero entry on the corresponding antidiagonal. This proves the dimension bound in the official definition of `SmallSupport`. [Homogeneous equations and dimension bound](src/HodgeRectangularSegre.lean)

Each projective factor of complex dimension r has one real 2i-cell for every 0 ≤ i ≤ r. Its closure is the i-dimensional coordinate projective subspace. Splitting the real coordinate cube into the two factor cubes constructs the finite product CW structure and identifies the closed product cells. The Segre homeomorphism transports this structure to X, where the real d-skeleton equals the support defined by the cutoff k = ⌊d/2⌋. For k ≥ m+n the support equals X. The skeleton comparison for rational singular chains gives the required supported representative. [Projective cells](src/HodgeProjectiveCW.lean) · [Product CW structure](src/HodgeSegreProductCW.lean) · [Segre homeomorphism](src/HodgeSegreProjectorEmbedding.lean) · [Skeleton identification](src/HodgeSegreFlagIdentification.lean)

The audit checks the type of the general result against the official problem specialized to the Segre embedding, with m and n left arbitrary. The stronger chain-level proof only assumes that the input is a rational cycle supported on X. The previous calculations of the explicit surface cycles and the hyperplane cap product on the Segre fourfold are included below. [Official problem](https://lefttosolve.com/p/wp-hodge-conjecture) · [Audit](Audit.lean)

## The Segre fourfold

Let X be the image of the Segre embedding of two complex projective planes in complex projective eight-space. For every k and every rational 2k-cycle c on X, there is a cycle a carried by a fixed algebraic subset of complex dimension at most k and a rational (2k+1)-chain b in X such that ∂b = c − a. The proof uses the singular chains and the algebraic dimension test in the Left to Solve Hodge statement. [Specialized statement and stronger chain result](src/HodgeSegreHodgeCase.lean)

The support in degree 2k is the part of X where the homogeneous coordinates with row index plus column index greater than k vanish. It contains the real 2k-skeleton of the product CW structure. The k+1 linear forms summing the coordinates on successive anti-diagonals have no common zero there. For a rank-one matrix, the last nonzero coordinates of the two factors contribute a single nonzero term on their last occupied anti-diagonal. [Algebraic support and skeleton containment](src/HodgeSegreAlgebraicSkeleton.lean)

For a Hausdorff CW complex, inclusion of the n-skeleton surjects on integral singular homology in degree n. A common denominator makes a rational cycle integral. The integral preimage and bounding chain can then be divided by that denominator. The formal proof also handles degree zero and transports representatives from the carrier subtypes back to the ambient chains, keeping the bounding chain inside X. [Integral-to-rational chain comparison](src/HodgeSkeletalSupport.lean)

The integral and rational homology groups have a cell-indexed basis in every degree. The even Betti numbers in degrees 0, 2, 4, 6 and 8 are 1, 2, 3, 2 and 1. Odd-degree homology and homology above degree 8 vanish. The two previously constructed ruling classes are a basis in degree two. Hyperplane cap product from degree four onto degree two has a section taking the ruling classes to the row and column surface classes. [All-degree homology](src/HodgeSegreAllDegrees.lean) · [Ruling classes and cap product](src/HodgeSegreCurveBasis.lean)

The declaration `segre_hodge_case` specializes the quantifiers of the official `main` theorem at ambient dimension eight, complex dimension four and this fixed carrier, for all k ≤ 4. `Audit.lean` substitutes those three values into the official type and checks definitional equality with the proved type. Its support proof applies to every rational cycle before imposing smoothness or the vanishing of periods. The general Hodge conjecture remains open. [Official problem](https://lefttosolve.com/p/wp-hodge-conjecture) · [Clay Mathematics Institute](https://www.claymath.org/millennium/hodge-conjecture/)

## Degree-four homology

For the Segre embedding of `ℂP² × ℂP²` in `ℂP⁸`, the three named surface cycles give a basis of the rational fourth homology computed with the Left to Solve statement's supported singular chains. The result uses the integral cellular comparison ported here to the statement's Lean 4.33.1 environment. [Assembled theorems](src/HodgeSegreBasis.lean)

| Declaration in `OMA.SegreAssembly` | Conclusion |
| --- | --- |
| `integralSegreCellBasis` | Integral fourth homology is the free abelian group on the three real four-cells. |
| `cellSurfaceMap_surjective`, `three_surfaces_span_all` | The specified map from rational four-cell coefficients onto supported fourth homology takes its unit vectors to the row, middle and column classes `U, V, W`. |
| `surfaceBasisEquiv`, `unique_surface_coordinates`, `fourth_betti_number` | Every class has unique rational coordinates in that basis and the fourth Betti number is three. |
| `full_primitive_kernel` | Cap product with the hyperplane class has kernel `ℚ·(U − V + W)`. |
| `segre_four_cycle_support` | Every supported rational four-cycle differs from a cycle on the union of the three surfaces by the boundary of a five-chain in the fourfold. |

The four-cell indices are `(0,2), (1,1), (2,0)`, where each entry is a complex cell dimension. The integral comparison gives an upper bound after passage to rational coefficients. The explicit cycles, the two projections and their hyperplane cap products give three independent classes. This proves surjectivity for the specified map and avoids making an orientation comparison between the chosen integral generators and the geometric representatives. The scope of the result is this particular Segre fourfold.

The generic result `Hatcher.ClassicalCW.homologyCellBasisOfSparseCells` applies to CW complexes with no pair of consecutive occupied cell dimensions. The proof uses the relative homology of the skeletal pairs, the exact sequences, and stability from finite skeleta to the space. The sphere computation uses the cone pair and its quotient. One sphere generator is chosen for each positive dimension. The classical statements are Hatcher's Theorem 2.35 and its third application in section 2.2. [Algebraic Topology, pp. 139–140](https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf#page=44)

## Verify

Use Python 3.8 or newer, Git, Lean 4.33.1 and a built checkout of `google-deepmind/formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. From that checkout run

```sh
lake env python3 /absolute/path/to/this/package/verify.py "$PWD" --jobs 3
```

The verifier checks the two Git revisions, the compiler version and every source digest, then compiles the 144 local modules in a fresh temporary directory using the checkout's Lake environment. The 67 axiom checks in `Audit.lean` must all succeed. Each declaration's transitive axioms must be a subset of `propext`, `Classical.choice` and `Quot.sound`. The hash-pinned official statement contains its original open `main` theorem. The verifier checks that this file produces the single expected placeholder warning and that all audited results pass the axiom check. [Audit commands](Audit.lean) · [Source manifest](sources.json) · [Replay and audit output](audit.txt)

The ZIP provides all 144 modules under `src/`. The GitHub layout also works in a checkout with sibling research directories `segre-fourfold` and `relative-excision-v433`. For modules shared with those directories, the verifier reads the location recorded in the manifest and checks the same SHA-256 digest. On Windows, `git -c core.autocrlf=false clone …` preserves the source line endings recorded in the manifest. [Previous research packages](https://github.com/ogawa-tdu/open-math-agents/tree/41a5543f82ea70c2584bcfdaed53256003ad1952/research)

## Source credits

- The original Left to Solve problem statement is by @Hennyrick. The 47 reused Hodge research modules and the statement are byte-identical to the earlier Segre package. [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/ddbad7abcd5638cb168fceba18cc1c374793dc09/statements/wp-hodge-conjecture.lean) · [Prior research](https://github.com/ogawa-tdu/open-math-agents/tree/41a5543f82ea70c2584bcfdaed53256003ad1952/research/segre-fourfold)
- The 51 `Hatcher` modules derive from Jack McCarthy's formalization at commit `8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb`. The port uses the Lean 4.33.1 category and simplex APIs, splits wedge additivity and skeletal stability into separate modules, and computes the suspension step through a cone pair. [Upstream Hatcher project](https://github.com/Deicyde/hatcher-at/tree/8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb)
- The 27 `Excision` modules are Joël Riou's excision development at commit `e224b606b87b917a82acb642f182e4558222e429` in the existing Lean 4.33.1 port. [Upstream excision](https://github.com/joelriou/excision/tree/e224b606b87b917a82acb642f182e4558222e429) · [Ported supplement](https://github.com/ogawa-tdu/open-math-agents/tree/41a5543f82ea70c2584bcfdaed53256003ad1952/research/relative-excision-v433)
- `Relative`, `SSetPair`, `HomologicalComplexKernels`, `MathlibTopology` and `MathlibCompactSpaceStdSimplex` are adapted from Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The original files credit Joël Riou and, for the relative simplicial homology and pair modules, Andrew Yang. [Mathlib v4.34.1 source](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib)

The source files are distributed under the Apache License 2.0. Copyright and attribution notices accompany the sources. [License](LICENSE) · [Notices](NOTICE)
