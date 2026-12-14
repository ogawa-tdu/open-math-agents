# Integral Hodge classes on the Fermat cubic fourfold

Let $X=\{\sum_{i=0}^5 z_i^3=0\}\subset\mathbb P^5$. An integral class in $H_4(X;\mathbb Z)$ passes the official rational middle Hodge tests if and only if it is a **unique integer combination of the 21 Yang–Yu planes**. The equality holds in integral singular homology, with no multiple or torsion correction. [Integral Hodge theorem and coefficient recovery](src/HodgeFermatIntegralHodge.lean) · [Integral period kernel](src/HodgeFermatIntegralPlaneEquality.lean)

| Integral group | Rank | Explicit basis |
|---|---:|---|
| [Fourth homology](src/HodgeFermatIntegralFullBasis.lean) | 23 | The 21 planes, the original affine Pham class $c$ and its first-coordinate rotation $Rc$ |
| [Middle Hodge lattice](src/HodgeFermatIntegralPlaneEquality.lean) | 21 | The Yang–Yu plane classes $P_0,\ldots,P_{20}$ |
| [Primitive middle Hodge lattice](src/HodgeFermatIntegralPrimitiveBasis.lean) | 20 | $P_i-P_{20}$ for $0\le i<20$ |

Here the primitive lattice is the inverse image of the official rational primitive Hodge subspace under change of coefficients. The theorem concerns this specific cubic fourfold and middle degree.

## Rational periods and algebraic support

On the Fermat cubic fourfold, the 21 Yang–Yu plane classes span the rational middle classes that pass all official off-diagonal period tests. Their 20 differences from the last plane give a basis for the primitive part. The proof constructs a smooth closed $(3,1)$ residue representative with a nonzero Pham period. Its single complex period detects the two complementary rational directions in the 23-dimensional fourth homology. [One-period criterion](src/HodgeFermatSinglePeriod.lean) · [Middle-degree theorem](src/HodgeFermatMiddleHodge.lean) · [The 21 planes](#the-21-planes) · [Residue construction](#the-global-smooth-residue-and-its-two-components)

For every smooth rational four-cycle satisfying the period tests, the same fixed union of 21 planes supports a smooth cycle $a$ and there is a rational five-chain $b$ in the cubic with $\partial b=c-a$. This proves the official support conclusion at $d=4$, $k=2$ for this hypersurface. [Fixed support and bounding chain](src/HodgeFermatMiddleHodge.lean)

The cocycle condition H2 of the [proposed dual reduction R3](https://github.com/lefttosolve2/open-math-agents/pull/285144) also holds on this cubic in middle degree. A rational functional on fourth homology factors through the single Griffiths period exactly when it vanishes on the 21 planes. For a rational simplex cocycle, testing those 21 cycles suffices to obtain the required representation on every smooth cycle by one fixed form and a $\mathbb Q$-linear map $\mathbb C\to\mathbb Q$. [Factorization and the specialized H2](src/HodgeFermatDualReduction.lean)

For the cubic `Σ xᵢ³ = 0` in complex projective five-space, every smooth rational four-chain supported on a paired-coordinate plane has zero period against every official degree-four off-diagonal test. The theorem also applies to arbitrary projective linear planes in a projective fourfold. The proof uses the smooth extension and the barycentric integral in the Left to Solve statement. [Surface periods](src/HodgeSurfacePeriods.lean) · [Fermat plane cycles](src/HodgeFermatSurfacePeriods.lean)

A real top-degree form on a complex surface is fixed by simultaneous unit rotations. A primitive eighth root distinguishes every off-diagonal weight of total degree four. Extra constant coordinates allow the fourfold test to be evaluated along a holomorphic surface lift. Local affine coordinates extracted from a projector column then factor the derivative of a smooth simplex. Unique differentiability on the affine simplex identifies that derivative even on its boundary. [Rotation proof](src/HodgeSurfaceTangent.lean) · [Restriction to smaller lifts](src/HodgeSurfaceLift.lean) · [Plane atlas](src/HodgeLinearPlaneAtlas.lean)

## The integral Griffiths period lattice

Let $c$ be the oriented Pham cycle, let $R$ multiply its first coordinate by a primitive cube root $\zeta_3$, and let $\lambda$ be the nonzero Griffiths period of $c$. On the full integral singular homology $H_4(X;\mathbb Z)$, the period image is exactly $\lambda\mathbb Z[\zeta_3]$. Every value $(a+b\zeta_3)\lambda$ is attained on $ac+bRc$. The shortest nonzero period has absolute value $|\lambda|$, attained on $c$, since the squared norm of $a+b\zeta_3$ is the integer $a^2-ab+b^2$. [Period image, realization and minimum](src/HodgeFermatIntegralPeriodLattice.lean)

The 32 translated Pham cycles form a $\mathbb Z$-basis of the fourth homology of the affine chart. Folding an individual chamber onto the double simplex detects the corresponding integer coefficient. On the projective cubic, each integral class is a sum of a class from the affine chart and a class from one chosen plane. The plane contributes zero to the residue period. [Signed integral cycles](src/HodgeFermatIntegralPhamCycles.lean) · [Detection on the double simplex](src/HodgeFermatIntegralAffineDetector.lean) · [Integral affine basis](src/HodgeFermatIntegralAffineSpan.lean) · [Projective decomposition](src/HodgeFermatIntegralCompactification.lean)

## The 21 planes

### The integral kernel

The affine Griffiths period kernel has an explicit basis of 30 integral classes. Take each translated Pham cycle other than the pivots $c$ and $Rc$. If the sum of its five binary exponents is $0$, $1$, or $2$ modulo three, subtract $c$, subtract $Rc$, or add $c+Rc$, respectively. Its nonpivot coefficient stays one, and its period vanishes by $1+\zeta_3+\zeta_3^2=0$. The 30 nonpivot coordinates recover the coefficients of every integral affine zero-period class. [Explicit affine kernel basis](src/HodgeFermatIntegralKernelGenerators.lean)

On the projective fourfold, these 30 compactified cycles together with the first normalized Yang–Yu plane generate the full integral period kernel. The plane normalization is integral at chain level. Pairing complementary shuffles in the symmetric square produces an integral representative whose hyperplane-square degree is one. The hyperplane square has integer values on every integral four-class of the plane, so this representative generates $H_4(\mathbb P^2;\mathbb Z)$. [Integral plane chains](src/HodgeFermatIntegralPlaneClasses.lean) · [Integer-valued hyperplane square](src/HodgeFermatIntegralHyperplaneSquare.lean) · [31 named projective generators](src/HodgeFermatIntegralPlaneGenerator.lean)

The compactification kernel in the integral affine group is the image of $1+D+D^2$, where $D$ rotates all five affine coordinates. The ten columns indexed by the first ten binary monomials in lexicographic order are an integral basis of the kernel. First, the orbit sum for one coordinate cancels on integral affine homology. Exchanging that coordinate with the anchor transports this identity to the diagonal rotation after compactification. This proves integral vanishing of the orbit sums. [First-coordinate trace](src/HodgeFermatIntegralFirstTrace.lean) · [Coordinate exchange](src/HodgeFermatIntegralDeckSymmetry.lean) · [Integral norm](src/HodgeFermatIntegralDeck.lean)

Conversely, a class killed by rationalized compactification has integral affine coordinates in the rational rank-ten norm space. The first ten rows and columns of the unscaled norm matrix form a block with an explicit integral inverse. The ten coordinates determine the relation over $\mathbb Q$ and recover its integral expansion. Every integral projective class killed by rationalization lifts to such an affine class, so $H_4(X;\mathbb Z)$ is torsion-free. [Integral coordinates](src/HodgeFermatIntegralCoordinates.lean) · [Unimodular block](src/HodgeFermatPhamNormMinor.lean) · [Ten relations and injectivity](src/HodgeFermatPhamIntegralRelations.lean)

There is a separate index question inside rational homology. The auxiliary-plane incidence matrix $A$ has determinant $-27$. The image of the integral period kernel modulo the plane lattice injects into the cokernel of $A$, giving an initial index bound of 27. The calculation below proves the actual index is **one**. [Integral intersection evaluations](src/HodgeFermatIntegralIntersection.lean) · [Denominator certificate](src/HodgeFermatIntegralIncidenceBound.lean) · [Index bound](src/HodgeFermatIntegralPlaneIndex.lean)

### The two ordered Pham rows

The two chart-ordered Pham cycles give all 42 predicted intersection numbers when evaluated by the 21 plane functionals, both rationally and on the integral lifts. Substituting these two rows for the first two auxiliary rows gives determinant $-1$. These ordered cycles use a different choice of chart from the two pivots of the full integral basis. [Degtyarev–Shimada, Theorem 2.2](https://doi.org/10.2969/jmsj/06830975) · [Sign convention](src/HodgeFermatPhamIntersectionSigns.lean) · [Geometric rows and determinant](src/HodgeFermatPhamCompleteRows.lean)

| Ordered cycle | Columns with $+1$ | Columns with $-1$ |
|---|---|---|
| Base | 0, 8, 11 | 2, 4, 13 |
| Last-coordinate rotation | 2, 6, 13, 15, 16 | 0, 8 |

All remaining entries are zero. Column numbers start at zero.

Columns $7,9,12,17,18,19,20$ are disjoint from every signed chamber in both cycles, so all fourteen evaluations vanish. [Signed cycles and disjointness](src/HodgeFermatPhamAnchorIntersection.lean)

The unrotated Pham cycle has intersection number $+1$ with the first Yang–Yu plane (column $0$) on the official rational fourth homology. Their unique common point is $[1:0:0:0:-\zeta^2:0]$. The sixteen incident chambers form one oriented local four-cycle. In the paired real coordinates $(1,3,2,5)$ their alternating coefficients cancel their orientation changes. The normal projection carries that cycle to the local class of the normalized projective plane. The sign is calibrated against a single positive shuffle of its explicit plane chain at a quadratic with two distinct roots. [Actual intersection and comparison with the formula](src/HodgeFermatPhamFirstPositiveIntersection.lean) · [The unique geometric intersection](src/HodgeFermatPhamPositiveVertex.lean) · [The regular branch of the plane chain](src/HodgeFermatPhamPlaneCalibration.lean)

The coordinate transposition exchanging $z_2$ and $z_4$ carries the first plane to column $13$ (the fourteenth plane). Three explicit five-chains on the cubic give the change of orientation of the signed Pham cycle. Its intersection with this plane is $-1$. For all 28 entries with nonzero anchor exponent, the plane and chamber images share a single vertex, with 16 incident chambers. These include 15 entries whose predicted intersection number is zero. [Signed boundary under the transposition](src/HodgeFermatPhamSymmetricIntersectionPrism.lean) · [Negative geometric intersection](src/HodgeFermatPhamSymmetricIntersection.lean) · [Supports for all 42 pairs](src/HodgeFermatPhamAnchorVertex.lean)

Both ordered Pham cycles have intersection number zero with the second Yang–Yu plane (column $1$), although each chamber union meets it at $[1:0:0:0:-\zeta^2:0]$. The transposition $z_1\leftrightarrow z_3$ preserves its equation $z_1+z_3=0$ and fixes $z_5$, the rotated coordinate. In standard coordinates the transposition reorders one pair. The transverse normalization fixes the same oriented intersection functional on all of rational fourth homology. For each cycle a five-chain on the cubic bounds its sum with the swapped cycle. The resulting negative sign forces its evaluation to vanish, also on the integral lift. [Plane and functional invariance](src/HodgeFermatPhamSecondSwapFunctional.lean) · [Orientation reversal on both cycles](src/HodgeFermatPhamSecondSwapOrientation.lean) · [Zero evaluations and common point](src/HodgeFermatPhamSecondIntersection.lean)

Of the 29 zero entries, fourteen are disjoint intersections and fifteen are point intersections. For the nonzero entries, signed transpositions and common cube-root scalings of coordinate pairs reduce the computation to the calibrated plane or a disjoint plane. A rotation $R_j$ of one non-anchor coordinate satisfies $c+R_jc+R_j^2c=0$ already as a chain. This fixes the remaining signs when the anchor exponent is one. [Zero evaluations](src/HodgeFermatPhamZeroIntersections.lean) · [Three-term relation](src/HodgeFermatPhamAxisRotation.lean) · [Covariance](src/HodgeFermatPhamCovariance.lean) · [Finite certificates](src/HodgeFermatPhamRowCertificates.lean) · [Transport on homology](src/HodgeFermatPhamRowTransport.lean)

For the thirteen point intersections beyond the second plane, the table gives the actual coordinate exchange. Columns and homogeneous coordinates are indexed from zero. In the row labeled by $\alpha$, the two coordinates map by $(z_a,z_b)\mapsto(\alpha^{-1}z_b,\alpha z_a)$. This involution preserves the plane equation $\alpha z_a+z_b=0$ and the normalized intersection functional. Conjugation by the row rotation reduces the action on the Pham class to a transposition on its five non-anchor coordinates. A five-chain on the cubic realizes the sign change. [Plane symmetry](src/HodgeFermatPhamSwapPlane.lean) · [Conjugation](src/HodgeFermatPhamSwapConjugation.lean) · [Orientation on the base row](src/HodgeFermatPhamSwapSign.lean)

| Coordinates $(a,b)$ | Factor $\alpha$ | Base columns | Rotated columns |
|---|---|---|---|
| $(2,4)$ | $1$ | 3, 5 | 3, 5 |
| $(2,5)$ | $1$ | 6, 16 | — |
| $(3,4)$ | $1$ | 10 | 10 |
| $(1,3)$ | $1$ | 14 | 14 |
| $(4,5)$ | $1$ | 15 | — |
| $(1,5)$ | $\zeta$ | — | 4 |
| $(3,5)$ | $\zeta$ | — | 11 |

The evaluations at planes 11 and 6 give the identity matrix on the ordered pair of integral cycles. The two cycles split off a copy of $\mathbb Z^2$ from integral fourth homology. A combination with coefficients $a,b$ is divisible by $m$ exactly when $m$ divides both coefficients. [Integral lifts](src/HodgeFermatPhamIntegralTests.lean) · [Splitting and divisibility](src/HodgeFermatPhamRowSplitting.lean)

### Recovering integral plane coordinates

Write $N=9A^{-1}$. For an integer evaluation vector $v$, the two residues are $(Nv)_0$ modulo 9 and $((N_{5,*}/3)\cdot v)$ modulo 3. They identify the incidence cokernel with $\mathbb Z/9\oplus\mathbb Z/3$. We evaluate the 21 auxiliary tests directly on all 32 affine Pham generators. The calculation treats all 27 phase triples in a fixed pairing and transports the results by moving the anchor, permuting pairs and keeping the orientation sign. [Residues](src/HodgeFermatPlaneLatticeCongruences.lean) · [27 phase triples](src/HodgeFermatPhamCanonicalSigns.lean) · [Chart change](src/HodgeFermatPhamChartUndo.lean) · [Pair transformations](src/HodgeFermatPhamPairCovariance.lean) · [Coordinates](src/HodgeFermatPhamAuxiliarySlots.lean)

For a generator of period $(a+b\zeta_3)\lambda$ the two residues are $(8a+2b\bmod 9,\ b\bmod 3)$. Both vanish on every corrected generator, proving equality in rational homology of the images of the two integer lattices. Torsion-freeness then gives equality in integral homology. In particular, if $x$ passes the Hodge tests and $v$ is its vector of auxiliary intersections, each entry of $Nv$ is divisible by nine and the coefficient vector of $x$ is $Nv/9$. [Residue calculation](src/HodgeFermatPhamAuxiliaryResidues.lean) · [672 geometric evaluations and index one](src/HodgeFermatPhamAuxiliaryIntersections.lean) · [Torsion comparison](src/HodgeFermatPlaneLatticeTorsion.lean) · [Reconstruction](src/HodgeFermatIntegralHodge.lean)

### Plane incidence

Each plane in Yang and Yu's list has a split complex linear parametrization, and the sum of six cubes vanishes on it. Transporting the normalized projective-plane four-cycle along this parametrization gives a generator of the plane's rational fourth homology. Its inclusion defines `yangYuClass i` in the official fourth homology of the cubic. The source uses the fifth plane printed in the authors' corrected appendix. [Coordinate list](src/HodgeFermatPlanes.lean) · [Plane generators](src/HodgeFermatPlaneClasses.lean) · [Yang and Yu, §6 and Appendix A](https://cam.tju.edu.cn/research/downAchiev.php?id=706)

For all 441 ordered pairs, the projective intersection is the projectivization of the embedded kernel of the explicit three-by-three restriction matrix. Applying the incidence rule to the complex kernel dimensions 0, 1, 2 and 3 gives the published entries 0, 1, −1 and 3 respectively. The proof computes the minors over the Eisenstein integers and compares the result with complex rank and nullity. The integer matrix has determinant 27. Its product with the stated coefficients of the squared hyperplane class is the vector of ones. [Geometric intersections](src/HodgeFermatPlaneIntersections.lean) · [Exact minors](src/HodgeFermatIncidence.lean) · [Rank and nullity](src/HodgeFermatIntersectionDimension.lean) · [Determinant and degrees](src/HodgeFermatPlaneGram.lean)

## Intersection with the standard plane

Let $Q$ be the plane cut out by the three equations $x_{2i}+x_{2i+1}=0$. The relative group $H_4(X,X\setminus Q;\mathbb Q)$ is one-dimensional. An affine chart along $Q$ has two complex normal coordinates. Excision and the exact sequence of a triple restore the line omitted by the chart, using vanishing in degrees four and five along that line. The vendored triple-sequence proof is copyright 2026 Jack McCarthy and distributed under the Apache License 2.0. [License](LICENSES/Apache-2.0.txt) · [Triple chains at the upstream revision](https://github.com/Deicyde/hatcher-at/blob/8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb/Hatcher/Singular/TripleChains.lean) · [Normal coordinates](src/HodgeFermatPlaneThom.lean) · [Vanishing along the line](src/HodgeFermatCubicLinePurity.lean) · [Relative group](src/HodgeFermatPlanePurity.lean)

The functional `StandardPlane.intersection` takes an **absolute** class in the official $H_4(X;\mathbb Q)$ to a rational number. On its projection domain, the class of the last Yang–Yu plane maps to the normalized fundamental class of the projective plane. Naturality and excision let this evaluation descend through localization at $Q$. Vanishing on the image of the complement and evaluation to one on the last Yang–Yu plane uniquely determine the functional. It vanishes on every class supported away from $Q$ and takes the value $+1$ on each paired-coordinate plane meeting $Q$ in one projective point. [Absolute and relative comparison](src/HodgeFermatRelativeComparison.lean) · [Functional on the cubic](src/HodgeFermatStandardPlaneIntersection.lean) · [Single-point evaluations](src/HodgeFermatTransverseIntersection.lean)

## Independence from 21 auxiliary planes

Permuting coordinates and multiplying individual coordinates by cube roots of unity carries any paired-coordinate plane to the standard plane and preserves the Fermat equation. On each plane the resulting change of parametrization is complex projective linear and preserves its normalized fundamental class. Composing the induced homology map with `StandardPlane.intersection` gives a rational functional on the absolute fourth homology of the cubic for each auxiliary plane. [Transport of plane classes and functionals](src/HodgeFermatPlaneTransport.lean)

Take the 21 auxiliary planes as rows and the 21 Yang–Yu planes as columns. The coordinate restrictions over the Eisenstein integers give 117 singleton intersections and 324 empty intersections. Their functional values are respectively one and zero. The mixed matrix has signed determinant **−27**. Lean checks the entries from the coordinates and checks the determinant by integer matrix products and triangularization. [Auxiliary coordinates, matrix and determinant](src/HodgeFermatAuxiliaryPlanes.lean) · [Restriction matrices](src/HodgeFermatAuxiliaryIncidence.lean) · [Projective intersections](src/HodgeFermatAuxiliaryGeometry.lean)

The evaluation matrix is invertible over the rationals, so the 21 Yang–Yu fundamental classes are linearly independent in the official fourth homology. The 20 differences from the last plane form a basis for the primitive Hodge classes inside their span. These two ranks are unconditional. [Evaluations, independence and primitive basis](src/HodgeFermatYangYuIndependence.lean)

## Hyperplane degree

Inclusion into projective five-space sends every paired-coordinate plane generator to the standard plane class. A homotopy through injective complex linear maps first removes the three paired coefficients. A second homotopy implements the permutation of coordinates. The four-skeleton calculation shows that the standard plane generates the ambient fourth homology. On the cubic, each plane therefore has degree one, and inclusion from the plane is injective in rational fourth homology. [Homotopies of planes](src/HodgeFermatPlaneHomotopy.lean) · [Coordinate permutations](src/HodgeProjectiveCoordinateHomotopy.lean) · [Ambient generator](src/HodgeProjectiveDegreeFour.lean) · [Degrees on the cubic](src/HodgeFermatGeometricDegree.lean)

The geometric degree equals evaluation against the Alexander–Whitney cup square of the restricted hyperplane cocycle on every rational four-class of the cubic. On the standard plane, capping the normalized generator with the hyperplane cocycle gives the line class, on which the cocycle evaluates to one. The cup square on projective five-space restricts to this square, and its evaluation is independent of the chosen simplex frames. [Projective frames](src/HodgeProjectiveAmbientFrames.lean) · [Cup square and frame independence](src/HodgeProjectivePlaneDegreeCheck.lean) · [Ambient comparison](src/HodgeProjectiveHyperplaneSquare.lean)

The degree of any rational combination of the 21 classes is the sum of its coefficients. The twenty differences from the final plane span exactly the degree-zero part of the plane span. Both statements hold before any comparison with homological intersection numbers. [Plane-span theorem](src/HodgeFermatGeometricDegree.lean)

## Hyperplane sections on the cubic

The hyperplane sections of all 21 planes represent a single nonzero class in the rational second homology of the cubic. An explicit singular two-cycle on any projective line has hyperplane degree one, as verified by its winding on the boundary of a triangle. Each plane has second Betti number one, so every line in a plane represents the hyperplane cap of that plane's normalized four-class. [Normalized line cycle](src/HodgeFermatSharedLine.lean) · [Second homology of a plane](src/HodgeFermatPlaneCapLine.lean)

Two additional Fermat planes connect the original planes through 22 line intersections. For every edge of this tree, an exact calculation over the Eisenstein integers proves that the complex intersection of the two planes is a projective line. Following these common lines identifies the caps already on the union of the 23 planes. The capped difference of any two named plane cycles is the boundary of a rational three-chain supported on that union. [Tree and intersections](src/HodgeFermatLineTree.lean) · [Supported bounding chains](src/HodgeFermatPrimitiveCap.lean)

If `L` is the common curve class and `x` belongs to the span of the 21 planes, then `h ∩ x = deg(x) • L`. The twenty differences from the final plane span precisely the kernel of hyperplane cap **inside this span**. For any cycle in the cubic representing such a degree-zero combination, its capped chain bounds in the cubic. [Cap formulas and kernels](src/HodgeFermatPrimitiveCap.lean)

## Smooth representatives and primitive Hodge classes

On the affine parameter plane `t₀ + t₁ + t₂ = 1`, the vector `((t₁ − t₀) + i(t₂ − t₀), t₀t₁t₂, 0)` never vanishes. Its projectivization gives a globally smooth extension of a triangle in the coordinate line. Subtracting the constant triangle at infinity makes a cycle. Boundary winding gives it hyperplane degree one, and the line's single two-cell identifies its class with the original normalized generator in the line itself. [Polynomial line cycle](src/HodgeFermatSmoothLine.lean) · [Homology comparison](src/HodgeFermatLineCycleComparison.lean)

The shuffle product of two copies of that cycle, pushed through multiplication of binary linear forms and the plane parametrization, has a globally smooth extension on each simplex. Dividing the ordered product by two gives the established normalized plane class. The smooth and original representatives differ by the boundary of a five-chain on the same plane. This works for every paired-coordinate Fermat plane. [Smooth product](src/HodgeFermatSmoothPlane.lean) · [Normalized class and bounding chain](src/HodgeFermatPrimitiveHodge.lean)

All 21 plane classes satisfy the official smooth off-diagonal period tests. A rational combination of these classes is primitive exactly when the coefficients sum to zero. This identifies the subspace for which the twenty independent differences give the displayed basis. [Primitive Hodge span](src/HodgeFermatPrimitiveHodge.lean) · [Primitive basis](src/HodgeFermatYangYuIndependence.lean)

## The period kernel and primitive classes

Multiplying one coordinate by a primitive cube root induces a concrete action on fourth homology. Its cube is the identity. Integrating an ambient form on a rotated smooth chain equals integrating the pulled-back form on the original chain. If the form has eigenvalue ζ, a single nonzero period λ supplies two rationally independent values, λ and ζλ. [Geometric action](src/HodgeFermatSymmetry.lean) · [Chain-level pullback](src/HodgeFermatPeriodAction.lean)

Let $R$ rotate one coordinate and let $L$ be the residue period on fourth homology. The map $x\mapsto (L(x),L(Rx))$ vanishes on every diagonal class. Its values on the Pham class $c$ and on $Rc$ are rationally independent. Indeed, $L(c)\ne0$ and $c+Rc+R^2c=0$, so a rational dependence would give a rational root of $t^2+t+1$. The fourth Betti number is 23, and the 21 independent plane classes exhaust the resulting kernel. Each diagonal cycle is homologous in the cubic to a smooth cycle on their union. [Rank argument](src/HodgeFermatResiduePlaneSpan.lean) · [Official fourth Betti number](src/HodgeFermatFourHomology.lean) · [Middle-degree support](src/HodgeFermatMiddleHodge.lean)

## The 32 Pham generators and the fourth Betti number

The 21 plane cycles, the rotated Pham cycle $Rc$, and $c$ together form a basis of the full rational fourth homology. In these coordinates, write $a$ for the coefficient of $c$, $b$ for the coefficient of $Rc$, and $\lambda=L(c)$. Then $L(x)=(a+b\zeta)\lambda$. Every rational pair $(a,b)$ occurs and the value determines it uniquely. In particular the full rational period image is $\lambda\mathbb{Q}(\zeta)$ and the kernel is precisely the plane span. [Plane and Pham basis](src/HodgeFermatResidueOrbit.lean) · [Period coordinates](src/HodgeFermatPeriodCoordinates.lean) · [Single-period theorem](src/HodgeFermatSinglePeriod.lean)

Let $U$ be the last affine chart of the cubic $X$, let $c$ be its signed Pham cycle, and let $T$ rotate all five affine coordinates simultaneously by a primitive cube root $\zeta$. The 32 translates of $c$ form a basis of $H_4(U;\mathbb Q)$. Mapping them into the official projective homology gives the rational exact sequence

$$
0\longrightarrow \operatorname{im}(1+T+T^2)
\longrightarrow H_4(U;\mathbb Q)
\longrightarrow \ker\bigl(\deg:H_4(X;\mathbb Q)\longrightarrow\mathbb Q\bigr)
\longrightarrow 0.
$$

The norm image has dimension 10, so the degree kernel has dimension $32-10=22$. A degree-one plane splits the degree map, giving $\dim_{\mathbb Q}H_4(X;\mathbb Q)=23$. The theorem `official_pham_presentation` proves surjectivity, equality of the kernel with the norm image, finite dimensionality, and the Betti number together. This is the rational cubic-fourfold case of Looijenga’s sequence (4.1). [Official presentation and degree kernel](src/HodgeFermatFourHomology.lean) · [Norm projector](src/HodgeFermatBetti.lean) · [Looijenga, Lemma 1.1 and §4](https://arxiv.org/html/2602.16599v1#S4)

On $U$ the equation is $\sum_{i=0}^4 z_i^3=1$. A deformation retract identifies its singular homology with that of a join of five triples of points, built from 243 four-simplices. Deleting the barycentres of 32 selected chambers makes the join contractible. Excision at these points gives 32 one-dimensional local groups. The signed chamber cycles realize the geometric translates, and the chamber maps detect their linear independence. [Affine retraction](src/HodgeFermatAffineSkeleton.lean) · [Singular realization](src/HodgeFermatBettiRealization.lean) · [Contraction](src/HodgeFermatJoinContraction.lean) · [Excision](src/HodgeFermatJoinExcision.lean) · [Detection](src/HodgeFermatJoinDetection.lean)

For compactification, exactness of the pair $(X,U)$ and the deck action at infinity identify its relations. A coordinate flag in the hyperplane at infinity computes $\dim H_4(X,U;\mathbb Q)=1$. The only possible contribution is $H_0$ of the affine cubic surface with two complex normal directions. A nonzero plane class detects the relative group. Consequently the affine image is the whole degree kernel. [Compactification relations](src/HodgeFermatInfinityPresentation.lean) · [Coordinate flag](src/HodgeFermatFlagBounds.lean) · [Normal degree shifts](src/HodgeFermatFlagThomComplex.lean) · [Affine stratum homology](src/HodgeFermatFlagFibres.lean) · [Looijenga’s integral presentation, §2](https://arxiv.org/abs/1005.1733)

## The double-pole integral on the closed Pham cycle

On the positive chamber put $y_i=t_i^2/(\sum_j t_j^6)^{1/3}$, with $\sum_i t_i=1$. The determinant with rows $y,\partial_1y,\ldots,\partial_4y$ gives the density $16\prod_i t_i/(\sum_j t_j^6)^{5/3}$. Write $J$ for its integral over the real four-simplex. Lean proves $J>0$ and computes the affine Euler-contraction period on $c$ as $(1-\zeta)^5J$. [Smooth cycle](src/HodgeFermatPhamCycle.lean) · [Density and positivity](src/HodgeFermatPhamChamber.lean) · [Official simplex integral](src/HodgeFermatPhamAffinePeriod.lean)

Let $F=\sum_{j=0}^5 x_j^3$. The projective rational five-form $\Omega/F^2$ is invariant under a change of homogeneous lift, and its six chart representatives are holomorphic on the complement with vanishing real exterior derivative. Above $[y:-1]$, use the tube $[s y:-1]$ with $|s-1|=R$ and $0<R\leq 1/2$. The defining cubic along it is $s^3-1$ and winds once positively. Integrate counterclockwise in $s$ first and then over the four oriented simplex directions. Its radial factor is $s^4/(s^3-1)^2$, so Cauchy’s first-derivative formula gives

$$
\frac{1}{2\pi i}\oint_{|s-1|=R}\frac{s^4}{(s^3-1)^2}\,ds=\frac29,
\qquad
\operatorname{tubePeriod}_R(c)=\frac29(1-\zeta)^5J\ne0.
$$

The normalized integral has the same factor $2/9$ on every smooth chain supported in $U$. For a diagonal action with five affine weights $w_0,\ldots,w_4$, the mixed form transforms by $\prod_i w_i$ on all ambient matrices. The pure Griffiths test therefore has period $(\prod_i w_i)\lambda$ on each of the 32 translated closed Pham cycles, equal to the normalized tube integral there for every $0<R\leq 1/2$. [Ambient character](src/HodgeFermatResidueDiagonalAction.lean) · [Pure test on the translates](src/HodgeFermatGriffithsCharacter.lean)

Sweeping $c$ around the normal loop also gives a singular five-chain in the complement whose boundary is zero. The integral theorem evaluates the parametrized tube by iterated integration. [Homogeneous form and tube](src/HodgeFermatResidueTube.lean) · [Closedness in the six charts](src/HodgeFermatResidueClosed.lean) · [Normal contour](src/HodgeFermatResidueContour.lean) · [Tube period](src/HodgeFermatResiduePeriod.lean) · [Translated periods](src/HodgeFermatResidueTranslates.lean) · [Closed prism chain](src/HodgeFermatResiduePrism.lean)

The Jacobian ideal of $F$ is $(x_0^2,\ldots,x_5^2)$. Squarefree monomials give a basis of its quotient in each degree, with ranks $1,20,1$ in degrees $0,3,6$. Under each coordinate rotation the numerator $\Omega$ contributes one factor of $\zeta$. The simultaneous all-ones character therefore occurs only for the constant numerator class at pole order two, with Griffiths indices $(3,1)$. [Jacobian quotient](src/HodgeFermatResidueJacobian.lean) · [Graded dimensions](src/HodgeFermatResidueGrading.lean) · [Character and pole order](src/HodgeFermatResidueCharacter.lean)

The 32 tube values determine a unique rational-linear functional on the degree kernel and extend to the official fourth homology, which also admits a rotation eigenfunctional taking the computed nonzero value on $c$. [Homology functionals and uniqueness](src/HodgeFermatPhamSurvival.lean)

## The global smooth residue and its two components

Put $S(z)=\sum_i |z_i|^4$ and use the transverse vector $W_i(z)=\bar z_i^2/S(z)$, so $dF_z(W)=3$. Along the moving normal circle $z+tW(z)$ the normalized double-pole coefficient has two terms. Differentiating the numerator gives a $(3,1)$ form $A$. The quadratic term in the cubic denominator gives a $(4,0)$ form $K$. Both extend smoothly to the official ambient projector space. Their pullbacks agree with the homogeneous formulas on arbitrary differentiable lifts. Lean also identifies $A$ with a weighted Čech cocycle. [Smooth extension](src/HodgeFermatGlobalResidue.lean) · [Type of A](src/HodgeFermatGlobalResidueType.lean) · [Type of K](src/HodgeFermatGlobalResidueMixed.lean) · [Normal-circle integral](src/HodgeFermatGlobalResidueMeridian.lean) · [Čech comparison](src/HodgeFermatResidueWeights.lean)

The sum $M=A+K$ is closed along the cubic. On the chart $[y:-1]$ its restriction to the affine fibre differs from $2/9$ times the Euler contraction by the exterior derivative of an explicit smooth three-form. The four-dimensional affine chamber chain is closed, and simplex Stokes annihilates the exact term. Consequently the official period of $M$ on $c$ equals $\frac29(1-\zeta)^5 J$, the normalized tube integral. [Tangential closedness](src/HodgeFermatGlobalResidueClosed.lean) · [Affine primitive](src/HodgeFermatResidueComparisonHermitian.lean) · [Stokes for smooth chains](src/HodgeSmoothStokesChain.lean) · [Equality on the closed cycle](src/HodgeFermatResidueChamberPeriod.lean)

A smooth cycle that bounds a continuous chain in $X$ admits a smooth filling with the same boundary. The proof approximates a finite family of singular simplices compatibly on their faces and retracts a neighborhood onto the cubic. Thus integrating $M$ on smooth representatives determines a unique rational-linear functional $H_4(X;\mathbb Q)\to\mathbb C$. Its value on $[c]$ is the normalized tube period for every allowed radius. The package also constructs an extending singular cocycle. [Relative smoothing of fillings](src/HodgeSmoothRelativeFilling.lean) · [Neighborhood retraction](src/HodgeFermatResidueNeighborhood.lean) · [Descent and uniqueness](src/HodgeFermatResidueDescentContinuous.lean) · [Value on the official homology class](src/HodgeFermatResidueHomologyTest.lean)

On the positive chamber, $K$ has the additional real weight $(1-\sum_i y_i^5)/(1+\sum_i y_i^4)^2$. Its product with the chamber density has strictly positive integral. Summing the translated chambers gives a nonzero period of $K$ on $c$, so the period of $A$ differs from the tube value. To obtain a pure representative by an exact correction, one needs a global smooth $(3,0)$ potential $B$ with $(dB)^{4,0}=K$ along $X$. The half-sum of $dB(v)$ and $dB(iv)$ extracts this component on a holomorphic chart. [Positive integral](src/HodgeFermatResidueComparisonDensity.lean) · [The two periods differ](src/HodgeFermatResidueComparisonCorrectionPeriod.lean) · [Component extraction](src/HodgeFermatResiduePotentialRotation.lean) · [Classical residue comparison, Sertöz §§4.2–4.3](https://arxiv.org/html/1803.08068v2#S4)

Every point of the Fermat cubic lies on a projective line contained in the cubic. Restricting to these lines and applying Liouville's theorem proves that a function of strictly negative homogeneous degree on the punctured cone vanishes if its restrictions to the lifted lines are holomorphic. This supplies a vanishing statement for scalar coefficients relevant to the potential equation. [Lines through every point](src/HodgeFermatResidueCoveringLines.lean) · [Negative-degree vanishing](src/HodgeFermatResidueCanonical.lean)

The uncorrected component $A$ fails the tangential closedness condition of the official test. If it were closed, the coefficient of $K=M-A$ in a holomorphic volume frame would be holomorphic. On the explicit line $[3:-6:4:5:t:-t]$ this coefficient is nonzero at $t=0$ and tends to zero at infinity, contradicting Liouville's theorem. [Line and coefficient](src/HodgeFermatResidueCorrectionLine.lean) · [Chart evaluation](src/HodgeFermatResidueLineFrame.lean) · [Failure of the official test](src/HodgeFermatResidueRawTest.lean)

The conjugate of $K$ is a smooth $(0,4)$ form on the Fermat graph atlas. Applying the verified Koppelman operator and conjugating gives a smooth intrinsic $(3,0)$ potential $B_X$ with $(dB_X)^{4,0}=K$. Each graph chart reads its four coordinates as ratios of entries in a projector column. Pulling its local potential back by this readout and weighting by a subordinate partition gives an ambient extension on a neighborhood of $X$. A smooth cutoff extends the sum to the whole projector space. [Top coefficient and transitions](src/HodgeFermatResidueIntrinsicCorrection.lean) · [Intrinsic potential](src/HodgeFermatResidueIntrinsicPotential.lean) · [Ambient extension](src/HodgeFermatResidueAtlasExtension.lean)

Factoring each normalized chart through a graph chart transports the potential and its tangential derivative. The globally smooth form $M-dB$ therefore satisfies the official closed $(3,1)$ test on every holomorphic lift and has the same periods as $M$ on every smooth closed representative. Its value on $c$ is the normalized double-pole tube value. [Graph factorization](src/HodgeFermatResidueGraphFactor.lean) · [Potential equations](src/HodgeFermatResidueGraphPotential.lean) · [Official residue and its period](src/HodgeFermatPureGriffiths.lean) · [Andersson, Proposition 8.1](https://doi.org/10.1007/s12220-018-0078-3)

The classical Green operator gives a second expression for the intrinsic potential via $\bar\partial^*G\overline K$. The Lean construction above uses the explicit projective integral. [Demailly, Chapter VI §7](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=309) · [Verified integral operator](src/HodgeFermatKoppelmanSmoothTop.lean)

## The Bochner–Martinelli kernel on four complex coordinates

Write $s(z)=\sum_{j=1}^4|z_j|^2$ and $dV=\prod_{j=1}^4 dx_j\,dy_j$. For $\varepsilon>0$, the smooth coefficients $K_{j,\varepsilon}=\bar z_j/(s+\varepsilon)^4$ have antiholomorphic divergence

$$
\sum_{j=1}^4 \frac{\partial K_{j,\varepsilon}}{\partial\bar z_j}
=\frac{4\varepsilon}{(s+\varepsilon)^5}.
$$

Its integral over $\mathbb C^4$ equals $\pi^4/6$ for every $\varepsilon>0$. The proof transfers the product volume to eight orthogonal real coordinates and evaluates the radial integral using the primitive $\tfrac12(r^2/(r^2+\varepsilon))^4$. [Wirtinger computation](src/HodgeFermatMartinelliRegularized.lean) · [Lebesgue mass](src/HodgeFermatMartinelliMass.lean)

Multiplying the divergence by $6/\pi^4$ gives a probability density $\rho_\varepsilon$. The dilation $z=\sqrt\varepsilon\,w$ takes $\rho_\varepsilon(z)\,dV(z)$ to $\rho_1(w)\,dV(w)$. Dominated convergence gives $\int\rho_\varepsilon\varphi\,dV\to\varphi(0)$ as $\varepsilon\downarrow0$ for every bounded continuous test, including functions with values in a real Banach space. [Dilation and convergence](src/HodgeFermatMartinelliWeakLimit.lean) · [Normalized divergence theorem](src/HodgeFermatMartinelliDiagonal.lean)

The singular coefficients $K_j=\bar z_j/s^4$ are locally integrable, and their divergence vanishes off the origin. For every compactly supported complex-valued $C^1$ test, passing to the limit in integration by parts proves the distributional identity

$$
-\frac{6}{\pi^4}\sum_{j=1}^4\int_{\mathbb C^4}K_j\,\frac{\partial\varphi}{\partial\bar z_j}\,dV=\varphi(0).
$$

The pairing is complex bilinear. [Local integrability](src/HodgeFermatResidueMartinelli.lean) · [Off-origin derivatives](src/HodgeFermatResidueMartinelliDerivative.lean) · [Coefficient limits](src/HodgeFermatMartinelliCoefficientLimit.lean) · [Integration by parts](src/HodgeFermatMartinelliByParts.lean) · [Distributional identity](src/HodgeFermatMartinelliCurrent.lean)

## The diagonal on the projective Fermat cubic

At each point of the cubic $X$, choose a nonzero homogeneous coordinate and solve the local cubic equation for a second nonzero coordinate. A local branch of the cube root gives a chart with four complex parameters. On an overlap the transition $T$ is biholomorphic and its real Jacobian satisfies

$$
\det_{\mathbb R} DT=|\det_{\mathbb C}DT|^2>0.
$$

For a compactly supported $C^1$ test on the overlap, the translated Bochner–Martinelli integral in the target chart and its change of variables in the source chart both equal the test value at the center. The positive Jacobian multiplies the integrand, and the Jacobians multiply on triple overlaps. The regularized integrals agree for each positive regularization parameter and converge to the same point evaluation. [Four-parameter charts](src/HodgeFermatMartinelliAtlas.lean) · [Transition derivatives](src/HodgeFermatMartinelliTransitions.lean) · [Translated local identity](src/HodgeFermatMartinelliLocalDiagonal.lean) · [Change of variables](src/HodgeFermatMartinelliChangeOfVariables.lean) · [Signed overlap formula](src/HodgeFermatMartinelliOrientedOverlap.lean)

For a $(0,4)$-form, pullback of the antiholomorphic volume frame contributes the complex factor $\overline{\det_{\mathbb C}DT}$. This factor obeys the triple-overlap cocycle law. Multiplying the signed diagonal evaluation of the target coefficient by the pulled-back frame gives the value of the pulled-back form at the center on every tuple of four real tangent vectors. [Antiholomorphic frame and diagonal evaluation](src/HodgeFermatMartinelliTopFrame.lean)

Choose a smooth partition of unity $\{\rho_i\}$ subordinate on $X$ to a finite subcover. Each chart applies its local integral to $\rho_i\varphi$, with the weight inside the derivative. Summing gives $\sum_i\rho_i(x)\varphi(x)=\varphi(x)$. For a continuous two-point test $\Phi(x,y)$ that is $C^1$ in the second variable in each chart, integrating the center against a finite measure $\mu$ pairs $\Phi$ with the diagonal measure $\Delta_*\mu$. This constructs the scalar diagonal term on $X\times X$. [Finite partition](src/HodgeFermatMartinelliPartition.lean) · [Coordinate tests](src/HodgeFermatMartinelliChartTest.lean) · [Diagonal pairing](src/HodgeFermatMartinelliFiniteDiagonal.lean) · [Fermat specialization](src/HodgeFermatMartinelliGluing.lean)

Expanding $\bar\partial(\rho_i\varphi)$ splits the scalar identity into the integrals of $\rho_i\bar\partial\varphi$ and $\varphi\bar\partial\rho_i$. Lean checks the integrability of both terms and proves that their sum over the charts equals $\varphi(x)$. For $\varphi=1$, the cutoff-derivative terms alone sum to $1$. [Local product formula](src/HodgeFermatMartinelliCutoff.lean) · [Global cutoff identity](src/HodgeFermatMartinelliParametrix.lean)

## Local primitives and the projective kernel

For a compactly supported $C^1$ coefficient $f$ on $\mathbb C^4$, convolution with the four locally integrable Bochner–Martinelli coefficients gives a $(0,3)$-form $u$. Lean projects its real exterior derivative onto type $(0,4)$ and proves $\bar\partial u=f\,d\bar z_1\wedge\cdots\wedge d\bar z_4$. A bump function gives this identity near any chosen point for a coefficient defined only on a Fermat chart. On overlaps, local primitives of the same top form differ by a $\bar\partial$-closed form. These differences satisfy the additive cocycle identity on triple overlaps. [Convolution](src/HodgeFermatKoppelmanLocal.lean) · [Type projection](src/HodgeFermatKoppelmanLocalForms.lean) · [Local primitive](src/HodgeFermatKoppelmanLocalHomotopy.lean) · [Overlaps](src/HodgeFermatKoppelmanLocalOverlap.lean)

For homogeneous lifts $w,z\in\mathbb C^6$, the Gram determinant $G(w,z)=\sum_{i<j}|w_i z_j-w_j z_i|^2$ is positive when the projective points differ. At a chart point $x$ with lift $W(x)$, the directional quadratic limit is $G(W(x),DW_x v)$. A complex linear change of tangent coordinates takes this positive form to the ordinary squared norm. Including its positive real Jacobian gives unit Dirac mass for the **frozen tangent kernel**. [Gram determinant](src/HodgeFermatKoppelmanGram.lean) · [Quadratic limit](src/HodgeFermatKoppelmanTangent.lean) · [Tangent metric and mass](src/HodgeFermatKoppelmanMetric.lean)

The horizontal Hefer form for the Fermat cubic contracts with $2\pi i z$ to give $F(z)-\alpha_0^3F(w)$. Lean verifies the radial cancellation, the target holomorphicity of the weighted component $\alpha_0^2 h$, and the differential and contraction identities for the source weight. [Fermat Hefer component](src/HodgeFermatKoppelmanHefer.lean) · [Weight identities](src/HodgeFermatKoppelmanHeferWeight.lean)

The source Leray factor uses the actual four derivatives of the cubic graph. If the solved affine coordinate is $w_j$ with zero-based index $j$, inserting the normal $N$ with $dF(N)=1$ first in the affine five-volume gives $(-1)^j/(3w_j^2)$. Its product with $2\pi i$ is the coefficient used in the chart formula. [Normal, graph determinant and residue factor](src/HodgeFermatKoppelmanLeray.lean)

For fixed $w$, polarize the evaluation variables to independent $z,t$, then set $t=\bar z$. The determinant has rows given by the weighted Hefer form, the normalized Leray row, and three derivatives of that row in $t$. Its exterior derivative in $t$ vanishes on the cubic where the denominator is nonzero. Restricting to $t=\bar z$ identifies this derivative with the $(0,4)$ component of the real exterior derivative. [Determinant exterior derivative](src/HodgeFermatKoppelmanOffExterior.lean) · [Normalized Leray row](src/HodgeFermatKoppelmanOffPolarized.lean) · [Polarized kernel](src/HodgeFermatKoppelmanOffDiagonal.lean) · [Antiholomorphic derivative](src/HodgeFermatKoppelmanDbar.lean)

With source slots ordered first, reordering the mixed wedge factors contributes thirteen inversions. Alternation over the three target arguments gives a factor of $3!$, so this coefficient is $-6$ times the ordered determinant. Multiplying by the source Leray factor and pulling back in the evaluation variable gives a target $(0,3)$-form. Its $\bar\partial$ vanishes whenever the source and evaluation projectors differ, including when the two points use different projective charts. [Mixed wedge signs and multiplicity](src/HodgeFermatKoppelmanOffWedge.lean) · [Off-diagonal derivative on the cubic](src/HodgeFermatKoppelmanProjective.lean)

The chart form is jointly $C^1$ off the diagonal. For a compact source set $K$ in one chart, a continuous complex coefficient on $K$, and a locally finite source measure, the integral in the source variable is $\bar\partial$-closed at every target point outside the projective image of $K$. Lean verifies the hypotheses for differentiating the integral using joint regularity on a product neighborhood disjoint from the diagonal. [Joint regularity](src/HodgeFermatKoppelmanOffRegular.lean) · [Differentiation under the integral](src/HodgeFermatKoppelmanOffIntegral.lean) · [Integral outside the source support](src/HodgeFermatKoppelmanSeparated.lean)

For the displacement scaled by $2\pi i$, the normalized Leray row is divided by $2\pi i$. Scaling that row and its three derivative rows supplies the fourth power of the scaling factor. The corresponding flat numerical conversion is $(2i)^4[-6/(2\pi i)^4]=-6/\pi^4$. [Row and volume normalization](src/HodgeFermatKoppelmanNormalization.lean)

Subtracting multiples of the Leray numerator row from the three derivative rows cancels their quotient-rule terms. On setting $t=\bar z$, the determinant has denominator $G(w,z)^4$ and a numerator row linear in $\bar z-\bar w$. In a common chart the evaluated coefficient is bounded by $C\lVert y-x\rVert^{-7}$ near the diagonal, both for a varying source and for a varying target. In eight real dimensions the source integral converges absolutely near the singularity, including the graph residue factor and any continuous input coefficient, for each fixed tuple of three target vectors. [Exact cancellation](src/HodgeFermatKoppelmanSingularity.lean) · [Singularity bounds](src/HodgeFermatKoppelmanSingularityBound.lean) · [Integrability of the chart form](src/HodgeFermatKoppelmanIntegrability.lean)

Along $y=x+\lambda v$ with $v\ne0$, multiplying the determinant coefficient by $|\lambda|^8/\bar\lambda$ yields an explicit limit as $\lambda\to0$ through nonzero complex values. Both the numerator and denominator use the derivative of the actual graph at $x$ in this limit. The source residue factor reduces the resulting five-row determinant to four polarized Gram covectors evaluated on a graph tangent basis. On conjugate graph tangents, this four-row determinant is the positive real Jacobian of the tangent frame times the conjugate coordinate determinant. [Directional principal coefficient](src/HodgeFermatKoppelmanBlowup.lean) · [Normal and tangent cofactors](src/HodgeFermatKoppelmanCofactor.lean) · [Identification with the frozen metric](src/HodgeFermatKoppelmanCofactorMetric.lean)

On the fixed annulus $1\le\lVert v\rVert\le2$ in chart coordinates, the rescaled nonlinear determinant converges against every continuous scalar test to this directional profile. For a triple $b$ of fixed chart vectors, the same limit for the normalized Leray chart form has numerator $-(6/\pi^4)J\,\overline{\det(v,b)}$, where $J$ is the positive Jacobian of the tangent frame, and denominator $G(W(x),DW_xv)^4$. [Weak limit on the annulus](src/HodgeFermatKoppelmanAnnulus.lean) · [Normalized Leray chart form](src/HodgeFermatKoppelmanLerayLimit.lean)

Take a compactly supported $C^1$ cutoff $\varphi$ whose Wirtinger derivatives in the tangent frame vanish off this annulus. Pairing these derivatives with the rescaled Leray chart form on the four complementary triples of frame vectors gives a flux tending to $\varphi(0)$. A smooth bump equal to one in the unit ball and vanishing outside the ball of radius two therefore gives limiting flux $+1$ for the actual chart kernel. [Cutoff flux and unit mass](src/HodgeFermatKoppelmanFlux.lean)

## The local distributional identity for the projective kernel

Fix a source point $x$ in a Fermat graph chart $A$. Write $K_i(x,y)$ for the Leray three-form evaluated on the oriented triple complementary to chart direction $i$. For every $C^1$ test $f$ supported on a compact subset of $A$, the four ordinary chart Wirtinger derivatives satisfy

$$
\frac{1}{\pi^4}\sum_{i=1}^{4}\int_A K_i(x,y)\,\frac{\partial f}{\partial\bar y_i}(y)\,dy=f(x).
$$

Here $dy$ denotes real eight-dimensional Lebesgue volume. The factor $-6$ from the mixed wedge is included in $K_i$. On the punctured chart, the vanishing exterior derivative gives a zero pairing by integration by parts. Excision at radius $t$ contributes $t^8$ from volume and $t^{-1}$ from the cutoff derivative. The bound of order $\lVert y-x\rVert^{-7}$ gives absolute integrability, and the annular flux with the moving weight $f(x+tv)$ tends to $f(x)$. [Punctured Stokes identity](src/HodgeFermatKoppelmanStokes.lean) · [Moving cutoff weight](src/HodgeFermatKoppelmanCutoffError.lean) · [Dilation](src/HodgeFermatKoppelmanDilationTest.lean) · [Excision](src/HodgeFermatKoppelmanExcision.lean) · [Chart-coordinate Dirac identity](src/HodgeFermatKoppelmanChartCurrent.lean)

For a two-point test $\Phi(x,y)$ continuous on $S\times A$ and $C^1$ in $y$, each target slice may have its own compact support in $A$. Integrating the target pairing first and then the source $x$ against $\rho\,d\mu$ on a compact $S\subset A$ gives $\int_S \rho(x)\Phi(x,x)\,d\mu(x)$ for every locally finite $\mu$ and continuous $\rho$ on $S$. [Local tests and iterated diagonal pairing](src/HodgeFermatKoppelmanChartDiagonal.lean)

On the projective cubic, a finite chart partition applies the local Leray pairing to each partition-weighted test. The sum gives $f(x)$ independently of the partition. For a continuous two-point test with chartwise $C^1$ target slices and a finite center measure $\mu$, the integrated sum equals the pairing with the diagonal measure $\Delta_*\mu$. [Projective scalar current and partition independence](src/HodgeFermatKoppelmanProjectiveCurrent.lean)

## The global integral on top antiholomorphic forms

For the projective two-point Leray kernel, changing target charts pulls its alternating three-form back by the derivative of the transition. On changing source coordinates by $T$, the kernel acquires $\det_{\mathbf C}DT$. The input $(0,4)$ coefficient contributes its complex conjugate, so the source integrand transforms by the positive real Jacobian $|\det_{\mathbf C}DT|^2$. Both laws hold for the actual kernel, including its assigned value on the diagonal. [Target transition](src/HodgeFermatKoppelmanTargetOverlap.lean) · [Source transition and density](src/HodgeFermatKoppelmanSourceOverlap.lean)

In a common chart each fixed frame coefficient obeys a uniform bound $C/\|y-x\|^7$ near the diagonal in eight real dimensions. A coordinate change in the source gives joint local absolute integrability for every pair of charts. Fubini's theorem then exchanges the source integral with testing the target derivative. On the overlap the test evaluates at the source point with the holomorphic determinant, and a source outside the test chart contributes zero by Stokes. [Diagonal bound](src/HodgeFermatKoppelmanJointBound.lean) · [Mixed-chart integrability](src/HodgeFermatKoppelmanMixedBound.lean) · [Mixed-chart weak formula](src/HodgeFermatKoppelmanMixedFubini.lean)

The normalized source integrals define a global $(0,3)$-form $Kf$ for every chartwise $C^1$ $(0,4)$-form $f$ on the Fermat cubic fourfold. The Bochner integral exists at every target point. The representatives agree on chart overlaps, their values are independent of the finite source partition, and $\bar\partial Kf=f$ holds against every compactly supported $C^1$ scalar test in every target chart. [Integrated forms](src/HodgeFermatKoppelmanIntegralForms.lean) · [Partition independence](src/HodgeFermatKoppelmanIntrinsic.lean) · [Global weak identity](src/HodgeFermatKoppelmanGlobalHomotopy.lean)

The operator is complex-linear and its output is $C^1$ on every chart. Near the source support the proof translates the source by the target, factors out the integrable singularity of order seven, and differentiates the remaining profile under the integral. The weak identity then gives the classical equation $\bar\partial Kf=f$ at every point on every four-tuple of tangent vectors. The theorem `projective_top_homotopy` uses the projective atlas and a partition chosen by compactness. [Local regularity at the singularity](src/HodgeFermatKoppelmanPrimitiveRegular.lean) · [Linearity](src/HodgeFermatKoppelmanLinearity.lean) · [Pointwise global homotopy](src/HodgeFermatKoppelmanGlobalRegular.lean)

## Smooth primitives and degree $(0,4)$ Dolbeault cohomology

For a smooth $(0,4)$-form $f$, the same projective integral $Kf$ is smooth. Writing the source as $a=y+h$ near the diagonal separates the fixed weight $\lVert h\rVert^{-7}$ from a smooth function of the target, source, and unit direction. At each finite order the target derivatives act on that function. Compactness gives uniform bounds on the differentiated profiles, and $\lVert h\rVert^{-7}$ remains integrable in eight real dimensions. The cutoff radius can depend on the differentiation order because each split represents the same integral. The compact part away from the diagonal is smooth by parameter differentiation. [Weighted parameter integral](src/HodgeFermatKoppelmanSmoothProfileIntegral.lean) · [Regularity off the diagonal](src/HodgeFermatKoppelmanSmoothFar.lean) · [Smoothness of the global primitive](src/HodgeFermatKoppelmanSmoothTop.lean)

The smooth Dolbeault complex in top degree uses compatible smooth sections in the projective graph charts. Its incoming differential sends a $(0,3)$-form to the $(0,4)$ part of its exterior derivative. The $(0,5)$ fiber vanishes because an alternating complex-antilinear five-form vanishes on a complex four-dimensional vector space. Thus every top form is closed. The identity $\bar\partial Kf=f$ gives a smooth primitive for every top form, so the quotient of closed forms by exact forms is the zero complex vector space. [Smooth atlas sections](src/HodgeFermatDolbeaultForms.lean) · [Dolbeault differential and quotient](src/HodgeFermatDolbeaultTop.lean) · [Surjectivity, vanishing of all classes and complex dimension zero](src/HodgeFermatDolbeaultVanishing.lean)

## Verification

The local homology, relative homotopy and double-simplex fundamental class proofs use Jack McCarthy’s Apache-2.0 Hatcher formalization at revision `8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb`. The port adapts the simplex weight identities and the proofs using the simplex and categorical APIs to Lean 4.33.1. [Upstream double-simplex proof](https://github.com/Deicyde/hatcher-at/blob/8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb/Hatcher/Singular/DoubleSimplexFundamentalClass.lean) · [License](LICENSES/Apache-2.0.txt)

In a checkout of this research branch, run the following command in the pinned formal-conjectures project, with its Lean toolchain and Mathlib cache installed. The script resolves inherited Lean sources through the Segre package manifest, checks their digests, compiles the complete import closure into a temporary directory, and audits the declarations listed in `Audit.lean`.

```sh
lake env python3 /path/to/open-math-agents/research/fermat-fourfold/verify.py "$PWD" --jobs 4
```

The integral kernel verification record lists the changed source digests, the modules rebuilt in the isolated environment, and the axioms of the added declarations. [Integral kernel verification record](integral-kernel-verified.log)

The pins are Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The official statement contains its original open theorem. The audit permits only `propext`, `Classical.choice`, and `Quot.sound` in the results reported here. [Audit list](Audit.lean) · [Replay script](verify.py) · [Global homotopy verification record](global-homotopy-verified.log) · [Smooth Dolbeault verification record](dolbeault-top-verified.log) · [Middle-degree verification record](middle-hodge-verified.log) · [Residue character verification record](residue-character-verified.log) · [Integral period lattice verification record](integral-period-lattice-verified.log)
