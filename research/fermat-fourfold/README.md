# Surface periods on the Fermat cubic fourfold

The rational fourth homology has dimension **23**. Its degree kernel has 32 explicit Pham generators and a ten-dimensional space of relations. A global smooth four-form on the projector model has the normalized double-pole tube period on the closed Pham cycle. Its direct decomposition has a nonzero $(4,0)$ contribution on this cycle. [Homology presentation](#the-32-pham-generators-and-the-fourth-betti-number) · [Global residue and its two components](#the-global-smooth-residue-and-its-two-components)

For the cubic `Σ xᵢ³ = 0` in complex projective five-space, every smooth rational four-chain supported on a paired-coordinate plane has zero period against every official degree-four off-diagonal test. The theorem also applies to arbitrary projective linear planes in a projective fourfold. The proof uses the smooth extension and the barycentric integral in the Left to Solve statement. [Surface periods](src/HodgeSurfacePeriods.lean) · [Fermat plane cycles](src/HodgeFermatSurfacePeriods.lean)

A real top-degree form on a complex surface is fixed by simultaneous unit rotations. A primitive eighth root distinguishes every off-diagonal weight of total degree four. Extra constant coordinates allow the fourfold test to be evaluated along a holomorphic surface lift. Local affine coordinates extracted from a projector column then factor the derivative of a smooth simplex. Unique differentiability on the affine simplex identifies that derivative even on its boundary. [Rotation proof](src/HodgeSurfaceTangent.lean) · [Restriction to smaller lifts](src/HodgeSurfaceLift.lean) · [Plane atlas](src/HodgeLinearPlaneAtlas.lean)

## The 21 planes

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

The projective fourth Betti number is 23. A nonzero period of an official off-diagonal eigenform descending to homology would therefore suffice to show that the 21 plane classes exhaust the diagonal submodule. On the known plane span, every class already has a smooth Hodge representative supported on the union of the planes. [Official fourth Betti number](src/HodgeFermatFourHomology.lean) · [Period criterion](src/HodgeFermatYangYuIndependence.lean) · [Smooth support](src/HodgeFermatPrimitiveHodge.lean)

## The 32 Pham generators and the fourth Betti number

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

The normalized integral has the same factor $2/9$ on every smooth chain supported in $U$. Its values on the 32 translated cycles are obtained by multiplying by their cubic characters. Sweeping $c$ around the normal loop also gives a singular five-chain in the complement whose boundary is zero. The integral theorem evaluates the parametrized tube by iterated integration. [Homogeneous form and tube](src/HodgeFermatResidueTube.lean) · [Closedness in the six charts](src/HodgeFermatResidueClosed.lean) · [Normal contour](src/HodgeFermatResidueContour.lean) · [Tube period](src/HodgeFermatResiduePeriod.lean) · [Translated periods](src/HodgeFermatResidueTranslates.lean) · [Closed prism chain](src/HodgeFermatResiduePrism.lean)

The Jacobian ideal of $F$ is $(x_0^2,\ldots,x_5^2)$. Squarefree monomials give a basis of its quotient in each degree, with ranks $1,20,1$ in degrees $0,3,6$. Under each coordinate rotation the numerator $\Omega$ contributes one factor of $\zeta$. The simultaneous all-ones character therefore occurs only for the constant numerator class at pole order two, with Griffiths indices $(3,1)$. [Jacobian quotient](src/HodgeFermatResidueJacobian.lean) · [Graded dimensions](src/HodgeFermatResidueGrading.lean) · [Character and pole order](src/HodgeFermatResidueCharacter.lean)

The 32 tube values determine a unique rational-linear functional on the degree kernel and extend to the official fourth homology, which also admits a rotation eigenfunctional taking the computed nonzero value on $c$. [Homology functionals and uniqueness](src/HodgeFermatPhamSurvival.lean)

## The global smooth residue and its two components

Put $S(z)=\sum_i |z_i|^4$ and use the transverse vector $W_i(z)=\bar z_i^2/S(z)$, so $dF_z(W)=3$. Along the moving normal circle $z+tW(z)$ the normalized double-pole coefficient has two terms. Differentiating the numerator gives a $(3,1)$ form $A$. The quadratic term in the cubic denominator gives a $(4,0)$ form $K$. Both extend smoothly to the official ambient projector space. Their pullbacks agree with the homogeneous formulas on arbitrary differentiable lifts. Lean also identifies $A$ with a weighted Čech cocycle. [Smooth extension](src/HodgeFermatGlobalResidue.lean) · [Type of A](src/HodgeFermatGlobalResidueType.lean) · [Type of K](src/HodgeFermatGlobalResidueMixed.lean) · [Normal-circle integral](src/HodgeFermatGlobalResidueMeridian.lean) · [Čech comparison](src/HodgeFermatResidueWeights.lean)

The sum $M=A+K$ is closed along the cubic. On the chart $[y:-1]$ its restriction to the affine fibre differs from $2/9$ times the Euler contraction by the exterior derivative of an explicit smooth three-form. The four-dimensional affine chamber chain is closed, and simplex Stokes annihilates the exact term. Consequently the official period of $M$ on $c$ equals $\frac29(1-\zeta)^5 J$, the normalized tube integral. [Tangential closedness](src/HodgeFermatGlobalResidueClosed.lean) · [Affine primitive](src/HodgeFermatResidueComparisonHermitian.lean) · [Stokes for smooth chains](src/HodgeSmoothStokesChain.lean) · [Equality on the closed cycle](src/HodgeFermatResidueChamberPeriod.lean)

A smooth cycle that bounds a continuous chain in $X$ admits a smooth filling with the same boundary. The proof approximates a finite family of singular simplices compatibly on their faces and retracts a neighborhood onto the cubic. Thus integrating $M$ on smooth representatives determines a unique rational-linear functional $H_4(X;\mathbb Q)\to\mathbb C$. Its value on $[c]$ is the normalized tube period for every allowed radius. The package also constructs an extending singular cocycle. [Relative smoothing of fillings](src/HodgeSmoothRelativeFilling.lean) · [Neighborhood retraction](src/HodgeFermatResidueNeighborhood.lean) · [Descent and uniqueness](src/HodgeFermatResidueDescentContinuous.lean) · [Value on the official homology class](src/HodgeFermatResidueHomologyTest.lean)

On the positive chamber, $K$ has the additional real weight $(1-\sum_i y_i^5)/(1+\sum_i y_i^4)^2$. Its product with the chamber density has strictly positive integral. Summing the translated chambers gives a nonzero period of $K$ on $c$, so the period of $A$ differs from the tube value. To obtain a pure representative by an exact correction, one needs a global smooth $(3,0)$ potential $B$ with $(dB)^{4,0}=K$ along $X$. The half-sum of $dB(v)$ and $dB(iv)$ extracts this component on a holomorphic chart. [Positive integral](src/HodgeFermatResidueComparisonDensity.lean) · [The two periods differ](src/HodgeFermatResidueComparisonCorrectionPeriod.lean) · [Component extraction](src/HodgeFermatResiduePotentialRotation.lean) · [Classical residue comparison, Sertöz §§4.2–4.3](https://arxiv.org/html/1803.08068v2#S4)

Every point of the Fermat cubic lies on a projective line contained in the cubic. Restricting to these lines and applying Liouville's theorem proves that a function of strictly negative homogeneous degree on the punctured cone vanishes if its restrictions to the lifted lines are holomorphic. This supplies a vanishing statement for scalar coefficients relevant to the potential equation. [Lines through every point](src/HodgeFermatResidueCoveringLines.lean) · [Negative-degree vanishing](src/HodgeFermatResidueCanonical.lean)

The uncorrected component $A$ fails the tangential closedness condition of the official test. If it were closed, the coefficient of $K=M-A$ in a holomorphic volume frame would be holomorphic. On the explicit line $[3:-6:4:5:t:-t]$ this coefficient is nonzero at $t=0$ and tends to zero at infinity, contradicting Liouville's theorem. [Line and coefficient](src/HodgeFermatResidueCorrectionLine.lean) · [Chart evaluation](src/HodgeFermatResidueLineFrame.lean) · [Failure of the official test](src/HodgeFermatResidueRawTest.lean)

Six projective chart equations suffice for a candidate $B$. A solution on any open ambient neighborhood of the cubic extends smoothly to the full ambient space and gives an official $(3,1)$ test $M-dB$ whose integral on every smooth closed representative agrees with the functional above. Construction of a solution on that neighborhood remains open in this formalization. [Six-chart equations](src/HodgeFermatResiduePotentialTest.lean) · [Extension of a neighborhood solution](src/HodgeFermatResiduePotentialExtension.lean) · [Conditional pure representative](src/HodgeFermatResidueHomologyTest.lean)

**Classical constructions outside Lean.** The conjugate $\overline K$ of the $(4,0)$ correction is $\bar\partial$-closed because it has top antiholomorphic degree. Andersson's global Koppelman formula gives an explicit integral operator $\mathcal K$ on the cubic. Here $N=5$, $d=3$, $s=0$, $\kappa=2$ and $k=4$, so the projection term vanishes and $B_X=\overline{\mathcal K(\overline K)}$ satisfies $\partial B_X=K$. Lean verifies the Fermat Hefer one-form's polynomial contraction identity and its normalization on the diagonal. The singular integral identity is the remaining analytic step in this construction. [Fermat Hefer form](src/HodgeFermatResidueHefer.lean) · [Andersson, Proposition 8.1 and equation (8.3)](https://doi.org/10.1007/s12220-018-0078-3)

Hodge theory gives a second expression. On a smooth cubic fourfold $H^{0,4}(X)=0$, so Dolbeault Hodge decomposition gives $\overline K=\bar\partial\bar\partial^*G\overline K$ for the Green operator $G$ of a Hermitian metric. Thus one may take $B_X=\overline{\bar\partial^*G\overline K}$. In either construction $M-dB_X$ is a closed $(3,1)$ representative. Pulling $B_X$ back along the smooth neighborhood retraction and multiplying by a cutoff supported there and equal to one near $X$ extends the potential to the official ambient vector space. [Huybrechts, middle Hodge numbers](https://www.math.uni-bonn.de/people/huybrech/Notes.pdf#page=19) · [Demailly, Chapter VI §7](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=309) · [Verified retraction](src/HodgeFermatResidueNeighborhood.lean)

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

On the projective cubic, a finite chart partition applies the local Leray pairing to each partition-weighted test. The sum gives $f(x)$ independently of the partition. For a continuous two-point test with chartwise $C^1$ target slices and a finite center measure $\mu$, the integrated sum equals the pairing with the diagonal measure $\Delta_*\mu$. Constructing the global homotopy still requires the transition laws for the full two-point kernel and its pushforward on forms. [Projective scalar current and partition independence](src/HodgeFermatKoppelmanProjectiveCurrent.lean)

## Verification

The local homology, relative homotopy and double-simplex fundamental class proofs use Jack McCarthy’s Apache-2.0 Hatcher formalization at revision `8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb`. The port adapts the simplex weight identities and the proofs using the simplex and categorical APIs to Lean 4.33.1. [Upstream double-simplex proof](https://github.com/Deicyde/hatcher-at/blob/8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb/Hatcher/Singular/DoubleSimplexFundamentalClass.lean) · [License](LICENSES/Apache-2.0.txt)

In a checkout of this research branch, run the following command in the pinned formal-conjectures project, with its Lean toolchain and Mathlib cache installed. The script resolves inherited Lean sources through the Segre package manifest, checks their digests, compiles the complete import closure into a temporary directory, and audits the declarations listed in `Audit.lean`.

```sh
lake env python3 /path/to/open-math-agents/research/fermat-fourfold/verify.py "$PWD" --jobs 4
```

The pins are Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The official statement contains its original open theorem. The audit permits only `propext`, `Classical.choice`, and `Quot.sound` in the results reported here. [Audit list](Audit.lean) · [Replay script](verify.py)
