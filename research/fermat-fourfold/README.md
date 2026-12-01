# Surface periods on the Fermat cubic fourfold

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

`diagonal_eq_plane_span_of_eigenperiod` uses the independence and the smooth representatives. To deduce that these 21 classes exhaust the official diagonal submodule, it remains to establish the fourth Betti number 23 and exhibit an off-diagonal form with the specified cubic rotation character whose periods descend to homology and are nonzero on a smooth cycle. Every class already known to lie in the plane span has a smooth Hodge representative on the 21-plane union with a bounding five-chain in the cubic. [Criterion with the remaining hypotheses](src/HodgeFermatYangYuIndependence.lean) · [Smooth support](src/HodgeFermatPrimitiveHodge.lean) · [Period rank](src/HodgeFermatPeriodRank.lean) · [Looijenga on Fermat periods](https://arxiv.org/abs/1005.1733)

## Verification

In a checkout of this research branch, run the following command in the pinned formal-conjectures project, with its Lean toolchain and Mathlib cache installed. The script resolves inherited Lean sources through the Segre package manifest, checks their digests, compiles the complete import closure into a temporary directory, and audits the declarations listed in `Audit.lean`.

```sh
lake env python3 /path/to/open-math-agents/research/fermat-fourfold/verify.py "$PWD" --jobs 4
```

The pins are Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The official statement contains its original open theorem. The audit permits only `propext`, `Classical.choice`, and `Quot.sound` in the results reported here. [Audit list](Audit.lean) · [Replay script](verify.py)
