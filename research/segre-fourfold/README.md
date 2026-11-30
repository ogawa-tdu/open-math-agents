# Singular chains for the Segre fourfold

This research branch studies the Segre embedding of the product of two complex projective planes in projective 8-space. It uses the rational singular simplices, boundary and projector coordinates in the Left to Solve Hodge conjecture statement. The statements below concern this fourfold.

## The three cap products

Write C for a rational four-cycle on one plane, L for a rational two-cycle on its coordinate line, and h for a closed rational two-cochain on the plane. Suppose h caps [C] to the image of [L] and evaluates to 1 on L. Form the embedded two-cochain by adding the pullbacks of h along the two partial traces. Then the three four-cycles carried by point × plane, line × line, and plane × point cap to p, p+q and q, respectively. Here p and q are the images of the two line cycles at a fixed coordinate point. They are linearly independent. The calculation takes place in supported homology in the official ambient space. See `embedded_cap_three` and `ruling_independent` in [HodgeProductAssembly.lean](HodgeProductAssembly.lean).

The central four-cycle is the signed shuffle product of the two line cycles. Six four-simplices triangulate the product of their triangles. An explicit coboundary removes repeated-vertex evaluations; the two surviving terms give the two ruling classes. Prism three-chains identify each moving terminal point with the chosen fiber point. Degree-five shuffle chains show that the product class depends only on the input homology classes. See [HodgeProductCapClasses.lean](HodgeProductCapClasses.lean) and [HodgeShuffleHomology.lean](HodgeShuffleHomology.lean).

## Spanning and the remaining comparison

The two fiber projections split on the official fourth homology. The mixed shuffle lies in their joint kernel. Assuming the two single-plane evaluations above, the three surface classes are independent and their span has dimension 3. They span the whole fourth homology if that space is finite dimensional and has dimension at most 3. See [HodgeMiddleProjections.lean](HodgeMiddleProjections.lean) and [HodgeSurfaceIndependence.lean](HodgeSurfaceIndependence.lean).

Explicit closed-disk quotient maps describe how each complex projective space is obtained by attaching its open cell. In the product, the counts in real dimensions 0, 2, 4, 6 and 8 are 1, 2, 3, 2 and 1. The free rational cellular groups in degrees 3, 4 and 5 have dimensions 0, 3 and 0. See [HodgePlaneCells.lean](HodgePlaneCells.lean). A concrete singular triangle covers the coordinate projective line and collapses its boundary to a point. Subtracting its constant triangle gives a specified two-cycle. See [HodgeProjectiveLineCycle.lean](HodgeProjectiveLineCycle.lean) and [HodgeProjectiveLineQuotient.lean](HodgeProjectiveLineQuotient.lean).

## A specified cycle on the plane

Multiplying two binary linear forms gives a continuous map from the product of the two coordinate projective lines to the projective plane of binary quadratics. Define C as one half the pushforward of the shuffle of the two explicit line cycles. This is a rational four-cycle in the official complex. The two rulings through the chosen point both map to the original coordinate line, pointwise. The multiplicity two motivating the coefficient is visible in the ordered factorizations. See [HodgeQuadraticCycle.lean](HodgeQuadraticCycle.lean) and [HodgeQuadraticDegree.lean](HodgeQuadraticDegree.lean).

For this named C, Lean derives the single-plane cap equality itself from two inputs about h. Its normalized representative must evaluate to 1 on the specified triangle. Its pullback along quadratic multiplication must agree in cohomology with the sum of the two restrictions to the lines. The proof sends both ruling classes to the same line and uses the rational coefficient one half. The resulting cap table on the embedded fourfold and the conditional spanning statement are in [HodgeQuadraticBridge.lean](HodgeQuadraticBridge.lean).

The remaining upper-bound input is a surjection from the rank-three cellular group in degree four to the official singular H₄. The geometric first Chern cocycle with the stated evaluation and pullback law, the identification of these oriented geometric cycles with the fundamental classes in the official complex, and the identification of the embedded cocycle with the Segre hyperplane class remain to be formalized. The equation of one actual hyperplane section and the two simple branches on the middle surface are checked separately in [HodgeSegreSlice.lean](HodgeSegreSlice.lean). [HodgeSegreBridge.lean](HodgeSegreBridge.lean) gives a representative on the fixed union of the three surfaces for every supported four-cycle under the stated inputs.

The classical topological computations are in Hatcher, *Algebraic Topology*, §3.2. The hyperplane bundle of the Segre embedding is described in the Stacks Project. [Hatcher](https://pi.math.cornell.edu/~hatcher/AT/ATch3.2.pdf) · [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD).

## Replay

The pinned environment is Lean 4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that formal-conjectures checkout with its dependencies built, run

```sh
lake env bash /absolute/path/to/this/directory/verify.sh
```

The script builds the official statement, both earlier proof modules, all the new modules, and the audit. The recorded [audit](audit.txt) covers the 281 new public declarations. Their dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The upstream main theorem contains a placeholder and the new results are independent of it. The general Hodge conjecture remains open.

The original problem statement is by @Hennyrick. [Upstream source](https://github.com/lefttosolve2/open-math-agents/blob/ddbad7abcd5638cb168fceba18cc1c374793dc09/statements/wp-hodge-conjecture.lean). The bundled license and notices are included in [LICENSE](LICENSE) and [NOTICE](NOTICE).
