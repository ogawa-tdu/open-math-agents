# Relative singular excision on the Hodge formalization's pin

This source snapshot verifies relative singular homology and excision with coefficients in any suitable preadditive category. Its rational specialization takes the coefficient object `ModuleCat.of ℚ ℚ`.

## Verification

Unzip the archive and run `bash verify-excision.sh /path/to/formal-conjectures` from a shell with Lake and the project's toolchain available. The verification uses Lean 4.33.1 and checks the project's Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The checkout needs its Mathlib build already available. Python 3 coordinates the independent Lean invocations. Every invocation rebuilds the snapshot's modules into its local `.build` directory. Use `JOBS=1` for serial execution.

`ExcisionAudit.lean` prints the axioms of nine theorems, including the exact homology sequence and the actual relative-chain and relative-homology excision results. The verifier fails on placeholder declarations or a `sorryAx` audit dependency.

## Verified interface

- `Hatcher.Relative.pairSequence_exact` gives exactness of the singular homology sequence of the topological pair, with its connecting map.
- `TopCat.ExcisionCondition.homotopyEquivalences` proves that inclusions of the form `(B, A ∩ B) → (X, A)` induce a relative-chain homotopy equivalence when the two interiors cover the space.
- `TopPair.homotopyEquivalences_of_excision` gives the equivalent result for a pair map satisfying the embedding, range and closed-complement hypotheses.
- `Hatcher.Excision.coverChainMap_homotopyEquivalence` and `Hatcher.Excision.coverHomologyMap_isIso` present this result for Hatcher's actual `coverPairHom`, relative chain functor and relative homology functor.
- `Hatcher.Excision.deletedSubsetHomologyMap_isIso_of_closure_subset_interior` applies to the actual deletion map `(X ∖ Z, A ∖ Z) → (X, A)` under `closure Z ⊆ interior A`.

The adaptation of `BinaryCover.lean` uses Joël Riou's compiled chain equivalence and preserves the public cover, deletion-map, and homology theorem statements. Its auxiliary `CoverCondition.smallSimplicesCondition` produces Riou's `TopCat.SmallSimplicesCondition`. Code using Hatcher's newer subdivision implementation or its separate augmented small-chain machinery needs that implementation independently.

## Provenance

The original mathematical sources are distributed under Apache-2.0. The snapshot includes the license and retains source copyright notices. The source inventory with SHA-256 hashes is in `SOURCES.sha256`.

- `Excision/` is the transitive source closure of Joël Riou's excision theorem at commit `e224b606b87b917a82acb642f182e4558222e429`. The adapters use the pinned Mathlib's existing homotopy-equivalence declarations and adjust functoriality proofs, imports and explicit arguments across the two versions. [Upstream excision source](https://github.com/joelriou/excision/tree/e224b606b87b917a82acb642f182e4558222e429)
- `SSetPair.lean`, `HomologicalComplexKernels.lean` and `Relative.lean` are adapted from Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The pairwise cokernel arguments for functor categories come from the same revision's `CategoryTheory/Limits/FunctorCategory/Shapes/Kernels.lean`. [Upstream relative simplicial homology](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Relative.lean)
- `Hatcher/Singular/Relative.lean` and `Hatcher/Excision/BinaryCover.lean` are adapted from `8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb`. [Upstream Hatcher project](https://github.com/Deicyde/hatcher-at/tree/8246f1cb1fcc8a56ec0362024e8ca6be357d4aeb)
