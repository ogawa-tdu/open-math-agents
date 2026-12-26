# Analytic Lefschetz (1,1) and local Poincaré–Lelong in Lean 4.33.1

This research companion uses the coordinate and homology model of the [Left to Solve Hodge problem](https://lefttosolve.com/p/wp-hodge-conjecture). It builds on [Kodaira generation](../hodge-kodaira/src/HSPMain.lean). The original Hodge problem stays open.

[Source archive and replay scripts](Hodge-Lelong-4.33.1.zip) · [Japanese guide](README.ja.md) · [Audit](audit.log) · [Dependency fingerprints](stage.log)

## Proven without a Chow hypothesis

- [Lefschetz in the analytic category](src/HPLDivisor.lean) represents a positive integral multiple of any rational class whose period reading is of type (1,1) as the difference of the Chern classes of two smooth connected effective analytic Cartier divisors in complex dimension at least two. With an integral cocycle representative [there is no clearing factor](src/HPLMoving.lean). The comparison is in rational cohomology.
- [The Chern class of the local equations](src/HPLChern.lean) agrees with the class of the line bundle on the prescribed cover. This argument uses logarithmic descent. [Homological support](src/HPLHomology.lean) on a threefold follows by cap product and a neighborhood retraction. This proves a statement about pushforward images. It leaves identification with specific oriented fundamental cycles open.
- [First jets](src/HPLJetAtlas.lean) and a [measure-zero argument](src/HPLBertini.lean) give transverse sections. [Connectedness](src/HPLDescent.lean) uses the reciprocal height of the quotients by a distinguished section. [Smooth hyperplane sections](src/HPLCut.lean) can avoid a countable set.
- [Poincaré–Lelong in normal coordinates](src/HPLMassIntrinsic.lean) holds for arbitrary pairs of complex directions at transverse zeros, including the metric term. The singular part of the complex Hessian with normalization four times the Wirtinger derivatives is supported on the normal coordinate hyperplane and has coefficient $2\pi u_1\overline{v_1}$. [The complement formula and change of frame](src/HPLComplement.lean) and [multiplicity on holomorphic curves](src/HPLSlice.lean) are separate results. The full global current identity for general singular divisors remains open here.

## A precise remaining hypothesis

[HPLMain](src/HPLMain.lean) reduces the algebraic smooth-flag criterion `Divisor11`, and the fourfold reduction to primitive (2,2) classes, to [IsolatedExtension](src/HPLPuncture.lean). This is the isolated-point extension problem for a closed subset smooth of complex dimension three off the origin. The proof constructs immersed charts on a punctured cone, then uses [homogeneous Taylor coefficients](src/HPLChow.lean) to give the actual projective equations once analytic extension at the vertex is available. The extension statement is an explicit premise. No proof of the algebraicity of general primitive classes is claimed.

## Reproduce

Unpack the archive. Install Lean 4.33.1 and build the Mathlib dependencies of [the pinned formal-conjectures commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From the unpacked directory run

```bash
sha256sum -c SHA256SUMS
export FORMAL_CONJECTURES=/path/to/formal-conjectures
export HODGE_OLEAN_DIR="$(mktemp -d)"
export HODGE_JOBS=2
bash replay.sh HPLAudit
```

The local audit covered 1,039 modules with matching dependency hashes reused. The 290 new public declarations checked by [HPLAudit](src/HPLAudit.lean) use at most `propext`, `Classical.choice` and `Quot.sound`. This is a research branch, separate from the official single-file checker.

Archive SHA-256 `35e7839434879634f0e37bf642bdd710393d1afd60c26520c63390b9690b660b`.
