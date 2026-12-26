# Isolated-point extension and algebraic divisors in Lean 4.33.1

[Verified sources with replay scripts](Hodge-Stein-4.33.1.zip) · [日本語の解説](README.ja.md) · [Audit](audit.log) · [Source fingerprints](stage.log)

This research companion to the [Left to Solve Hodge problem](https://lefttosolve.com/p/wp-hodge-conjecture) closes the extension hypothesis of the [previous divisor construction](../hodge-lelong/README.md). It leaves the general Hodge conjecture open.

## Main results

- [`isolated n`](src/HRSRamified.lean) proves the previously defined [`IsolatedExtension n`](../hodge-lelong/src/HPLPuncture.lean). For a closed subset of complex affine space accumulating at the origin, smooth of complex dimension three off the origin, finitely many analytic equations define its germ at the origin. The ambient dimension is arbitrary. No scaling symmetry or connectedness is assumed.
- [`surface_of_extension` and `divisor11_via_extension`](src/HRSMain.lean) apply this to projective surfaces and then to the analytic divisor construction. On a smooth projective threefold, Poincaré duals of rational classes with (1,1) period reading lie in the rational span of pushforward images from smooth algebraic surfaces with smooth curve sections. This is the project's `Divisor11` statement. It does not identify an individual cycle with a chosen oriented fundamental class.
- On a smooth projective fourfold we prove `AtDegree X 4 1` and `AtDegree X 4 2 ↔ Primitive22 hs`. The exact remaining condition is `Fourfold X ↔ Primitive22 hs ∧ AtDegree X 4 3`. The index k denotes homology degree 2k.
- A [second proof](src/HRSChow.lean) treats smooth projective submanifolds in every dimension. It gives homogeneous equations of any sufficiently high common degree defining the entire affine cone. It uses [OpenAI/math's smooth cone criterion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/An/ChowCuts.lean). See [port details](OPENAI-NOTICE.md) and [license](OPENAI-LICENSE).

## How ramification is handled

[Generic projections](src/HRSRegular.lean) give regular sheets on an [open set](src/HRSManifoldOpen.lean). Suitable complex lines meet the exceptional locus in at most countably many points. [Bounded holomorphic extension](src/HRSRemovable.lean) then applies both to the indicator of a given fiber cardinality and to the [symmetric coefficients](src/HRSTuple.lean). A [cluster tuple](src/HRSCluster.lean) works for every linear test at once. [Finite probes](src/HRSProbes.lean) recover exactly the fiber, including at critical values. This argument proves the isolated-point statement independently of the homogeneous cone criterion.

## Reproduce

The [audit module](src/HRSAudit.lean) checks 130 new declarations and the upstream cone criterion. Their reported axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`. The replay covered 1,111 modules, reusing compiled dependencies with matching source and transitive dependency fingerprints. The official problem remains open.

Unpack the archive and use Lean 4.33.1 with the built dependencies of [the pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following in the unpacked directory.

```bash
sha256sum -c SHA256SUMS
export FORMAL_CONJECTURES=/path/to/formal-conjectures
export HODGE_OLEAN_DIR="$(mktemp -d)"
export HODGE_JOBS=2
bash replay.sh HRSAudit
```

Archive SHA-256 is `001855244d5759a40a359d96f60c96e7347523e7d0ee6bf94c18736ae80aaa2d`.
