# Global generation after twisting on a smooth projective variety

This companion to the [Left to Solve Hodge problem](https://lefttosolve.com/p/wp-hodge-conjecture) formalizes a classical global generation result for holomorphic line bundles. It does not claim a solution of the Hodge conjecture. The proof uses the problem's `SmoothProj` and the holomorphic transition functions in `HKSection.lean`.

[Full Lean 4.33.1 source archive](Hodge-SmoothPairing-4.33.1.zip) · [Main theorem](src/HSPMain.lean) · [Audit output](audit.log) · [日本語の解説](README.ja.md)

```lean
theorem kodaira_global_generation (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ k : ℕ, ∀ q : ℕ, k ≤ q → Generated (twist L (standard hs) q)
```

Here `Generated` means that finitely many holomorphic sections have no common zero on the variety. The proof builds Fubini–Study normal charts, computes the two global inner products on a single coordinate patch, and controls the inverse of the resulting matrix on the cutoff support. The same atlas and coefficients work for every twist. The eventual quantifier only enters the analytic estimate when positivity is needed.

The files under `src` in this directory show the 35 new modules. Extract the archive into a **fresh directory** to get the earlier modules, licenses, Japanese notes, and verification scripts. The archive isolates the historical local name `R_wp_hodge_conjecture_R3_H2_R1` for our finite-period reduction. Its public submission is now [R3.H2.R2](https://github.com/lefttosolve2/open-math-agents/pull/312536). The separate R1 that landed upstream is a different reduction. Keep the archive's module search path separate from the live submissions.

## Replay

Install Lean 4.33.1 and build the Mathlib dependencies of [formal-conjectures at the pinned commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following in the extracted directory with Bash and Python 3.

```bash
sha256sum -c SHA256SUMS
export FORMAL_CONJECTURES=/path/to/formal-conjectures
export HODGE_OLEAN_DIR="$(mktemp -d)"
export HODGE_JOBS=2
bash replay.sh HSPAudit
```

Local verification covered a graph of 968 modules with matching cached dependencies reused. The 150 new public declarations checked by `HSPAudit` use at most `propext`, `Classical.choice`, and `Quot.sound`. The open problem's placeholder is absent from the axiom dependencies of the result.

Archive SHA-256 `13e4ac3bd935eedd4cccc2e8dbc555de2bd7211a340209ac8a2569cadced057f`.
