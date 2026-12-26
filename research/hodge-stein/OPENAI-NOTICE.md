# Third-party Lean sources

The 30 Lean files under `src/OAI/NumberTheory/Transcendence/` are from [OpenAI, math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence) at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. Their original copyright and author notices are preserved. See [the upstream Apache 2.0 license](OPENAI-LICENSE).

The port to Lean 4.33.1 replaces uses of the newer `ite_eq_left`, `ite_eq_right`, `dite_eq_left` and `dite_eq_right` lemmas with the corresponding `if_pos`, `if_neg`, `dif_pos` and `dif_neg` lemmas. Each changed file carries a modification notice. Under `Geo/` the changed files are

- `An/HolFamily.lean`
- `An/HolOs.lean`
- `An/HolRing.lean`
- `An/Immersion.lean`
- `An/Tangent.lean`
- `Analytic/Chart.lean`
- `Analytic/SCV.lean`

The interface with the Hodge development and the new proofs under `src/HRS*.lean` are separate from those upstream sources.
