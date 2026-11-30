# An exact pure-noise calibration for phase linking

Take three channels with two independent observations per channel. Each complex observation has independent real and imaginary parts with law $N(0,1/2)$. Form the uncentered sample covariance, give each of its three off-diagonal pairs weight one, and maximize the sum of cosines of the phase residuals over vertex phases. The maximum possible score is 3.

**Pure noise reaches a score of at least $3\sqrt{3}/2$ with probability exactly $5/6$.** The theorem `PhaseLinking.gaussian_sample_triangle_probability` starts with the twelve independent real Gaussian coordinates and uses the optimized score of the observations. A second theorem gives the expectation lower bound $(1+5\sqrt{3})/4$. The original question asks about the expected score for general sample sizes and weights. [MathOverflow 492230](https://mathoverflow.net/questions/492230/on-the-expected-quality-of-a-rank-1-approximation-of-a-complex-gaussian-noise)

On an equally weighted cycle of length $n\ge3$, let $\delta\in(-\pi,\pi]$ be the sum of the observed edge phases modulo $2\pi$. The maximum is $n\cos(\delta/n)$. On a triangle, crossing the stated threshold is equivalent, almost surely, to the oriented product of the three Gram entries having nonnegative real part. With two observations, the squared overlap of the first two normalized channel vectors is uniform on $[0,1]$. Given overlap $r$, the threshold event for the independent third channel has probability $(1+r)/2$. Integrating with respect to the squared overlap gives $5/6$. [Cycle optimization](PhaseLinking/Cycle.lean) · [Gaussian calculation](PhaseLinking/Calibration.lean) · [Main theorems](PhaseLinking.lean)

## Reproduce

Run the following in this directory with Lean 4.33.1 and Lake. The included manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

`Verify.lean` prints the axioms used by the listed results.
