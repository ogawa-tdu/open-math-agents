# An exact pure-noise calibration for phase linking

Suppose all complex observations are independent, with real and imaginary parts independently distributed as $N(0,1/2)$. Form the uncentered sample covariance. Let $S^*$ be the maximum, over channel phases, of the weighted sum of cosines of the off-diagonal phase residuals. The source question asks how high this optimized score can be on average under pure noise. [MathOverflow 492230](https://mathoverflow.net/questions/492230/on-the-expected-quality-of-a-rank-1-approximation-of-a-complex-gaussian-noise)

## Exact threshold probability on a triangle

Take three channels with unit weight on every pair, so the maximum possible score is 3. For every number $m\ge 1$ of samples per channel, the exact probability of reaching $3\sqrt{3}/2$ is

$$
p_m=\Pr(S^*\ge 3\sqrt{3}/2)=\frac12+\frac12\int_0^1(1-t^2)^{m-1}\,dt.
$$

The first three probabilities are $1$, $5/6$, and $23/30$. The sequence decreases strictly, and $p_m\le 0.55$ holds exactly when $m\ge 79$. Its excess above one half satisfies $\sqrt{m}(p_m-1/2)\to\sqrt{\pi}/4$. The finite-sample comparisons use exact factorial arithmetic. [Observed-score theorems](PhaseLinking/TriangleCalibration.lean) · [Factorial formula](PhaseLinking/ThresholdSequence.lean) · [Rate via the Wallis product](PhaseLinking/ThresholdRate.lean)

On a triangle, the optimization gives $3\cos(\delta/3)$, where $\delta\in(-\pi,\pi]$ is the closure phase. The threshold is therefore equivalent to a nonnegative closure cosine. Fix the first two channel vectors and let $r$ be the absolute value of their normalized inner product. Almost surely, the probability over the third channel is $(1+r)/2$. Averaging over $r$ gives the integral above. [Cycle optimization](PhaseLinking/Cycle.lean) · [Conditional probability](PhaseLinking/ConditionalThreshold.lean) · [Integration in the raw Gaussian model](PhaseLinking/TriangleThreshold.lean)

## How the triangle score changes with sample size

Write $S_m^*$ for the optimized score of the unit-weight triangle with $m$ samples per channel. For every real threshold $s$ and every $m\ge1$, $\Pr(S_{m+1}^*\ge s)\le\Pr(S_m^*\ge s)$. The proof constructs scores with the observed distributions on a common probability space. In the limit their closure angle is uniform on $(-\pi,\pi]$, so the limiting exceedance probability on the score range $3/2\le s\le3$ is

$$
\lim_{m\to\infty}\Pr(S_m^*\ge s)=\frac{3}{\pi}\arccos(s/3).
$$

The expected score decreases strictly from $\mathbb E[S_1^*]=3$ to $9\sqrt3/(2\pi)\approx2.481$. Thus even with many independent samples, pure noise produces an optimized score averaging about 82.7% of the maximum. For a limiting exceedance probability $\alpha\in[0,1]$, the threshold is $3\cos(\pi\alpha/3)$. At 5% this is approximately $2.99589$ on a scale with maximum 3. [Common probability space](PhaseLinking/TriangleScoreLaw.lean) · [Threshold probabilities](PhaseLinking/TriangleScoreTails.lean) · [Expected score](PhaseLinking/TriangleScoreMean.lean)

## Adding channels at a fixed sample size

For a complete graph with $n\ge 2$ channels and equal unit weights, let $q_n(m)=\mathbb E[S^*_{n,m}]/\binom n2$. At one sample per channel $q_n(1)=1$. At every fixed $m\ge2$, $q_{n+1}(m)<q_n(m)$ for all $n\ge2$. In particular the expected fraction for a triangle bounds that of every larger complete graph at the same sample size.

Deleting each channel in turn counts each original edge equally often. The strict result holds already at the data level when the global optimized score per edge is compared with the average of the separately optimized scores per edge after deletion. Equality would force every edge phase residual to have zero sine: differentiate the full score and a deletion score with respect to the same channel phase, then subtract. The resulting requirement that all oriented triangle Gram products be real fails almost surely for Gaussian data when $m\ge2$. [Counting after deletion](PhaseLinking/ChannelDeletion.lean) · [Stationarity of the phase residuals](PhaseLinking/EdgeStationarity.lean) · [Channel-count theorems](PhaseLinking/ChannelComparison.lean)

## When the expected score per edge tends to zero

For any sequences of channel counts $n_j\ge2$ and independent sample counts $m_j\ge1$, the expected optimized score per edge satisfies

$$
q_{n_j}(m_j)\longrightarrow0\quad\Longleftrightarrow\quad n_j\longrightarrow\infty\ \text{and}\ m_j\longrightarrow\infty.
$$

The two counts can grow at arbitrary relative speeds. Aligning all edges incident to one channel gives $q_n(m)\ge\max\{2/n,b_m\}$, with $b_m>0$ at each finite sample size. For the upper bound, write $C_m$ for the expected cosine of the closure phase around four distinct channels. A deterministic fourth-moment inequality and a count of closed walks give $q_n(m)^4\le32/n+16|C_m|$. Conditional on the two opposite channel vectors, the paths through the other two channels are independent. This reduces $C_m$ to an average squared phase correlation, which tends to zero as $m$ grows. [Noise floors](PhaseLinking/CompleteNoiseFloor.lean) · [Four-cycle limit](PhaseLinking/FourCycleNoise.lean) · [Fourth-moment bound](PhaseLinking/CompleteMomentBound.lean) · [Joint limit theorem](PhaseLinking/JointScaling.lean)

## Expected score for general weights

For any positive number of channels, any fixed nonnegative pair weights, and $m\ge2$ samples per channel, write $T$ for the total weight and $d$ for the largest sum of weights incident to one channel. Then

$$
\mathbb E[S^*]\ge d+b_m(T-d),\qquad b_2=\frac{\pi}{6},\qquad b_{m+1}=\frac{2m}{2m+1}b_m.
$$

Choosing a channel of weighted degree $d$ as the phase reference aligns all its incident edges. Each remaining edge contributes the cosine of a triangle closure phase. For a unit-weight triangle with two samples, this gives $\mathbb E[S^*]\ge2+\pi/6$. [General lower bound](PhaseLinking/StarBound.lean) · [Triangle example](PhaseLinking/StarExample.lean)

## Reproduce

Run the following in this directory with Lean 4.33.1 and Lake. The included manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

`Verify.lean` prints the axioms used by the listed results.
