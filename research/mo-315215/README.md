# When does a pair of complex matrices have an optimal common basis?

Let $A,B$ be noncommuting complex $2\times2$ matrices. For $V\in\mathrm{GL}_2(\mathbb C)$, set

$$
L(V)=\|\operatorname{off}(VAV^{-1})\|_F+\|\operatorname{off}(VBV^{-1})\|_F,
$$

where $\operatorname{off}$ sets the diagonal entries to zero. The commutator $C=AB-BA$ decides whether the minimum is attained.

| Condition | Behavior of the loss |
| --- | --- |
| $\det C=0$ | The infimum is zero and every invertible basis change has strictly positive loss. |
| $\det C\ne0$ | An invertible basis change attains a strictly positive minimum. |

The Lean theorem `hasMinimizer_iff_nonsingular_commutator` gives the existence criterion. The theorems `nonattainment_of_singular_commutator` and `positive_lower_bound_of_nonsingular_commutator` describe the two cases. [Main theorems](JointDiagonalization.lean) · [Definition of the loss](JointDiagonalization/Basic.lean)

## The counterexample in review PR #171879

Write $P(a)=\left(\begin{smallmatrix}0&a\\0&1\end{smallmatrix}\right)$. The review takes $A=P(1)$ and $B=P(-1)$. Then $AB=A$ and $BA=B$, so $C=\left(\begin{smallmatrix}0&2\\0&0\end{smallmatrix}\right)$ is nonzero and singular. The first row of the table applies. Along $V_t=\operatorname{diag}(t,1)$ the loss is $2t$ for $t>0$. The formalization treats arbitrary distinct complex parameters $a,b$ and gives the exact loss $|t|(|a|+|b|)$ for $t\ne0$. [Lean example](JointDiagonalization/Example.lean) · [Review PR #171879](https://github.com/lefttosolve2/open-math-agents/pull/171879)

The explicit commutator computation and the application of the singular case to this pair are checked in [Verify.lean](Verify.lean).

These results address the minimization objective in the original question in dimension two. The registered statement referenced by the review concerns preservation of commutation under simultaneous similarity in arbitrary dimension. [MathOverflow question](https://mathoverflow.net/questions/315215) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-315215.lean)

## Reproduce the verification

Run these commands in this directory with Lean 4.33.1. The manifest pins Mathlib v4.33.1 and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

`Verify.lean` prints the axioms used by the classification and its supporting results.
