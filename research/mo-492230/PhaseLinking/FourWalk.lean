import PhaseLinking.Noise

namespace PhaseLinking

open MeasureTheory

/-- Real part of the product of four phase entries of the zero-diagonal observation matrix. -/
noncomputable def fourWalk {n m : ℕ} (z : Observations n m) (i j k l : Fin n) : ℝ :=
  if i = j ∨ j = k ∨ k = l ∨ l = i then 0
  else Real.cos ((gram z i j).arg + (gram z j k).arg + (gram z k l).arg + (gram z l i).arg)

/-- Expected closure cosine of a four-channel cycle under the raw Gaussian observations. -/
noncomputable def fourCycleMean (m : ℕ) : ℝ :=
  ∫ z, fourWalk z 0 1 2 3 ∂noiseLaw 4 m

end PhaseLinking
