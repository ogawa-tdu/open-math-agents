import Mathlib

namespace PhaseLinking

/-- Closure cosine of three complex sample rows, oriented by the inner product. -/
noncomputable def rowTriangleCos {m : ℕ} (x y z : EuclideanSpace ℂ (Fin m)) : ℝ :=
  Real.cos ((inner ℂ x y).arg + (inner ℂ y z).arg + (inner ℂ z x).arg)

end PhaseLinking
