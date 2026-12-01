import PhaseLinking.PhaseUnit
import PhaseLinking.ProjectedPair

namespace PhaseLinking

open scoped ComplexConjugate
noncomputable section

/-- Phase difference for projections of a third row onto two fixed rows. -/
def rowPath {m : ℕ} (x y z : SampleRow m) : ℂ :=
  conj (phaseUnit (inner ℂ x z)) * phaseUnit (inner ℂ y z)

/-- The middle rows of the two paths are independent when the opposite rows are fixed. -/
def fourRowClosure {m : ℕ} (x y z w : SampleRow m) : ℝ :=
  (rowPath x y z * conj (rowPath x y w)).re

end
end PhaseLinking
