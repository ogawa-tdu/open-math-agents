import Mathlib

/-! The real Euclidean Laplacian of a complex-valued test on the plane. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

def second (f : ℂ → ℂ) (v z : ℂ) : ℂ := fderiv ℝ (fun x => fderiv ℝ f x v) z v

def lap (f : ℂ → ℂ) (z : ℂ) : ℂ := second f 1 z + second f Complex.I z

end OMA.HodgeLelong
