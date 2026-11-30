import Mathlib

namespace PhaseLinking

/-- Quantile of the absolute overlap in complex dimension `k+2`, using an upper-tail uniform. -/
noncomputable def overlapQuantile (k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (1 - u ^ (((k : ℝ) + 1)⁻¹))

noncomputable def angleScore (w : ℂ) : ℝ := 3 * Real.cos (w.arg / 3)

noncomputable def overlapShift (r : ℝ) : ℝ := r / Real.sqrt (1-r^2)

noncomputable def shiftedScore (r : ℝ) (w : ℂ) : ℝ :=
  angleScore (w + (overlapShift r : ℂ))

/-- Coupled triangle score at `k+2` samples, driven by a uniform and two Gaussian scalars. -/
noncomputable def coupledScore (k : ℕ) (p : ℝ × ℂ × ℂ) : ℝ :=
  shiftedScore (overlapQuantile k p.1) (p.2.2 / p.2.1)

theorem overlapQuantile_mem_Ioo (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    overlapQuantile k u ∈ Set.Ioo 0 1 := by
  have h₁ := Real.rpow_lt_one hu.1.le hu.2 (by positivity : 0 < ((k : ℝ)+1)⁻¹)
  have h₂ := Real.rpow_pos_of_pos hu.1 (((k : ℝ)+1)⁻¹)
  constructor
  · exact Real.sqrt_pos.mpr (by linarith)
  · exact (Real.sqrt_lt' one_pos).mpr (by norm_num; linarith)

end PhaseLinking
