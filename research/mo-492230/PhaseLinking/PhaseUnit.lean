import PhaseLinking.GaussianCoordinates

namespace PhaseLinking

noncomputable section

/-- The unit phasor of a nonzero complex number, extended by zero at the origin. -/
def phaseUnit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- Cosine similarity of the two phasors. -/
def phaseProduct (u v : ℂ) : ℝ := ((starRingEnd ℂ) (phaseUnit u) * phaseUnit v).re

@[fun_prop] theorem measurable_phaseUnit : Measurable phaseUnit := by
  unfold phaseUnit
  fun_prop

@[fun_prop] theorem measurable_phaseProduct :
    Measurable (fun p : ℂ × ℂ => phaseProduct p.1 p.2) := by
  unfold phaseProduct
  fun_prop

theorem norm_phaseUnit_le (z : ℂ) : ‖phaseUnit z‖ ≤ 1 := by
  by_cases hz : z = 0 <;> simp [phaseUnit, hz]

theorem abs_phaseProduct_le (u v : ℂ) : |phaseProduct u v| ≤ 1 := by
  unfold phaseProduct
  grw [Complex.abs_re_le_norm, norm_mul, Complex.norm_conj, norm_phaseUnit_le,
    norm_phaseUnit_le, one_mul]

theorem phaseUnit_mul (z w : ℂ) : phaseUnit (z*w) = phaseUnit z * phaseUnit w := by
  simp [phaseUnit, mul_div_mul_comm]

theorem conj_phaseUnit (z : ℂ) :
    (starRingEnd ℂ) (phaseUnit z) = phaseUnit ((starRingEnd ℂ) z) := by
  simp [phaseUnit]

theorem conj_mul_phaseUnit_re (z : ℂ) : ((starRingEnd ℂ) z * phaseUnit z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [phaseUnit, hz]
  · rw [phaseUnit, ← mul_div_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp

end
end PhaseLinking
