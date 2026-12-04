import HodgeFermatMartinelliRegularized
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of the regularized coefficients against compactly supported
tests, using the local integrability of the singular coefficient. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem norm_regularizedCoefficient_le (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 4) (z : V) :
    ‖regularizedCoefficient ε i z‖ ≤ ‖coefficient i z‖ := by
  by_cases hz : z = 0
  · subst z
    simp [regularizedCoefficient, coefficient]
  have hs := radiusSq_pos hz
  simp only [regularizedCoefficient, coefficient, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (add_nonneg hs.le hε)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hs 4)
    (pow_le_pow_left₀ hs.le (le_add_of_nonneg_right hε) 4)

theorem tendsto_regularizedCoefficient (i : Fin 4) (z : V) :
    Tendsto (fun ε : ℝ => regularizedCoefficient ε i z) (𝓝[>] 0) (𝓝 (coefficient i z)) := by
  by_cases hz : z = 0
  · subst z
    simp [regularizedCoefficient, coefficient]
  have h0 : ((radiusSq z + (0 : ℝ) : ℝ) : ℂ)^4 ≠ 0 := by
    simp only [add_zero]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (radiusSq_pos hz).ne')
  have hc : ContinuousAt (fun ε : ℝ => regularizedCoefficient ε i z) 0 :=
    continuousAt_const.div ((Complex.continuous_ofReal.comp
      (continuous_const.add continuous_id)).continuousAt.pow 4) h0
  simpa [regularizedCoefficient, coefficient] using hc.continuousWithinAt.tendsto

theorem tendsto_integral_regularizedCoefficient (i : Fin 4) {ψ : V → ℂ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ => ∫ z, regularizedCoefficient ε i z * ψ z) (𝓝[>] 0)
      (𝓝 (∫ z, coefficient i z * ψ z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖coefficient i z * ψ z‖)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((regularizedCoefficient_smooth ε hε i 1).continuous.mul hψ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact .of_forall fun z => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_regularizedCoefficient_le ε (le_of_lt hε) i z)
        (norm_nonneg _)
  · exact ((coefficient_locallyIntegrable i).integrable_smul_right_of_hasCompactSupport
      hψ hsupp).norm
  · exact .of_forall fun z => (tendsto_regularizedCoefficient i z).mul tendsto_const_nhds

end
end OMA.FermatFourfold.Pham.Martinelli
