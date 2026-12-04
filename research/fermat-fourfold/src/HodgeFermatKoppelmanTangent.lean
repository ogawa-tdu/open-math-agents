import HodgeFermatKoppelmanGram
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The quadratic principal part of the denominator at the projective
diagonal, along every complex direction of a four-dimensional cubic chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanGram
open ResidueCharts Filter
open scoped Topology
noncomputable section

theorem gram_continuous (w : Six) : Continuous (gram w) := by
  unfold gram minor
  fun_prop

/-- Rescaling the actual nonlinear cubic chart gives its induced tangent
Gram form. This limit is taken through all nonzero complex parameters. -/
theorem tangent_gram_limit (A : ProjectiveChart) {x : Martinelli.V} (hx : x ∈ A.target)
    (v : Martinelli.V) :
    Tendsto (fun t : ℂ => gram (A.lift x) (A.lift (x + t • v)) / ‖t‖^2) (𝓝[≠] 0)
      (𝓝 (gram (A.lift x) (fderiv ℂ A.lift x v))) := by
  have hD := ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).hasFDerivAt
  have hd : HasDerivAt (fun t : ℂ => A.lift (x + t • v)) (fderiv ℂ A.lift x v) 0 := by
    have hline := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    simpa [Function.comp_def] using hD.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hs := (gram_continuous (A.lift x)).continuousAt.tendsto.comp
    (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have h := gram_affine_line (A.lift x) (t⁻¹ • (A.lift (x+t • v)-A.lift x)) t
  simp only [smul_smul, mul_inv_cancel₀ ht', one_smul, add_sub_cancel] at h
  simp only [zero_add, zero_smul, add_zero, Function.comp_apply]
  exact (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr ht'))).mpr (by
    rw [mul_comm]
    exact h.symm)

theorem tangent_gram_lower_bound (A : ProjectiveChart) {x : Martinelli.V} (hx : x ∈ A.target)
    (v : Martinelli.V) :
    Martinelli.radiusSq v ≤ 2 * gram (A.lift x) (fderiv ℂ A.lift x v) := by
  apply ge_of_tendsto ((tangent_gram_limit A hx v).const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hp := sq_pos_of_pos (norm_pos_iff.mpr ht')
  have h := chart_lower_bound A x (x + t • v)
  have hr : Martinelli.radiusSq (t • v) = ‖t‖^2 * Martinelli.radiusSq v := by
    simp [Martinelli.radiusSq, mul_pow, Finset.mul_sum]
  rw [add_sub_cancel_left, hr] at h
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact h

end
end OMA.FermatFourfold.Pham.KoppelmanGram
